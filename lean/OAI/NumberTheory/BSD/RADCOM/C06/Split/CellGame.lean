module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Cell
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.DuelOps
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Cell

/-!
# Window calculus for duels
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Split

open Sheet Ob Arr Cut Coh Label MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

variable {W : Coh} {A B : W.C.Ob} {x y x' y' : W.G.Cut}

namespace Box

lemma map (b : Box A x y) {f} (i : W.Integral A B f) :
    Box B (f.map x) (f.map y) :=
  ⟨i.reg_map b.left, i.reg_map b.right, map_mono _ b.le⟩

lemma inf (b : Box A x y) (k : W.Reg A x') :
    Box A (x ⊓ x') (y ⊓ x') :=
  ⟨b.left.inf k, b.right.inf k, inf_le_inf_right _ b.le⟩

variable [W.Metric]

lemma map_peak_le {f} (b : Box A x y) (c : Box B x' y')
    (i : W.Integral A B f) (l : f.map x ≤ x') (r : f.map y ≤ y') (t) :
    f.map (peak A x y t) ≤ peak B x' y' t := by
  have a := b.lower t
  have d := c.lower t
  have k := (map_le_iff_le_comap (show x ≤ f.src.full by rw [i.on.src]; exact b.left.le)).mp
    (l.trans d.le)
  apply le_sup_right.trans
  apply c.le_peak (d.right.sup (i.reg_map a.right)) (d.le.trans le_sup_left)
    (sup_le (c.upper t).le ((map_mono _ (b.upper t).le).trans r))
  have g := i.score_le a.right d.right t
  have m := b.score_le t (a.right.inf (i.reg_comap d.right)) (le_inf a.le k)
    (inf_le_left.trans (b.upper t).le)
  linarith

lemma peak_le (b : Box A x y) (c : Box A x' y') (l : x ≤ x') (r : y ≤ y') (t) :
    peak A x y t ≤ peak A x' y' t := by
  have m := b.map_peak_le c (W.integral_id b.left.bundle)
  rw [map_id, map_id] at m
  have k := m (inf_le_left.trans l) (inf_le_left.trans r) t
  rwa [map_id, inf_eq_left.mpr (b.lower t).right.le] at k

private lemma ext_tail {u v : SLaw}
    (h : ∀ t, u.μ.real (Set.Ici t) = v.μ.real (Set.Ici t)) :
    u = v :=
  SLaw.ext (Measure.ext_of_Ici _ _ fun t =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h t))

lemma law_isom (b : Box A x y) {f} (i : W.Isom A B f) :
    cellLaw B (f.map x) (f.map y) = cellLaw A x y := by
  have adj {u v} (hu : W.Reg B u) : f.inv.map u ≤ v ↔ u ≤ f.map v := by
    rw [map_le_iff_le_comap, i.iso.comap_inv]
    rw [i.inv.on.src]; exact hu.le
  have c := b.map i.toIntegral
  apply ext_tail
  intro t
  have e := le_antisymm (b.map_peak_le c i.toIntegral le_rfl le_rfl t)
    ((adj (c.lower t).right).mp (c.map_peak_le b i.inv.toIntegral
      ((adj c.left).mpr le_rfl) ((adj c.right).mpr le_rfl) t))
  rw [← b.tail, ← c.tail, ← e, i.iso.mono.len_map, i.iso.mono.len_map]
  · rw [i.on.src]; exact b.left.le
  · rw [i.on.src]; exact (b.lower t).right.le

section
variable {X : W.G.Ob} {α : Type*} [MeasurableSpace α] {L : Label X.End α}
  (b : Box A x y) (h : L.IntegralOn A) (l : L.Stable x) (r : L.Stable y)

include b h l r

lemma peak_stable (t) : L.Stable (peak A x y t) := by
  refine ⟨by rw [h.obj]; exact (b.lower t).right.le, ?_⟩
  intro s
  exact b.map_peak_le b (h.proj s) (l.map_le s) (r.map_le s) t

lemma peak_event (s t) :
    peak A (x ⊓ L.cut s) (y ⊓ L.cut s) t = peak A x y t ⊓ L.cut s := by
  have k := b.inf (h.reg s)
  apply le_antisymm (le_inf (k.peak_le b inf_le_left inf_le_left t)
    ((k.upper t).le.trans inf_le_right))
  rw [← (b.peak_stable h l r t).map_proj]
  exact b.map_peak_le k (h.proj s) (l.map_proj s).le (r.map_proj s).le t

lemma split {s} (hs : MeasurableSet s) :
    cellLaw A (x ⊓ L.cut s) (y ⊓ L.cut s) + cellLaw A (x ⊓ L.cut sᶜ) (y ⊓ L.cut sᶜ) =
    cellLaw A x y := by
  have v {z} (k : L.Stable z) : len (z ⊓ L.cut s) + len (z ⊓ L.cut sᶜ) = len z := by
    rw [← len_sup ((L.cut_disjoint_compl hs).mono inf_le_right inf_le_right), k.split hs]
  apply ext_tail
  intro t
  rw [SLaw.μ_add, measureReal_add_apply, ← b.tail,
    ← (b.inf (h.reg s)).tail, ← (b.inf (h.reg sᶜ)).tail,
    b.peak_event h l r, b.peak_event h l r,
    sub_add_sub_comm, v (b.peak_stable h l r t), v l]

end

omit [W.Metric] in
lemma sat (b : Box A x y) : W.Sat (W.slice A x y) :=
  b.left.slice b.right b.le

lemma slope (b : Box A x y) : W.slope (W.cell A x y) = cellLaw A x y :=
  b.left.slope_cell b.right b.le

lemma pull {s} (v : W.Sat s) (b : Box s.obj x y) :
    cellLaw s.obj x y =
      cellLaw s.host ((W.η.slice s).pull x) ((W.η.slice s).pull y) := by
  have c : Box s.host ((W.η.slice s).pull x) ((W.η.slice s).pull y) :=
    ⟨v.reg_pull b.left, v.reg_pull b.right, (W.η.slice s).pull_mono b.le⟩
  obtain ⟨g, o, i⟩ := v.cell_iso_pull b.left b.right b.le
  rw [← c.slope, ← b.slope]
  exact W.slope_iso b.sat.obj o i

end Box

variable [W.Metric]

lemma cellLaw_self (h : W.Reg A x) : cellLaw A x x = 0 := by
  rw [← SLaw.mass_eq_zero, Box.mass ⟨h, h, le_rfl⟩, sub_self]

lemma cellLaw_slice {α : Type*} [MeasurableSpace α] {X Y : W.G.Ob}
    {L : Label X.End α} {M : Label Y.End α} {s} (v : W.Sat s)
    (h : L.IntegralOn s.host) (e : OnSlice (W.η.slice s) L M)
    {E} (hE : MeasurableSet E) :
    cellLaw s.obj ⊥ (M.cut E) =
      cellLaw s.host ((W.η.slice s).lo ⊓ L.cut E) ((W.η.slice s).hi ⊓ L.cut E) := by
  rw [(Box.low ((h.slice v e).reg E)).pull v, Slice.pull_bot, e.pull_cut]
  have k := e.stable_hi.inf (L.stable_cut E)
  have b : Box s.host _ _ :=
    ⟨v.reg_lo, v.reg_lo.sup (v.reg_hi.inf (h.reg E)), le_sup_left⟩
  rw [← b.split h e.stable_lo (e.stable_lo.sup k) hE,
    sup_inf_cut e.stable_lo k E, sup_inf_cut e.stable_lo k Eᶜ,
    inf_assoc, inf_idem, inf_assoc, (L.cut_disjoint_compl hE).eq_bot,
    inf_bot_eq, sup_bot_eq,
    sup_eq_right.mpr (inf_le_inf_right _ (W.η.slice s).lo_le_hi),
    cellLaw_self (v.reg_lo.inf (h.reg _)), add_zero]

namespace Box
variable [W.Strict]

omit [W.Metric] in
lemma leftMul (b : Box A x y) (h : W.Bundle B) :
    Box (B*A) ((gen B).full*x) ((gen B).full*y) :=
  ⟨h.reg_full.mul b.left, h.reg_full.mul b.right, mul_le_mul' le_rfl b.le⟩

variable [W.TensorCompat]

lemma law_leftMul (b : Box A x y) (h : W.Bundle B) :
    cellLaw (B*A) ((gen B).full*x) ((gen B).full*y) =
      W.slope B * cellLaw A x y := by
  rw [← b.slope, ← W.slope_mul h (show W.Bundle (W.cell A x y) from b.sat.obj)]
  have e := (h.whole.mul b.sat).slope_eq
  rw [h.whole.eta_mul b.sat, eta_whole, b.sat.eta.lo_whole_mul,
    Slice.hi_mul, hi_whole,
    b.left.eta_lo_slice b.right b.le, b.left.eta_hi_slice b.right b.le] at e
  exact e.symm

lemma law_neutral (b : Box A x y) (h : W.Neutral B) :
    cellLaw (B*A) ((gen B).full*x) ((gen B).full*y) =
      (W.r B).toNNReal • cellLaw A x y := by
  rw [b.law_leftMul h.bundle, h.semi.slope_eq]
  change (W.r B).toNNReal • (1 : SLaw) * _ = _
  rw [smul_mul_assoc, one_mul]

lemma peak_neutral (b : Box A x y) (h : W.Neutral B) (t) :
    peak (B*A) ((gen B).full*x) ((gen B).full*y) t = (gen B).full * peak A x y t :=
  b.peak_smul ((b.lower t).leftMul h.bundle) ((b.upper t).leftMul h.bundle)
    (b.law_neutral h) ((b.lower t).law_neutral h)

end Box

variable {G : Type} [MeasurableSpace G] {o : Root W G} {s : Shore o}

omit [W.Metric] in
lemma Shore.Window.box (i : s.Window x y) : Box s.B x y :=
  ⟨i.lo.reg, i.hi.reg, i.le⟩

variable [Group G] [W.Strict] [W.TensorCompat]

lemma Shore.Valid.inv_peak (h : s.Valid) (i : s.Window x y) (t) :
    s.Inv (peak s.B x y t) := by
  refine ⟨(i.box.lower t).right, ?_⟩
  rw [← i.box.peak_neutral h.root.neutral]
  exact (i.box.leftMul h.root.bundle).peak_stable h.integral i.lo.stable i.hi.stable t

end OAI.NumberTheory.BSD.RADCOM.Split
