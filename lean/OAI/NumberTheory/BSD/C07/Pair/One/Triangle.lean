module

public import OAI.NumberTheory.BSD.C07.Pair.One.Scalar
public import OAI.NumberTheory.BSD.C07.Pair.One.Shave
import OAI.NumberTheory.BSD.C07.Pair.Stable
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Geometry with a single label

Rectangles contribute their expected areas even in presence of an
additional age flag. For triangle volumes we sweep first along age
(on horizontal cross-sections), then along the vertical axis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Coupling

open HeckeWeil.AR Set PairOne

variable {G : Type*} {L : Type*} [RankLat L]

section

variable (p : Coupling L G) (a : Age L)

/-- Density, normalizing length formulas in a pair. Invariant under
horizontal width change and age restriction. -/
def density (p : Coupling L G) (a : Age L) : ℝ := total L / (a.height * (p.v.width * p.h.width))

theorem density_nonneg : 0 ≤ p.density a :=
  div_nonneg (total_nonneg _) (mul_nonneg a.pos.le (mul_nonneg p.v.pos.le p.h.pos.le))

theorem total_eq : total L = p.density a * (a.height * (p.v.width * p.h.width)) :=
  (div_mul_cancel₀ _ (mul_pos a.pos (mul_pos p.v.pos p.h.pos)).ne').symm

theorem density_harm (x : ℝ) :
    total L * x / (a.height * harm p.v.width p.h.width) =
      p.density a * (p.v.width + p.h.width) * x := by
  unfold density harm
  rw [← mul_div_assoc, div_div_eq_mul_div]
  ring

end

variable {p : Coupling L G} {a : Age L} {cap l e : ℝ}

theorem tri_le_rect (hl : 0 ≤ l) (g : G) : p.tri a cap l e g ≤ p.rect g e e :=
  tri_le fun u hu _ b hb c hc he =>
    inf_le_right.trans (p.rect_mono g (by cash) (by cash))

theorem tri_le_v (hl : 0 ≤ l) (g : G) : p.tri a cap l e g ≤ p.v.pkt g e :=
  (tri_le_rect hl g).trans inf_le_left

theorem tri_le_h (hl : 0 ≤ l) (g : G) : p.tri a cap l e g ≤ p.h.pkt g e :=
  (tri_le_rect hl g).trans inf_le_right

theorem tri_of_nonpos (hl : 0 ≤ l) (he : e ≤ 0) (g : G) :
    p.tri a cap l e g = ⊥ := by
  refine le_bot_iff.mp ((tri_le_v hl g).trans ?_)
  rw [p.v.pkt_of_nonpos _ he]

theorem diag_of_nonpos (hl : 0 ≤ l) (he : e ≤ 0) :
    p.diag a cap l e = ⊥ :=
  le_bot_iff.mp (iSup_le fun g => (tri_of_nonpos hl he g).le)

/-- Triangle just on age and the horizontal axis. -/
def wing (p : Coupling L G) (a : Age L) (cap l e : ℝ) (g : G) : L :=
  ⨆ u ∈ Icc 0 cap, a.boxlet u ⊓ p.h.pkt g (e - l * u)

theorem le_wing (g : G) {u c : ℝ} (hu : u ∈ Icc 0 cap) (hc : c ≤ e - l * u) :
    a.boxlet u ⊓ p.h.pkt g c ≤ p.wing a cap l e g :=
  le_iSup₂_of_le u hu (inf_le_inf le_rfl (p.h.mono g hc))

theorem tri_le_wing (g : G) : p.tri a cap l e g ≤ p.wing a cap l e g :=
  tri_le fun u hu hu' b hb c hc he =>
    (inf_le_inf le_rfl inf_le_right).trans (le_wing g ⟨hu,hu'⟩ (by cash))

theorem wing_mono (g : G) {e' : ℝ} (he : e ≤ e') :
    p.wing a cap l e g ≤ p.wing a cap l e' g :=
  iSup₂_le fun _ hu => le_wing g hu (sub_le_sub_right he _)

namespace Fits

variable (hy : p.Fits a)
include hy

theorem wing_stable (g : G) : p.v.Stable (p.wing a cap l e g) :=
  Panel.Stable.iSup fun u => Panel.Stable.iSup fun _ =>
    (hy.stable u).1.inf (hy.vh _ _)

variable [Infinite G]

theorem v_inf_wing (g : G) (b : ℝ) :
    p.v.pkt g b ⊓ p.wing a cap l e g =
      ⨆ u ∈ Icc 0 cap, a.boxlet u ⊓ p.rect g b (e - l * u) := by
  unfold wing
  rw [iSup_subtype', Panel.Stable.pkt_inf_iSup, iSup_subtype]
  · exact iSup_congr fun _ => iSup_congr fun _ => inf_left_comm ..
  · exact fun u => (hy.stable u).1.inf (hy.vh _ _)

theorem v_wing_le_tri (g : G) {b : ℝ} (hb : 0 ≤ b) :
    p.v.pkt g b ⊓ p.wing a cap l (e - b) g ≤ p.tri a cap l e g := by
  rw [hy.v_inf_wing]
  refine iSup₂_le fun u hu => ?_
  rcases le_total (e - b - l * u) 0 with h | h
  · simp [rect, p.h.pkt_of_nonpos _ h]
  · exact p.rect_le_tri a g hu.1 hu.2 hb h (by cash)

theorem tri_eq (hl : 0 ≤ l) (hv : e ≤ p.v.width) (g : G) :
    p.tri a cap l e g =
      ⨆ b ∈ Icc 0 p.v.width, p.v.pkt g b ⊓ p.wing a cap l (e - b) g := by
  apply le_antisymm _ (iSup₂_le fun b hb => hy.v_wing_le_tri g hb.1)
  refine tri_le fun u hu hu' b hb c hc he =>
    le_iSup₂_of_le b (show b ∈ Icc 0 p.v.width from ⟨hb, by cash⟩) ?_
  rw [rect, inf_left_comm]
  exact inf_le_inf le_rfl (le_wing g ⟨hu,hu'⟩ (by cash))

theorem len_wing (hl : 0 < l) (hc : cap ∈ Icc 0 a.height) (hh : e ≤ p.h.width) (g : G) :
    len (p.wing a cap l e g) =
      p.density a * p.v.width * primitive l e cap := by
  rw [primitive_eq_integral hl hc.1, ← intervalIntegral.integral_const_mul]
  apply len_braid hc.1 (a.mono.monotoneOn _)
  · intro r _ s _ hrs; exact p.h.mono _ (by cash)
  intro r hr s hs
  have ht : max (e - l * s) 0 ≤ p.h.width := max_le (by cash [hs.1]) p.h.pos.le
  rw [(hy.stable r).2.len_inf_pkt, min_eq_right ((div_le_one p.h.pos).mpr ht),
    a.law_of_le hr.1 (hr.2.trans hc.2), p.total_eq a]
  have := p.h.pos; have := a.pos
  field_simp

theorem len_tri_prefix (hl : 0 < l) (hc : cap ∈ Icc 0 a.height)
    (hv : e ≤ p.v.width) (hh : e ≤ p.h.width) (g : G) {d : ℝ} (hd : d ∈ Icc 0 p.v.width) :
    len (p.tri a cap l e g ⊓ p.v.pkt g d) =
      p.density a * (area l e cap - area l (e - d) cap) := by
  have hx := p.v.mono g
  have hy' : Antitone (fun t => p.wing a cap l (e - t) g) :=
    fun _ _ h => wing_mono _ (sub_le_sub_left h _)
  have eq := intervalIntegral.integral_comp_sub_left (a := 0) (b := d)
    (fun x => primitive l x cap) e
  rw [sub_zero] at eq
  rw [area_sub, ← eq, ← intervalIntegral.integral_const_mul, hy.tri_eq hl.le hv,
    braid_inf_prefix (hx.monotoneOn _) (hy'.antitoneOn _) hd]
  apply len_braid hd.1 (hx.monotoneOn _) (hy'.antitoneOn _)
  intro r hr s hs
  rw [inf_comm, (hy.wing_stable g).len_inf_pkt, max_eq_left hr.1,
    min_eq_right ((div_le_one p.v.pos).mpr (hr.2.trans hd.2)),
    hy.len_wing hl hc ((sub_le_self _ hs.1).trans hh)]
  have := p.v.pos
  field_simp

theorem len_tri (hl : 0 < l) (hc : cap ∈ Icc 0 a.height)
    (hv : e ≤ p.v.width) (hh : e ≤ p.h.width) (g : G) :
    len (p.tri a cap l e g) = p.density a * area l e cap := by
  have eq := hy.len_tri_prefix hl hc hv hh g (right_mem_Icc.mpr p.v.pos.le)
  rwa [p.v.pkt_width, inf_top_eq, area_of_nonpos hl hc.1 (sub_nonpos.mpr hv), sub_zero] at eq

theorem gap_tri_v (hl : 0 < l) (hc : cap ∈ Icc 0 a.height)
    (hv : e ≤ p.v.width) (hh : e ≤ p.h.width) (g : G) {d : ℝ} (hd : d ∈ Icc 0 p.v.width) :
    gap (p.tri a cap l e g) (p.v.pkt g d) = p.density a * area l (e - d) cap := by
  rw [gap_eq, hy.len_tri_prefix hl hc hv hh _ hd, hy.len_tri hl hc hv hh, ← mul_sub,
    sub_sub_cancel]

end Fits

/-- Length of a putative tangent segment. -/
def overlap (p : Coupling L G) (a : Age L) (cap l s j : ℝ) (g : G) : ℝ :=
  len (p.diag a cap l j ⊓ p.tri a cap l s g)

theorem Fits.overlap_self [Infinite G] (hy : p.Fits a)
    (hl : 0 < l) (hc : cap ∈ Icc 0 a.height)
    (hv : e ≤ p.v.width) (hh : e ≤ p.h.width) (g : G) :
    p.overlap a cap l e e g = p.density a * tangent l e e cap := by
  rw [overlap, inf_of_le_right (tri_le_diag g), tangent_self, hy.len_tri hl hc hv hh]

namespace ShortensAge

variable [Infinite G] {L' : Type*} [RankLat L'] {p' : Coupling L' G} {a' : Age L'}
  {g : G} {d : ℝ} {f : L → L'} (t : p.ShortensAge a p' a' g d f)
  {s j k : ℝ}
include t

theorem density_eq (hd : 0 ≤ d) : p.density a = p'.density a' := by
  unfold density
  rw [t.height, t.vwidth, mul_comm p'.v.width, mul_comm p'.v.width,
    mul_left_comm a'.height p.h.width, mul_left_comm a'.height p'.h.width,
    div_mul_eq_div_div, div_mul_eq_div_div (total L'), t.total_div hd]

theorem overlap_le (hy : p.Fits a) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hs : s ≤ p'.h.width) {i : G} (hi : i ≠ g) :
    p.overlap a cap l s j i ≤ p'.overlap a' cap l s j i := by
  have hdis : Disjoint (p.tri a cap l s i) (p.h.pkt g d) := by
    have hp := (p.h.isCompl_pkt hi.symm d).symm.disjoint
    rw [t.width, add_sub_cancel_right] at hp
    exact hp.mono_left ((tri_le_h hl i).trans (p.h.mono i hs))
  unfold overlap
  rw [← (t.len_eq_iff _).mpr (hdis.mono_left inf_le_right)]
  apply len_mono
  exact le_inf ((t.mono inf_le_left).trans (t.map_diag_le hy hd))
    ((t.mono inf_le_right).trans_eq (t.map_tri_of_ne hy hi))

/-- Increment comparison at the shortening label. The triangle
falls inside the cheaper diagonal after shortening. -/
theorem overlap_increment (hy : p.Fits a) (hd : 0 ≤ d)
    (hjk : j ≤ k) (h : s - d ≤ j) :
    p.overlap a cap l s k g - p.overlap a cap l s j g ≤
      (len (p.diag a cap l k) - len (p.diag a cap l j)) -
      (len (p'.omitting a' cap l k g) - len (p'.diag a' cap l j)) := by
  let D := p.diag a cap l
  let P := p.tri a cap l s g
  have hDj : f (D j ⊔ P) ≤ p'.diag a' cap l j := by
    rw [t.map_sup]
    refine sup_le (t.map_diag_le hy hd) ?_
    rw [show f P = _ from t.map_tri hy hd]
    exact (tri_mono g le_rfl h).trans (tri_le_diag g)
  have hDk : p'.omitting a' cap l k g ≤ f (D k ⊔ P) :=
    (t.omitting_le_map hy).trans (t.mono le_sup_left)
  have hgap := (sub_le_gap ..).trans ((gap_mono hDk hDj).trans (t.gap_le ..))
  rw [gap_of_ge (sup_le_sup (diag_mono le_rfl hjk) le_rfl)] at hgap
  unfold overlap
  cash only [hgap, len_val (D j) P, len_val (D k) P]

end ShortensAge

end OAI.NumberTheory.BSD.C07.Coupling

/-!
# The tangent argument

Widen and shorten at the same label to control increments of
`overlap`. Widening many times lets us find a step of small
growth (relative to predicted diagonal volume). The resulting
lower bound propagates **backwards** in threshold.

The only loss in comparing increments is from omitting one label
from diagonal volume. It's already enough to get a cofinite
tangent estimate; this is what lets us start the transfer argument.
Later we use exact volume estimates even omitting any label, so that
the estimate is sharp at every label. The two applications use
the same argument with different filters on labels.
-/

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR Set Filter PairOne
open scoped Topology

universe u

variable {G : Type*} {L : Type u} [RankLat L] {ν l cap s : ℝ}
  {p : Coupling L G} {a : Age L}

namespace Coupling

theorem Upper.bound (hu : p.Upper a ν) {e : ℝ}
    (hc : cap ∈ Icc 0 a.height) (he : e ≤ min p.v.width p.h.width) :
    len (p.diag a cap ν e) ≤
      p.density a * (p.v.width + p.h.width) * primitive ν e cap := by
  simpa only [a.boxlet_zero, gap_of_ge bot_le, len_bot, primitive_zero, sub_zero,
    density_harm] using hu 0 cap e le_rfl hc.1 hc.2 (by simpa only [mul_zero, sub_zero])

namespace Fits

variable [Infinite G]

/-- Lower volume via vertical expenditure alone. -/
private theorem lower_v (hy : p.Fits a) (hl : 0 < l)
    (hc : cap ∈ Icc 0 a.height) (hs : s ≤ p.h.width) :
    p.density a * p.v.width * primitive l s cap ≤ len (p.diag a cap l s) := by
  let A := p.v.width
  have hb : Tendsto (fun n : ℕ => A / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcont : Continuous (fun b => p.density a * A * primitive l (s - b) cap) := by
    unfold primitive; fun_prop
  rw [show primitive l s cap = primitive l (s - 0) cap by rw [sub_zero]]
  apply le_of_tendsto ((hcont.tendsto 0).comp hb)
  refine (eventually_ge_atTop 1).mono fun n hn => ?_
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq G n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hA : 0 < A := p.v.pos
  let b := A / n
  have hb : 0 ≤ b := by cash
  have hb' : b ≤ p.v.width := show b ≤ A by cash
  let W := p.wing a cap l (s - b)
  let r (i : G) := W i ⊓ p.v.pkt i b
  have hr (i : G) : len (r i) = p.density a * A * primitive l (s - b) cap * (b / A) := by
    unfold r W
    rw [(hy.wing_stable i).len_inf_pkt, max_eq_left hb,
      min_eq_right ((div_le_one p.v.pos).mpr hb'),
      hy.len_wing hl hc ((sub_le_self _ hb).trans hs)]
  have hcost : (∑ _i ∈ t, max b 0) ≤ p.v.width := by
    rw [Finset.sum_const, nsmul_eq_mul, ht, max_eq_left hb]
    exact show n * b ≤ A by cash
  calc
    _ = ∑ i ∈ t, len (r i) := by
      simp_rw [hr]
      rw [Finset.sum_const, ht, nsmul_eq_mul, mul_left_comm,
        show (n : ℝ) * (b / A) = 1 by cash, mul_one]
      rfl
    _ = len (t.sup r) := (p.v.len_sup_of_le hcost (fun _ _ => inf_le_right)).symm
    _ ≤ _ := len_mono (Finset.sup_le fun i _ =>
      (inf_comm ..).le.trans ((hy.v_wing_le_tri i hb).trans (tri_le_diag i)))

theorem lower_h (hy : p.Fits a) (hl : 0 < l)
    (hc : cap ∈ Icc 0 a.height) (hs : s ≤ p.v.width) :
    p.density a * p.h.width * primitive l s cap ≤ len (p.diag a cap l s) := by
  let q : Coupling L G := ⟨p.h,p.v⟩
  have hq : q.Fits a := ⟨hy.vh.symm, fun t => (hy.stable t).symm⟩
  have ρ : p.density a = q.density a := by
    unfold density
    rw [mul_comm p.v.width p.h.width]
  rw [ρ]
  apply (hq.lower_v hl hc hs).trans
  apply len_mono
  refine diag_le fun g u hu hu' b hb c hc e => ?_
  rw [rect, inf_comm (q.v.pkt g b)]
  exact p.rect_le_diag a g hu hu' hc hb (by cash)

end Fits

/-- A potential for a pair of thresholds. Upper slack at `k` plus
excess over the horizontal-only lower volume at `j`. -/
def potential (p : Coupling L G) (a : Age L) (cap l j k : ℝ) : ℝ :=
  (p.density a * (p.v.width + p.h.width) * primitive l k cap - len (p.diag a cap l k)) +
  (len (p.diag a cap l j) - p.density a * p.h.width * primitive l j cap)

/-- Rewrite increment comparison in terms of change of potential.
Shortening at label g from q to p. -/
theorem ShortensAge.overlap_cost [Infinite G]
    {L' : Type u} [RankLat L'] {q : Coupling L' G} {a' : Age L'}
    {g : G} {j k d η : ℝ} {f : L' → L}
    (t : q.ShortensAge a' p a g d f) (hq : q.Fits a')
    (hd : 0 ≤ d) (hjk : j ≤ k) (h : s - d ≤ j)
    (herr : len (p.diag a cap l k) - η ≤ len (p.omitting a cap l k g)) :
    q.overlap a' cap l s k g - q.overlap a' cap l s j g ≤
      p.potential a cap l j k - q.potential a' cap l j k +
      p.density a * (d * (primitive l k cap - primitive l j cap)) + η := by
  rw [potential, potential, t.density_eq hd, t.vwidth, t.width]
  cash only [t.overlap_increment (cap := cap) (l := l) hq hd hjk h, herr]

end Coupling

namespace DiagSystem

/-- Hypotheses needed for tangents at fixed `l`. -/
structure Control (S : DiagSystem G ν) (l : ℝ) (F : Filter G) : Prop where
  pos : 0 < l
  upper {L : Type u} [RankLat L] {p : Coupling L G} {a : Age L} {cap e : ℝ}
    (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width) :
    len (p.diag a cap l e) ≤
      p.density a * (p.v.width + p.h.width) * primitive l e cap
  loss {L : Type u} [RankLat L] {p : Coupling L G} {a : Age L} {cap e : ℝ}
    (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in F, len (p.diag a cap l e) - ε ≤ len (p.omitting a cap l e g)

theorem control_cofinite (S : DiagSystem G ν) : S.Control ν cofinite where
  pos := S.pos
  upper {_} _ {p _ _ _} hp hc he := (S.upper hp).bound hc
    (he.trans (le_min (harm_le_left p.v.pos p.h.pos) (harm_le_right p.v.pos p.h.pos)))
  loss _ _ _ _ hε := Coupling.eventually_omitting _ _ _ _ _ hε

namespace Control

/-- Universal lower bound (up to vanishing error) on tangent length
in the high-width regime. -/
private def Bound (S : DiagSystem.{u} G ν) (F : Filter G) (cap l s j r : ℝ) : Prop :=
  ∀ {L : Type u} [RankLat L] {p : Coupling L G} {a : Age L}, S.valid p a →
    cap ∈ Icc 0 a.height → s ≤ harm p.v.width p.h.width →
    ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ g in F, p.density a * r - ε ≤ p.overlap a cap l s j g

variable [Infinite G] {S : DiagSystem.{u} G ν} {F : Filter G} {j k : ℝ}
  (H : S.Control l F)
include H

theorem potential_nonneg (hp : S.valid p a)
    (hc : cap ∈ Icc 0 a.height) (hjk : j ≤ k) (hk : k ≤ harm p.v.width p.h.width) :
    0 ≤ p.potential a cap l j k :=
  add_nonneg (sub_nonneg.mpr (H.upper hp hc hk))
    (sub_nonneg.mpr ((S.fits hp).lower_h H.pos hc
      (hjk.trans (hk.trans (harm_le_left p.v.pos p.h.pos)))))

/-- Step down in threshold. Induct on a rough bound on the
potential: if widening makes the potential drop a lot use induction;
otherwise the increment estimate applies with small error. -/
private theorem step_aux (hjk : j ≤ k) (hk : k ≤ s)
    {d : ℚ} (hd : 0 < d) (hs : s - d ≤ j)
    {r r' : ℝ} (hr : Bound S F cap l s k r)
    (hr' : r' ≤ r - d * (primitive l k cap - primitive l j cap))
    {ε : ℝ} (hε : 0 < ε)
    (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (hw : s ≤ harm p.v.width p.h.width)
    (n : ℕ) (hn : p.potential a cap l j k < n * (ε / 3)) :
    ∀ᶠ g in F, p.density a * r' - ε ≤ p.overlap a cap l s j g := by
  induction n generalizing L with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    exact (hn.not_ge (H.potential_nonneg hp hc hjk (hk.trans hw))).elim
  | succ n ih =>
    obtain ⟨L',inst,q,a',hq,ht⟩ := S.widen hp d hd
    have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd.le
    obtain ⟨_,t₀⟩ := ht (Classical.ofNonempty : G)
    have hc' : cap ∈ Icc 0 a'.height := t₀.height.symm ▸ hc
    have hw' : s ≤ harm q.v.width q.h.width := hw.trans
      (harm_mono p.v.pos p.h.pos t₀.vwidth.ge (by rw [t₀.width]; exact le_add_of_nonneg_right hd'))
    -- Transfer back from the wider test by shortening at a different label.
    suffices h : ∀ᶠ g in F, q.density a' * r' - ε ≤ q.overlap a' cap l s j g by
      rw [t₀.density_eq hd'] at h
      refine h.mono fun g hg => hg.trans ?_
      obtain ⟨i,hi⟩ := exists_ne g
      obtain ⟨_,t⟩ := ht i
      exact t.overlap_le (S.fits hq) hd' H.pos.le
        (hw.trans (harm_le_right p.v.pos p.h.pos)) hi.symm
    rcases lt_or_ge (q.potential a' cap l j k) (n * (ε / 3)) with hn' | hn'
    · exact ih hq hc' hw' hn'
    have hdiff : p.potential a cap l j k - q.potential a' cap l j k ≤ ε / 3 := by
      cash only [hn, hn']
    have hε' : 0 < ε / 3 := by positivity
    filter_upwards [hr hq hc' hw' hε', H.loss hp hc (hk.trans hw) hε'] with g hg herr
    obtain ⟨_,t⟩ := ht g
    rw [t.density_eq hd'] at hg ⊢
    cash only [hg, hdiff, t.overlap_cost (S.fits hq) hd' hjk hs herr,
      mul_le_mul_of_nonneg_left hr' (p.density_nonneg a)]

private theorem step (hjk : j ≤ k) (hk : k ≤ s)
    {d : ℚ} (hd : 0 < d) (hs : s - d ≤ j)
    {r r' : ℝ} (hr : Bound S F cap l s k r)
    (hr' : r' ≤ r - d * (primitive l k cap - primitive l j cap)) :
    Bound S F cap l s j r' := by
  intro L _ p a hp hc hw ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (p.potential a cap l j k / (ε / 3))
  exact H.step_aux hjk hk hd hs hr hr' hε hp hc hw n
    ((div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hn)

private theorem bound_mesh (hc : 0 ≤ cap) (hj : j ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    Bound S F cap l s j
      (tangent l s j cap - 2 * δ * (primitive l s cap - primitive l j cap)) := by
  apply short_steps_down (P := fun j => Bound S F cap l s j
    (tangent l s j cap - 2 * δ * (primitive l s cap - primitive l j cap))) hj hδ
  · intro L _ p a hp hcp hw ε hε
    refine Eventually.of_forall fun g => ?_
    rw [(S.fits hp).overlap_self H.pos hcp (hw.trans (harm_le_left p.v.pos p.h.pos))
      (hw.trans (harm_le_right p.v.pos p.h.pos)), sub_self, mul_zero, sub_zero]
    exact sub_le_self _ hε.le
  intro x y hx hxy hy hsmall ih
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (show s - x < s - x + δ by cash)
  have hd₀ : 0 < (d : ℝ) := by cash
  apply H.step hxy.le hy (d := d) (by exact_mod_cast hd₀) (by cash) ih
  cash only [hd', hsmall, primitive_mono_e H.pos hc hxy.le,
    tangent_increment_lower H.pos hc s hxy.le]

private theorem bound_tangent (hj : j ≤ s) :
    Bound S F cap l s j (tangent l s j cap) := by
  intro L _ p a hp hc hw ε hε
  let M := p.density a * (2 * (primitive l s cap - primitive l j cap))
  have hm : 0 ≤ M :=
    mul_nonneg (p.density_nonneg a) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (primitive_mono_e H.pos hc.1 hj)))
  let δ := (ε / 2) / (M + 1)
  have hδ : 0 < δ := by positivity
  have herr : M * δ ≤ ε / 2 := by
    exact (mul_le_mul_of_nonneg_right (show M ≤ M+1 by cash) hδ.le).trans
      (mul_div_cancel₀ _ (by positivity : M + 1 ≠ 0)).le
  refine (H.bound_mesh hc.1 hj hδ hp hc hw (half_pos hε)).mono fun g hg => le_trans ?_ hg
  unfold M at herr
  cash -zeta only [herr]

/-- The tangent lower bound. Enlarge the horizontal width first to
bring the depths of interest into critical range. -/
theorem tangent_bound (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height)
    (hv : s < p.v.width) (hh : s ≤ p.h.width) (hj : j ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in F, p.density a * tangent l s j cap - ε ≤ p.overlap a cap l s j g := by
  obtain ⟨d,hd⟩ := exists_rat_gt (max 0 (s * p.v.width / (p.v.width - s)))
  have hd₀ : 0 < (d : ℝ) := (le_max_left ..).trans_lt hd
  obtain ⟨L',inst,q,a',hq,ht⟩ := S.widen hp d (by exact_mod_cast hd₀)
  obtain ⟨_,t₀⟩ := ht (Classical.ofNonempty : G)
  have hc' : cap ∈ Icc 0 a'.height := t₀.height.symm ▸ hc
  have hw : s ≤ harm q.v.width q.h.width := by
    rw [t₀.vwidth, harm, le_div_iff₀ (add_pos p.v.pos q.h.pos), t₀.width]
    cash only [hd,hv,p.h.pos]
  rw [← t₀.density_eq hd₀.le]
  refine (H.bound_tangent hj hq hc' hw hε).mono fun g hg => hg.trans ?_
  obtain ⟨i,hi⟩ := exists_ne g
  obtain ⟨_,t⟩ := ht i
  exact t.overlap_le (S.fits hq) hd₀.le H.pos.le hh hi.symm

end Control
end DiagSystem

end OAI.NumberTheory.BSD.C07
