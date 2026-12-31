module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Proof of prime slot API

Assumes compatibility of the canonical specializations under restriction
to sectors (separate work).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

section ApertureTransfer

variable {K : GField} {v : FinPlace K} {a b r w : ℝ}
variable {A L M : Type*} [Lattice A] [BoundedOrder A]
    [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

variable {P : Profile K.G → L} {Q : Profile K.G → M}

section Lengths

variable {len : L → ℝ} {len' : M → ℝ}

omit [BoundedOrder L] [BoundedOrder M] in
lemma ApertureLengthsAt.transport (h : ApertureLengthsAt r w a b P len v)
    (hlen : ∀ f g, len' (Q f ⊓ Q g) = len (P f ⊓ P g)) :
    ApertureLengthsAt r w a b Q len' v where
  upper dis hw := (hlen _ _).trans_le (h.upper dis hw)
  formula dis hw hD hwid := (hlen _ _).trans (h.formula dis hw hD hwid)

omit [BoundedOrder L] [BoundedOrder M] in
lemma ApertureAt.transport (h : ApertureAt r w a b P len v)
    (hlen : ∀ f g, len' (Q f ⊓ Q g) = len (P f ⊓ P g))
    (hle : ∀ f g, P f ≤ P g → Q f ≤ Q g) :
    ApertureAt r w a b Q len' v where
  toApertureLengthsAt := h.toApertureLengthsAt.transport hlen
  through ha hb ht hm := hle _ _ (h.through ha hb ht hm)

end Lengths

omit [BoundedOrder L] [BoundedOrder M] in
lemma ApertureAt.of_lengths {len : L → ℝ} {len' : M → ℝ}
    (h : ApertureAt r w a b P len v)
    (hs : StrictMono len')
    (hlen : ∀ f g, len' (Q f ⊓ Q g) = len (P f ⊓ P g)) :
    ApertureAt r w a b Q len' v := by
  apply h.transport hlen
  intro f g hfg
  rw [← inf_eq_left]
  by_contra hc
  apply (hs (lt_of_le_of_ne inf_le_left hc)).not_ge
  conv_lhs => rw [← inf_idem (Q f)]
  rw [hlen, hlen, inf_idem, inf_eq_left.mpr hfg]

lemma ClusterAt.transport (x : Profile K.G → A)
    (l : BoundedLatticeHom A L) (m : BoundedLatticeHom A M)
    (hle : ∀ u v, l u ≤ l v → m u ≤ m v)
    (h : ClusterAt w a b (fun f => l (x f)) v) :
    ClusterAt w a b (fun f => m (x f)) v := by
  have eq (u v) (he : l u = l v) : m u = m v :=
    le_antisymm (hle _ _ he.le) (hle _ _ he.ge)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hw hs
    obtain ⟨dis,hfg⟩ := h.split f g hw hs
    rw [disjoint_iff, ← map_inf, ← map_bot m, ← map_sup]
    exact ⟨eq _ _ (by rw [map_inf, map_bot, dis.eq_bot]), eq _ _ (by rw [map_sup, hfg])⟩
  · intro c B s hs hL hw
    rw [← map_sup]
    apply eq
    rw [map_sup]
    exact h.spans B s hs hL hw
  · intro c t u y z hh hp he hw
    change t.sup (m ∘ fun I => x (Box.profile ⟨I,z,hh⟩)) = ⊤
    rw [← map_finset_sup, ← map_top m]
    apply eq
    rw [map_finset_sup, map_top]
    exact h.period hh hp he hw
  · intro c j B C hc hL hw
    exact hle _ _ (h.cross hc hL hw)
  · intro hu c j B C hc hL hw s
    exact hle _ _ (h.cross_unram hu hc hL hw s)
  · intro c j B C s t hc hL hB hC
    exact hle _ _ (h.cluster hc hL hB hC)

lemma ClusterAt.of_lengths (x : Profile K.G → A)
    (l : BoundedLatticeHom A L) (m : BoundedLatticeHom A M)
    (h : ClusterAt w a b (fun f => l (x f)) v)
    (len : L → ℝ) (len' : M → ℝ) (hs : StrictMono len')
    (hlen : ∀ u, len' (m u) = len (l u)) :
    ClusterAt w a b (fun f => m (x f)) v := by
  apply h.transport
  intro u z huz
  rw [← inf_eq_left, ← map_inf]
  by_contra hc
  rw [map_inf] at hc
  apply (hs (lt_of_le_of_ne inf_le_left hc)).ne
  rw [← map_inf, hlen, hlen, map_inf, inf_eq_left.mpr huz]

section Palette

variable {R : Arith} {A : Palette R K} {X : R.Bundle}
  {slot : Profile K.G → X.Cut}

lemma Aperture.atWindow (h : Aperture A X r w slot v) (hab : a ≤ b)
    (e : (A.place v).Eval) :
    ApertureAt r w a b (fun f => A.sp v a b X (slot f))
      (fun x => e.len x.obj) v where
  upper dis hw := h.upper e dis hw hab
  formula dis hw hD hwid := h.formula e dis hw hD (le_sub_iff_add_le'.mp hwid)
  through ha hb ht hm := h.through ha hb ht hm

lemma ClusterLaw.atWindow (h : ClusterLaw A X w slot v) (a b : ℝ) :
    ClusterAt w a b (fun f => A.sp v a b X (slot f)) v where
  split := h.split
  spans := h.spans
  period := h.period
  cross := h.cross
  cross_unram hu _ _ _ _ hc := h.cross_unram hu hc
  cluster := h.cluster

end Palette

end ApertureTransfer

section EvalTransfer

variable {R : Arith} {K : GField} {A : Palette R K} {X : R.Bundle}
    {r w : ℝ} {slot : Profile K.G → X.Cut} {v : FinPlace K}

lemma evalSlot_of_sector (ha : Aperture A X r w slot v) (hc : ClusterLaw A X w slot v)
    {u : R.Place} {s : Arith.Specialization u} {e : u.Eval}
    (d : (A.place v).Eval)
    (h : ∀ a b, ∃ g : BoundedLatticeHom (Sb (u.reduce a b X.obj))
      (Sb (A.reduce v a b X.obj)),
      (∀ x, d.len (g x).obj = e.len x.obj) ∧
      ∀ z, g (s.sp a b X z) = A.sp v a b X z) :
    EvalSlot s e X r w slot v where
  lengths := by
    intro a b hab
    obtain ⟨g, gl, gs⟩ := h a b
    refine (ha.atWindow hab d).toApertureLengthsAt.transport ?_
    intro i j
    rw [← gl, map_inf, gs, gs]
  aperture := by
    intro a b hab L _ _ len sp hm
    obtain ⟨g, gl, gs⟩ := h a b
    obtain ⟨hs, f, fl, fs⟩ := hm
    refine (ha.atWindow hab d).of_lengths hs ?_
    intro i j
    rw [fs, fs, ← map_inf, fl, ← gl, map_inf, gs, gs]
  cluster := by
    intro a b L _ _ len sp hm
    obtain ⟨g, gl, gs⟩ := h a b
    obtain ⟨hs, f, fl, fs⟩ := hm
    simp only [fs]
    refine ClusterAt.of_lengths (fun i => s.sp a b X (slot i)) g f ?_
      (fun x => d.len x.obj) len hs (fun x => (fl x).trans (gl x).symm)
    simp only [gs]
    exact hc.atWindow a b

lemma evalSlot_sector (ha : Aperture A X r w slot v) (hc : ClusterLaw A X w slot v)
    (e : (A.place v).Eval) :
    EvalSlot (A.spec v) e X r w slot v :=
  evalSlot_of_sector ha hc e fun _ _ =>
    ⟨BoundedLatticeHom.id _, fun _ => rfl, fun _ => rfl⟩

end EvalTransfer

variable {R : Arith} {K : GField} {A : Palette R K} {X : R.Bundle}
    {r w : ℝ} {slot : Profile K.G → X.Cut} {v : FinPlace K}

lemma evalSlot_of_picks [R.Grouping] [R.GroupingEval]
    (ha : Aperture A X r w slot v) (hc : ClusterLaw A X w slot v)
    {u : R.Place} {s : Arith.Specialization u} {e : u.Eval}
    (h : (A.place v).SectorOf u) (hs : s.Subsector (A.spec v)) (hp : e.Picks (A.place v)) :
    EvalSlot s e X r w slot v := by
  refine evalSlot_of_sector ha hc (e.part (A.place v)) fun a b =>
    ⟨h.partOutHom a b X.obj, h.len_partOut hp, hs a b X⟩

theorem primeSlotAPI [Arith.HaveCanSpec] [ApertureTheory] [∀ R : Arith, R.GroupingKit]
    (sub : ∀ {R : Arith} [R.Full] {u v : R.Place},
      v.SectorOf u → u.canSpec.Subsector v.canSpec) :
    PrimeSlotAPI where
  eval_slot := by
    intro B _ _ K X r w slot h p e
    have hg := Base.Regular.pal_good B K (fun _ => inferInstance)
    have hv : ((B.pal K).place (B.sector p e K)).SectorOf (B.prime p) :=
      B.subsector_prime (B.p_sector ..)
    exact evalSlot_of_picks (h.aperture hg _) (h.cluster hg _) hv (sub hv) (B.picks_sector ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
