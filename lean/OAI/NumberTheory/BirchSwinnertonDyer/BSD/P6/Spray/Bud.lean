module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Nibble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Root

/-!
# Roots over a canopy

A Bud is a choice of root upstairs, continuous and turn-equivariant.
Its nibble (`bite`) and Net representative will give Kummer.

Includes norm of Buds, giving the cochain identity for the Kummer norm
relation. No surjectivity hypothesis on the finite étale map in the
norm formula, nor on the Vista incidence.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray
open scoped Analytic
open ZMod (stdAddChar)

variable {k : Type} [Field k] {B : Vista k}
variable {X X' : QP k} {P : Canopy B X} {Q : Canopy B X'}
variable {f : X ⟶ X'} {x : B.pt X} {x' : B.pt X'}
variable {A : Type} [CommRing A]
variable {m n : ℕ} [NeZero m] [NeZero n]
variable {u : X ⟶ QP.gm k} {u' : X' ⟶ QP.gm k}

structure Bud (P : Canopy B X) (n : ℕ) (u : X ⟶ QP.gm k) extends Rad B n (P.p ≫ u)

@[instance_reducible]
def powerCanopy [CharZero k] (B : Vista k) (n : ℕ) [NeZero n] :
    Canopy B (QP.gm k) where
  Y := QP.gm k
  p := gmPower k n
  cov := ⟨(gmPower_etale_finite k n).2, (gmPower_etale_finite k n).1⟩
  surj := gmPower_surj B.emb

namespace Bud

@[instance_reducible]
def taut [CharZero k] (B : Vista k) (n : ℕ) [NeZero n] :
    Bud (powerCanopy B n) n (𝟙 _) :=
  ⟨Rad.taut B n⟩

def lift [CharZero k] (r : Bud P n u) : P.Lift (powerCanopy B n) u where
  g := r.up
  w := r.toRad.up_pow
  continuous := r.toRad.up_continuous
  turn t x := (r.toRad.up_eqv t x).symm

open Filter

lemma eventually_nonempty [CharZero k] (B : Vista k) (n : ℕ) [NeZero n] (u : X ⟶ QP.gm k) :
    ∀ᶠ P : Canopy B X in atTop, Nonempty (Bud P n u) := by
  filter_upwards [(powerCanopy B n).eventually_lift u]
  rintro P ⟨l⟩
  exact ⟨⟨(Rad.taut B n).pullAlong l.g l.continuous
    (fun t x => (l.turn _ _).symm) l.w⟩⟩

def smaller (r : Bud P n u) (d : m ∣ n) : Bud P m u :=
  ⟨r.reduce d⟩

section

variable {l : Type} [Field l] {C : Vista l} (s : C.Step k)
variable {P : Canopy s.src X}

def bc (r : Bud P n u) :
    Bud (P.bc s) n (u.bc s.map) where
  val := r.val
  pow := r.pow
  cont := r.cont
  eqv t := r.eqv (s.unturn t)

end

section

lemma same (u : X ⟶ QP.gm k) {x y : B.pt P.Y}
    (e : P.map x = P.map y) :
    (P.p ≫ u).hom.app B.emb x = (P.p ≫ u).hom.app B.emb y :=
  congrArg (B.map u) e

variable (r : Bud P n u)

/-- Geometric Kummer nibble, given a Bud. -/
def bite : Nibble B P.p (ZMod n) where
  val x y _ := r.gap x y
  cocycle e e' := (r.toRad.gap_add (same u e) (same u e')).symm
  move cx cy h :=
    (r.toRad.gap_lc cx cy (fun t => same u (h t))).apply_eq_of_preconnectedSpace _ _

lemma respects [CharZero k] : r.bite.Respects (cycTw k n) :=
  fun t _ _ e => r.toRad.gap_turn t (same u e)

lemma std_bite (x y e) :
    stdAddChar (r.bite.val x y e) = r.val y / r.val x :=
  r.toRad.std_gap (same u e)

lemma pull_bite [CharZero k] : (taut B n).bite.pull r.lift.box = r.bite := by
  ext
  rfl

lemma bite_smaller (d : m ∣ n) :
    (r.smaller d).bite = r.bite.coeff (ZMod.castHom d (ZMod m)) := by
  ext _ _ e
  exact r.toRad.gap_reduce d (same u e)

/-- Kummer representative on P. -/
def stroke : P.net (ZMod n) := r.bite.stroke

lemma deg : (P.net (ZMod n)).Deg 1 r.stroke := r.bite.deg_stroke

def sap (v : Vet P x) : ℂ := r.val v.v

omit [NeZero n] in
lemma pow_sap (v : Vet P x) :
    r.sap v ^ n = gmVal B.emb (B.map u x) := by
  rw [sap, r.pow]
  exact congrArg (gmVal _ ∘ B.map u) v.eqn

lemma V₁ (v w : Vet P x) :
    stdAddChar (v.V₁ r.stroke w) = r.sap w / r.sap v := by
  rw [Vet.V₁, stroke, Nibble.val_stroke]
  exact r.std_bite _ _ (v.pair_ok w)

end

lemma bite_bc {l : Type} [Field l] {C : Vista l} (s : C.Step k)
    {P : Canopy s.src X} (r : Bud P n u) :
    (r.bc s).bite = r.bite.bc s := by
  ext
  rfl

end Bud

/-! ### Norm roots -/

lemma continuous_fiber_prod {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {p : S → T} (h : IsFiniteCover p) {g : S → ℂ} (hg : Continuous g) :
    Continuous (fun t => ∏ᶠ s : p ⁻¹' {t}, g s) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨U,ht,ho,e,w,-⟩ := h.isBundle.exists_trivialization t
  let F := p ⁻¹' {t}
  have : Finite F := (h.finite t).to_subtype
  have hc : Continuous (fun x : U => ∏ᶠ i : F, g (e.symm (x,i))) :=
    continuous_finprod (fun i =>
      hg.comp (e.symm.continuous.comp (continuous_id'.prodMk continuous_const)).subtype_val)
      (locallyFinite_of_finite _)
  refine ContinuousOn.continuousAt
    (_root_.continuousOn_iff_continuous_domRestrict.mpr (hc.congr ?_)) (ho.mem_nhds ht)
  intro x
  let l (i : F) : p ⁻¹' {x.val} :=
    ⟨e.symm (x,i), show p _ = _ from by rw [← w, e.apply_symm_apply]⟩
  refine finprod_eq_of_bijective l ⟨?_,?_⟩ (fun _ => rfl)
  · intro i j eq
    exact congrArg Prod.snd (e.symm.injective
      (Subtype.ext (congrArg (fun z : p ⁻¹' {x.val} => z.val) eq)))
  · rintro ⟨s,hs⟩
    change p s = x at hs
    let y : p ⁻¹' U := ⟨s, show p s ∈ U from hs.symm ▸ x.prop⟩
    have hy : (e y).1 = x := Subtype.ext ((w y).trans hs)
    exact ⟨(e y).2, Subtype.ext (by simp only [l, ← hy, e.symm_apply_apply]; rfl)⟩

namespace Bud

variable (r : Bud (Q.base f) n u)

def basket (v : B.pt Q.Y) : ℂ :=
  ∏ᶠ w : (Q.up f).g ⁻¹' {v}, r.val w

omit [NeZero n] in
lemma basket_vet (v : Vet Q x') :
    r.basket v.v =
      ∏ᶠ x : B.map f ⁻¹' {x'}, r.sap (v.sprig x.prop) := by
  let l (x : B.map f ⁻¹' {x'}) : (Q.up f).g ⁻¹' {v.v} :=
    ⟨(v.sprig x.prop).v, v.up_sprig _⟩
  symm
  refine finprod_eq_of_bijective l ⟨?_,?_⟩ (fun _ => rfl)
  · intro x y eq
    exact Subtype.ext (((v.sprig x.prop).eqn).symm.trans
      ((congrArg (fun z => (Q.base f).map z.val) eq).trans (v.sprig y.prop).eqn))
  · intro w
    have hw : (Q.up f).g w = v.v := w.prop
    have e : B.map f ((Q.base f).map w) = x' := by rw [← (Q.up f).w, hw, v.eqn]
    exact ⟨⟨_,e⟩, Subtype.ext ((Q.pb f).ext
      ((v.up_sprig e).trans hw.symm) (v.sprig e).eqn)⟩

variable (hf : f.IsEtCover)

include hf in
lemma top_up (Q : Canopy B X') : IsFiniteCover (Q.up f).g :=
  (hf.top B.emb).pull (Q.pb f).flip

include hf in
omit [NeZero n] in
lemma basket_turn (t : B.Turn) (v : B.pt Q.Y) :
    r.basket (t.on _ v) = t.ring (r.basket v) := by
  have : Finite ((Q.up f).g ⁻¹' {v}) := ((top_up hf Q).finite v).to_subtype
  unfold basket
  rw [map_finprod _ (Set.toFinite _)]
  symm
  let l (w : (Q.up f).g ⁻¹' {v}) : (Q.up f).g ⁻¹' {t.on _ v} :=
    ⟨t.on _ w, ((Q.up f).turn t w).symm.trans (congrArg _ w.prop)⟩
  refine finprod_eq_of_bijective l ⟨?_,?_⟩ (fun _ => (r.eqv t _).symm)
  · exact fun _ _ eq => Subtype.ext ((t.bijective_on _).injective (congrArg Subtype.val eq))
  · rintro ⟨w,hw⟩
    obtain ⟨w,rfl⟩ := (t.bijective_on _).surjective w
    exact ⟨⟨w,(t.bijective_on _).injective (((Q.up f).turn t w).trans hw)⟩,rfl⟩

def IsNorm (B : Vista k) (f : X ⟶ X') (u : X ⟶ QP.gm k) (u' : X' ⟶ QP.gm k) : Prop :=
  ∀ x', gmVal B.emb (B.map u' x') = ∏ᶠ x : B.map f ⁻¹' {x'}, gmVal B.emb (B.map u x)

variable (h : IsNorm B f u u')

/-- Norm Bud, with value product over fiber. -/
def bunch : Bud Q n u' where
  val := r.basket
  cont := continuous_fiber_prod (top_up hf Q) r.cont
  eqv := r.basket_turn hf
  pow v := by
    have : Finite (B.map f ⁻¹' {Q.map v}) := ((hf.top B.emb).finite _).to_subtype
    let w : Vet Q (Q.map v) := ⟨v,rfl⟩
    change r.basket w.v ^ n = gmVal B.emb (B.map u' (Q.map v))
    rw [basket_vet, h, finprod_pow (Set.toFinite _)]
    exact finprod_congr (fun _ => pow_sap _ _)

lemma bunch_stroke :
    (r.bunch hf h).stroke = Q.trace hf _ r.stroke := by
  refine Vet.ext_V₁ _ _ ((r.bunch hf h).deg) ((Q.trace hf _).graded r.deg) ?_
  intro x' v w
  have : Finite (B.map f ⁻¹' {x'}) := ((hf.top B.emb).finite _).to_subtype
  apply ZMod.injective_stdAddChar
  rw [Vet.V₁_trace, V₁, stdAddChar_finsum]
  change r.basket w.v / r.basket v.v = _
  rw [basket_vet, basket_vet, ← finprod_div_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finprod_congr (fun _ => (V₁ _ _ _).symm)

end Bud

/-! ### Cup evaluation -/

namespace Vet

lemma V₂_cup (v w u : Vet P x) (a b : P.net A) (ha : (P.net A).Deg 1 a) :
    v.V₂ (Net.cup P.map A a b) w u = v.V₁ a w * w.V₁ b u := by
  rw [V₂, Net.val_cup (show 1+1=2 from rfl) ha]
  unfold V₁ pair
  exact congrArg₂ _
    (congrArg _ (Tuple.pair_eq rfl rfl).symm)
    (congrArg _ (Tuple.pair_eq rfl rfl).symm)

lemma V₂_cup_dye (v w u : Vet P x) (a : P.net A)
    (χ : B.pt X → A) (h : Steady χ) :
    v.V₂ (Net.cup P.map A a (Net.dye P.map χ h)) w u = v.V₂ a w u * χ x := by
  unfold V₂
  rw [Net.val_cup_dye, triple_eq]
  rfl

end Vet
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
