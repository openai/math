module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.TorsionFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.RankOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy

/-! # Working with functions on a fiber -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

variable {k : Type} [Field k] {B : Vista k}
variable {X Y : QP k} {f : X ⟶ Y}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {i : k →+* R} {x : Y.space.pt i}
variable {ρ : R →+* S} {a : k →+* S}

/-- Points above x. Allows flexible structure map `a` on S. -/
def At (f : X ⟶ Y) (x : Y.space.pt i) (ρ : R →+* S) (z : X.space.pt a) : Prop :=
  ∃ e : ρ.comp i = a, f.hom.app a z = Y.space.map ρ e x

/-- Unit-valued function (use with `Natural`). -/
abbrev Func (f : X ⟶ Y) (x : Y.space.pt i) : Type 1 :=
  ∀ {S : Type} [CommRing S] (ρ : R →+* S) {a : k →+* S} (z : X.space.pt a),
    At f x ρ z → Sˣ

def Natural (F : Func f x) : Prop :=
  ∀ {S T : Type} [CommRing S] [CommRing T] (g : S →+* T)
    {ρ σ a b} {z : X.space.pt a} {w : X.space.pt b}
    {h : At f x ρ z} {h' : At f x σ w} (e : g.comp a = b),
    g.comp ρ = σ → X.space.map g e z = w →
      g (F ρ z h) = (F σ w h' : T)

namespace At

variable {z : X.space.pt a}

lemma over (h : At f x ρ z) : ρ.comp i = a := h.choose

lemma eqn (h : At f x ρ z) : f.hom.app a z = Y.space.map ρ h.over x := h.choose_spec

lemma same {w : X.space.pt a} (h : At f x ρ z) (h' : At f x ρ w) :
    f.hom.app a z = f.hom.app a w := h.eqn.trans h'.eqn.symm

lemma map (h : At f x ρ z) (g : S →+* T) {b} (e : g.comp a = b) :
    At f x (g.comp ρ) (X.space.map g e z) :=
  ⟨by rw [RingHom.comp_assoc, h.over, e],
    by rw [Sch.NatHom.naturality, h.eqn, Sch.map_map]⟩

end At

namespace Fiber

def base (x : Y.space.pt i) : Sch.trivial R ⟶ Y.space.bc i where
  app ρ _ := Y.space.map ρ rfl x
  naturality g e _ := by subst e; exact (Sch.map_map ..).symm

abbrev Obj (f : X ⟶ Y) (x : Y.space.pt i) : Sch R :=
  Sch.fiberProd (f.hom.bc i) (base x)

lemma at_rep (p : (Obj f x).pt ρ) : At f x ρ p.1.1 := ⟨rfl,p.2⟩

def rep {z : X.space.pt a} (h : At f x ρ z) : (Obj f x).pt ρ :=
  ⟨(X.space.map (.id _) h.over.symm z,()), by
    change f.hom.app _ _ = Y.space.map ρ rfl x
    rw [Sch.NatHom.naturality, h.eqn, Sch.map_map]
    rfl⟩

lemma rep_val {z : X.space.pt (ρ.comp i)} (h : At f x ρ z) :
    (rep h).1.1 = z := Sch.map_id ..

def play (u : (Obj f x).Funcˣ) : Func f x :=
  fun {_} _ _ {_} _ h => Units.map ((Obj f x).eval (rep h)).toMonoidHom u

lemma play_val (u : (Obj f x).Funcˣ) {z : X.space.pt a} (h : At f x ρ z) :
    (play u ρ z h : S) = (Obj f x).eval (rep h) u := rfl

lemma play_nat (u : (Obj f x).Funcˣ) : Natural (play u) := by
  intro S T _ _ g ρ σ a b z w h h' e l m
  rw [play_val, play_val, ← Sch.eval_map_apply g l]
  congr 2
  refine Subtype.ext (Prod.ext ?_ rfl)
  obtain rfl := h.over
  obtain rfl := h'.over
  rw [rep_val]
  change X.space.map g e (rep h).val.1 = w
  rw [rep_val, m]

lemma is_play [(Obj f x).Aff] (F : Func f x) (hF : Natural F) :
    ∃ u : (Obj f x).Funcˣ, ∀ {S : Type} [CommRing S] (ρ : R →+* S) {a}
      (z : X.space.pt a) (h : At f x ρ z), (F ρ z h : S) = (Obj f x).eval (rep h) u := by
  refine ⟨F _ _ (at_rep (Obj f x).gpt), ?_⟩
  intro S _ ρ a z h
  obtain rfl := h.over
  symm
  refine hF _ ?_ (Sch.eval_over _) ?_
  · rw [← RingHom.comp_assoc, Sch.eval_over]
  · exact (congrArg (fun p => p.val.1) (Sch.map_eval_gpt (rep h))).trans (rep_val h)

open AlgebraicGeometry

lemma et (hf : f.IsEtCover) (x : Y.space.pt i) :
    IsFinite (Obj f x).scheme.hom ∧ Etale (Obj f x).scheme.hom := by
  obtain ⟨ft,et⟩ := ((show f.hom.IsEtCover from hf).bc i).of_ptPullback
    (Sch.fiberSquare _ (base x))
  have := Sch.trivial_isIso (R := R)
  unfold Obj
  rw [← Over.w (Sch.fiberSnd (f.hom.bc i) (base x)).scheme]
  exact ⟨inferInstance,inferInstance⟩

lemma ff [IsDomain R] [IsPrincipalIdealRing R] (hf : f.IsEtCover) (x : Y.space.pt i) :
    (Obj f x).FiniteFree :=
  let Z := Obj f x
  have := (et hf x).2
  have := Sch.Aff.of_finite (et hf x).1
  have := (Z.finite_scheme_iff).mp (et hf x).1
  have := (Z.flat_scheme_iff).mp inferInstance
  ⟨inferInstance, inferInstance⟩

private lemma detect (Z : Sch ℂ) [Etale Z.scheme.hom] (v : Z.Func)
    (h : ∀ x : Z.pt (.id ℂ), Z.eval x v = 0) : v = 0 := by
  let g (w : Z.Func) : Z ⟶ (QP.ga ℂ).space :=
    ⟨fun _ x => Z.eval x w, fun _ _ x => Sch.eval_map_apply _ _ x w⟩
  have := SmoothIntegral.reduced Z.scheme.hom
  have : g v = g 0 := Sch.hom_ext_ac (fun x => (h x).trans (map_zero _).symm)
  refine Sch.func_ext (fun x => ?_)
  exact congrArg (fun f => f.app _ x) this

lemma tester (hf : f.IsEtCover) {ρ : R →+* ℂ} (inj : Function.Injective ρ)
    {a} {z} (h : At f x ρ (a := a) z) : Tester (Obj f x) ρ := by
  have := (et hf x).2
  have : Etale ((Obj f x).bc ρ).scheme.hom :=
    MorphismProperty.of_isPullback ((Obj f x).isPullback_bc ρ) this
  exact ⟨inj, ⟨rep h⟩, detect _⟩

lemma tester_canopy (P : Canopy B Y) (x : Y.space.pt i) {ρ : R →+* ℂ}
    (inj : Function.Injective ρ) (e : ρ.comp i = B.emb) : Tester (Obj P.p x) ρ := by
  obtain ⟨_,hz⟩ := P.surj (Y.space.map ρ e x)
  exact tester P.cov inj ⟨e,hz⟩

end Fiber

lemma Fiber.exists_rep (e : ρ.comp i = a) (p : (Obj f x).pt ρ) :
    ∃ (z : X.space.pt a) (h : At f x ρ z), rep h = p := by
  subst e
  exact ⟨_, at_rep p, Subtype.ext (Prod.ext (rep_val _) rfl)⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Descent of scalar functions, checked at one geometric generic fiber. -/
lemma scalar (P : Canopy B Y) {ρ : R →+* ℂ}
    (inj : Function.Injective ρ) (e : ρ.comp i = B.emb)
    (F : Func P.p x) (hF : Natural F)
    (hc : ∀ (w z : B.pt P.Y) (hw : At P.p x ρ w) (hz : At P.p x ρ z),
      F ρ w hw = F ρ z hz) :
    ∃ u : Rˣ, ∀ {S : Type} [CommRing S] (σ : R →+* S)
      {a} (z : P.Y.space.pt a) (hz : At P.p x σ z), (F σ z hz : S) = σ u := by
  have := Fiber.ff P.cov x
  obtain ⟨v,hv⟩ := Fiber.is_play F hF
  obtain ⟨u,hu⟩ := (Fiber.tester_canopy P x inj e).constantUnit (f := v) (by
    intro p q
    obtain ⟨_,hw,rfl⟩ := Fiber.exists_rep e p
    obtain ⟨_,hz,rfl⟩ := Fiber.exists_rep e q
    rw [← hv, ← hv, hc _ _ hw hz])
  refine ⟨u, fun σ _ _ _ => ?_⟩
  rw [hv, hu, Sch.eval_algebraMap]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
