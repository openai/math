module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Germ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The full-level modular curve and powers

For `D ≥ 4`, `vine D 0` is our model of the modular curve with full
level-D marking. It is smooth and affine of dimension 1. We don't
formulate a universal property; we work via explicit complex
uniformization. `vine D t` is a fiber power of an elliptic curve over
the modular curve. It comes with a Book, giving the uniformization
using a base variable in the upper half-plane and a torus of real
dimension `2*t`; also we give morphisms realizing operations of
combining coordinates with markings and changing marking. Finally,
there is `W`, encoding a difference of abscissas, yielding a morphism
to the multiplicative group on the appropriate locus.

All are over the rationals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Edge Polar

lemma ext_pt {K : Type} [Field K] {X Y : QP K} (r : K →+* ℂ) {f g : X ⟶ Y}
    (h : ∀ x, f.hom.app r x = g.hom.app r x) : f = g := by
  have := SmoothIntegral.reduced (X.bc r).space.scheme.hom
  apply QP.hom_ext
  apply Sch.bc_injective_ff (ff_field r)
  change (f.bc r).hom = (g.bc r).hom
  apply Sch.hom_ext_ac
  exact h

variable (D t : ℕ) [Tall D]

/-- Full modular curve (t=0), or fiber power of the universal elliptic curve. -/
def vine : QP ℚ := (seed D).vine t

def book (r : ℚ →+* ℂ) : Book D t ((vine D t).scene r) :=
  (seed D).book t r

lemma dim_vine : (vine D t).Dim (t+1) := (seed D).dim t

instance : (vine D 0).space.Aff := (seed D).aff
instance : IsDedekindDomain (vine D 0).space.Func := (seed D).dedekind

variable {D t} {s : ℕ}

section Charts

variable (r : ℚ →+* ℂ)

/-- Flat uniformization, torus coordinates. Meaningful at positive height. -/
def ch (M : Label D) (z : ℂ) (x : Fin t → Tor) : (vine D t).space.pt r :=
  (seed D).ch r M z x

lemma book_ch (M : Label D) (q : Plane t) :
    (book D t r).ch M q = ch r M q.1 (positions q.2) :=
  (seed D).book_ch r M q

lemma onto_ch (p : (vine D t).space.pt r) : ∃ M z x, 0 < z.im ∧ ch r M z x = p := by
  obtain ⟨M,q,hq,rfl⟩ := (book D t r).onto p
  exact ⟨M,_,_,hq,(book_ch ..).symm⟩

lemma ext_ch {B : QP ℚ} {f g : vine D t ⟶ B}
    (h : ∀ M (z : ℂ), 0 < z.im → ∀ x, f.hom.app r (ch r M z x) = g.hom.app r (ch r M z x)) :
    f = g := by
  apply ext_pt r
  intro p
  obtain ⟨M,z,x,hz,rfl⟩ := onto_ch r p
  exact h M z hz x

lemma inj_ch (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    Function.Injective (ch (t := t) r M z) := by
  intro x y e
  obtain ⟨x,rfl⟩ := positions_surjective x
  obtain ⟨y,rfl⟩ := positions_surjective y
  obtain ⟨n,rfl⟩ := ((book D t r).fiber_eq (Tall.min D) hz).mp
    ((book_ch r M (z,x)).trans (e.trans (book_ch r M (z,y)).symm))
  simp

lemma map_nhds_ch (M : Label D) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) :
    map (Function.uncurry (ch r M)) (𝓝 (z,x)) = 𝓝 (ch r M z x) := by
  obtain ⟨x,rfl⟩ := positions_surjective x
  have e : map (Prod.map id positions) (𝓝 (z,x)) = 𝓝 (z,positions x) :=
    (IsOpenMap.id.prodMap isOpenMap_positions).map_nhds_eq
      (continuous_id.prodMap continuous_positions).continuousAt
  rw [← e, map_map, ← book_ch r M (z,x)]
  rw [← (book D t r).map_nhds M hz, show (book D t r).ch M = _ from funext (book_ch r M)]
  rfl

lemma continuousAt_ch (M : Label D) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) :
    ContinuousAt (Function.uncurry (ch r M)) (z,x) :=
  (map_nhds_ch r M hz x).le

/-- Uniformization of base. -/
def rootPt (M : Label D) (z : ℂ) : (vine D 0).space.pt r :=
  ch r M z 0

lemma ch_root (M : Label D) (z : ℂ) (x : Fin 0 → Tor) :
    ch r M z x = rootPt r M z :=
  congrArg _ (Subsingleton.elim ..)

lemma book_root (M : Label D) (q : Plane 0) :
    (book D 0 r).ch M q = rootPt r M q.1 := by rw [book_ch,ch_root]

lemma onto_rootPt (p : (vine D 0).space.pt r) : ∃ M z, 0 < z.im ∧ rootPt r M z = p := by
  obtain ⟨M,z,x,hz,rfl⟩ := onto_ch r p
  exact ⟨M,z,hz,(ch_root ..).symm⟩

lemma ext_rootPt {B : QP ℚ} {f g : vine D 0 ⟶ B}
    (h : ∀ M (z : ℂ), 0 < z.im → f.hom.app r (rootPt r M z) = g.hom.app r (rootPt r M z)) :
    f = g :=
  ext_ch r (fun M z hz x => by rw [ch_root]; exact h M z hz)

lemma rootPt_switch (γ : Mob) (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    rootPt r (tag γ M) (mz γ z) = rootPt r M z := by
  have e := (book D 0 r).switch γ M (z,0) hz
  rw [book_root,book_root] at e
  exact e

lemma rootPt_trans {M N : Label D} {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (e : rootPt r M z = rootPt r N w) : ∃ γ : Mob, tag γ M = N ∧ mz γ z = w := by
  obtain ⟨γ,_,rfl,h⟩ := (book D 0 r).trans hz hw
    ((book_root r M (z,0)).trans (e.trans (book_root r N (w,0)).symm))
  exact ⟨γ,rfl,congrArg Prod.fst h.symm⟩

lemma local_rootPt (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    ∃ g, (Salon ℂ).LocalIso ((vine D 0).scene r) (rootPt r M) g z := by
  obtain ⟨g,hg⟩ := (book D 0 r).iso M (z,0) hz
  have a : (Salon ℂ).HolAt (Salon (HolPlane 0)) (fun w => (w,0)) z :=
    Scene.holAt_salon_iff.mpr (by fun_prop)
  have b : (Salon (HolPlane 0)).HolAt (Salon ℂ) Prod.fst (z,0) :=
    Scene.holAt_salon_iff.mpr ((ContinuousLinearMap.fst ℂ ℂ (Fin 0 → ℂ)).analyticAt _)
  have c : (Salon ℂ).LocalIso (Salon (HolPlane 0)) (fun w => (w,0)) Prod.fst z := {
    left := .of_forall fun _ => rfl
    right := .of_forall fun _ => Prod.ext rfl (Subsingleton.elim ..)
    smooth := a.smooth
    smooth_inv := b.smooth
    hol := a
  }
  exact ⟨_,(c.trans hg).congr (.of_forall fun _ => book_root ..) (.refl ..)⟩

lemma holAt_rootPt (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    (Salon ℂ).HolAt ((vine D 0).scene r) (rootPt r M) z :=
  (local_rootPt r M hz).choose_spec.hol

lemma map_nhds_rootPt (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    map (rootPt r M) (𝓝 z) = 𝓝 (rootPt r M z) :=
  (local_rootPt r M hz).choose_spec.homeo.map_nhds_eq

lemma continuousAt_rootPt (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (rootPt r M) z :=
  (map_nhds_rootPt r M hz).le

end Charts

section Operations

/-- Fiberwise linear combinations and marked translation. -/
def linear (a : Fin s → Fin t → ℤ) (P : Fin s → Tile D) : vine D t ⟶ vine D s :=
  (seed D).linear a P

lemma linear_ch (a : Fin s → Fin t → ℤ) (P : Fin s → Tile D)
    (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (linear a P).hom.app r (ch r M z x) =
      ch r M z (fun i => (∑ j, a i j • x j) + spot M (P i)) :=
  (seed D).linear_ch a P r M hz x

/-- Projection to base. -/
def foot (D t : ℕ) [Tall D] : vine D t ⟶ vine D 0 :=
  linear 0 0

lemma foot_ch (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (foot D t).hom.app r (ch r M z x) = rootPt r M z := by
  rw [foot,linear_ch _ _ _ _ hz,ch_root]

lemma fiber_ch (r) (M) {z : ℂ} (hz : 0 < z.im) (q : (vine D t).space.pt r) :
    (foot D t).hom.app r q = rootPt r M z ↔ ∃ x, ch r M z x = q := by
  constructor
  · obtain ⟨N,w,hw,e⟩ := (book D t r).onto q
    subst q
    rw [book_ch,foot_ch _ _ hw]
    intro h
    obtain ⟨γ,rfl,rfl⟩ := rootPt_trans r hw hz h
    have e := (book D t r).switch γ N w hw
    rw [book_ch,book_ch] at e
    exact ⟨_,e⟩
  · rintro ⟨x,rfl⟩
    exact foot_ch _ _ hz x

lemma proper_foot (D t : ℕ) [Tall D] (r : ℚ →+* ℂ) : IsProperMap ((foot D t).hom.app r) := by
  have c := (foot D t).hom.continuous_app r
  have := ((vine D 0).scene r).t2
  have := (vine D 0).space.locallyCompact_pt r
  refine isProperMap_iff_isCompact_preimage.mpr ⟨c,fun K hK => ?_⟩
  apply (book D t r).compact _ (hK.isClosed.preimage c)
  intro M
  filter_upwards [(book D 0 r).avoids hK M, tendsto_comap.eventually (eventually_gt_atTop 0)]
    with z h hz x
  specialize h 0
  rw [book_root] at h
  rw [book_ch, Set.mem_preimage, foot_ch _ _ hz]
  exact h

lemma linear_foot (a : Fin s → Fin t → ℤ) (P : Fin s → Tile D) :
    linear a P ≫ foot D s = foot D t :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom,Sch.comp_app,linear_ch _ _ _ _ hz,foot_ch _ _ hz,foot_ch _ _ hz]

/-- Section from markings. -/
def sectionOf (P : Fin s → Tile D) : vine D 0 ⟶ vine D s :=
  linear 0 P

lemma sectionOf_rootPt (P : Fin s → Tile D) (r) (M) {z : ℂ} (hz : 0 < z.im) :
    (sectionOf P).hom.app r (rootPt r M z) = ch r M z (fun i => spot M (P i)) := by
  rw [sectionOf,rootPt,linear_ch _ _ _ _ hz]; simp

lemma sectionOf_foot (P : Fin s → Tile D) : sectionOf P ≫ foot D s = 𝟙 _ :=
  ext_rootPt (algebraMap ℚ ℂ) fun M z hz => by
    rw [QP.comp_hom,Sch.comp_app,sectionOf_rootPt _ _ _ hz,foot_ch _ _ hz]
    rfl

/-- Fiberwise multiplication. -/
def times (D t N : ℕ) [Tall D] : vine D t ⟶ vine D t :=
  linear (fun i j => if i = j then N else 0) 0

lemma times_ch (N) (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (times D t N).hom.app r (ch r M z x) = ch r M z (N • x) := by
  rw [times,linear_ch _ _ _ _ hz]
  exact congrArg _ (funext fun i => by simp [ite_smul])

/-- Left marking change. -/
def deck (g : Label D) (t : ℕ) : vine D t ⟶ vine D t :=
  (seed D).deck g t

lemma deck_ch (g : Label D) (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (deck g t).hom.app r (ch r M z x) = ch r (g * M) z x :=
  (seed D).deck_ch g r M hz x

lemma deck_rootPt (g : Label D) (r) (M) {z : ℂ} (hz : 0 < z.im) :
    (deck g 0).hom.app r (rootPt r M z) = rootPt r (g * M) z :=
  deck_ch g r M hz 0

lemma deck_one (D t : ℕ) [Tall D] : deck (D := D) 1 t = 𝟙 _ :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [deck_ch _ _ _ hz,one_mul]
    rfl

lemma deck_mul (g h : Label D) (t : ℕ) :
    deck (g*h) t = deck h t ≫ deck g t :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom,Sch.comp_app,deck_ch _ _ _ hz,deck_ch _ _ _ hz,deck_ch _ _ _ hz,mul_assoc]

instance (g : Label D) (t : ℕ) : IsIso (deck g t) :=
  ⟨deck g⁻¹ t, by rw [← deck_mul,inv_mul_cancel,deck_one],
    by rw [← deck_mul,mul_inv_cancel,deck_one]⟩

lemma deck_foot (g : Label D) (t : ℕ) :
    deck g t ≫ foot D t = foot D t ≫ deck g 0 :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,deck_ch _ _ _ hz,
      foot_ch _ _ hz,foot_ch _ _ hz,deck_rootPt _ _ _ hz]

end Operations

/-- Abscissa at the point minus abscissa at h, in our model.
Considered away from zero point and zero h. -/
def W (h : Tile D) (M : Label D) (z : ℂ) (x : Tor) : ℂ :=
  (seed D).W h M z x

lemma frame_W {h : Tile D} (hh : h+h ≠ 0) (M : Label D) :
    Frame (spot M h) (W h M) :=
  (seed D).frame_W hh M

/-- Pulling back W to any open (more generally any parameter space)
avoiding the support of its divisor gives an algebraic unit. -/
lemma alg_W {h : Tile D} (hh : h+h ≠ 0) (r) {U : QP ℚ} (f : U ⟶ vine D 1)
    (hf : ∀ y, ∃ M z x, 0 < z.im ∧ ord (spot M h) x = 0 ∧
      f.hom.app r y = ch r M z (fun _ => x)) :
    ∃ u : U ⟶ QP.gm ℚ, ∀ y M (z : ℂ) x, 0 < z.im → x ≠ 0 →
      f.hom.app r y = ch r M z (fun _ => x) → gmval (u.hom.app r y) = W h M z x :=
  (seed D).alg_W hh r f hf

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
