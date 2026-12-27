module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GactRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder

/-!
Local trace. Finite case of global and local actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open BSD.Common BSD.Plate BSD.Plate.QP BSD.Plate.Sing
open scoped _root_.Topology Analytic

namespace BSD.Weight

section

variable {R : Type} [CommRing R] (X : QP R)
variable (b : R →+* K)

private lemma close_app {c : R →+* K} (h : c = b) (e : X.Close c b)
    {S : Type} [CommRing S] (a : K →+* S) (x : X.space.pt (a.comp c)) :
    e.hom.hom.app a x = X.space.map (.id S) (show _ = a.comp b from congrArg a.comp h) x := by
  subst c
  rw [Close.hom_refl, X.space.map_id]
  rfl

lemma fixed_inv_close {σ : K →+* K} (h : σ.comp b = b) (e : X.Close b (σ.comp b)) :
    ((Step.fixed X.space b σ h).qiso (X.bc b)).inv = e.hom := by
  have : ((Step.fixed X.space b σ h).qiso (X.bc b)).symm = e.iso :=
    Iso.ext_inv (QP.hom_ext (Sch.hom_ext fun a x => (close_app X b h e.symm a x).symm))
  exact congrArg Iso.hom this

variable (A : Type) [CommRing A] [GalTag A]

lemma move_bc (σ : K →+* K) :
    move A (X.bc b) σ = X.gal A b cx (cx.comp σ) :=
  X.gal_bc cx (cx.comp σ) A b (.id K)

lemma gact_fixed (g : GalAbs ℚ) (h : drift g b = b) :
    X.gact b A g = act A (X.bc b) (Step.fixed _ b _ h) := by
  have e : X.Close b (drift g b) := h.symm ▸ Close.refl X b
  ext x
  erw [gact_eq X b A e, act_apply, move_bc, fixed_inv_close _ _ h e]
  rfl

lemma eventually_gact_fixed :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ h : drift g b = b,
      (X.bc b).gact (.id K) A g = act A (X.bc b) (Step.fixed _ b _ h) := by
  filter_upwards [(eventually_seat.mp (X.eventually_gact_bc b (.id K))).1] with g e
  exact fun h => (e A).trans (gact_fixed X b A g h)

end

section

variable (ℓ : ℕ) [Fact ℓ.Prime]

def χlocal (X : QP K) (g : GalAbs ℚ) : ℚ_[ℓ] :=
  str ℚ_[ℓ] (X.gact (.id K) ℚ_[ℓ] g)

lemma eventually_χlocal_fixed {R : Type} [CommRing R] (X : QP R) (b : R →+* K) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ h : drift g b = b,
      χlocal ℓ (X.bc b) g = χ ℓ (X.bc b) (Step.fixed _ b _ h) := by
  filter_upwards [eventually_gact_fixed X b ℚ_[ℓ]] with g e
  exact fun h => congrArg (str _) (e h)

variable {X Y : QP K}

lemma eventually_χlocal_of_bijective (u : X ⟶ Y)
    (bij : Function.Bijective (u.B cx ℚ_[ℓ])) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), χlocal ℓ X g = χlocal ℓ Y g := by
  filter_upwards [(eventually_seat.mp (eventually_gact_B (.id K) u)).1] with g h
  exact (str_iso (Y.gact_linear (.id K) ℚ_[ℓ] g) (X.gact_linear (.id K) ℚ_[ℓ] g)
    (u.B_linear (arch (.id K)) _ _) bij (fun x => (h ℚ_[ℓ] x).symm)).symm

lemma eventually_χlocal_iso (u : X ⟶ Y) [IsIso u] :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), χlocal ℓ X g = χlocal ℓ Y g :=
  eventually_χlocal_of_bijective ℓ u (u.B_bijective _ _)

end

section Discrete

variable (X : Type) [TopologicalSpace X] [DiscreteTopology X]
variable (M : Type) [AddCommGroup M]

lemma co_discrete : (Co X M).Single 0 := by
  intro a
  change (Co X M).part 0 a = a
  apply sub_eq_zero.mp
  refine forall_zeroNear.mp fun x => zeroNear_iff.mpr ⟨{x}, by simp, ?_⟩
  rw [map_sub, DG.Hom.map_part, add_zero, (Co_single ↥({x} : Set X) M _).eq, sub_self]

lemma betti_discrete : (Betti X M).Single 0 := by
  intro a
  induction a using DG.H_induction
  exact (co_discrete _ _ _).cl _

lemma bAtPt_equiv : Function.Bijective (fun (b : Betti X M) x => bAtPt x b) := by
  refine ⟨fun {a b} h => bAtPt_ext (betti_discrete _ _ _) (betti_discrete _ _ _) (congrFun h), ?_⟩
  intro f
  exact ⟨(Co X M).cl (co₀ f) ((co_discrete X M).d _), funext fun x => (bAtPt_cl x _ _).trans (atPt_co₀ x f)⟩

def discreteEquiv (A : Type) [CommRing A] (ι : Type)
    (p : ι → X) (hp : Function.Bijective p) :
    Betti X A ≃ₗ[A] (ι → A) :=
  .ofBijective
    { toFun := fun b j => bAtPt (p j) b
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => bAtPt_smul _ _ _ }
    ((Equiv.arrowCongr (Equiv.ofBijective p hp).symm (.refl A)).bijective.comp
      (bAtPt_equiv X A))

end Discrete

section

variable (A : Type) [CommRing A]

private def pointHom (X : QP K) (x : X.space.pt (.id K)) :
    QP.trivial K ⟶ X :=
  ⟨{ app := fun a _ => X.space.map a rfl x
     naturality := by
       intro _ _ _ _ a b i hi _
       subst b
       rw [X.space.map_map] }⟩

private lemma point_eval (X : QP K) (x : X.space.pt (.id K)) (a : K →+* ℂ) (b : X.B a A) :
    (pointHom X x).B a A b = bCnst _ A (bAtPt (X.space.map a rfl x) b) :=
  bPull_const ..

private lemma inj_trivial (a : K →+* ℂ) :
    Function.Injective (bCnst ((QP.trivial K).space.pt a) A) :=
  have : Nonempty ((QP.trivial K).space.pt a) := ⟨()⟩
  bCnst_injective ..

variable [GalTag A] (X : QP K) (x : X.space.pt (.id K))

lemma bAtPt_gal (a c : K →+* ℂ) (b) :
    bAtPt (X.space.map c rfl x) (X.gal A (.id K) a c b) =
      bAtPt (X.space.map a rfl x) b := by
  have h := QP.gal_B (.id K) a c A (pointHom X x) b
  rw [point_eval, point_eval, gal_bCnst] at h
  exact inj_trivial A c h.symm

lemma bAtPt_act {σ : K →+* K} (s : Step X.space σ) (b) :
    bAtPt (X.space.map cx rfl (s.run x)) (act A X s b) =
      bAtPt (X.space.map cx rfl x) b := by
  rw [← Step.via_run, ← s.hom.naturality]
  let y := (X.bc σ).space.map (f := .id K) cx rfl (X.space.map (f := .id K) σ rfl x)
  refine (bAtPt_bPull y ((s.qiso X).hom.cont cx) (act A X s b)).symm.trans ?_
  change bAtPt y ((s.qiso X).hom.B cx A (act A X s b)) = _
  rw [act_apply, Hom.B_B, Iso.hom_inv_id, Hom.B_id, DG.id_apply]
  have e : y = X.space.map (f := .id K) (cx.comp σ) rfl x := X.space.map_map σ rfl cx rfl x
  rw [e]
  exact bAtPt_gal ..

lemma eventually_bAtPt_gact :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ b,
      bAtPt (X.space.map cx rfl x) (X.gact (.id K) A g b) =
        bAtPt (X.space.map cx rfl x) b := by
  refine (eventually_seat (b := .id K) |>.mp ?_).1
  filter_upwards [eventually_gact_B (.id K) (pointHom X x),
    (QP.trivial K).eventually_close (seat_drift (.id K))] with g e hg
  intro b
  have h := e A b
  rw [point_eval, point_eval, gact_bCnst _ _ _ hg] at h
  exact inj_trivial A cx h.symm

end

section

open AlgebraicGeometry

lemma finite_map_dim_zero {F : Type} [Field F] (X : QP F) (h : X.Dim 0) :
    IsFinite X.space.scheme.hom := by
  have : Etale X.space.scheme.hom :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mpr h
  have : LocallyQuasiFinite X.space.scheme.hom := by
    constructor
    intro U hU V hV e
    have := X.space.scheme.hom.etale_appLE hU hV e
    algebraize [(X.space.scheme.hom.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  exact IsFinite.of_locallyQuasiFinite _

lemma finite_dim_zero {R : Type} [CommRing R] {F : Type} [Field F]
    (X : QP R) (h : X.Dim 0) (a : R →+* F) : Finite (X.space.pt a) :=
    have := finite_map_dim_zero (X.bc a) (h.bc a)
    have : (X.bc a).space.FiniteFree :=
      ((X.bc a).space.finiteFree_iff_finite).mpr this
    (X.bc a).space.pt_finite (.id F)

variable (X : QP K)

lemma finite_cx_iff : Finite (X.space.pt cx) ↔ Finite (X.space.pt (.id K)) :=
  (X.space.finiteFree_iff_pt_finite cx).symm.trans (X.space.finiteFree_iff_pt_finite (.id K))

lemma bijective_cx (h : Finite (X.space.pt (.id K))) :
    Function.Bijective (X.space.map cx (f := .id K) rfl) :=
  X.space.map_bijective_finite_ac h cx

lemma eventually_gact_finitePt (A : Type) [CommRing A] [GalTag A]
    (h : Finite (X.space.pt (.id K))) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ b, X.gact (.id K) A g b = b := by
  filter_upwards [eventually_all.mpr (eventually_bAtPt_gact A X)] with g hg
  intro b
  have := X.space.t2Space_pt cx
  have := (finite_cx_iff X).mpr h
  apply (bAtPt_equiv (X.space.pt cx) A).1
  funext x
  obtain ⟨x, rfl⟩ := (bijective_cx X h).2 x
  exact hg x b

end

lemma bijective_K (σ : K →+* K) : Function.Bijective σ :=
  AlgHom.normal_bijective ℚ K K σ.toRatAlgHom

lemma χ_finite (ℓ : ℕ) [Fact ℓ.Prime] (X : QP K) {σ : K →+* K} (s : Step X.space σ)
    (h : Finite (X.space.pt (.id K))) :
    χ ℓ X s = Nat.card {x // s.run x = x} := by
  have := X.space.t2Space_pt cx
  have := (finite_cx_iff X).mpr h
  exact str_perm (act_linear _ X s) (betti_discrete (X.space.pt cx) _)
    (discreteEquiv (X.space.pt cx) _ _ _ (bijective_cx X h)) _ (s.run_bijective (bijective_K σ))
    (fun b x => bAtPt_act _ X x s b)

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
