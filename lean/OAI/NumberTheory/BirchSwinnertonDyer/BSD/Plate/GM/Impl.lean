module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Transverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexSm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.HolQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CompactFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RSoft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann

/-!
# Application to smooth projective families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GM

open Sheaf Sing Function TopologicalSpace
open scoped BSD.Common.Analytic

section Smooth

variable {A B : Type} {E : DG}

/-- The map f identifies with a given subobject at a filtration step. -/
def Identifies (f : A → E) (S : E.Sub) : Prop :=
  Injective f ∧ Set.range f = S

lemma identifies_iff {f : A → E} {g : B → E} {S : E.Sub}
    {a : A → B} (h : Bijective a) (e : ∀ x, f x = g (a x)) :
    Identifies f S ↔ Identifies g S := by
  rw [show f = g ∘ a from funext e, Identifies, Identifies,
    Set.range_comp, h.2.range_eq, Set.image_univ]
  refine and_congr_left' ⟨?_, fun k => k.comp h.1⟩
  intro k x y
  obtain ⟨x,rfl⟩ := h.2 x
  obtain ⟨y,rfl⟩ := h.2 y
  exact fun e => congrArg a (k e)

variable {X : Type} [TopologicalSpace X] {C : Scene X}
    [CompactSpace X]

private lemma smooth_identifies (k : Kahler C) (p : ℤ) :
    Identifies (fun x => C.smPer ((C.F p).ι.RΓ.H x)) (C.step p) := by
  rw [← identifies_iff (C.dRFToRΓ_qi p).bijective
    (f:=fun x => C.per ((C.dRF p).ι.H x))]
  · refine ⟨C.per_bijective.1.comp (k.pure.adapted_f p), Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  · intro x
    rw [← C.smPer_dRToRΓ]
    exact congrArg C.smPer (DG.Hom.H_comm (fun a => (C.dRFToRΓ_ι p a).symm) x)

private lemma smooth_balanced (k : Kahler C) : Balanced C.step := by
  suffices b : Balanced (fun p => (C.dRF p).hIm) from
    b.transfer C.per C.per_linear C.per_bijective (fun _ _ => C.per_mem_step)
  have := k.finite_dR
  have bar (p) := DG.along_of_bijective
    (Involutive.bijective C.dRBar_dRBar)
    (fun x => C.dRBar_mem_dRF (p:=p) (a:=x))
  refine balanced_of_split (φ:=starRingEnd ℂ) (Complex.conjAe.surjective)
    (fun p => (C.dRFbar p).hIm) C.dRBar.H C.dRBar_semilinear.H
    (bar 0).bijective (fun p => (bar p).mem) ?_ ?_
  · intro n p; simpa only [add_zero] using k.pure_bar.split n p
  · intro n p; simpa only [add_zero] using k.pure_bar.disjoint n p

end Smooth

/-! ## Period bridge -/

section Bridge

variable (Y : QP ℂ)

abbrev C := Y.scene (.id ℂ)

def holPer : (AForms Y hol).RΓ.H.Hom (Betti (Pt Y) ℂ) :=
  (C Y).smPer.comp (Y.holSmooth (.id ℂ)).RΓ.H

lemma holPer_linear : (holPer Y).Linear ℂ :=
  (C Y).smPer_linear.comp (Y.holSmooth_linear _).RΓ.H

lemma holPer_base (x) :
    holPer Y ((base Y).RΓ.H x) = CS.period (Pt Y) ℂ x := by
  rw [holPer, DG.Hom.comp_apply, ← (C Y).smPer_unit, ← hyper_comp]
  suffices (Y.holSmooth (.id ℂ)).comp (base Y) = (C Y).deRhamUnit by rw [this]
  ext y c
  change Y.holSmooth (.id ℂ) y (base Y y c) = _
  erw [base, point_apply,
    (Y.holSmooth_linear _).map_smul, Y.holSmooth_one, (C Y).deRhamUnit_smul]

def algPer : (AForms Y .alg).RΓ.H.Hom (Betti (Pt Y) ℂ) :=
  (holPer Y).comp (pass Y).RΓ.H

lemma algPer_linear : (algPer Y).Linear ℂ :=
  (holPer_linear Y).comp ((emptyB Y).formsHol_semilinear (.id ℂ)).RΓ.H

variable (h : Y.Proj)
include h

lemma hol_identifies (p : ℤ) :
    Identifies (fun x => holPer Y (((AForms Y hol).tail p).ι.RΓ.H x)) ((C Y).step p) := by
  obtain ⟨k⟩ := Y.nonempty_kahler (.id ℂ)
  refine (identifies_iff (Y.holSmoothF_qi (.id ℂ) p).RΓ.bijective ?_).mpr
    (smooth_identifies k p)
  intro x
  exact congrArg (C Y).smPer
    (hyper_square ((AForms Y hol).tail p).ι (Y.holSmooth _)
      (Y.holSmoothF _ p) ((C Y).F p).ι (fun _ => rfl) (fun _ _ => rfl) x)

lemma alg_identifies (p : ℤ) :
    Identifies (fun x => algPer Y (((AForms Y .alg).tail p).ι.RΓ.H x)) ((C Y).step p) := by
  refine (identifies_iff ((emptyB Y).formsHol_tail_QI h p).bijective ?_).mpr
    (hol_identifies Y h p)
  intro x
  exact congrArg (holPer Y)
    (hyper_square ((AForms Y .alg).tail p).ι (pass Y) ((pass Y).tail p)
      ((AForms Y hol).tail p).ι (fun _ => rfl) (fun _ _ => rfl) x)

def link : Bridge (AForms Y .alg) (Betti (Pt Y) ℂ) where
  map := algPer Y
  lin := algPer_linear Y
  inj p := (alg_identifies Y h p).1

lemma link_step : (link Y h).step = (C Y).step := by
  funext p
  exact DG.Sub.ext (fun x => Set.ext_iff.mp (alg_identifies Y h p).2 x)

lemma link_balanced : Balanced (link Y h).step := by
  obtain ⟨k⟩ := Y.nonempty_kahler (.id ℂ)
  convert smooth_balanced k using 1
  exact link_step Y h

end Bridge

/-! ## Constant coefficients -/

section
variable {Z : Type} [TopologicalSpace Z]

lemma taut [MetrizableSpace Z] : Taut Z where
  qi := RCompare_qi_metric
  surj A := A.flabby_R.res_any

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev weight {W : Type} [AddCommGroup W] [Module ℂ W] (w : W) : ℂ →+ W :=
  ((LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight w).toAddMonoidHom

lemma betti_span (h : FiniteType Z) (S : Submodule ℂ R)
    (P : Betti Z S → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ w : S, ∀ x, P (bCoeff Z (weight w) x))
    (x : Betti Z S) : P x := by
  obtain ⟨l,e⟩ := LinearMap.exists_extend (LinearMap.id (R:=ℂ) (M:=S))
  have k : l.toAddMonoidHom.comp S.subtype.toAddMonoidHom = .id S :=
    AddMonoidHom.ext (fun x => without_expected_type DFunLike.congr_fun e x)
  suffices ∀ y, P (bCoeff Z l.toAddMonoidHom y) by
    simpa only [bCoeff_bCoeff,k,bCoeff_id, DG.id_apply] using this (bCoeff Z S.subtype.toAddMonoidHom x)

  intro y
  induction y using (h.qbc_ring (algebraMap ℂ R) (RingHom.flat_algebraMap_iff.mpr inferInstance)).bc.induction with
  | add _ _ a b => rw [map_add]; exact add _ _ a b
  | smul r y =>
    rw [← bCoeff_scale]
    change P (bCoeff Z _ (bCoeff Z _ (bCoeff Z _ y)))
    have e : (l.toAddMonoidHom.comp (AddMonoidHom.smul r)).comp
        (algebraMap ℂ R).toAddMonoidHom = weight (l r) := by
      apply AddMonoidHom.ext
      intro c
      change l (r * algebraMap ℂ R c) = c • l r
      rw [mul_comm, ← Algebra.smul_def,map_smul]
    rw [bCoeff_bCoeff, bCoeff_bCoeff, e]
    exact one _ y

lemma constant_span [MetrizableSpace Z] [StronglyLocallyContractibleSpace Z]
    (h : FiniteType Z) (S : Submodule ℂ R)
    (P : (constant Z S).RΓ.H → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ w : S, ∀ x, P ((coef Z w).RΓ.H x))
    (x) : P x := by
  suffices ∀ y, ∃ z, P z ∧ CS.period Z S z = y by
    obtain ⟨z,p,e⟩ := this (CS.period Z S x)
    exact (CS.period_bijective Z S).1 e ▸ p
  apply betti_span h S
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b, add _ _ ha hb,map_add ..⟩
  · intro w y
    obtain ⟨y,rfl⟩ := (CS.period_bijective Z ℂ).2 y
    exact ⟨_,one w y,CS.period_coeff Z (weight w) y⟩
end


/-! ## Combining horizontal equation and specialization -/

variable {U : Set ℂ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

namespace Axis

variable {X : QP ℂ} {A : Axis X} {Y : U → QP ℂ}
    (s : ∀ z : U, A.Slice (Y z) z)
    (l : Lasts (fun z => (s z).mapPt))
    (L : ∀ z, Betti (Pt (Y z)) ℂ →ₗ[ℂ] V)

lemma generated (b) (h : (Y b).Proj) : (horizon s l).Generated b := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (Page (b:ℂ)))
  intro P _ add one x
  obtain ⟨x,rfl⟩ := ((s b).sheet_qi p).RΓ.2 x
  apply constant_span (C (Y b)).finiteType p.W (fun x => P (((s b).sheet p).RΓ.H x)) _ _ x
  · intro x y hx hy
    rw [map_add]
    exact add _ _ hx hy
  · intro g x
    rw [← hyper_comp]
    exact one _ (available s l b p g) x

local instance : MetrizableSpace (hol.site X) := inferInstanceAs (MetrizableSpace (Pt X))

lemma flat (h : Still (fun z => (s z).mapPt) L) :
    (horizon s l).Flat (fun z => (L z).comp (holPer_linear (Y z)).map) := by
  intro b S o i x
  have e (z i) :
      (L z).comp (holPer_linear (Y z)).map
        (((horizon s l).base z).RΓ.H ((constantMove ℂ (withinMap (s z).mapPt (U:=S) i)).RΓ.H x)) =
      L z (subPull (s z).mapPt i (CS.period S ℂ x)) := by
    exact congrArg (L z) ((holPer_base _ _).trans (CS.period_pull ..))
  simp_rw [e]
  exact h o i (CS.period S ℂ x)

def deck : Deck A.alg (fun z => (s z).map .alg) (fun z => AForms (Y z) .alg) where
  ev z := (s z).evAlg
  T := A.T
  lin z := (s z).evAlg_linear
  lin_T := A.T_linear
  spec z := (s z).specialization
  small p := by
    obtain ⟨n,hn⟩ := (emptyB X).forms_exists_le .alg
    exact A.alg.countable_tail hn (emptyB X).rank_forms_tail_le p

include l
lemma flows (p : ∀ z, (Y z).Proj) (h : Still (fun z => (s z).mapPt) L)
    (b : U) :
    Flows A.alg (fun z x => L z ((deck s).eval (link (Y z) (p z)) x)) b := by
  have hol_eq := (horizon s l).flows _ taut ((s b).closed_map hol).isEmbedding
    (flat s l L h) (generated s l b (p b))
  refine hol_eq.transfer (pass X) A.pass_wedge (fun z x => ?_)
  exact congrArg (L z) (congrArg (holPer (Y z)) (hyper_square (s z).evAlg
    (pass (Y z)) A.passQ (s z).evHol (fun _ => rfl) (s z).pass_ev x).symm)
end Axis

/-! ## Conclusion -/

theorem swings_disk_impl (o : IsOpen U) [ContractibleSpace U]
    (L : Line U) (X : QP L.R) (h : X.Proj) :
    Swings X L.σ := by
  have : ∀ z, Module.Finite ℂ (X.B (L.σ z) ℂ) := fun z =>
    (X.scene (L.σ z)).finiteType.finite_self ℂ
  have t := (h.fibered L.σ).threaded
  have p (z) : (L.fiber X z).Proj := h.bc (L.σ z)
  suffices SwingsWith X L.σ (fun z => (link _ (p z)).step) by
    simp_rw [link_step] at this
    exact @this
  refine (Axis.deck (L.slice X)).transverse X L.σ (fun z => link _ (p z)) o t
    (fun z => link_balanced _ (p z)) ?_
  intro V _ _ P hl
  exact Axis.flows (L.slice X) (L.slices_last X h) P p (L.slices_still X h o t hl)

end GM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
