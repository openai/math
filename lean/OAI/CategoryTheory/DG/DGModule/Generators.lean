import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.DGCat.Opposite
import OAI.CategoryTheory.DG.DGModule.Cofibrations

/-!
Generating families detect acyclicity of modules and invertibility of derived module maps.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Generator detection on dg modules. -/

open _root_.CategoryTheory.Limits
open scoped ZeroObject

variable {A B : DG.DGCat}

namespace DGCat

theorem built_opp (A : DG.DGCat) (P : A.Obj → Prop) (x : A.Obj) :
    (opp.obj A).bundled.BuiltFrom P x ↔ A.bundled.BuiltFrom P x := by
  constructor
  · intro e M h
    exact e.left M.transpose () h
  · intro e M h
    let double : Morita.DGFunctor A.bundled.underlying (opp.obj A).bundled.underlying.op :=
      oppSquare.hom.app A
    exact e.left (M.transpose.resL double) () h

theorem generates_opp (A : DG.DGCat) {ι : Type*} (x : ι → A.Obj) :
    (opp.obj A).bundled.Generates x ↔ A.bundled.Generates x := by
  rw [Morita.BundledCategory.generates_iff, Morita.BundledCategory.generates_iff]
  exact forall_congr' (built_opp A (Set.range x))

theorem splitGenerates_opp (f : A ⟶ B) : SplitGenerates (opp.map f) ↔ SplitGenerates f :=
  generates_opp B f.obj

end DGCat

namespace DGModule
variable {M N : DGModule A}

private abbrev asLeftModule (M : DGModule A) : Morita.LeftModule A.bundled.underlying :=
  Morita.Bimodule.fromLeft M.toLeftModule M.unit

private def leftModuleHom (g : M ⟶ N) : Morita.BimoduleMap (asLeftModule M) (asLeftModule N) where
  underlying := {
    f := fun _ a => g.app a
    left_natural := fun _ _ _ => g.linear
    right_natural := fun _ _ a z t => map_smul (g.app a).map (show ℂ from t) (show M.C a from z)
  }

open _root_.OAI.CategoryTheory.DG.DGCat

theorem built_acyclic_iff (P : A.Obj → Prop) (x : A.Obj) :
    A.bundled.BuiltFrom P x ↔
      ∀ M : DGModule A, (∀ a, P a → Chains.Acyclic (M.C a)) → Chains.Acyclic (M.C x) := by
  simp only [Chains.acyclic_iff]
  constructor
  · intro e M h
    exact e.left (asLeftModule M) () h
  · intro h
    rw [← built_opp]
    intro M hM
    let L : DGModule (opp.obj (opp.obj A)) :=
      ⟨M.transpose.underlying.left (), M.transpose.unital.b ()⟩
    exact h (restrict (oppSquare.hom.app A) L) hM

theorem built_weakEq_iff (P : A.Obj → Prop) (x : A.Obj) :
    A.bundled.BuiltFrom P x ↔
      ∀ {M N : DGModule A} (g : M ⟶ N), (∀ a, P a → (g.app a).QuasiIso) → (g.app x).QuasiIso := by
  constructor
  · intro e M N g h
    simp only [quasi_iff_total] at h ⊢
    exact e.testLeft (leftModuleHom g).toZigzag () h
  · intro h
    rw [built_acyclic_iff]
    intro M hM
    have z (a) : Chains.Acyclic ((ev a).obj (0 : DGModule A)) :=
      Chains.acyclic_of_zero ((ev a).map_isZero (isZero_zero _))
    let g : 0 ⟶ M := 0
    have we : WeakEq ((ev x).map g) :=
      h g (fun a ha => Chains.weakEq_of_acyclic _ (z a) (hM a ha))
    exact (Chains.weakEq_acyclic we).mp (z x)

theorem homotopical_ev (x : A.Obj) : Homotopical (ev x) := fun _ _ _ h => h x

def derivedEval (x : A.Obj) : HoAction (fun M : DGModule A => M.C x) :=
  (homotopical_ev x).hoAction

theorem derivedEval_ho (x : A.Obj) (g : M ⟶ N) :
    derivedEval x (ho g) = ho ((ev x).map g) :=
  (homotopical_ev x).map_ho g

theorem iso_derivedEval_ho (x : A.Obj) (g : M ⟶ N) :
    IsIso (derivedEval x (ho g)) ↔ (g.app x).QuasiIso := by
  rw [derivedEval_ho]
  change _ ↔ WeakEq ((ev x).map g)
  exact ⟨CofCategory.sat _, WeakEq.isIso⟩

theorem iso_ev_iff (k : DerivedHom M N) : IsIso k ↔ ∀ x, IsIso (derivedEval x k) := by
  constructor
  · intro _ x; infer_instance
  · exact cofibrationAxioms.reflect (fun x => (derivedEval x).functor)
      (fun _ _ g h x => (iso_derivedEval_ho x g).mp (h x)) k

theorem derivedEval_res (f : B ⟶ A) (x : B.Obj) (k : DerivedHom M N) :
    derivedEval x (derivedRestrict f k) = derivedEval (f.obj x) k :=
  ((derivedRestrict f).trans (derivedEval x)).same (derivedEval (f.obj x)) (by
    intro _ _ g
    rw [HoAction.trans_apply, derivedRestrict_ho, derivedEval_ho, derivedEval_ho]
    rfl) k

theorem iso_res_iff (f : B ⟶ A) (k : DerivedHom M N) :
    IsIso (derivedRestrict f k) ↔ ∀ x, IsIso (derivedEval (f.obj x) k) := by
  rw [iso_ev_iff]
  simp only [derivedEval_res]

theorem built_iso_iff (P : A.Obj → Prop) (x : A.Obj) :
    A.bundled.BuiltFrom P x ↔
      ∀ {M N : DGModule A} (k : DerivedHom M N), (∀ a, P a → IsIso (derivedEval a k)) →
        IsIso (derivedEval x k) := by
  rw [built_weakEq_iff]
  constructor
  · intro h M N k hk
    obtain ⟨_, p, _, g, i, hp, hi, e⟩ := cofibrationAxioms.zig k
    have := hp.isIso
    have := hi.isIso
    have h' : IsIso (derivedEval x (ho g)) :=
      (iso_derivedEval_ho _ _).mpr (h g fun a ha => (iso_derivedEval_ho a g).mp (by
        rw [← e, HoAction.comp, HoAction.comp]
        have := hk a ha
        infer_instance))
    have d : k = inv (ho p) ≫ ho g ≫ inv (ho i) := by rw [← e]; simp
    rw [d, HoAction.comp, HoAction.comp]
    infer_instance
  · intro h M N g hg
    exact (iso_derivedEval_ho _ _).mp (h _ (fun a ha => (iso_derivedEval_ho a g).mpr (hg a ha)))

end DGModule

open DGModule

namespace DGCat

variable {ι : Type*}

theorem generates_weakEq_iff (x : ι → A.Obj) :
    A.bundled.Generates x ↔
      ∀ {M N : DGModule A} (g : M ⟶ N), (∀ i, (g.app (x i)).QuasiIso) → WeakEq g := by
  rw [Morita.BundledCategory.generates_iff]
  constructor
  · intro h M N g e a
    apply (built_weakEq_iff _ a).mp (h a) g
    rintro _ ⟨i, rfl⟩
    exact e i
  · intro h a
    exact (built_weakEq_iff _ a).mpr
      (fun g e => h g (fun i => e _ ⟨i, rfl⟩) a)

theorem generates_iso_iff (x : ι → A.Obj) :
    A.bundled.Generates x ↔
      ∀ {M N : DGModule A} (k : DerivedHom M N), (∀ i, IsIso (derivedEval (x i) k)) → IsIso k := by
  rw [Morita.BundledCategory.generates_iff]
  constructor
  · intro h M N k e
    rw [iso_ev_iff]
    intro a
    apply (built_iso_iff _ a).mp (h a) k
    rintro _ ⟨i, rfl⟩
    exact e i
  · intro h a
    exact (built_iso_iff _ a).mpr
      (fun k e => (iso_ev_iff k).mp (h k (fun i => e _ ⟨i, rfl⟩)) a)

theorem generates_res_iff {C : ι → DG.DGCat} (f : (i : ι) → C i ⟶ A) :
    A.bundled.Generates (fun x : (Σ i, (C i).Obj) => (f x.1).obj x.2) ↔
      ∀ {M N : DGModule A} (k : DerivedHom M N), (∀ i, IsIso (derivedRestrict (f i) k)) →
        IsIso k := by
  simp only [generates_iso_iff, Sigma.forall, iso_res_iff]

theorem splitGenerates_weakEq_iff (f : B ⟶ A) :
    SplitGenerates f ↔ ∀ {M N : DGModule A} (g : M ⟶ N), WeakEq ((pull f).map g) → WeakEq g :=
  generates_weakEq_iff _

theorem splitGenerates_iff (f : B ⟶ A) :
    SplitGenerates f ↔ (derivedRestrict f).functor.ReflectsIsomorphisms := by
  rw [SplitGenerates, generates_iso_iff]
  constructor
  · intro h
    constructor
    rintro ⟨M⟩ ⟨N⟩ k e
    exact h k ((iso_res_iff f k).mp e)
  · intro h M N k e
    have : IsIso ((derivedRestrict f).functor.map k) := (iso_res_iff f k).mpr e
    exact isIso_of_reflects_iso k (derivedRestrict f).functor

end DGCat

end

end OAI.CategoryTheory.DG
