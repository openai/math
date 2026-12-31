module

public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Phase
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Raw
public import OAI.NumberTheory.Langlands.BlochKato.GCC.RawLaw
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import OAI.NumberTheory.Langlands.FRep.ScalarSimple

/-!
# Diagonalizability and angular parts
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

/-! ### Slot spanning by simple constituents -/

section
variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [GeoAPI]
    {F : Type} [Field F] [NumberField F]
open Function FRep


theorem slot_span (s : Slot ι F) (T : Submodule ℂ s.val)
    (h : ∀ X : FRep (QpBar p) (AbsGal F), X.Geometric → X.Simple →
      ∀ f : (X.map ι.toRingHom).Hom s.val, Injective f → ∀ x, f x ∈ T)
    (u : s.val) : u ∈ T := by
  let P (Y : FRep ℂ (AbsGal F)) := ∀ f : Y.Hom s.val, Injective f → ∀ x, f x ∈ T
  have iso (X Y : FRep ℂ (AbsGal F)) (e : X.Iso Y) (h : P X) : P Y := by
    intro f hi x
    obtain ⟨e⟩ := e
    obtain ⟨y,rfl⟩ := e.surjective x
    exact h (f.comp e.toIntertwiningMap) (hi.comp e.injective) y
  have simple (Y : FRep ℂ (AbsGal F)) (hy : Y.Simple) : P Y := by
    intro f hi x
    let X := Y.map ι.symm.toRingHom
    have he : (X.map ι.toRingHom).Iso Y := round_trip Y ι.symm
    have hs : X.Simple := .of_map (he.simple.mpr hy)
    have hm : Y.Embeds s.val := ⟨f,hi⟩
    have ha : Eligible X := Eligible.of_embeds s.property (hm.map _)
    exact iso _ _ he (h _ ha.1 hs) f hi x
  suffices P s.val from this (.id _) injective_id u
  apply s.property.semisimple.induction (P := P) iso
  · intro f _ x
    rw [Subsingleton.elim x 0,map_zero]
    exact T.zero_mem
  intro X Y hx _ ih f hi xy
  obtain ⟨x,y⟩ := xy
  rw [show ((x,y) : X.prod Y) = X.inl Y x + X.inr Y y from
    Prod.ext (add_zero _).symm (zero_add _).symm, map_add]
  exact T.add_mem
    (simple X hx (f.comp (X.inl Y)) (hi.comp (by intro _ _ h; exact congrArg Prod.fst h)) x)
    (ih (f.comp (X.inr Y)) (hi.comp (by intro _ _ h; exact congrArg Prod.snd h)) y)


lemma slot_ext (s : Slot ι F) (a b : Module.End ℂ s.val)
    (h : ∀ X : FRep (QpBar p) (AbsGal F), X.Geometric → X.Simple →
      ∀ f : (X.map ι.toRingHom).Hom s.val, Injective f → ∀ x, a (f x) = b (f x)) :
    a = b :=
  LinearMap.ext (slot_span s (a.eqLocus b) h)

end

/-! ### Angular parts of semisimple operators -/

section
open WeilDegree _root_.NumberField

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {a b : (End ℂ V)ˣ}

@[expose] def Diagonalizable (f : End ℂ V) : Prop :=
  (⨆ z, eigenspace f z) = ⊤


lemma diagonalizable_of_semisimple {f : End ℂ V} (h : f.IsSemisimple) :
    Diagonalizable f := h.iSup_eigenspace_eq_top

lemma Diagonalizable.exists_angular (h : Diagonalizable a.val) :
    ∃ b, Angular a b := by
  rw [Diagonalizable, Submodule.iSup_eq_span] at h
  obtain ⟨J,B,hB⟩ : ∃ (J : Type) (B : Basis J ℂ V), ∀ j, ∃ z, B j ∈ eigenspace a.val z :=
    ⟨_,Basis.ofSpan h.ge,fun j => Set.mem_iUnion.mp (Basis.ofSpan_subset h.ge ⟨j,rfl⟩)⟩
  have hex (j) : ∃ z : ℂˣ, a.val (B j) = z.val • B j := by
    obtain ⟨z,hz⟩ := hB j
    rw [mem_eigenspace_iff] at hz
    have hn : z ≠ 0 := by
      rintro rfl
      exact B.ne_zero j (by simpa [← Module.End.mul_apply] using congrArg ((a⁻¹).val) hz)
    exact ⟨Units.mk0 z hn, hz⟩
  choose z hz using hex
  exact ⟨LAG.diagonal B (angPart ∘ z), J,FiniteDimensional.fintypeBasisIndex B,B,z,
    fun j => ⟨hz j,LAG.diagonal_apply _ _ _⟩⟩


section
omit [FiniteDimensional ℂ V]

lemma angular_apply (h : Angular a b)
    {x : V} {z : ℂ} (hx : a.val x = z • x) : b.val x = phase z • x := by
  classical
  obtain ⟨J,_,B,r,h⟩ := h
  apply B.repr.injective; ext i
  let f := B.coord i
  have rule {g : End ℂ V} {s : J → ℂ} (hg : ∀ j, g (B j) = s j • B j) :
      f (g x) = s i * f x := by
    have : f.comp g = s i • f := B.ext (fun j => by
      simp [hg, f, Finsupp.single_apply]
      split
      · subst j; rfl
      rfl)
    exact LinearMap.congr_fun this x
  have ha := rule (s := fun j => (r j).val) (fun j => (h j).1)
  rw [hx,map_smul,smul_eq_mul] at ha
  change f (b.val x) = f _
  rw [rule (s := fun j => phase ((r j).val)) (fun j => (h j).2),map_smul]
  by_cases hz : f x = 0
  · simp [hz]
  rw [mul_right_cancel₀ hz ha]; rfl


lemma angular_unique {c} (h : Angular a b) (hc : Angular a c) : b = c := by
  obtain ⟨J,_,B,r,h⟩ := h
  exact Units.ext (B.ext fun j => (h j).2.trans (angular_apply hc (h j).1).symm)

end


lemma angular_trace (h : Angular a b) :
    LinearMap.trace ℂ V b.val = (a.val.charpoly.roots.map phase).sum := by
  classical
  obtain ⟨J,_,B,r,h⟩ := h
  have mat (f : End ℂ V) (s : J → ℂ) (hf : ∀ j, f (B j) = s j • B j) :
      LinearMap.toMatrix B B f = Matrix.diagonal s := by
    ext i j
    simp [LinearMap.toMatrix_apply,hf,Matrix.diagonal_apply,Finsupp.single_apply,eq_comm]
    split
    · subst j; rfl
    rfl
  let s (j) := (r j).val
  have hr : a.val.charpoly.roots = Finset.univ.val.map s := by
    rw [← LinearMap.charpoly_toMatrix a.val B, mat _ s (fun j => (h j).1), Matrix.charpoly_diagonal]
    have e := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map s)
    rw [Multiset.map_map] at e
    exact e
  rw [LinearMap.trace_eq_matrix_trace _ B, mat _ (phase ∘ s) (fun j => (h j).2),
    Matrix.trace_diagonal, hr, Multiset.map_map]
  rfl

end

/-! ### Away from the coefficient prime: comparing a raw matrix and WD action -/

section
open WeilDegree _root_.NumberField

open Module

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [LocalWDData] [LocalWDTheory]
    {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)}
    {v : FinPlace F} {g : LocalWeil v.Comp}
    {l : ClosureHom F v.Comp}

/-- Image of a local Weil element at the chosen localization. -/
@[expose] def sigmaAt (l : ClosureHom F v.Comp) (g : LocalWeil v.Comp) : AbsGal F :=
  l.galMap (LocalWeil.toGalois _ g)


private lemma over (hX : X.Geometric)
    (hl : l.base = algebraMap F _) (hp : v.p.val ≠ p) (hg : deg g ≠ 0) :
    ∃ e : (X.wd v).r ≃ₗ[QpBar p] X, e.conj ((X.wd v).r.ρ g) = X.ρ (sigmaAt l g) := by
  obtain ⟨σ,rfl⟩ := v.loc.exists_auto l (by rw [hl]; rfl)
  obtain ⟨e,he⟩ := LocalWDAt.localWD_conj (hX.loc v) (by rwa [v.resChar_comp]) hg
  change (X.wd v).r ≃ₗ[QpBar p] X at e
  change e.conj ((X.wd v).r.ρ g) = X.ρ (v.loc.galMap _) at he
  let i := LinearMap.GeneralLinearGroup.toLinearEquiv (X.ρ.asGroupHom σ)
  refine ⟨e.trans i.symm, ?_⟩
  change i.symm.conj (e.conj _) = _
  rw [he,sigmaAt,ClosureHom.comp_galMap_apply,ClosureHom.auto_galMap_apply,map_mul,map_mul]
  rfl

variable (ι) in
lemma raw_conj (hX : X.Geometric)
    (hl : l.base = algebraMap F _) (hp : v.p.val ≠ p) (hg : deg g ≠ 0) :
    ∃ e : ((X.wd v).map ι.toRingHom).r ≃ₗ[ℂ] X.map ι.toRingHom,
      e.conj (((X.wd v).map ι.toRingHom).r.ρ g) =
        (X.map ι.toRingHom).ρ (sigmaAt l g) := by
  obtain ⟨e,he⟩ := over hX hl hp hg
  let := ι.toRingHom.toAlgebra
  refine ⟨LinearEquiv.baseChange _ ℂ _ _ e, ?_⟩
  change _ = (X.ρ _).baseChange ℂ
  rw [← he]
  change _ = (e.toLinearMap ∘ₗ (X.wd v).r.ρ g ∘ₗ e.symm.toLinearMap).baseChange ℂ
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp]
  rfl

variable (ι) in
lemma raw_roots (hX : X.Geometric)
    (hl : l.base = algebraMap F _) (hp : v.p.val ≠ p) (hg : deg g ≠ 0) :
    (X.map ι.toRingHom).roots (sigmaAt l g) = ((X.wd v).map ι.toRingHom).r.roots g := by
  obtain ⟨e,he⟩ := raw_conj ι hX hl hp hg
  unfold FRep.roots FRep.charpoly
  rw [← he,LinearEquiv.charpoly_conj]

end

/-! ### Diagonalizability and angular tuple -/

section
open WeilDegree _root_.NumberField

open Module Module.End

lemma Diagonalizable.induct {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : End ℂ V} (h : Diagonalizable A) {motive : V → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (eig : ∀ z : ℂ, ∀ x, x ≠ 0 → A x = z • x → motive x)
    (x : V) : motive x := by
  refine Submodule.iSup_induction (motive := motive) _ (h.ge (Submodule.mem_top (x := x))) ?_ zero add
  intro z x hx
  by_cases h : x = 0
  · exact h.symm ▸ zero
  exact eig z x h (mem_eigenspace_iff.mp hx)

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [LocalWDData] [LocalWDTheory]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]
    {F : Type} [Field F] [NumberField F]
    {v : FinPlace F} {g : LocalWeil v.Comp}
    {l : ClosureHom F v.Comp}

section

variable (e : ClosureHom ℚ F) (act : Actuation K ι)
    (hl : l.base = algebraMap F _) (hp : v.p.val ≠ p) (hg : deg g ≠ 0)
include e act hl hp hg

lemma simple_diagonalizable
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (hs : X.Simple) :
    Diagonalizable ((X.map ι.toRingHom).ρ (sigmaAt l g)) := by
  obtain ⟨E,hE⟩ := raw_conj ι hX hl hp hg
  rw [← hE]
  have h := diagonalizable_of_semisimple (act_semisimple act e hX hs g)
  apply top_unique
  rintro x -
  obtain ⟨x,rfl⟩ := E.surjective x
  induction x using h.induct with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | eig z x _ hx =>
    refine Submodule.mem_iSup_of_mem z (mem_eigenspace_iff.mpr ?_)
    change E ((((X.wd v).map ι.toRingHom).r.ρ g) (E.symm (E x))) = _
    rw [E.symm_apply_apply,hx,map_smul]


lemma slot_angular [GeoAPI] (s : Slot ι F) :
    ∃ y, Angular (s.val.ρ.asGroupHom (sigmaAt l g)) y := by
  apply Diagonalizable.exists_angular
  apply top_unique
  rintro x -
  refine slot_span s _ ?_ x
  intro X hX hs f _ y
  induction y using (simple_diagonalizable e act hl hp hg hX hs).induct with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | eig z x _ hx =>
    refine Submodule.mem_iSup_of_mem z (mem_eigenspace_iff.mpr ?_)
    change s.val.ρ _ _ = _
    rw [← f.isIntertwining, hx, map_smul]

end

lemma exists_tuple [GeoAPI]
    (act : Actuation K ι) (w : Window ι)
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp} {g : LocalWeil v.Comp} (hp : v.p.val ≠ p) (hg : deg g ≠ 0) :
    ∃! x, Tuple w l g x := by
  have ha (i) : ∃ y, Angular (w.orbit (projection l (g,1)) i) y :=
    slot_angular (l := l) (.id _) act (Subsingleton.elim ..) hp hg (w.x i)
  choose y hy using ha
  exact ⟨y,hy,fun x hx => funext fun i => angular_unique (hx i) (hy i)⟩

end

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
