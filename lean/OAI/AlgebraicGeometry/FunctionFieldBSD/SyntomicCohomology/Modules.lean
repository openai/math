module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Tail
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dossier
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.EtPreOK
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ProbeMod

/-!
# Module coefficients

Acyclicity: by the p-filtration, with graded pieces vector groups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ}


open ModPower

variable {A : AGp (Sp (G p))} {U : A.UVE}
  (m : Model p (rGW p) U) (n : ℕ)

abbrev modules : Crystal.Coeff p (rGW p) where
  obj X := .of (m.Mbar X n)
  map f := vmap p n f.φ
  id _ _ := vmap_id ..
  comp _ _ _ := vmap_comp ..

namespace Modules

private abbrev red : Crystal.Coeff p (rGW p) where
  obj X := .of (m.Idx → X.S)
  map f := f.ψ.toAddMonoidHom.compLeft m.Idx
  id _ _ := rfl
  comp _ _ _ := rfl

variable (X : Probe p (rGW p))

private def reduction : m.Mbar X (n+1) →+ (m.Idx → X.S) :=
  vdesc p _ X.ν (by
    intro a
    rw [pow_succ, mul_smul]
    have h : p • X.ν a = 0 := by
      rw [← map_nsmul, X.exact_ν]
      exact ⟨_,rfl⟩
    rw [h, smul_zero])

private lemma reduction_vmk (x) : reduction m n X (vmk p (n+1) x) = X.ν x := vdesc_vmk ..

private def norm : (modules m (n+1)).Hom (red m) where
  app := reduction m n
  natural f x := by
    obtain ⟨x,rfl⟩ := vmk_surjective _ _ x
    dsimp only [modules]
    rw [vmap_vmk, reduction_vmk, reduction_vmk]
    exact funext fun _ => DFunLike.congr_fun f.ρ _

private def expand : m.Mbar X n →+ m.Mbar X (n+1) :=
  vdesc p _ (p • vmk p _) (by
    intro a
    change p ^ n • (p • vmk p (n+1) a) = 0
    rw [← mul_smul, ← pow_succ, vpow_nsmul])

private lemma expand_vmk (x) : expand m n X (vmk p n x) = vmk p (n+1) (p • x) := by
  rw [map_nsmul, expand, vdesc_vmk]; rfl

private def inc : (modules m n).Hom (modules m (n+1)) where
  app := expand m n
  natural f x := by
    obtain ⟨x,rfl⟩ := vmk_surjective _ _ x
    dsimp only [modules]
    rw [expand_vmk, map_nsmul, map_nsmul, vmap_vmk, vmap_vmk, expand_vmk, map_nsmul]

private lemma triple : Crystal.Coeff.Triple (expand m n X) (reduction m n X) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := vmk_surjective p n x
    rw [expand_vmk, exact_vmk] at hx
    obtain ⟨y,hy⟩ := hx
    dsimp only at hy
    rw [pow_succ', mul_smul] at hy
    exact (exact_vmk ..).mpr ⟨y,X.injective_p hy⟩
  · intro x
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := vmk_surjective _ _ x
      rw [reduction_vmk, X.exact_ν] at h
      obtain ⟨y,rfl⟩ := h
      exact ⟨_,expand_vmk ..⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := vmk_surjective _ _ y
      rw [expand_vmk, reduction_vmk, X.exact_ν]
      exact ⟨_,rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := X.ν_surj x
    exact ⟨_,reduction_vmk ..⟩

private def empty : m.Mbar X 0 ≃+ (Empty → X.S) :=
  AddEquiv.ofBijective (0 : _ →+ _) ⟨by
    intro _ _ _
    exact funext fun _ => (subsingleton_zero p _).elim ..,
    fun _ => ⟨0,funext fun i => nomatch i⟩⟩

end Modules

variable [Fact p.Prime] [EtIntegralBC.{0}] [QCEt]

namespace Modules

lemma ok {S : Type} [CommRing S] {r : G p →+* S} (Y : EulerLift (coordBase p) r) :
    ((modules m n).pre Y).OK := by
  induction n with
  | zero =>
    exact (EtPre.OK.vector Empty).congr
      (fun U => empty m (Y.aff U).probe) (fun x => empty m (Y.loc x).probe)
      (fun _ _ _ _ => funext fun i => nomatch i)
  | succ n ih =>
    have redOk : ((red m).pre Y).OK :=
      (EtPre.OK.vector m.Idx).congr (fun _ => .refl _) (fun _ => .refl _)
        (fun _ _ _ _ => rfl)
    exact ih.ext redOk ((modules m _).restricts Y)
      (fun _ => (inc m n).app _) (fun _ => (norm m n).app _)
      (fun _ => (inc m n).app _) (fun _ => (norm m n).app _)
      (fun _ _ _ _ => (inc m n).natural ..) (fun _ _ _ _ => (norm m n).natural ..)
      (fun _ => (triple m n _).2.1) (fun _ => (triple m n _).2.1)
      (fun _ => (triple m n _).1) (fun _ => (triple m n _).2.2)

lemma valid : (modules m n).Valid (coordBase p) := by
  intro S _ r Y
  exact (ok m n Y).toValid

end Modules

abbrev mFile (j : ℕ) : Dossier p where
  c := modules m n
  valid := Modules.valid ..
  deep _ := mtail m n j
  φ_mem _ _ hx := fun i => ltail_φ p n (hx i)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
