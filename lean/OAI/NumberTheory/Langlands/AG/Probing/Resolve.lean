module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Space.Gamma

/-!
# Maps to projective spaces separate field-valued points
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace Probing
open QC Filter

def Agree (x y : X A) : Prop :=
  ∀ (ι : Type) [Finite ι] (f : X ⟶ ProjSpace (pt k) ι), f.app x = f.app y


variable {x y : X A} [AmpleAPI]

lemma Agree.linear [IsScheme X] [CompactSpace X.Pt] (h : Agree x y)
    (L : Line X) (d : L.sheaf.Generated)
    (v w : L.sheaf.Sec) (b : A) :
    v.eval x = b • w.eval x ↔ v.eval y = b • w.eval y := by
  obtain ⟨m,s,hs⟩ := AmpleAPI.generated_finite d (fun _ z => (L.isLine.isBundle z).finite)
  let t : Bool ⊕ Fin m → L.sheaf.Sec
    | .inl true => v
    | .inl false => w
    | .inr i => s i
  have p : ∀ ⦃B⦄ (z : X B), Submodule.span B (range fun i => (t i).eval z) = ⊤ := by
    intro B z
    rw [eq_top_iff,← hs z]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨.inr i,rfl⟩)
  have e := h _ (ProjSpace.lift (toPt _) L t p)
  let u : (Bool ⊕ Fin m) →₀ A :=
    Finsupp.single (.inl true) 1 - b • Finsupp.single (.inl false) 1
  have eq (z : X A) :
      u ∈ ((ProjSpace.lift (toPt _) L t p).app z).pt.kernel ↔ v.eval z = b • w.eval z := by
    rw [ProjSpace.kernel_lift_app, LinearMap.mem_ker]
    unfold u
    rw [map_sub,map_smul,sub_eq_zero]
    conv_rhs => rw [show v.eval z = _ from (freeLift_app t z (.inl true)).symm]
    conv_rhs => rw [show w.eval z = _ from (freeLift_app t z (.inl false)).symm]
    rfl
  rw [← eq,← eq,e]

omit [AmpleAPI] in
private lemma functional {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (h : IsField F) (x : V) (hx : x ≠ 0) :
    (∃ d : V →ₗ[F] F, d x = 1) ∧ Function.Injective (fun c : F => c • x) := by
  let := h.toField
  exact ⟨Module.Projective.exists_dual_eq_one F hx, smul_left_injective F hx⟩

omit [AmpleAPI] in
lemma field_nonvan (h : IsField A) {L : Line X} (v : L.sheaf.Sec)
    (x : X A) (p : PrimeSpectrum A) :
    point x p ∈ v.nonvanishing ↔ v.eval x ≠ 0 := by
  rw [v.point_mem_nonvanishing L.isLine.isBundle]
  constructor
  · rintro ⟨d,a⟩ e
    simp [e] at a
  intro hz
  obtain ⟨d,a⟩ := (functional h _ hz).1
  exact ⟨d,by rw [a]; exact p.isPrime.one_notMem⟩

variable [ExtensionAPI]

lemma Agree.test (h : Agree x y) (ha : IsField A) (p : PrimeSpectrum A)
    (L : Line X) (a : Ample L) (s : L.sheaf.Sec) (hx : point x p ∈ s.nonvanishing)
    (u : (unit s.away.space).Sec) :
    (∀ q, point y q ∈ s.nonvanishing) ∧
    ∀ mx my, (u.eval ⟨x,mx⟩ : A) = u.eval ⟨y,my⟩ := by
  have := a.qcSepScheme
  have d : (unit X).IsFinite := fun _ z => ((unit_isLine X).isBundle z).finite
  obtain ⟨m,g⟩ := eventually_atTop.mp (a.eventually_generated d)
  obtain ⟨n,⟨v,e⟩,hn⟩ := ((ExtensionAPI.extend (M := unit X) s
    (openImm_onSet (s.isOpen_nonvanishing L.isLine.isBundle))
    (range_ptMap_onSet _) u).and (eventually_gt_atTop m.toNat)).exists
  let t := L.powSec s n
  let M := (Line.one X).mul (L.pow n)
  let w : M.sheaf.Sec := (1 : (unit X).Sec).tensor t
  have vanish (z : X A) (q : PrimeSpectrum A) :
      point z q ∈ s.nonvanishing ↔ w.eval z ≠ 0 := by
    rw [← L.nonvanishing_powSec s (show 0<n by omega),field_nonvan ha]
    change t.eval z ≠ 0 ↔ TensorProduct.tmul (R := A) (1:A) (t.eval z) ≠ 0
    simp
  have gen : M.sheaf.Generated := g n (by omega)
  have hy : w.eval y ≠ 0 := by
    have d := h.linear M gen w w 0
    simp only [zero_smul] at d
    exact mt d.mpr ((vanish x p).mp hx)
  have relation (z : X A) (hz) :
      v.eval z = (u.eval ⟨z,hz⟩ : A) • w.eval z := by
    have eq := congrArg (fun r => Sec.eval (X := s.away.space) r ⟨z,hz⟩) e
    refine eq.trans ?_
    change TensorProduct.tmul (R := A) (u.eval ⟨z,hz⟩ : A) (t.eval z) =
      (u.eval ⟨z,hz⟩ : A) • TensorProduct.tmul (R := A) (1:A) (t.eval z)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨fun q => (vanish y q).mpr hy, fun mx my => ?_⟩
  exact (functional ha _ hy).2
    (((h.linear M gen v w _).mp (relation x mx)).symm.trans (relation y my))

theorem Agree.eq (h : Agree x y) (ha : IsField A) (L : Line X) (a : Ample L) : x = y := by
  have := ha.nontrivial
  let p : PrimeSpectrum A := Classical.ofNonempty
  obtain ⟨n,s,hn,hx,-,⟨B,⟨e⟩⟩⟩ := a.basis isOpen_univ (mem_univ (point x p))
  have d := h.test ha p _ ((Ample.pow_iff hn).mpr a) s hx
  have mx : ∀ q, point x q ∈ s.nonvanishing :=
    fun q => (field_nonvan ha ..).mpr ((field_nonvan ha ..).mp hx)
  let u : s.away.space A := ⟨x,mx⟩
  let v : s.away.space A := ⟨y,(d 0).1⟩
  suffices u = v from congrArg Subtype.val this
  apply ((Space.isIso_iff_bijective e.inv).mp inferInstance A).1
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro b
  exact (d (readFunctions e.inv b)).2 _ _

end Probing
end OAI.NumberTheory.Langlands.AG
