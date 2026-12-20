module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Degree of vector bundles

As with lines, tensoring acts on the dimension filtration.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {r s : ℕ} {V W M : X.Mod}

public lemma VBOfRank.length_tensor (hv : V.VBOfRank r) (M : X.Mod) (x : X) :
    (V.tensor M).length x = r * M.length x := by
  obtain ⟨b⟩ := hv.exists_basis x
  let e : (V.tensor M) x ≃ₗ[X.𝒪 x] (Fin r → M x) :=
    b.equivFun.rTensor _ ≪≫ₗ TensorProduct.piLeft .. ≪≫ₗ
      .piCongrRight (fun _ => TensorProduct.lid ..)
  rw [length, e.length_eq, Module.length_pi]
  simp [length]

public lemma VBOfRank.length (hv : V.VBOfRank r) (x : X) :
    V.length x = r * X.𝒪.self.length x :=
  (V.tensorRid x).symm.length_eq.trans (hv.length_tensor _ _)

section
variable {A : Type*} [AddCommGroup A]

@[expose] public def tensDiff (e : X.Mod → A) (V : X.Mod) (r : ℕ) (M : X.Mod) : A :=
  e (V.tensor M) - r • e M

variable [AlgebraicGeometry.IsNoetherian X] {n : ℕ} {e : X.Mod → A}

public lemma DimInvariant.eq_smul_vb (he : DimInvariant e n) (hd : Order.krullDim X ≤ n)
    (hv : V.VBOfRank r) :
    e V = r • e X.𝒪.self :=
  he.eq_smul hv.fp X.𝒪.vb_self.fp (dimLT_of_krullDim hd _) (dimLT_of_krullDim hd _) r
    (fun _ _ => hv.length _)

public lemma DimInvariant.tensDiff (he : DimInvariant e n) (hv : V.VBOfRank r) :
    DimInvariant (tensDiff e V r) (n+1) where
  additive se ha hb hc := by
    unfold ModSh.tensDiff
    rw [he.additive se ha hb hc,
      he.additive (se.lTensor _ (.inl hv.vb)) (hv.fp.tensor ha)
        (hv.fp.tensor hb) (hv.fp.tensor hc),
      smul_add]
    abel
  zero {M} hm hd := by
    refine sub_eq_zero.mpr (he.eq_smul (hv.fp.tensor hm) hm ?_ hd r
      (fun _ _ => hv.length_tensor _ _))
    intro x hx
    rw [← length_zero_iff, hv.length_tensor, (M.length_zero_iff _).mpr (hd x hx), mul_zero]
end

variable {k : Type} [Field k] (f : X ⟶ Sp k)

/-- Euler degree (using a given rank). -/
@[expose] public def degree (M : X.Mod) (f : X ⟶ Sp k) (r : ℕ) : ℤ :=
  M.euler f - r * X.𝒪.self.euler f

public lemma Equiv.degree_eq (e : V.Equiv W) (r : ℕ) : V.degree f r = W.degree f r := by
  rw [degree, degree, e.euler_eq f]

public lemma degree_line (L : X.Line) : L.toMod.degree f 1 = L.degree f := by
  simp [degree, LineBundle.degree, LineBundle.euler, LineBundle.toMod_one]

public lemma degree_eq_tensDiff (M : X.Mod) (r : ℕ) :
    M.degree f r = tensDiff (fun N : X.Mod => N.euler f) M r X.𝒪.self := by
  rw [degree, tensDiff, nsmul_eq_mul, M.tensorRid.euler_eq f]

variable [IsProper f] (hd : Order.krullDim X ≤ 1)
include hd

public theorem VBOfRank.euler_tensor (hv : V.VBOfRank r) (hw : W.VBOfRank s) :
    (V.tensor W).euler f = r * W.euler f + s * V.degree f r := by
  have := f.noetherian_dom
  rw [degree_eq_tensDiff, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← ((dimInvariant_euler f).tensDiff hv).eq_smul_vb (by simpa) hw, tensDiff]
  abel

public theorem VBOfRank.degree_tensor (hv : V.VBOfRank r) (hw : W.VBOfRank s) :
    (V.tensor W).degree f (r*s) = r * W.degree f s + s * V.degree f r := by
  rw [degree, hv.euler_tensor f hd hw, degree, degree, Nat.cast_mul]
  ring

public theorem VBOfRank.euler_twist (hv : V.VBOfRank r) (L : X.Line) :
    (V.twist L).euler f = V.euler f + r * L.degree f := by
  have := f.noetherian_dom
  rw [LineBundle.degree_eq_diff, ← nsmul_eq_mul,
    ← ((dimInvariant_euler f).diff L).eq_smul_vb (by simpa) hv, diff]
  abel

public theorem VBOfRank.degree_twist (hv : V.VBOfRank r) (L : X.Line) :
    (V.twist L).degree f r = V.degree f r + r * L.degree f := by
  rw [degree, degree, hv.euler_twist f hd]
  abel

end OAI.NumberTheory.Transcendence.ModSh
