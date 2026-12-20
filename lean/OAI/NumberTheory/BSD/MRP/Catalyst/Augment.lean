module
public import OAI.NumberTheory.BSD.Cat.Arrow.Tensor
public import OAI.NumberTheory.BSD.MRP.BitPair
import OAI.NumberTheory.BSD.Cat.Arrow.Perturb
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Binary catalyst augmentation identity

Take a test consisting of two arrows through a middle object X, and a
candidate bridge endomorphism of X. Amplify by X itself on the right and
a binary ancilla on the left. Then the natural swap of the two X's, times
an off-diagonal matrix unit on the ancilla, provides a universal
augmentation of the candidate.

For ranks normalized by the current middle-object volume (assuming both
positive), the rank r achieved by the bridge increases to
r + (p - r)(q - r)/2, where p and q are the ranks of the outside arrows.
This is an application of triangular perturbation; the induced arrow from
kernel to cokernel is a simple tensor up to a swap.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Catalyst
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C : Stage} {W X Y Z B : C.Obj}

private theorem rk_e (b : BitPair (B ⟶ₒ B)) : b.e.rk = B.vol / 2 := by
  have e : b.e.rk = b.p.rk := le_antisymm
    (by simpa only [b.pe] using b.p.rk_mul_le_left b.e) (b.e.rk_mul_le_left b.f)
  rw [e, eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm]
  exact b.half Hom.Stable.top Hom.Stable.top

variable [C.Tensor] [C.TensorFlat] [C.TensorVol]

private theorem rk_bit (b : BitPair (B ⟶ₒ B)) {a : X ⟶ₒ Y} (d : X ⟶ₒ Y)
    {i : W ⟶ₒ X} {q : Y ⟶ₒ Z} (hi : i.LExact a) (hq : a.RExact q) :
    (B.id ⊗ₕ a + b.e ⊗ₕ d).rk =
      B.vol * a.rk + B.vol / 2 * (q ∘ₒ d ∘ₒ i).rk := by
  rw [Hom.rk_add_triangular (b.p ⊗ₕ X.id) (b.p ⊗ₕ Y.id)]
  · have hki : (B.id ⊗ₕ i).range = (B.id ⊗ₕ a).ker :=
      (hi.id_tens B.flat).exact
    have hrq : (B.id ⊗ₕ a).range = (B.id ⊗ₕ q).ker :=
      (hq.id_tens B).exact
    rw [Hom.rk_tens, Hom.rk_id, ← hki, hrq, ← Hom.rk_sandwich_gap,
      ← Hom.tens_comp, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id, Hom.rk_tens, rk_e]
  · simp only [← Hom.tens_comp, Hom.id_comp, Hom.comp_id]
  · rw [← Hom.tens_comp, show b.e ∘ₒ b.p = 0 from b.ep, Hom.zero_tens]
  · rw [← Hom.tens_comp, show b.p ∘ₒ b.e = b.e from b.pe, Hom.id_comp]

omit [C.TensorFlat] in
private theorem swap_rank (f : W ⟶ₒ X) (g : X ⟶ₒ Z) :
    (g ⊗ₕ X.id ∘ₒ (X.braid X).hom ∘ₒ f ⊗ₕ X.id).rk = f.rk * g.rk := by
  rw [braid_nat, ← Hom.assoc, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id, Iso.rk_pre,
    Hom.rk_tens, mul_comm]

omit [C.TensorFlat] in
private theorem induced (f : W ⟶ₒ X) (t : X ⟶ₒ X) (g : X ⟶ₒ Z) :
    let a := g ∘ₒ t ∘ₒ f
    let i := a.ker.incl
    let q := a.range.proj
    let d := g ⊗ₕ X.id ∘ₒ (X.braid X).hom ∘ₒ f ⊗ₕ X.id
    (q ⊗ₕ X.id ∘ₒ d ∘ₒ i ⊗ₕ X.id).rk = (f.rk - a.rk) * (g.rk - a.rk) := by
  intro a i q d
  have hi : i.range = ((g ∘ₒ t) ∘ₒ f).ker := a.lexact_ker.exact
  have hq : q.ker = (g ∘ₒ t ∘ₒ f).range := a.rexact_range.exact.range.symm
  unfold d
  rw [Hom.assoc, Hom.assoc, ← Hom.tens_comp, ← Hom.assoc, ← Hom.tens_comp,
    Hom.id_comp, swap_rank, Hom.rk_kernel_comp hi, Hom.rk_cokernel_comp hq]
  rfl

/-- Binary augmentation identity. -/
theorem augment (b : BitPair (B ⟶ₒ B)) (f : W ⟶ₒ X) (t : X ⟶ₒ X) (g : X ⟶ₒ Z) :
    let r := (g ∘ₒ t ∘ₒ f).rk
    let F := B.id ⊗ₕ f ⊗ₕ X.id
    let G := B.id ⊗ₕ g ⊗ₕ X.id
    let T := B.id ⊗ₕ t ⊗ₕ X.id + b.e ⊗ₕ (X.braid X).hom
    (G ∘ₒ T ∘ₒ F).rk =
      B.vol * (r * X.vol) + B.vol / 2 * ((f.rk - r) * (g.rk - r)) := by
  intro r F G T
  let a := g ∘ₒ t ∘ₒ f
  let d := g ⊗ₕ X.id ∘ₒ (X.braid X).hom ∘ₒ f ⊗ₕ X.id
  have hi : (a.ker.incl ⊗ₕ X.id).LExact (a ⊗ₕ X.id) :=
    a.lexact_ker.tens_id X.flat
  have hq : (a ⊗ₕ X.id).RExact (a.range.proj ⊗ₕ X.id) :=
    a.rexact_range.tens_id X
  have e : G ∘ₒ T ∘ₒ F = B.id ⊗ₕ a ⊗ₕ X.id + b.e ⊗ₕ d := by
    simp only [G,T,F,a,d, Hom.add_comp, Hom.comp_add, ← Hom.tens_comp,
      Hom.id_comp, Hom.comp_id]
  have h :
      (a.range.proj ⊗ₕ X.id ∘ₒ d ∘ₒ a.ker.incl ⊗ₕ X.id).rk = (f.rk - r) * (g.rk - r) :=
    induced f t g
  rw [e, rk_bit b d hi hq, Hom.rk_tens, Hom.rk_id, h]

end OAI.NumberTheory.BSD.MRP.Catalyst
