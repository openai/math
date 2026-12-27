module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.FunnelTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Mixing many copies simultaneously

The equivariance of a whole shaped arrow, not just selected blocks,
survives joint mixing of (row, column) copy indices by placement-independent
scalar coefficients with moderate bound. See
`EdgeKit.mix`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.Motion
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

section
variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C : Control R}
  {X X' Y Y' : Log.Proj C}

private theorem rearrange (r : Log.Proj.Relabel X X') (t : Log.Proj.Relabel Y Y')
    (f : X.format ⟶ Y.format) (i x y) :
    (r.symm.permute ≫ f ≫ t.permute).mat i x y =
      f.mat i ((t.e i).symm x) ((r.e i).symm y) := by
  change ((t.perm * f.mat) * r.symm.perm) i x y = _
  rw [t.perm_eq_select, Log.Proj.Relabel.perm, MF.mul_insert_apply, MF.select_mul_apply]
  rfl

private theorem rearrange_eqv (B : Bimod (FMat C)) (h : B.Precise)
    (r : Log.Proj.Relabel X X') (t : Log.Proj.Relabel Y Y')
    {a : (B.projs h).Hom X X} {a' : (B.projs h).Hom X' X'}
    {b : (B.projs h).Hom Y Y} {b' : (B.projs h).Hom Y' Y'}
    (ha : (B.projs h).Equivar r.hom a a')
    (hb : (B.projs h).Equivar t.hom b b')
    (f : X.format ⟶ Y.format) (hf : B.Equivar f a.val b.val) :
    ∃ g, B.Equivar g a'.val b'.val ∧
      ∀ i x y, g.mat i x y = f.mat i ((t.e i).symm x) ((r.e i).symm y) :=
  have hr : (B.projs h).Equivar r.symm.hom a' a :=
    Bimod.Square.inv' (f := r.iso) (g := r.iso) ha
  ⟨_, ((B.square_relabel_iff ..).mp hr).comp (hf.comp ((B.square_relabel_iff ..).mp hb)),
    rearrange r t f⟩
end

@[expose] public section

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {D I : Type} {A : Base W I} {s t z : I → Log.Shape}
variable {X Y : A.FCat D} (G : EdgeKit W D)

abbrev Base.copies (A : Base W I) (hs : A.Static s) (X : A.FCat D) :=
  (A.scalarRight.kron D).fobj X (A.scalar.staticObj D hs)

/-- Expand by appending another copy index. Reassociate once to expose the two
copy indices as a single pair (so other steps can act on these pairs). -/
private theorem expand (hs : A.Static s) (ht : A.Static t)
    {a : (G.raw A).Hom X X} {b : (G.raw A).Hom Y Y}
    {f : A.copies hs X ⟶ A.copies hs Y}
    (hf : (G.raw A).Equivar f (G.copies hs a) (G.copies hs b)) :
    ∃ g, (G.raw A).Equivar g (G.copies (hs.mul ht) a) (G.copies (hs.mul ht) b) ∧
      ∀ p x y, g.mat p x y = f.mat p (x.1, x.2.1) (y.1, y.2.1) *
        (1 : Matrix (t p.1) (t p.1) (End W)) x.2.2 y.2.2 := by
  let free (Z : A.FCat D) := Log.Proj.free _ _ Z.size
  let lift {Z : A.FCat D} (c : (G.raw A).Hom Z Z) : (G.edge A).Hom (free Z) (free Z) :=
    ⟨c, (G.raw A).id_pre _, (G.raw A).post_id _⟩
  let k := A.scalarRight
  let assoc {Z : A.FCat D} (c : (G.raw A).Hom Z Z) :=
    G.assoc k k A.scalar.scalarRight k (lift c) (G.std A.scalar hs) (G.std A.scalar ht)
  obtain ⟨g, hg, hm⟩ := rearrange_eqv (G.raw A) (G.precise A) _ _ (assoc a) (assoc b) _
    ((G.tensorRaw k).square hf (.id ..))
  rw [G.tensor_val k, G.tensor_val k, G.tensor_std_val] at hg
  exact ⟨_, hg, hm⟩

namespace Mix

variable {m n h j : Type} [Fintype m] [Fintype n] [Fintype h] [Fintype j]
variable [DecidableEq m] [DecidableEq n] [DecidableEq h] [DecidableEq j]

private abbrev enter (p : j × j × h) (v : h) : ℝ := if p.2 = (p.1, v) then 1 else 0
private abbrev leave (w : h → h → j → j → ℝ) (u : h) (p : j × j × h) :=
  w u p.2.2 p.1 p.2.1

private theorem calc_mat {R : Type*} [Ring R] [Algebra ℝ R]
    (w : h → h → j → j → ℝ)
    (f : Matrix (m × j) (n × j) R)
    (g : Matrix (m × j × j × h) (n × j × j × h) R)
    (hg : ∀ p q, g p q = f (p.1, p.2.1) (q.1, q.2.1) *
      (1 : Matrix (j × h) (j × h) R) p.2.2 q.2.2)
    (x : m) (y : n) (u v : h) :
    let pre : Matrix _ (n × h) R := .of fun (p : n × j × j × h) q =>
      (1 : Matrix n n R) p.1 q.1 * algebraMap ℝ R (enter p.2 q.2)
    let post : Matrix (m × h) _ R := .of fun p (q : m × j × j × h) =>
      (1 : Matrix m m R) p.1 q.1 * algebraMap ℝ R (leave w p.2 q.2)
    (post * (g * pre)) (x, u) (y, v) = ∑ k, ∑ l, w u v k l • f (x, k) (y, l) := by
  intro pre post
  have step x' k l v' : (g * pre) (x', k, l, v') (y, v) =
      if v' = v then f (x', k) (y, l) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (y, l, l, v') (by simp)]
    · by_cases hv : v' = v <;> simp [hg, pre, enter, hv]
    · rintro ⟨y', e, l', v''⟩ _ hn
      simp only [hg, Matrix.one_apply, pre, Matrix.of_apply, enter]
      split <;> rename_i h
      · injection h; subst_vars
        split
        · subst_vars
          split
          · rename_i h
            injection h; subst_vars
            exact (hn rfl).elim
          · simp
        · simp
      · simp
  rw [Matrix.mul_apply]
  simp [Fintype.sum_prod_type, post, leave, Matrix.one_apply, step,
    mul_ite, ite_mul, Algebra.smul_def]

end Mix

variable [CostLinear ℝ C]

/-- A row-static scalar arrow. -/
def Base.band (A : Base W I) (hs : A.Static s) (hz : A.Static z)
    (w : ∀ i, z i → s i → ℝ) {c : I → ℝ} (hc : Moderate A.u c)
    (hw : ∀ i x y, |w i x y| ≤ c i) :
    A.staticObj D hs ⟶ A.staticObj D hz :=
  ⟨fun p => .of fun x y => algebraMap ℝ (End W) (w p.1 x y), by
    refine ⟨hz.pull _, hs.pull _, fun p x y => A.S.algebraMap_mem _, ?_⟩
    let K := Σ p : I × D, z p.1 × s p.1
    refine ScaledWeight.id.smul_moderate ((hc.comp fun p : K => p.1.1).of_le ?_)
    intro p
    rw [Real.norm_eq_abs, abs_abs]
    exact (hw ..).trans (le_abs_self _)⟩

theorem EdgeKit.band (hs : A.Static s) (hz : A.Static z)
    (w : ∀ i, z i → s i → ℝ) {c : I → ℝ} (hc : Moderate A.u c)
    (hw : ∀ i x y, |w i x y| ≤ c i) :
    (G.raw A).Equivar (A.band hs hz w hc hw) (G.mask A hs) (G.mask A hz) :=
  G.scalar _ _ _ _ fun i x y => ⟨w i x y, fun _ => rfl⟩

/-- Jointly mix copy indices of an equivariant arrow, keeping the copies of the same actions.
Even though the number of entries can vary with the row, the output factors into three steps
(insert; expanded input; read out), each on whole controlled arrays. -/
theorem EdgeKit.mix (hs : A.Static s) (hz : A.Static z)
    (w : ∀ i, z i → z i → s i → s i → ℝ)
    {c : I → ℝ} (hc : Moderate A.u c) (hw : ∀ i u v k l, |w i u v k l| ≤ c i)
    {a : (G.raw A).Hom X X} {b : (G.raw A).Hom Y Y} {f : A.copies hs X ⟶ A.copies hs Y}
    (hf : (G.raw A).Equivar f (G.copies hs a) (G.copies hs b)) :
    ∃ g : A.copies hz X ⟶ A.copies hz Y, (G.raw A).Equivar g (G.copies hz a) (G.copies hz b) ∧
      ∀ p x y u v, g.mat p (x, u) (y, v) =
        ∑ k, ∑ l, w p.1 u v k l • f.mat p (x, k) (y, l) := by
  obtain ⟨h, hh, he⟩ := expand G hs (hs.mul hz) hf
  have ht : A.scalar.Static _ := hs.mul (hs.mul hz)
  have hz' : A.scalar.Static z := hz
  have hin := G.band hz' ht (fun _ => Mix.enter) (Moderate.const _ 1) (by
    intro i x y
    unfold Mix.enter
    split <;> simp)
  have hout := G.band ht hz' (fun i => Mix.leave (w i)) hc (fun _ _ _ => hw ..)
  let Q := G.tensorRaw A.scalarRight
  exact ⟨_, ((Q.square (.id _ a) hin).comp hh).comp (Q.square (.id _ b) hout),
    fun p => Mix.calc_mat (w p.1) (f.mat p) (h.mat p) (he p)⟩

end
end BSD.P6.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
