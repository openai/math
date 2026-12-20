module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Border
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-! Support and validity lemmas for borders. -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
namespace Kinds

variable {k : Kinds} {s t r u : Finset ℕ} {b : Bool}
  {M N : QMat ℕ ℕ} {A : HMat ℕ} {x y : QCol ℕ}

namespace Cross

@[simp] theorem zero : k.Cross s t 0 :=
  ⟨by simp, by simp, .zero⟩

theorem mono (h : k.Cross s t M) (hs : s ⊆ r) (ht : t ⊆ u) : k.Cross r u M :=
  ⟨h.rows.mono hs, h.cols.mono ht, h.graded⟩

theorem add (h : k.Cross s t M) (g : k.Cross s t N) : k.Cross s t (M+N) :=
  ⟨h.rows.add g.rows, h.cols.add g.cols, h.graded.add g.graded⟩

theorem sub (h : k.Cross s t M) (g : k.Cross s t N) : k.Cross s t (M-N) :=
  ⟨h.rows.sub g.rows, h.cols.sub g.cols, h.graded.sub g.graded⟩

theorem neg (h : k.Cross s t M) : k.Cross s t (-M) :=
  ⟨QMat.rows_neg.mpr h.rows, QMat.cols_neg.mpr h.cols, h.graded.neg⟩

theorem smul (h : k.Cross s t M) (c : ℝ) : k.Cross s t (c • M) :=
  ⟨h.rows.smul _, h.cols.smul _, h.graded.smul_of_mem (fun _ => coe_mem_qReal _)⟩

theorem adj (h : k.Cross s t M) : k.Cross t s M.adj :=
  ⟨h.cols.adj, h.rows.adj, h.graded.adj⟩


theorem mul (h : k.Cross s t M) (g : k.Cross r u N) : k.Cross s u (M*N) :=
  ⟨h.rows.mul _, g.cols.mul _, h.graded.mul g.graded⟩

theorem mul_pin (h : k.Cross s t M) (g : k.Pin r b x) : k.Pin s b (M*x) :=
  ⟨h.rows.mul _, h.graded.mul g.graded⟩

theorem entries (h : k.Cross s t M) : M.EntriesIn qReal :=
  h.graded.mem

@[simp] theorem diagId : k.Cross s s (.diagId s) :=
  ⟨by simp, by simp, .diagId _⟩

end Cross

namespace Pin

@[simp] theorem zero : k.Pin s b 0 :=
  ⟨by simp, .zero⟩

theorem mono (h : k.Pin s b x) (g : s ⊆ t) : k.Pin t b x :=
  ⟨h.rows.mono g, h.graded⟩

theorem add (h : k.Pin s b x) (g : k.Pin s b y) : k.Pin s b (x+y) :=
  ⟨h.rows.add g.rows, h.graded.add g.graded⟩

theorem sub (h : k.Pin s b x) (g : k.Pin s b y) : k.Pin s b (x-y) :=
  ⟨h.rows.sub g.rows, h.graded.sub g.graded⟩

theorem neg (h : k.Pin s b x) : k.Pin s b (-x) :=
  ⟨QMat.rows_neg.mpr h.rows, h.graded.neg⟩

theorem smul (h : k.Pin s b x) (c : ℝ) : k.Pin s b (c • x) :=
  ⟨h.rows.smul _, h.graded.smul_of_mem (fun _ => coe_mem_qReal _)⟩

theorem mul_adj (h : k.Pin s b x) (g : k.Pin t b y) : k.Cross s t (x*y.adj) :=
  ⟨h.rows.mul _, g.rows.adj.mul _, h.graded.mul g.graded.adj⟩

theorem entries (h : k.Pin s b x) : x.EntriesIn qReal :=
  h.graded.mem

theorem unitCol {e} (he : e ∈ s) : k.Pin s (k e) (QMat.unitCol e) :=
  ⟨QMat.rows_unitCol he, .unitCol _⟩

end Pin

theorem Valid.cross (h : k.Valid s true A) : k.Cross s s A.mat :=
  ⟨h.on.1, h.on.2, h.width⟩

theorem Cross.valid (h : k.Cross s s A.mat) : k.Valid s true A :=
  ⟨⟨h.rows, h.cols⟩, h.graded⟩

theorem Cross.herm (h : k.Cross s s M) : k.Valid s true M.herm :=
  Cross.valid ((h.add h.adj).smul _)

theorem Pin.cov (h : k.Pin s b x) : k.Valid s true x.cov :=
  Cross.valid (h.mul_adj h)

theorem Cross.pull (h : k.Cross s t M) (g : k.Valid r true A) :
    k.Valid t true (A.pull M) :=
  Cross.valid ((h.adj.mul g.cross).mul h)

theorem Cross.push (h : k.Cross s t M) (g : k.Valid r true A) :
    k.Valid s true (A.push M) :=
  Cross.valid ((h.mul g.cross).mul h.adj)

end Kinds


namespace Post

open Kinds
variable {k : Kinds} {s r p p' : Finset ℕ} {b : Bool}
  {Z : QMat ℕ ℕ} {w : HMat ℕ} {B : Border} {x y : QCol ℕ}

namespace Border.Valid

theorem mono (h : B.Valid k s p) (hs : s ⊆ r) (hp : p ⊆ p') :
    B.Valid k r p' :=
  ⟨Cross.valid (h.A.cross.mono hs hs), h.C.mono hs hp, Cross.valid (h.D.cross.mono hp hp)⟩

theorem plusCov (h : B.Valid k s p) (hx : k.Pin s b x) (hy : k.Pin p b y) (t : ℝ) :
    (B.plusCov x y t).Valid k s p :=
  ⟨Cross.valid (h.A.cross.add ((hx.mul_adj hx).smul t)),
   h.C.add ((hx.mul_adj hy).smul t),
   Cross.valid (h.D.cross.add ((hy.mul_adj hy).smul t))⟩

theorem extend (h : B.Valid k s p) (e : ℕ) (hx : k.Pin s (k e) x) (hy : k.Pin p (k e) y)
    (t : ℝ) : (B.extend e x y t).Valid k (insert e s) p := by
  have hs := Finset.subset_insert e s
  obtain ⟨a, c, d⟩ := (h.mono hs le_rfl).plusCov
    ((hx.mono hs).add (Pin.unitCol (Finset.mem_insert_self ..))) hy t
  exact ⟨a, c, d⟩

theorem appendWidth (h : B.Valid k s p) (hz : k.Cross p r Z) (hw : k.Valid r true w) :
    k.Valid (s ∪ r) true (B.appendWidth Z w) := by
  have hl : s ⊆ s ∪ r := Finset.subset_union_left
  have hr : r ⊆ s ∪ r := Finset.subset_union_right
  have h₁ := h.A.cross.mono hl hl
  have h₂ := (hw.cross.add (hz.pull h.D).cross).mono hr hr
  have h₃ := ((h.C.mul hz).mono hl hr).herm
  exact Cross.valid ((h₁.add h₂).add (h₃.cross.smul 2))

end Border.Valid

namespace Stage

variable {work : Set ℕ} {I J : Stage} {e : ℕ} {t : ℝ}

theorem Step.valid (h : I.Step k work p e x y t)
    (hi : I.Valid k work p) : (I.extend e x y t).Valid k work p := by
  refine ⟨?_, hi.border.extend e h.left h.right t, div_pos hi.pos h.pos, hi.strict.mono ?_⟩
  · rw [extend_axes, Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨h.mem, hi.sub⟩
  · exact le_add_of_nonneg_right (smul_nonneg h.pos.le (QMat.cov_nonneg _))

theorem To.valid (h : I.To k work p J)
    (hi : I.Valid k work p) : J.Valid k work p := by
  induction h with
  | refl => exact hi
  | tail _ h ih => exact h.valid ih

end Stage


namespace Border

variable (B x y Z w) (t : ℝ)

@[simp] theorem plusCov_μ : (B.plusCov x y t).μ = B.μ := rfl

@[simp] theorem plusCov_zero : B.plusCov x y 0 = B := by
  simp [plusCov]

@[simp] theorem extend_μ (e) : (B.extend e x y t).μ = B.μ / t := rfl

theorem appendWidth_add (v : HMat ℕ) :
    B.appendWidth Z (w+v) = B.appendWidth Z w + v := by
  unfold appendWidth
  abel

theorem plusCov_appendWidth :
    (B.plusCov x y t).appendWidth Z w =
    B.appendWidth Z w + t • (x + Z.adj * y).cov := by
  apply HMat.ext
  simp only [appendWidth, plusCov, HMat.mat_add, HMat.mat_pull, HMat.mat_cov, HMat.mat_smul,
    HMat.mat_herm, smul_smul, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
  simp only [QMat.mul_add, QMat.add_mul, QMat.adj_add, QMat.mul_smul, QMat.smul_mul,
    QMat.adj_mul, QMat.adj_smul, QMat.adj_adj, QMat.mul_assoc, smul_add]
  abel

theorem extend_appendWidth (e) :
    (B.extend e x y t).appendWidth Z w =
    B.appendWidth Z w + t • (x + Z.adj * y + QMat.unitCol e).cov := by
  rw [add_right_comm x]
  exact plusCov_appendWidth ..

end Border

end Post
end OAI.NumberTheory.BSD.RADCOM.C05
