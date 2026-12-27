module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Rank.Rank

/-!
# Limits in rank

Convergence API and extension of the completion rule from scalars
to matrices, raw projectives, and tame projectives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology BSD.Bound

namespace BSD.Log

variable {R : Type*} [Ring R] {α : Type*}

namespace Rank

variable (r : Rank R) {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

/-- Convergence of matrices in rank. -/
def Tends (f : α → Matrix m n R) (l : Filter α) (x : Matrix m n R) : Prop :=
  Tendsto (fun a => r.mat (f a - x)) l (𝓝 0)

namespace Tends

variable {r} {l : Filter α} {f g : α → Matrix m n R} {x y : Matrix m n R}

lemma const (x : Matrix m n R) : r.Tends (fun _ => x) l x := by
  simp [Tends]; exact tendsto_const_nhds

lemma comp {β : Type*} {s : Filter β} {t : β → α} (h : r.Tends f l x) (ht : Tendsto t s l) :
    r.Tends (fun b => f (t b)) s x :=
  by have h₀ := Tendsto.comp h ht; exact h₀

lemma congr (h : r.Tends f l x) (e : ∀ᶠ a in l, f a = g a) :
    r.Tends g l x := Tendsto.congr' (e.mono (fun _ e => by rw [e])) h

lemma entry (h : r.Tends f l x) (i j) :
    Tendsto (fun a => r.scalar (f a i j - x i j)) l (𝓝 0) :=
  squeeze_zero (fun _ => r.scalar_nonneg _) (fun a => r.entry_le (f a - x) i j) h

lemma of_entry (h : ∀ i j, Tendsto (fun a => r.scalar (f a i j - x i j)) l (𝓝 0)) :
    r.Tends f l x := by
  refine squeeze_zero (fun _ => r.nonneg _) (fun a => r.le_sum_entry (f a - x)) ?_
  simpa only [Finset.sum_const_zero, Matrix.sub_apply] using
    tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => h i j))

lemma add (hf : r.Tends f l x) (hg : r.Tends g l y) :
    r.Tends (fun a => f a + g a) l (x+y) := by
  refine squeeze_zero (fun _ => r.nonneg _)
    (fun a => show r.mat _ ≤ r.mat (f a - x) + r.mat (g a - y) by
      rw [add_sub_add_comm]; exact r.add_le ..) ?_
  simpa using Tendsto.add hf hg

lemma neg (h : r.Tends f l x) : r.Tends (fun a => -f a) l (-x) := by
  unfold Tends
  simp only [neg_sub_neg, r.sub_comm x]
  exact h

lemma sub (hf : r.Tends f l x) (hg : r.Tends g l y) :
    r.Tends (fun a => f a - g a) l (x-y) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma mul {g : α → Matrix n k R} {y : Matrix n k R}
    (hf : r.Tends f l x) (hg : r.Tends g l y) :
    r.Tends (fun a => f a * g a) l (x*y) := by
  refine squeeze_zero (fun _ => r.nonneg _) (fun a => r.sub_mul_le ..) ?_
  simpa using Tendsto.add hf hg

lemma rank (h : r.Tends f l x) :
    Tendsto (fun a => r.mat (f a)) l (𝓝 (r.mat x)) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg) (fun a => by rw [Real.dist_eq]; exact r.abs_sub_le ..) h

lemma unique [l.NeBot] (hx : r.Tends f l x) (hy : r.Tends f l y) : x = y := by
  have h := tendsto_nhds_unique (hx.sub (const y)).rank (show Tendsto _ _ (𝓝 0) from hy)
  exact sub_eq_zero.mp ((r.eq_zero_iff _).mp h)

end Tends

variable {X Y Z : Raw R}

/-- Convergence of raw morphisms in rank. -/
def TendsRaw (f : α → (X ⟶ Y)) (l : Filter α) (x : X ⟶ Y) : Prop :=
  Tendsto (fun a => r.raw (f a - x)) l (𝓝 0)

namespace TendsRaw

variable {r} {l : Filter α} {f g : α → (X ⟶ Y)} {x y : X ⟶ Y}

lemma iff : r.TendsRaw f l x ↔ r.Tends (fun a => (f a).matrix) l x.matrix := Iff.rfl

lemma matrix (h : r.TendsRaw f l x) :
    r.Tends (fun a => (f a).matrix) l x.matrix := h

lemma const (x : X ⟶ Y) : r.TendsRaw (fun _ => x) l x :=
  iff.mpr (.const _)

lemma reindex {β : Type*} {s : Filter β} {t : β → α} (h : r.TendsRaw f l x)
    (ht : Tendsto t s l) : r.TendsRaw (fun b => f (t b)) s x :=
  by have h₀ := Tendsto.comp h ht; exact h₀

lemma congr (h : r.TendsRaw f l x) (e : ∀ᶠ a in l, f a = g a) :
    r.TendsRaw g l x := iff.mpr (h.matrix.congr (e.mono fun _ e => by rw [e]))

lemma add (hf : r.TendsRaw f l x) (hg : r.TendsRaw g l y) :
    r.TendsRaw (fun a => f a + g a) l (x+y) :=
  iff.mpr (hf.matrix.add hg.matrix)

lemma neg (h : r.TendsRaw f l x) : r.TendsRaw (fun a => -f a) l (-x) :=
  iff.mpr h.matrix.neg

lemma sub (hf : r.TendsRaw f l x) (hg : r.TendsRaw g l y) :
    r.TendsRaw (fun a => f a - g a) l (x-y) :=
  iff.mpr (hf.matrix.sub hg.matrix)

lemma comp {g : α → (Y ⟶ Z)} {y : Y ⟶ Z} (hf : r.TendsRaw f l x) (hg : r.TendsRaw g l y) :
    r.TendsRaw (fun a => f a ≫ g a) l (x ≫ y) :=
  iff.mpr (hg.matrix.mul hf.matrix)

lemma rank (h : r.TendsRaw f l x) :
    Tendsto (fun a => r.raw (f a)) l (𝓝 (r.raw x)) := h.matrix.rank

lemma unique [l.NeBot] (hx : r.TendsRaw f l x) (hy : r.TendsRaw f l y) : x = y :=
  Proj.Hom.ext_matrix (hx.matrix.unique hy.matrix)


lemma over {f : ℕ → (X ⟶ Y)} (h : r.TendsRaw f atTop x)
    {S : Subring R} (hs : r.Closed ↑S) (hf : ∀ n, (f n).over S) : x.over S :=
  fun i j => hs _ (fun n => hf n i j) (h.matrix.entry i j)

lemma encode (h : r.TendsRaw f l x) (p : Presentation X) (q : Presentation Y) :
    r.Tends (fun a => p.encode q (f a)) l (p.encode q x) :=
  ((const _).comp (h.comp (const _))).matrix

lemma of_matrix [l.NeBot] {a : Matrix Y.shape X.shape R}
    (h : r.Tends (fun t => (f t).matrix) l a) :
    ∃ x, r.TendsRaw f l x ∧ a = x.matrix := by
  refine ⟨Raw.hom a ?_ ?_, iff.mpr h,rfl⟩
  · exact (h.mul (.const _)).unique (h.congr (Eventually.of_forall fun t =>
      (Proj.Hom.right_matrix (f t)).symm))
  · exact ((Tends.const _).mul h).unique (h.congr (Eventually.of_forall fun t =>
      (Proj.Hom.left_matrix (f t)).symm))

lemma of_encode [l.NeBot] (p : Presentation X) (q : Presentation Y)
    {a : Matrix q.n p.n R}
    (h : r.Tends (fun t => p.encode q (f t)) l a) :
    ∃ x, r.TendsRaw f l x ∧ a = p.encode q x := by
  obtain ⟨u,hu,_⟩ := of_matrix (f := fun t => p.p ≫ f t ≫ q.i) h
  have hx : r.TendsRaw f l (p.i ≫ u ≫ q.p) :=
    ((const _).comp (hu.comp (const _))).congr (Eventually.of_forall fun t => by simp)
  exact ⟨_,hx,h.unique (hx.encode p q)⟩

end TendsRaw
end Rank

namespace Complete

variable {L : Plot R} {r : Rank R} {I : Type} {b : Budget I} (hc : Complete L r)
include hc

/-- Completion for matrices. -/
lemma matrix {m n : I → Shape}
    (f : CMat R (fun t : I × ℕ => m t.1) (fun t => n t.1))
    (hf : L.Good b.bump f)
    (hd : ∀ i j, r.mat (f (i,j+1) - f (i,j)) ≤ Real.exp (-scale (b.T i) * j)) :
    ∃ x : CMat R m n, L.Good b x ∧ ∀ i, r.Tends (fun j => f (i,j)) atTop (x i) := by
  have h₀ := hf.reindex (fun i => (i,0)) (Budget.bump_le (c := b) .rfl (Poly.const _ (Nat.cast 0)))
  let J := (Σ i, m i × n i)
  let a (t : J × ℕ) := f (t.1.1,t.2) t.1.2.1 t.1.2.2
  have ha : L.Tame (b.comp Sigma.fst).bump a :=
    hf.entry_reindex (fun t : J × ℕ => (t.1.1,t.2)) .rfl
      (fun t => t.1.2.1) (fun t => t.1.2.2)
  obtain ⟨x,hx,ht⟩ := hc ha (fun t j =>
    (r.entry_le (f (t.1,j+1)-f (t.1,j)) t.2.1 t.2.2).trans (hd _ _))
  exact ⟨fun i => Matrix.of fun u v => x ⟨i,u,v⟩,
    ⟨h₀.row,h₀.col,hx⟩,
    fun i => .of_entry (fun u v => ht ⟨i,u,v⟩)⟩

/-- Completion for raw morphisms, not requiring the idempotents to be tame. -/
lemma raw {X Y : I → Raw R} (f : ∀ t : I × ℕ, X t.1 ⟶ Y t.1)
    (hf : L.Good b.bump (VP.matrices f))
    (hd : ∀ i j, r.raw (f (i,j+1) - f (i,j)) ≤ Real.exp (-scale (b.T i) * j)) :
    ∃ x : ∀ i, X i ⟶ Y i, L.Good b (VP.matrices x) ∧
      ∀ i, r.TendsRaw (X := X i) (Y := Y i) (fun j => f (i,j)) atTop (x i) := by
  obtain ⟨a,ha,h⟩ := hc.matrix (m := fun i => (Y i).shape) (n := fun i => (X i).shape)
    (VP.matrices f) hf hd
  choose x hx he using fun i =>
    Rank.TendsRaw.of_matrix (X := X i) (Y := Y i) (f := fun j => f (i,j)) (h i)
  exact ⟨x,ha.congr he,hx⟩

/-- Completion for virtual projectives. -/
lemma vp {S : I → Subring R} (hs : ∀ i, r.Closed ↑(S i)) {X Y : VP L b S}
    (f : (VP.reparam Prod.fst b.le_bump).obj X ⟶ (VP.reparam Prod.fst b.le_bump).obj Y)
    (hd : ∀ i j, r.raw (f.raw (i,j+1) - f.raw (i,j)) ≤ Real.exp (-scale (b.T i) * j)) :
    ∃ x : X ⟶ Y, ∀ i, r.TendsRaw (X := X.raw i) (Y := Y.raw i) (fun j => f.raw (i,j)) atTop (x.raw i) := by
  obtain ⟨p,hp⟩ := X.has
  obtain ⟨q,hq⟩ := Y.has
  have hg := f.good (X.license_pull hp Prod.fst b.le_bump) (Y.license_pull hq Prod.fst b.le_bump)
  obtain ⟨a,ha,h⟩ := hc.matrix (m := fun i => (q i).n) (n := fun i => (p i).n)
    (fun t => (p t.1).encode (q t.1) (f.raw t)) hg (fun i j => by
      dsimp only
      rw [← Presentation.encode_sub, r.mat_encode]
      exact hd i j)
  choose x hx he using fun i =>
    Rank.TendsRaw.of_encode (X := X.raw i) (Y := Y.raw i) (f := fun j => f.raw (i,j)) (p i) (q i) (h i)
  exact ⟨⟨x,fun i => (hx i).over (hs i) (fun j => f.over (i,j)),
    .test hp hq (ha.congr he)⟩,hx⟩

end Complete
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
