module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol

/-!
# Diagonal extraction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Tri
open scoped Classical
open Matrix
variable {F R B C R' B' C' S : Type} [Field F]

def Face (X Y : Tri F R B C) : Prop :=
  X.score = Y.score ∧ ∃ (r : R → ℝ) (c : C → ℝ), ∀ i j k,
    (Y.mat (i,j) k ≠ 0 → 0 ≤ r i + c k) ∧
    X.mat (i,j) k = if r i + c k = 0 then Y.mat (i,j) k else 0

namespace Face

variable {X Y : Tri F R B C}

lemma le [Fintype R] [Fintype B] [Fintype C] {u : RawX F S} {d : Tensor.Format S B} {τ} (h : X.Face Y)
    (hu : u.Law τ) (hx : X.Sound) (hy : Y.Sound) : u.val d X ≤ u.val d Y := by
  obtain ⟨s,r,c,h⟩ := h
  exact hu.face_le d hy hx r c (fun _ _ _ => (h ..).1) (fun _ _ _ => (h ..).2) s

lemma reindex (h : X.Face Y) (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') :
    (X.reindex r b c).Face (Y.reindex r b c) := by
  obtain ⟨s,a,d,h⟩ := h
  exact ⟨by simp [Tri.reindex,s],a ∘ r.symm,d ∘ c.symm,fun _ _ _ => h ..⟩

lemma prod (h : X.Face Y) (Z : Tri F R' B' C') :
    (X.prod Z).Face (Y.prod Z) := by
  obtain ⟨s,r,c,h⟩ := h
  refine ⟨by simp [Tri.prod,s],r ∘ Prod.fst,c ∘ Prod.fst,fun i j k => ?_⟩
  simp [Tri.prod, (h ..).2]
  exact fun nz _ => (h ..).1 nz

lemma copies (h : X.Face Y) (e : S → B ≃ B') :
    (X.copies e).Face (Y.copies e) := by
  obtain ⟨s,r,c,h⟩ := h
  refine ⟨by simp [Tri.copies,s],r ∘ Prod.snd,c ∘ Prod.snd,fun i j k => ?_⟩
  rcases eq_or_ne i.1 k.1 with g|g
  · simpa [Tri.copies,g] using h i.2 ((e k.1).symm j) k.2
  · simp [Tri.copies,g]

end Face
end Tri

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay
namespace Page

lemma push_fst (x : s.Page p E) {a : A.Same D} (h : E.Same a.sum) (f K i j k) :
    x.push h f K (s.bipI _ _ K (.inl i),j) k =
    x.push (h.trans a.left.symm) (f ≫ₐ bip.fst) K (i,j) k := by
  rw [x.push_seq h a.left.symm,band,lane_mul_apply]
  simp [ev_fst]
  rfl

lemma push_snd (x : s.Page p E) {a : A.Same D} (h : E.Same a.sum) (f K i j k) :
    x.push h f K (s.bipI _ _ K (.inr i),j) k =
    x.push (h.trans a.right.symm) (f ≫ₐ bip.snd) K (i,tapeCast p a.right.symm j) k := by
  rw [x.push_seq h a.right.symm,band,lane_mul_apply]
  simp [ev_snd]

variable (x : s.Page p A) (y : s.Page p D)
  (f : A.Proj A') (g : D.Proj D') {a : A.Same D} {b : A'.Same D'}
  (r : a.sum.Proj b.sum)
  (hf : bip.inl ≫ₐ r.hom ≫ₐ bip.fst = f.hom)
  (hg : bip.inr ≫ₐ r.hom ≫ₐ bip.snd = g.hom)
  (hz : bip.inl ≫ₐ r.hom ≫ₐ bip.snd = 0)
include hf hg hz

lemma diagonal_face (K) :
    (((x.pair a y).proj (f.sum g a b)).tri K).Face (((x.pair a y).proj r).tri K) := by
  refine ⟨rfl,fun i => Sum.elim (fun _ => 1) (fun _ => 0) ((s.bipI _ _ _).symm i),
    Sum.elim (fun _ => -1) (fun _ => 0), fun i j k => ?_⟩
  rw [← mat,← mat,mat_proj,mat_proj,push_pair,push_pair]
  obtain ⟨i,rfl⟩ := (s.bipI _ _ _).surjective i
  simp only [Equiv.symm_apply_apply]
  cases i <;> cases k <;>
    simp only [Sum.elim_inl,Sum.elim_inr,fromCols_apply_inl,fromCols_apply_inr] <;>
    first | (rw [push_fst,push_fst]) | rw [push_snd,push_snd]
  all_goals simp [Row.Proj.sum,hf,hg,hz,push_zero]

lemma diagonal_le [CharZero F] (P : S.Palette p) (z : s.Page p E) :
    P.vol (((x.pair a y).proj (f.sum g a b)).mul z) ≤ P.vol (((x.pair a y).proj r).mul z) := by
  apply le_of_tendsto_of_tendsto (P.tendsto_vol _) (P.tendsto_vol _)
  apply Eventually.of_forall
  intro K
  refine Tri.Face.le ?_ (P.law _) (sound ..) (sound _ K)
  rw [mul_tri,mul_tri]
  exact (((diagonal_face x y f g r hf hg hz K).prod _).copies _).reindex ..

end Page
end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
