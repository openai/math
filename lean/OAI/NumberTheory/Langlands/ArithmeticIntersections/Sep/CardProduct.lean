module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Card

/-!
# Matrix formula and witnesses for shuffle product
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay

def mixCast (a : A.Same A') (d : D.Same D') :
    s.Mix A.grade D.grade ≃ s.Mix A'.grade D'.grade :=
  .cast (congrArg₂ s.Mix a.grade_eq d.grade_eq)

lemma tapeCast_mul (a : A.Same A') (d : D.Same D') (m : s.Mix A.grade D.grade)
    (x : s.Tape p A.grade) (y : s.Tape p D.grade) :
    tapeCast p (a.mul d) (s.mulTape p m (x,y)) =
      s.mulTape p (mixCast a d m) (tapeCast p a x,tapeCast p d y) := by
  suffices ∀ (g g' h h') (u : g = g') (v : h = h') m x y,
      Equiv.cast (congrArg (s.Tape p) (congrArg₂ (· * ·) u v)) (s.mulTape p m (x,y)) =
        s.mulTape p (Equiv.cast (congrArg₂ s.Mix u v) m)
          (Equiv.cast (congrArg (s.Tape p) u) x,Equiv.cast (congrArg (s.Tape p) v) y)
    from this _ _ _ _ a.grade_eq d.grade_eq ..
  rintro _ _ _ _ rfl rfl
  intros
  rfl

variable {L : Type}

/-- Combine row-tape coordinates, using any labelling of the shuffles. -/
def glue (p : B → ℕ+) (A D : Row s.C) (K : ℕ+) (e : L ≃ s.Mix A.grade D.grade) :
    L × RT p A K × RT p D K ≃ RT p (A * D) K :=
  (e.prodCongr (.prodProdProdComm ..)).trans <|
  (copyMove _ (s.mulTape p)).trans <|
  (s.mulI A D K).prodCongr (.refl _)

lemma glue_apply (p : B → ℕ+) (A D : Row s.C) (K : ℕ+) (e : L ≃ s.Mix A.grade D.grade) m i j :
    glue p A D K e (m,i,j) =
      (s.mulI A D K (e m,i.1,j.1), s.mulTape p (e m) (i.2,j.2)) := rfl

lemma band_mul (a : A.Same A') (d : D.Same D') (f g K) :
    s.band p (a.mul d) (f ⊗ₐ g) K =
      stamp (glue p A' D' K (mixCast a d)) (glue p A D K (.refl _))
        (kronecker (s.band p a f K) (s.band p d g K)) := by
  ext i j
  obtain ⟨⟨n,i',j'⟩,rfl⟩ := (glue _ _ _ K (mixCast a d)).surjective i
  obtain ⟨⟨m,i,j⟩,rfl⟩ := (glue _ _ _ K (.refl _)).surjective j
  rw [stamp_apply]
  simp only [glue_apply,Equiv.refl_apply,band,lane_apply,s.ev_tMap a d]
  simp only [tapeCast_mul a d m]
  unfold mixCast
  rcases eq_or_ne n m with rfl|ne
  · simp [kronecker,lane_apply,ite_and]
    split_ifs <;> rfl
  · simp [ne]

namespace Page

section
variable (x : s.Page p A) (y : s.Page p D)

def columns (K) (e : L ≃ s.Mix A.grade D.grade) :
    L × x.Col K × y.Col K ≃ (x.mul y).Col K :=
  e.prodCongr (.refl _)

lemma score_mul (K m i j) :
    (x.mul y).score K (m,i,j) = x.score K i + y.score K j := rfl

lemma mat_mul_apply (K m i j n u v) :
    (x.mul y).mat K (glue p A D K (.refl _) (m,i,j)) (n,u,v) =
      if m = n then x.mat K i u * y.mat K j v else 0 := by
  simp [mat,mul_tri,Tri.reindex,glue_apply,Tri.copies,Tri.prod]

lemma mat_mul (K) (e : L ≃ s.Mix A.grade D.grade) :
    (x.mul y).mat K =
      stamp (glue p A D K e) (x.columns y K e) (kronecker (x.mat K) (y.mat K)) := by
  ext i j
  obtain ⟨⟨m,i,j'⟩,rfl⟩ := (glue _ _ _ K e).surjective i
  obtain ⟨⟨n,u,v⟩,rfl⟩ := (x.columns y K e).surjective j
  rw [stamp_apply]
  change (x.mul y).mat K (glue p A D K (.refl _) (e m,i,j')) (e n,u,v) = _
  rw [mat_mul_apply]
  simp [kronecker]

lemma push_mul (a : A.Same A') (d : D.Same D') (f g K) :
    (x.mul y).push (a.mul d) (f ⊗ₐ g) K =
      stamp (glue p A' D' K (mixCast a d)) (x.columns y K (.refl _))
        (kronecker (x.push a f K) (y.push d g K)) := by
  rw [push, band_mul a d, mat_mul x y K (.refl _), stamp_mul, kron_mul]
  rfl

end

variable {x : s.Page p A} {y : s.Page p D} {x' : s.Page p A'} {y' : s.Page p D'}

def colStamp (a : A.Same A') (d : D.Same D') {K}
    (M : Matrix (x'.Col K) (x.Col K) F) (N : Matrix (y'.Col K) (y.Col K) F) :
    Matrix ((x'.mul y').Col K) ((x.mul y).Col K) F :=
  stamp (x'.columns y' K (mixCast a d)) (x.columns y K (.refl _)) (kronecker M N)

lemma push_mul_col {a : A.Same A'} {d : D.Same D'} {f g K M N}
    (h : x.push a f K = x'.mat K * M) (k : y.push d g K = y'.mat K * N) :
    (x.mul y).push (a.mul d) (f ⊗ₐ g) K =
      (x'.mul y').mat K * colStamp a d M N := by
  rw [x.push_mul y a d, h, k, colStamp, x'.mat_mul y' K (mixCast a d),stamp_mul,kron_mul]

lemma colStamp_apply (a : A.Same A') (d : D.Same D') {K}
    (M : Matrix (x'.Col K) (x.Col K) F) (N : Matrix (y'.Col K) (y.Col K) F) m i j n u v :
    colStamp a d M N (m,i,j) (n,u,v) =
      if m = mixCast a d n then M i u * N j v else 0 := by
  obtain ⟨m,rfl⟩ := (mixCast a d).surjective m
  rw [colStamp]
  change stamp _ _ _ (x'.columns y' K (mixCast a d) (m,i,j))
    (x.columns y K (.refl _) (n,u,v)) = _
  rw [stamp_apply]
  simp [kronecker]

lemma Match.mul {f c g e} (h : x.Match f x' c) (k : y.Match g y' e) :
    (x.mul y).Match (f ⊗ₐ g) (x'.mul y')
      (fun K => (mixCast h.same k.same).prodCongr ((c K).prodCongr (e K))) := by
  refine ⟨h.same.mul k.same, fun K => ?_, ?_⟩
  · rw [push_mul_col (h.eq K) (k.eq K)]
    congr 1
    ext ⟨m,i,j⟩ ⟨n,u,v⟩
    rw [colStamp_apply]
    change _ = (move F
      ((mixCast h.same k.same).prodCongr ((c K).prodCongr (e K)))) (m,i,j) (n,u,v)
    rw [move_apply]
    simp [move_apply,ite_and]
    split_ifs <;> rfl
  · rintro K ⟨m,i,j⟩
    simp [score_mul,h.scores,k.scores]
    rfl

lemma proj_mul (π : A.Proj A') (ρ : D.Proj D') :
    ∃ c, ((x.mul y).proj (π.mul ρ)).Match (aid _) ((x.proj π).mul (y.proj ρ)) c :=
  ⟨_, Match.projected ((Match.proj π).mul (Match.proj ρ))⟩

end Page
end Assay

namespace Sheet.Witness

open Assay.Page

lemma mul {x : s.Page p A} {y : s.Page p D} {x' : s.Page p A'} {y' : s.Page p D'}
    {f g} (h : S.Witness x f x') (k : S.Witness y g y') :
    S.Witness (x.mul y) (f ⊗ₐ g) (x'.mul y') := by
  apply ofShows (h.same.mul k.same)
  intro ε he
  filter_upwards [h.shows (half_pos he), k.shows (half_pos he)]
  rintro K ⟨_,h,hb⟩ ⟨_,k,kb⟩
  refine ⟨_,push_mul_col h k,?_⟩
  rintro ⟨m,i,j⟩ ⟨n,u,v⟩
  rw [colStamp_apply,score_mul,score_mul]
  split
  · intro nz
    obtain ⟨nz,nz'⟩ := mul_ne_zero_iff.mp nz
    rw [S.log_mul K nz nz']
    linarith only [hb _ _ nz, kb _ _ nz']
  · simp

end Sheet.Witness
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
