module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core
import OAI.NumberTheory.BirchSwinnertonDyer.Project

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]


namespace SwapTest

section Marginal

variable {e : Env} {E : Slot} [Live E]

/-- The displacement test at one step with spectators C,D. -/
def loss (x : Core e (A*B*C)) (y : Core e (A*D)) : ℝ :=
  let p := braid _ _ _ _ ◂ₛ (x ⊗ₛ y)
  dist p ((tailSwap A B).mul (.refl _) ◂ₛ p)

variable (x : Core e (A*B*C)) (y : Core e (A*D))

theorem loss_mix (z : Core e (A*D)) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    loss x (mix t y z) ≤ (1-t) * loss x y + t * loss x z := by
  let f (u : Core e (A*D)) := braid _ _ _ _ ◂ₛ (x ⊗ₛ u)
  let g := Core.perm ((tailSwap A B).mul (.refl _)) ∘ f
  have hf : Isometry f := Isometry.of_dist_eq fun _ _ => by simp [f]
  have hg : Isometry g := (Core.isometry_perm _).comp hf
  change dist (f _) (g _) ≤ _
  rw [hf.catMix, hg.catMix]
  exact dist_mix_mix_le ht ..

theorem loss_reindex (r : Reindex D E) :
    loss x ((Reindex.refl A).mul r ◂ₛ y) = loss x y := by
  symm
  dsimp only [loss]
  rw [← Core.dist_perm ((Reindex.refl _).mul ((Reindex.refl _).mul r))]
  congr 1
  · dance; intros; rfl
  · dance; intros; rfl

theorem loss_pad (z : Core e E) :
    loss x ((.assoc A D E) ◂ₛ (y ⊗ₛ z)) = loss x y := by
  symm
  dsimp only [loss]
  rw [← Core.dist_ten_right _ _ z, ← Core.dist_perm
    ((Reindex.assoc _ _ E).trans ((Reindex.refl _).mul (.assoc C D E)))]
  congr 1
  · dance; intros; rfl
  · dance; intros; rfl

theorem loss_self :
    loss x ((.assoc A B C) ◂ₛ x) =
      dist (braid _ _ _ _ ◂ₛ (x ⊗ₛ x))
        ((twin A B).mul (.refl _) ◂ₛ (braid _ _ _ _ ◂ₛ (x ⊗ₛ x))) := by
  dsimp only [loss]
  let r : Reindex (A*B*A*(C*(B*C))) (A*B*(A*B)*(C*C)) :=
    fun _ => {
      toFun p := ((p.1.1, p.1.2, p.2.2.1), p.2.1, p.2.2.2)
      invFun q := ((q.1.1, q.1.2.1), q.2.1, q.1.2.2, q.2.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Core.dist_perm r]
  congr 1
  · dance; intros; rfl
  · dance; intros; rfl

def selfTest (y : Core e (A*D)) : ℝ :=
  let p := (.assoc A D D) ◂ₛ (y ⊗ₛ (0 : Core e D))
  dist p ((Reindex.refl A).mul (.swap D D) ◂ₛ p)

/-- A payload, allowing arbitrary spectator; we take seat 0. -/
structure Trial (e : Env) (A : Slot) [Live A] where
  D : Slot
  [live : Live D]
  y : Core e (A*D)

attribute [instance] Trial.live

theorem step (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : Trial e A, loss x t.y ≤ loss x ((.assoc A B C) ◂ₛ x) ∧ selfTest t.y ≤ δ := by
  let m := loss x ((.assoc A B C) ◂ₛ x)
  let R := (fun t : Trial e A => dist 0 t.y ^ 2) '' {t | loss x t.y ≤ m}
  have hR : R.Nonempty := by
    apply Set.Nonempty.image
    exact ⟨{ D := _, y := (.assoc A B C) ◂ₛ x }, show m ≤ m from le_rfl⟩
  have hb : BddBelow R := by
    use 0
    rintro _ ⟨t, -, rfl⟩
    exact sq_nonneg _
  obtain ⟨_, ⟨t, ht, rfl⟩, hopt⟩ := exists_lt_of_csInf_lt hR
    (lt_add_of_pos_right _ (show 0 < δ ^ 2 / 4 by positivity))
  change loss x t.y ≤ m at ht
  refine ⟨t, ht, ?_⟩
  let p := (.assoc A t.D t.D) ◂ₛ (t.y ⊗ₛ (0 : Core e t.D))
  let s := (Reindex.refl A).mul (.swap t.D t.D)
  let q := s ◂ₛ p
  have hp : dist 0 p = dist 0 t.y := by
    simpa [p] using (Core.dist_perm (.assoc A t.D t.D)
      ((0 : Core e (A*t.D)) ⊗ₛ (0 : Core e t.D)) (t.y ⊗ₛ (0 : Core e t.D))).trans
        (Core.dist_ten_right ..)
  have hq : dist 0 q = dist 0 p := by simpa [q] using Core.dist_perm s 0 p
  have hh : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hl : loss x (mix (1/2) p q) ≤ m := by
    apply (loss_mix x p q hh).trans
    dsimp only [q,s,p]
    rw [loss_reindex, loss_pad]
    linarith
  have ho : sInf R ≤ dist 0 (mix (1/2) p q) ^ 2 :=
    csInf_le hb ⟨{ D := _, y := mix (1/2) p q },hl,rfl⟩
  have h := ho.trans (dist_mix_sq_le hh ..)
  rw [hq,hp] at h
  change dist p q ≤ δ
  apply le_of_sq_le_sq _ hδ.le
  linarith

end Marginal

open Layout Space

/-- Produce an A marginal. -/
theorem marginal (x : S.Space (A*B)) (h : twin A B ◂ₛ (x ⊗ₛ x) = x ⊗ₛ x) :
    ∃ y : S.Space A, tailSwap A B ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y := by
  obtain ⟨w,a,ha⟩ := x.represented
  obtain ⟨δ,-,hpos,hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose t ht hcost using fun n => step (a n) (δ n) (hpos n)
  let v : S.Layout := {slot := fun n => (t n).D, seat := fun _ => 0}
  let b : v.Shot A := fun n => (t n).y
  have calm : v.Calm b :=
    squeeze_zero (fun _ => dist_nonneg) hcost (hδ.mono_left deep_le)
  obtain ⟨y,hy⟩ := exists_rep_iff.mpr calm
  refine ⟨y, ((ha.ten hy).perm _).uniq (((ha.ten hy).close_iff _).mp ?_)⟩
  change Tendsto (fun n => loss (a n) (b n)) deep (𝓝 0)
  apply squeeze_zero (fun _ => dist_nonneg) ht
  have hs := (ha.ten ha).perm (twin A B)
  rw [h] at hs
  simp only [loss_self]
  exact ((ha.ten ha).close_iff _).mpr hs

/-- If an A marginal exists, the two-copy swap on B passes. -/
theorem right_twin (x : S.Space (A*B)) (y : S.Space A)
    (h : tailSwap A B ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y) :
    let u := (.swap A B) ◂ₛ x
    twin B A ◂ₛ (u ⊗ₛ u) = u ⊗ₛ u := by
  intro u
  let w := x ⊗ₛ x ⊗ₛ y
  let a := Reindex.assoc (A*B) (A*B) A
  let s := (Reindex.swap (A*B) (A*B)).mul (.refl A)
  let t := (a.trans ((Reindex.refl (A*B)).mul (tailSwap A B))).trans a.symm
  -- s swaps both registers between copies; t swaps second A with y.
  -- (st)³ swaps the B registers.
  let f := s.trans t
  let g := (f.trans f).trans f
  have hs : s ◂ₛ w = w := by simp [w,s,perm_mul,ten_swap]
  have ht : t ◂ₛ w = w := by
    simp only [t,a,w,perm_trans,ten_assoc,perm_mul,h,perm_refl]
    rw [← ten_assoc, perm_symm_perm]
  have hg : g ◂ₛ w = w := by simp [g,f,perm_trans,hs,ht]
  let r := ((Reindex.swap A B).mul (.swap A B)).mul (.refl A)
  have : (twin B A ◂ₛ (u ⊗ₛ u)) ⊗ₛ y = u ⊗ₛ u ⊗ₛ y := calc
    _ = r ◂ₛ g ◂ₛ w := by unfold u w; dance; intros; rfl
    _ = _ := by rw [hg]; unfold u w; dance; intros; rfl
  exact (ten_eq_ten.mp this).1

end SwapTest

namespace Space
open SwapTest

theorem fresh_strip_aux (x : S.Space (A*B)) (y : S.Space A)
    (h : tailSwap A B ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y) :
    ∃ z : S.Space B, x = y ⊗ₛ z := by
  let u := (.swap A B) ◂ₛ x
  obtain ⟨z,hz⟩ := marginal u (right_twin x y h)
  let r := ((Reindex.assoc (B*A) B A).trans (.swap _ _)).trans
    ((Reindex.swap B A).mul (.swap B A))
  have : x ⊗ₛ (y ⊗ₛ z) = y ⊗ₛ z ⊗ₛ x := calc
    _ = (.assoc _ _ _) ◂ₛ (tailSwap A B ◂ₛ (x ⊗ₛ y) ⊗ₛ z) := by rw [h,ten_assoc]
    _ = r ◂ₛ (tailSwap B A ◂ₛ (u ⊗ₛ z) ⊗ₛ y) := by unfold u; dance; intros; rfl
    _ = _ := by rw [hz]; unfold u; dance; intros; rfl
  exact ⟨z,(ten_eq_ten.mp this).1⟩

theorem split_aux (x : S.Space (A*B))
    (h : twin A B ◂ₛ (x ⊗ₛ x) = x ⊗ₛ x) :
    ∃ (y : S.Space A) (z : S.Space B), x = y ⊗ₛ z := by
  obtain ⟨y,hy⟩ := marginal x h
  exact ⟨y, fresh_strip_aux x y hy⟩

end Space

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
