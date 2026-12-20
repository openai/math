module
public import OAI.NumberTheory.HeckeWeil.G.SplitRep
public import OAI.NumberTheory.HeckeWeil.G.Stack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Array operations on spectator tapes -/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

lemma many₂ {ι : Type*} [Finite ι] (a b : ι → web W A) :
    ∃ (T : F) (x y : ι → W (A ▣ T)),
      (∀ i, Rep (x i) (a i)) ∧ (∀ i, Rep (y i) (b i)) := by
  obtain ⟨_, h, k⟩ := ((ev_all a).and (ev_all b)).exists
  exact ⟨_, _, _, h, k⟩

variable [Copies F] [Lat W] [Blocks W]
open Blocks

section
variable {a b : web W A} {x y : W (A ▣ T)}

private lemma st_only (I : Slots) (i : I) (hx : Rep x a) (hy : Rep y b) :
    SplitRep (stack I (I.only i x y)) (stack I (I.only i a b)) := by
  refine st I fun j => ?_
  unfold Slots.only
  split
  · exact hx
  · exact hy

private lemma plus (hx : Rep x a) (hy : Rep y b) :
    SplitRep (x ⊕ᵍ y) (a ⊕ᵍ b) := by
  refine st _ fun j => ?_
  cases j
  · exact hx
  · exact hy

private lemma sh (hx : Rep x a) (hy : Rep y b) :
    SplitRep (shear x y) (shear a b) :=
  (plus hx hy).mix _ _
end

private lemma fuse (I J : Slots) (a : I → J → web W A) :
    ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A) ▷ᵍ stack I (fun i => stack J (a i)) =
      stack (I.prod J) (fun ij => a ij.1 ij.2) := by
  obtain ⟨T, h⟩ := (eventually_all.mpr fun i => ev_all (a i)).exists
  apply (((st I fun i => (st J (h i)).rep).rep).act _).eq
    (st (I.prod J) fun ij => h ij.1 ij.2).rep
  rw [← payload, ← fuse_stack I J (fun i j => view (a i j) T)]
  route_via

instance [Rich F] : Blocks (web W) where
  stack_inf I _ a b := by
    obtain ⟨_, _, _, h, k⟩ := many₂ a b
    exact (st I fun i => (h i).inf (k i)).eq ((st I h).inf (st I k)) (stack_inf ..)
  stack_sup I _ a b := by
    obtain ⟨_, _, _, h, k⟩ := many₂ a b
    exact (st I fun i => (h i).sup (k i)).eq ((st I h).sup (st I k)) (stack_sup ..)
  stack_shift I _ a s := by
    obtain ⟨_, _, h⟩ := many a
    exact (st I fun i => (h i).shift s).eq ((st I h).shift s) (stack_shift ..)
  dist_stack I _ a b := by
    obtain ⟨_, x, y, h, k⟩ := many₂ a b
    simp_rw [(st I h).dist (st I k), fun i => (h i).dist (k i)]
    exact dist_stack I x y
  stack_const I _ a := by
    obtain ⟨_, x, h⟩ := one a
    apply (st I fun _ => h).rep.eq (h.ten_O _)
    rw [stack_const]
  stack_ten I _ _ a b := by
    obtain ⟨_, _, h⟩ := many a
    obtain ⟨_, _, k⟩ := one b
    apply ((st I h).ten k).eq (st I fun i => (h i).ten k)
    rw [stack_ten, payload]
    rfl
  ctrl_stack I _ _ g a := by
    obtain ⟨_, _, h⟩ := many a
    exact ((st I h).ctrl I g).eq (st I fun i => (h i).act _) (ctrl_stack ..)
  perm_stack I J _ e a := by
    obtain ⟨_, _, h⟩ := many a
    apply ((st I h).act _ _).eq (st J fun j => h (e.symm j))
    rw [Frame.par_id, perm_stack]
  fuse_stack I J _ := by exact fuse I J
  mix_id I _ a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.split.mix I _).eq h.split (mix_id ..)
  mix_trans I _ g k a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.split.mix I _).eq ((h.split.mix I g).mix I k) (mix_trans ..)
  mix_inf I _ g a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.split.inf i.split).mix I g).eq
      ((h.split.mix I g).inf (i.split.mix I g)) (mix_inf ..)
  mix_shift I _ g a s := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.split.shift s).mix I g).eq ((h.split.mix I g).shift s) (mix_shift ..)
  dist_mix I _ g a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.split.mix I g).dist (i.split.mix I g), h.split.dist i.split, dist_mix]
  mix_act I _ _ g e a := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.split.act _ e).mix I g).eq ((h.split.mix I g).act _ e) (mix_act ..)
  mix_ten I _ _ g a z0 := by
    obtain ⟨T, x, h⟩ := one a
    obtain ⟨_, _, k⟩ := one z0
    apply ((h.split.ten k).mix I g).eq ((h.split.mix I g).ten k)
    rw [mix_act, mix_ten]
  mix_const I _ g a := by
    obtain ⟨T, x, h⟩ := one a
    exact ((st I fun _ => h).mix I g).eq (st I fun _ => h) (mix_const ..)
  mix_only I _ g j k hg a b le := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((st_only I j h i).mix I g).eq (st_only I k h i)
      (mix_only I g j k hg x y ((i.le h).mp le))
  shear_elim a b c d h1 h2 h3 h4 := by
    obtain ⟨T, x, y, z, w, h, i, j, m⟩ := four a b c d
    obtain ⟨p, q⟩ := shear_elim x y z w ((j.le h).mp h1) ((j.le i).mp h2)
      ((h.le m).mp h3) ((i.le m).mp h4)
    exact ⟨((sh h i).inf (plus m j)).eq (plus (h.inf i) j) p,
      ((sh h i).sup (plus m j)).eq (plus m (h.sup i)) q⟩

end OAI.NumberTheory.HeckeWeil.G.Dup
