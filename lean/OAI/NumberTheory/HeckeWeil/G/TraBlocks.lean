module
public import OAI.NumberTheory.HeckeWeil.G.TraWeb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Arrays in the transverse Web -/

open OAI.NumberTheory.HeckeWeil.AR Tra Filter

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W]

lemma stack_flow (I : Slots)
    {d : I → Tits (W A)} {e : Tits (W (F.copy I ▣ A))}
    (h : ∀ t, stack I (fun i => d i t) = e t) (x : I → W A) (s : ℝ) :
    stack I (fun i => flow (d i) (x i) s) = flow e (stack I x) s :=
  tail_id (tendsto_stack I fun _ => tendsto_flow ..) (tendsto_flow ..)
    fun _ => by rw [stack_chord, h]

namespace Horizon
open scoped Topology BigOperators

/-- Vanishing on copy spacers. -/
class CopyZero (H : Horizon W) : Prop where
  zero (I : Slots) (t : ℝ) : H.D (F.copy I) t = 0

variable (H : Horizon W) [CopyZero H]

omit [Blocks W] in
lemma D_copy (I : Slots) (t : ℝ) : H.D (F.copy I) t = 0 :=
  CopyZero.zero I t

lemma D_stack (I : Slots) (A : F) (t : ℝ) :
    stack I (fun _ => H.D A t) = H.D (F.copy I ▣ A) t := by
  rw [Blocks.stack_const, ← D_ten, D_copy]

lemma D_mix (I : Slots) (A : F) (g : I.GLQ) (t : ℝ) :
    mix I g (H.D (F.copy I ▣ A) t) = H.D (F.copy I ▣ A) t := by
  rw [← D_stack, Blocks.mix_const]

instance : BlockData H.web where
  stack I _ a := point _ (fun t => stack I (fun j => (a j).rep t))
  mix I _ g a := point _ (fun t => mix I g (a.rep t))

lemma good_stack (I : Slots)
    {x : ℝ → I → W A} (hx : ∀ j, Good (H.D A) (fun t => x t j)) :
    Good (H.D _) (fun t => stack I (x t)) := by
  intro ε h
  filter_upwards [eventually_all.mpr fun j => hx j _ (half_pos h)] with s hs t ht
  rw [← stack_flow I (H.D_stack I A)]
  exact (dist_stack_le I fun j => (hs j t ht).le).trans_lt (half_lt_self h)

lemma lim_stack (I : Slots) {a : I → H.web A} {x : ℝ → I → W A}
    (hx : ∀ j, Lim (fun t => x t j) (a j)) :
    Lim (fun t => stack I (x t)) (stack I a) := by
  refine (H.good_stack I fun j => (a j).lim_rep.good).lim_point.congr_dist ?_
  simp_rw [dist_stack_eq]
  simpa using (tendsto_avg fun j => ((a j).lim_rep.dist_zero (hx j)).pow 2).sqrt

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tra.Lim.gmix (I : Slots) (g : I.GLQ)
    {a : H.web (F.copy I ▣ A)} {x : ℝ → W (F.copy I ▣ A)} (hx : Lim x a) :
    Lim (fun t => mix I g (x t)) (mix I g a) :=
  tlim (isometry_mix I g) (H.D_mix I A g) hx

lemma st (I : Slots) (a : I → H.web A) :
    Lim (fun i => stack I (fun j => (a j).rep i)) (stack I a) :=
  lim_stack H I (fun j => (a j).lim_rep)

section
variable {x y : ℝ → W A} {a b : H.web A}

private lemma lo (hx : Lim x a) (hy : Lim y b) (I : Slots) (j : I) :
    Lim (fun i => stack I (I.only j (x i) (y i))) (stack I (I.only j a b)) := by
  apply lim_stack
  intro k
  unfold Slots.only
  by_cases h : k = j
  · simpa [h] using hx
  · simpa [h] using hy

private lemma lp (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => x i ⊕ᵍ y i) (a ⊕ᵍ b) := by
  apply lim_stack
  intro k
  cases k
  · exact hx
  · exact hy

private lemma ls (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => shear (x i) (y i)) (shear a b) :=
  (lp H hx hy).gmix H _ _
end

lemma elim_web (a b u v : H.web A)
    (h₁ : u ≤ a) (h₂ : u ≤ b) (h₃ : a ≤ v) (h₄ : b ≤ v) :
    shear a b ⊓ (v ⊕ᵍ u) = ((a ⊓ b) ⊕ᵍ u) ∧
    shear a b ⊔ (v ⊕ᵍ u) = (v ⊕ᵍ (a ⊔ b)) := by
  let x := fun i => u.rep i ⊓ (a.rep i ⊓ b.rep i)
  let y := fun i => v.rep i ⊔ (a.rep i ⊔ b.rep i)
  have hx : Lim x u := by
    have e := u.lim_rep.inf (a.lim_rep.inf b.lim_rep)
    exact (inf_eq_left.mpr (le_inf h₁ h₂)) ▸ e
  have hy : Lim y v := by
    have e := v.lim_rep.sup (a.lim_rep.sup b.lim_rep)
    exact (sup_eq_left.mpr (sup_le h₃ h₄)) ▸ e
  have h := fun i => Blocks.shear_elim (a.rep i) (b.rep i) (x i) (y i)
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
    (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
  constructor
  · exact ((ls H a.lim_rep b.lim_rep).inf (lp H hy hx)).eq
      (lp H (a.lim_rep.inf b.lim_rep) hx) fun i => (h i).1
  · exact ((ls H a.lim_rep b.lim_rep).sup (lp H hy hx)).eq
      (lp H hy (a.lim_rep.sup b.lim_rep)) fun i => (h i).2

instance : Blocks (H.web) where
  stack_inf I _ a b := (lim_stack H I fun j => (a j).lim_rep.inf (b j).lim_rep).eq
    ((st H I a).inf (st H I b)) fun _ => Blocks.stack_inf ..
  stack_sup I _ a b := (lim_stack H I fun j => (a j).lim_rep.sup (b j).lim_rep).eq
    ((st H I a).sup (st H I b)) fun _ => Blocks.stack_sup ..
  stack_shift I _ a s := (lim_stack H I fun j => (a j).lim_rep.shift s).eq
    ((st H I a).shift s) fun _ => Blocks.stack_shift ..
  dist_stack I _ a b := by
    rw [← Fintype.expect_eq_sum_div_card]
    refine tail_id (((st H I a).dist (st H I b)).pow 2)
      (tendsto_avg (fun j => ((a j).lim_rep.dist (b j).lim_rep).pow 2)) ?_
    exact fun _ => dist_sq_stack ..
  stack_const I _ a := (lim_stack H I fun _ => a.lim_rep).eq
    (lim_zero.gten H a.lim_rep) fun _ => by rw [D_copy, Blocks.stack_const]
  stack_ten I _ _ a b := by
    exact (((st H I a).gten H b.lim_rep).gact H _).eq
      (lim_stack H I fun j => (a j).lim_rep.gten H b.lim_rep) fun _ => Blocks.stack_ten ..
  ctrl_stack I _ _ g a := ((st H I a).gact H _).eq
    (lim_stack H I fun j => (a j).lim_rep.gact H (g j)) fun _ => Blocks.ctrl_stack ..
  perm_stack I J _ e a := by
    exact ((st H I a).gact H _).eq
      (lim_stack H J fun j => (a (e.symm j)).lim_rep) fun _ => Blocks.perm_stack ..
  fuse_stack I J _ a := by
    exact ((lim_stack H I fun j => st H J (a j)).gact H _).eq
      (lim_stack H (I.prod J) fun jk => (a jk.1 jk.2).lim_rep) fun _ => Blocks.fuse_stack ..
  mix_id I _ a := (a.lim_rep.gmix H I _).eq a.lim_rep fun _ => Blocks.mix_id ..
  mix_trans I _ g h a := (a.lim_rep.gmix H I _).eq
    ((a.lim_rep.gmix H I g).gmix H I h) fun _ => Blocks.mix_trans ..
  mix_inf I _ g a b := ((a.lim_rep.inf b.lim_rep).gmix H I g).eq
    ((a.lim_rep.gmix H I g).inf (b.lim_rep.gmix H I g)) fun _ => Blocks.mix_inf ..
  mix_shift I _ g a s := ((a.lim_rep.shift s).gmix H I g).eq
    ((a.lim_rep.gmix H I g).shift s) fun _ => Blocks.mix_shift ..
  dist_mix I _ g a b := tail_id
    ((a.lim_rep.gmix H I g).dist (b.lim_rep.gmix H I g))
    (a.lim_rep.dist b.lim_rep) fun _ => Blocks.dist_mix ..
  mix_act I _ _ g e a := ((a.lim_rep.gact H _).gmix H I g).eq
    ((a.lim_rep.gmix H I g).gact H _) fun _ => Blocks.mix_act ..
  mix_ten I _ _ g a b := by
    exact (((a.lim_rep.gten H b.lim_rep).gact H _).gmix H I g).eq
      (((a.lim_rep.gmix H I g).gten H b.lim_rep).gact H _) fun _ => Blocks.mix_ten ..
  mix_const I _ g a := ((st H I fun _ => a).gmix H I g).eq
    (st H I fun _ => a) fun _ => Blocks.mix_const ..
  mix_only I _ g j k hg a b h := by
    have hb := b.lim_rep.inf a.lim_rep
    rw [inf_eq_left.mpr h] at hb
    exact ((lo H a.lim_rep hb I j).gmix H I g).eq (lo H a.lim_rep hb I k) fun _ =>
      Blocks.mix_only I g j k hg _ _ inf_le_right
  shear_elim := elim_web H

lemma project_stack (I : Slots) (x : I → W A) :
    H.project (stack I x) = stack I (fun i => H.project (x i)) :=
  ((H.lim_stack I (fun i => H.glim (x i))).eq (H.glim _)
    (stack_flow I (H.D_stack I A) _)).symm

lemma glide_stack (I : Slots) (a : I → H.web A) (s : ℝ) :
    H.glide (stack I a) s = stack I (fun i => H.glide (a i) s) :=
  ((H.st I a).slide s).unique (H.lim_stack I fun i => (a i).lim_rep.slide s)

lemma project_mix (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    H.project (mix I g x) = mix I g (H.project x) :=
  (((H.glim x).gmix H I g).eq (H.glim _) ((isometry_mix I g).gflow (H.D_mix I A g) x)).symm

lemma glide_mix (I : Slots) (g : I.GLQ) (a : H.web (F.copy I ▣ A)) (s : ℝ) :
    H.glide (mix I g a) s = mix I g (H.glide a s) :=
  ((a.lim_rep.gmix H I g).slide s).unique ((a.lim_rep.slide s).gmix H I g)

end OAI.NumberTheory.HeckeWeil.G.Horizon
