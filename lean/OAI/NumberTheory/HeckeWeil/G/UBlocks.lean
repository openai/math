module
public import OAI.NumberTheory.HeckeWeil.G.UWeb
public import OAI.NumberTheory.HeckeWeil.G.UCopies
public import OAI.NumberTheory.HeckeWeil.G.Shear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Arrays in ultralimits -/

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology BigOperators

namespace Ultra

open Aux

variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable [∀ i, Copies (F i)] {W : ∀ i, Web (F i)}
variable [∀ i, Lat (W i)] [∀ i, Blocks (W i)]
variable {A B : frame U F}

instance : BlockData (web U W) where
  stack I _ a := UL.point _ _ (fun i => stack I (fun j => (a j).rep i))
  mix I _ g := UL.map _ (fun _ => mix I g)

private lemma stack_dist (I : Slots)
    {x y : ∀ i, I → W i (A i)} {a b : I → web U W A}
    (hx : ∀ j, Lim (fun i => x i j) (a j)) (hy : ∀ j, Lim (fun i => y i j) (b j)) :
    Tendsto (fun i => dist (stack I (x i)) (stack I (y i))) U
      (𝓝 (√(𝔼 j, dist (a j) (b j) ^ 2))) := by
  simp_rw [dist_stack_eq]
  exact (tendsto_avg fun j => ((hx j).dist (hy j)).pow 2).sqrt

lemma lim_stack (I : Slots) {a : I → web U W A}
    {x : ∀ i, I → W i (A i)} (hx : ∀ j, Lim (fun i => x i j) (a j)) :
    Lim (fun i => stack I (x i)) (stack I a) := by
  let y := fun i j => (a j).rep i
  have hy : ∀ j, Lim (fun i => y i j) (a j) := fun j => (a j).lim_rep
  have h := Near.of_tendsto (stack_dist I hy (fun _ => lim_zero))
  simp_rw [Pi.zero_apply, stack_zero] at h
  refine h.lim_point.congr_dist ?_
  simpa using stack_dist I hy hx

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.gmix
    (I : Slots) (g : I.GLQ) {a : web U W ((frame U F).copy I ▣ A)}
    {x : ∀ i, W i ((F i).copy I ▣ A i)} (hx : Lim x a) :
    Lim (fun i => mix I g (x i)) (mix I g a) :=
  hx.map_one _ ⟨0, Eventually.of_forall fun i =>
    (dist_eq_zero.mpr (mix_zero I g (A := A i))).le⟩
    (Eventually.of_forall fun _ _ _ => (Blocks.dist_mix ..).le)

namespace Aux

lemma st (I : Slots) (a : I → web U W A) :
    Lim (fun i => stack I (fun j => (a j).rep i)) (stack I a) :=
  lim_stack I (fun j => (a j).lim_rep)

section
variable {x y : ∀ i, W i (A i)} {a b : web U W A}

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
  (lp hx hy).gmix _ _
end

lemma ctrl_web (I : Slots) (g : I → (A ⟶ᵍ B)) (a : I → web U W A) :
    (frame U F).ctrl I g ▷ᵍ stack I a = stack I (fun j => g j ▷ᵍ a j) := by
  obtain ⟨p, g, e⟩ := UP.exists_batch g
  change _ = (fun j => gate p (g j)) at e
  subst_vars
  rw [ctrl_gate]
  refine ((st I a).gmove p _).eq_of_ae
    (lim_stack I fun j => (a j).lim_rep.gmove p _) ?_
  filter_upwards [p.often] with i hi
  simp only [move_on _ hi, Blocks.ctrl_stack]

variable [Free U]

lemma elim_web (a b u v : web U W A)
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
  · exact ((ls a.lim_rep b.lim_rep).inf (lp hy hx)).eq
      (lp (a.lim_rep.inf b.lim_rep) hx) fun i => (h i).1
  · exact ((ls a.lim_rep b.lim_rep).sup (lp hy hx)).eq
      (lp hy (a.lim_rep.sup b.lim_rep)) fun i => (h i).2

instance : Blocks (web U W) where
  stack_inf I _ a b := (lim_stack I fun j => (a j).lim_rep.inf (b j).lim_rep).eq
    ((st I a).inf (st I b)) fun _ => Blocks.stack_inf ..
  stack_sup I _ a b := (lim_stack I fun j => (a j).lim_rep.sup (b j).lim_rep).eq
    ((st I a).sup (st I b)) fun _ => Blocks.stack_sup ..
  stack_shift I _ a s := (lim_stack I fun j => (a j).lim_rep.shiftConst s).eq
    ((st I a).shiftConst s) fun _ => Blocks.stack_shift ..
  dist_stack I _ a b := by
    rw [← Fintype.expect_eq_sum_div_card]
    refine unique_real (((st I a).dist (st I b)).pow 2)
      (tendsto_avg (fun j => ((a j).lim_rep.dist (b j).lim_rep).pow 2)) ?_
    exact fun _ => dist_sq_stack ..
  stack_const I _ a := (lim_stack I fun _ => a.lim_rep).eq
    (lim_zero.gten a.lim_rep) fun _ => Blocks.stack_const ..
  stack_ten I _ _ a b := by
    rw [assoc_total]
    exact (((st I a).gten b.lim_rep).gact _).eq
      (lim_stack I fun j => (a j).lim_rep.gten b.lim_rep) fun _ => Blocks.stack_ten ..
  ctrl_stack I _ _ := ctrl_web I
  perm_stack I J _ e a := by
    rw [perm_total, id_total, par_total]
    exact ((st I a).gact _).eq
      (lim_stack J fun j => (a (e.symm j)).lim_rep) fun _ => Blocks.perm_stack ..
  fuse_stack I J _ a := by
    rw [assoc_total, inv_total, fuse_total, id_total, par_total, seq_total]
    exact ((lim_stack I fun j => st J (a j)).gact _).eq
      (lim_stack (I.prod J) fun jk => (a jk.1 jk.2).lim_rep) fun _ => Blocks.fuse_stack ..
  mix_id I _ a := (a.lim_rep.gmix I _).eq a.lim_rep fun _ => Blocks.mix_id ..
  mix_trans I _ g h a := (a.lim_rep.gmix I _).eq
    ((a.lim_rep.gmix I g).gmix I h) fun _ => Blocks.mix_trans ..
  mix_inf I _ g a b := ((a.lim_rep.inf b.lim_rep).gmix I g).eq
    ((a.lim_rep.gmix I g).inf (b.lim_rep.gmix I g)) fun _ => Blocks.mix_inf ..
  mix_shift I _ g a s := ((a.lim_rep.shiftConst s).gmix I g).eq
    ((a.lim_rep.gmix I g).shiftConst s) fun _ => Blocks.mix_shift ..
  dist_mix I _ g a b := unique_real
    ((a.lim_rep.gmix I g).dist (b.lim_rep.gmix I g))
    (a.lim_rep.dist b.lim_rep) fun _ => Blocks.dist_mix ..
  mix_act I _ _ g e a := by
    cases e using gate_cases
    rename_i p e
    rw [id_total, total_gate p, par_gate]
    refine ((a.lim_rep.gmove p _).gmix I g).eq_of_ae ((a.lim_rep.gmix I g).gmove p _) ?_
    filter_upwards [p.often] with i hi
    erw [move_on _ hi, move_on _ hi, Blocks.mix_act]
    rfl
  mix_ten I _ _ g a b := by
    rw [assoc_total]
    exact (((a.lim_rep.gten b.lim_rep).gact _).gmix I g).eq
      (((a.lim_rep.gmix I g).gten b.lim_rep).gact _) fun _ => Blocks.mix_ten ..
  mix_const I _ g a := ((st I fun _ => a).gmix I g).eq
    (st I fun _ => a) fun _ => Blocks.mix_const ..
  mix_only I _ g j k hg a b h := by
    obtain ⟨x, y, hx, hy, h⟩ := UL.exists_lim_le h
    exact ((lo hy hx I j).gmix I g).eq (lo hy hx I k) fun i =>
      Blocks.mix_only I g j k hg _ _ (h i)
  shear_elim := elim_web

end OAI.NumberTheory.HeckeWeil.G.Ultra.Aux
