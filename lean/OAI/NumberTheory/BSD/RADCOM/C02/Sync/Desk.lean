module
public import OAI.NumberTheory.HeckeWeil.G.UBlocks
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Passage

/-!
# Ultralimit web (fixed frame)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open Ultra

namespace Desk

variable {ι : Type 1} (u : Ultrafilter ι) {F : Frame}

abbrev reg (A : F) : frame u (fun _ => F) := fun _ => A

variable {A B C D : F}

def flat (g : A ⟶ᵍ B) : reg u A ⟶ᵍ reg u B := total u (fun _ => g)

lemma flat_seq (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) :
    flat u (g ≫ᵍ h) = flat u g ≫ᵍ flat u h :=
  (seq_total ..).symm

lemma flat_par (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    flat u (g ⊠ᵍ h) = flat u g ⊠ᵍ flat u h :=
  (par_total ..).symm

lemma flat_ctrl [Copies F] (I : Slots) (g : I → (A ⟶ᵍ B)) :
    flat u (F.ctrl I g) =
      (frame u (fun _ => F)).ctrl I (fun i => flat u (g i)) :=
  (ctrl_total ..).symm

variable (W : ι → Web F)

/-- Restriction of ultraproduct web to fixed frame. -/
@[instance_reducible]
def desk : Web F where
  Pt A := web u W (reg u A)
  act g x := flat u g ▷ᵍ x
  ten x y := x ⊗ᵍ y
  act_id x := Web.act_id _ x
  act_seq _ _ _ := by rw [flat_seq, Web.act_seq]
  act_par _ _ _ _ := by rw [flat_par, Web.act_par]
  act_swap x y := Web.act_swap _ x y
  act_assoc x y z := Web.act_assoc _ x y z
  act_unitor x := Web.act_unitor _ x
  act_zero g := Web.act_zero _ (flat u g)
  dist_act g _ _ := Web.dist_act _ (flat u g) ..
  ten_zero A B := (web u W).ten_zero (reg u A) (reg u B)
  dist_ten_r x y z := Web.dist_ten_r _ x y z

variable [Free u] [∀ i, Lat (W i)]

instance : Lat (desk u W) where
  comparison A := CompleteCat.comparison (W := web u W) (reg u A)
  complete A := CompleteCat.complete (W := web u W) (reg u A)
  kit A := LatKit.of (web u W (reg u A))
  rate_one A := Lat.rate_one (W := web u W) (reg u A)
  act_inf g := Lat.act_inf (W := web u W) (flat u g)
  act_shift g := Lat.act_shift (W := web u W) (flat u g)
  inf_ten {A B} := Lat.inf_ten (W := web u W) (A := reg u A) (B := reg u B)
  sup_ten {A B} := Lat.sup_ten (W := web u W) (A := reg u A) (B := reg u B)
  shift_ten {A B} := Lat.shift_ten (W := web u W) (A := reg u A) (B := reg u B)

instance [∀ i, TrivialCenter (W i)] : TrivialCenter (desk u W) where
  center {A} := TrivialCenter.center (W := web u W) (A := reg u A)

variable [Copies F] [∀ i, Blocks (W i)]

instance : BlockData (desk u W) where
  stack I {A} := stack (W := web u W) I (A := reg u A)
  mix I {A} := mix (W := web u W) I (A := reg u A)

instance : Blocks (desk u W) where
  stack_inf I {A} := Blocks.stack_inf (W := web u W) I (A := reg u A)
  stack_sup I {A} := Blocks.stack_sup (W := web u W) I (A := reg u A)
  stack_shift I {A} := Blocks.stack_shift (W := web u W) I (A := reg u A)
  dist_stack I {A} := Blocks.dist_stack (W := web u W) I (A := reg u A)
  stack_const I {A} := Blocks.stack_const (W := web u W) I (A := reg u A)
  mix_id I {A} := Blocks.mix_id (W := web u W) I (A := reg u A)
  mix_trans I {A} := Blocks.mix_trans (W := web u W) I (A := reg u A)
  mix_inf I {A} := Blocks.mix_inf (W := web u W) I (A := reg u A)
  mix_shift I {A} := Blocks.mix_shift (W := web u W) I (A := reg u A)
  dist_mix I {A} := Blocks.dist_mix (W := web u W) I (A := reg u A)
  mix_const I {A} := Blocks.mix_const (W := web u W) I (A := reg u A)
  mix_only I {A} := Blocks.mix_only (W := web u W) I (A := reg u A)
  stack_ten I {A B} := Blocks.stack_ten (W := web u W) I (A := reg u A) (B := reg u B)
  mix_ten I {A B} := Blocks.mix_ten (W := web u W) I (A := reg u A) (B := reg u B)
  shear_elim {A} := Blocks.shear_elim (W := web u W) (A := reg u A)
  ctrl_stack I {A B} g x := by
    change (web u W).act (flat u _) _ = _
    rw [flat_ctrl]
    exact Blocks.ctrl_stack (W := web u W) I (fun i => flat u (g i)) x
  perm_stack I J {A} e x := by
    change (web u W).act (flat u _) _ = _
    rw [flat_par]
    exact Blocks.perm_stack (W := web u W) I J (A := reg u A) e x
  fuse_stack I J {A} x := by
    change (web u W).act (flat u _) _ = _
    rw [flat_seq, flat_par]
    exact Blocks.fuse_stack (W := web u W) I J (A := reg u A) x
  mix_act I {A B} g e x := by
    change mix (W := web u W) I (A := reg u B) g (flat u (F.id (F.copy I) ⊠ᵍ e) ▷ᵍ _) =
      (web u W).act (flat u (F.id (F.copy I) ⊠ᵍ e)) _
    rw [flat_par]
    exact Blocks.mix_act (W := web u W) I g (flat u e) x

/-- Ultralimit passage. -/
def passage : Passage W (desk u W) (fun _ => 1) where
  filter := u
  positive := .of_forall fun _ => zero_lt_one
  Read f a := Tendsto f u (𝓝 a)
  const _ := tendsto_const_nhds
  add' := Tendsto.add
  mul' c h := h.const_mul c
  le' := le_of_tendsto_of_tendsto
  Rel f x := Lim f x
  total x := ⟨_, UL.lim_rep x⟩
  cong := Lim.congr
  len' hx := by simp only [div_one]; exact hx.len
  dist' hx hy := by simp only [div_one]; exact (hx.dist hy).pow 2
  zero := lim_zero
  shift' s hx := by simp only [one_mul]; exact hx.shiftConst s
  act' {A B} _ _ g hx := hx.gact (W:=W) (A:=reg u A) (B:=reg u B) (fun _ => g)
  ten' {A B} _ _ _ _ hx hy := hx.gten (W:=W) (A:=reg u A) (B:=reg u B) hy
  inf' hx hy := hx.inf hy
  sup' hx hy := hx.sup hy
  stack I A _ f hx := lim_stack (W:=W) (A:=reg u A) I (x:=fun i j => f j i) hx
  mix' I A _ _ g hx := hx.gmix (W:=W) (A:=reg u A) I g

lemma full : (passage u W).Full := by
  rintro A f ⟨C, h⟩
  exact ⟨_, (show Near u f (fun _ => 0) from ⟨C, .of_forall h⟩).lim_point⟩

end Desk
end OAI.NumberTheory.BSD.RADCOM.C02.Sync
