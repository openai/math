module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Row
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Action

/-!
# Cylinders

Tensoring a row with the zero of a passive register, with or without
additional slots, and action by wires. These are statements on each
pair of grades in the later assembly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G Wire

variable {F : Frame} [Copies F] {A B C : F} (z : A ▣ B ⟶ᵍ C)
  {W : Web F} [Lat W] {d : Band} {I J K : Slots}

namespace Row

def tube (x : SlotPane W A d I) : SlotPane W C d I :=
  ⟨side z x.val 0, by
    have h : InCap 0 0 (0 : W B) := by simp [InCap]
    simpa [side] using (x.cap.gten h).gact (sideGate z I)⟩

@[simp] lemma tube_val (x : SlotPane W A d I) :
    (tube z x).val = side z x.val 0 := rfl

lemma tube_bot : tube z (⊥ : SlotPane W A d I) = ⊥ := by
  apply Pane.ext
  simp [side, anchor, Lat.shift_ten, Lat.act_shift]

lemma tube_top : tube z (⊤ : SlotPane W A d I) = ⊤ := by
  apply Pane.ext
  simp [side, anchor, Lat.shift_ten, Lat.act_shift]

lemma tube_inf (x y : SlotPane W A d I) :
    tube z (x ⊓ y) = tube z x ⊓ tube z y := by
  apply Pane.ext
  simp only [tube_val, Pane.val_inf, side, Lat.inf_ten, Lat.act_inf]

lemma tube_sup (x y : SlotPane W A d I) :
    tube z (x ⊔ y) = tube z x ⊔ tube z y := by
  apply Pane.ext
  simp only [tube_val, Pane.val_sup, side, Lat.sup_ten, Lat.act_sup]

omit [Lat W] in
lemma side_gate (x : Row W A I) (f : F.copy I ▣ A ⟶ᵍ F.copy J ▣ A)
    (g : F.copy I ▣ C ⟶ᵍ F.copy J ▣ C) (b : B ⟶ᵍ B)
    (h : f ⊠ᵍ b ≫ᵍ sideGate z J = sideGate z I ≫ᵍ g) :
    side z (f ▷ᵍ x) 0 = g ▷ᵍ side z x 0 := by
  simpa [side] using congrArg (fun k => k ▷ᵍ (x ⊗ᵍ W.o B)) h

lemma tube_ctrl (g : I → (A ⟶ᵍ A)) (b : B ⟶ᵍ B) (x : SlotPane W A d I) :
    tube z (Pane.ctrl I g x) = Pane.ctrl I (fun i => parallel z (g i) b) (tube z x) :=
  Pane.ext (side_gate z _ _ _ b
    (F.faithful (by simp [Frame.forall_pack, forall_write, parallel])))

variable [Blocks W]

lemma tube_perm (e : I ≃ J) (x : SlotPane W A d I) :
    tube z ((bandCell W A d).perm I J e x) =
      (bandCell W C d).perm I J e (tube z x) :=
  Pane.ext (side_gate z _ _ _ (F.id B)
    (F.faithful (by simp [Frame.forall_pack, forall_write])))

lemma tube_stack (x : K → SlotPane W A d I) :
    tube z ((bandCell W A d).stack K I x) =
      (bandCell W C d).stack K I (fun k => tube z (x k)) := by
  apply Pane.ext
  simp only [bandCell, tube_val, side, Pane.val_act, Pane.val_stack]
  have h := W.act_par (F.rowsFuse A K I) (F.id B) (stack K (fun k => (x k).val)) 0
  rw [Web.act_id] at h
  rw [← h, stack_constant_ctrl, ← Blocks.stack_ten]
  simp only [← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω k i a b; rw [eval_sideGate]

lemma tube_pad (k : K) (x : SlotPane W A d I) :
    tube z ((bandCell W A d).pad K I k x) =
      (bandCell W C d).pad K I k (tube z x) := by
  rw [Cell.pad, tube_stack, Cell.pad]
  congr 1
  funext j
  simp only [Slots.only, apply_ite (tube z), tube_bot]

lemma tube_mix (g : I.GLQ) (x : SlotPane W A d I) :
    tube z ((bandCell W A d).mix I g x) =
      (bandCell W C d).mix I g (tube z x) := by
  apply Pane.ext
  change side z (mix I g x.val) 0 = mix I g (side z x.val 0)
  rw [side, side, sideGate, Web.act_seq, Web.act_seq, Blocks.mix_act, Blocks.mix_ten]

lemma tube_sync :
    Cell.Sync (bandCell W A d) (bandCell W C d) (fun _ x y => tube z x = y) where
  bot _ := tube_bot z
  top _ := tube_top z
  inf := by rintro _ _ _ _ _ rfl rfl; apply tube_inf
  sup := by rintro _ _ _ _ _ rfl rfl; apply tube_sup
  stack K I x _ e := by rw [tube_stack, funext e]
  perm := by rintro _ _ _ _ _ rfl; apply tube_perm
  mix := by rintro _ _ _ _ rfl; apply tube_mix
  reflect K I k x y h := by
    rw [tube_pad] at h
    have q := congrArg Pane.val h
    rw [val_band_pad, val_band_pad] at q
    have t := (stack_eq_iff ..).mp
      ((Web.ord (W := W) (F.rowsFuse C K I)).injective q) k
    exact Pane.ext (by simpa [Slots.only] using t)

lemma tube_push [Cell.ExactTheory] (m : Glass W A d) (n : Glass W C d)
    (f : Wire A I J) :
    ∀ x, tube z (m.push f x) = n.push (f.map (left z)) (tube z x) := by
  refine induction_slots
    (fun f => ∀ x, tube z (m.push f x) = n.push (f.map (left z)) (tube z x)) ?_ ?_ ?_ f
  · intro _ _ _ x
    rw [map_rat, n.push_rat, m.push_rat]
    exact (Cell.ExactTheory.sync m n (tube_sync z)).map _ rfl
  · intro _ g x
    rw [map_beads g (fun i => parallel z (g i) (F.id B)) (left z) (fun i => left_bead z _),
      n.push_beads, m.push_beads, tube_ctrl z g (F.id B)]
  · intro _ _ _ _ _ h k x
    rw [Matrix.map_mul, n.push_mul, m.push_mul, h, k]

def cyl (x : SlotPane W A d I) (J : Slots) : SlotPane W C d (I.prod J) :=
  layPane (Equiv.prodComm ..) (fun _ : J => tube z x)

lemma cyl_val (x : SlotPane W A d I) (J : Slots) :
    (cyl z x J).val = tensor z x.val 0 := by
  rw [cyl, val_layPane, tensor_zero_right]
  rfl

lemma mem_cyl (n : Glass W C d) (x : SlotPane W A d I) (J : Slots)
    (v : I.prod J → n.V) :
    v ∈ n.read (cyl z x J) ↔ ∀ j, (fun i => v (i,j)) ∈ n.read (tube z x) :=
  mem_layPane ..

variable (m : Glass W A d) (n : Glass W C d)

lemma play_tensor_left (f : Wire A I K) (J : Slots) [DecidableEq J]
    (v : I × J → n.V) (k j) :
    n.play (Wire.tensor z f (1 : Wire B J J)) v (k,j) =
      n.play (f.map (left z)) (fun i => v (i,j)) k := by
  rw [n.play_apply, Fintype.sum_prod_type, n.play_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [tensor_apply]
  · intro a _ h
    simp [tensor_apply, Ne.symm h]
  · simp

lemma cyl_push [Cell.ExactTheory] (f : Wire A I K) (x) (J : Slots) [DecidableEq J] :
    cyl z (m.push f x) J = n.push (Wire.tensor z f (1 : Wire B J J)) (cyl z x J) := by
  apply n.injective
  ext w
  rw [n.read_push, Submodule.mem_map, mem_cyl, tube_push z m n, n.read_push]
  simp only [Submodule.mem_map]
  constructor
  · intro h
    choose v hv ev using h
    refine ⟨fun p => v p.2 p.1, (mem_cyl ..).mpr hv, ?_⟩
    funext ⟨k,j⟩
    rw [play_tensor_left]
    exact congrFun (ev j) k
  · rintro ⟨v,hv,rfl⟩ j
    refine ⟨_, (mem_cyl ..).mp hv j, ?_⟩
    exact funext fun k => (play_tensor_left ..).symm

lemma tube_passive (x : SlotPane W A d I) (v : I → n.V) (hv : v ∈ n.read (tube z x))
    (b : Entry B) :
    (fun i => n.rep (right z b) (v i)) ∈ n.read (tube z x) := by
  induction b using Wire.induction with
  | gate g =>
    rw [right_bead, n.rep_bead]
    have h := n.operate_mem (fun _ => parallel z (F.id A) g) (tube z x) v hv
    rwa [← tube_ctrl z (fun _ => F.id A) g, Pane.ctrl_id] at h
  | add _ _ h k =>
    rw [map_add, map_add]
    exact (n.read (tube z x)).add_mem h k
  | smul q _ h =>
    rw [map_smul, map_smul]
    exact (n.read (tube z x)).smul_mem q h

lemma play_tensor_right (I : Slots) [DecidableEq I] (g : Wire B J K)
    (v : I × J → n.V) (k) :
    (fun i => n.play (Wire.tensor z (1 : Wire A I I) g) v (i,k)) =
      ∑ j, fun i => n.rep (right z (g k j)) (v (i,j)) := by
  funext i
  rw [n.play_apply, Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [tensor_apply]
  · intro a _ h
    simp [tensor_apply, Ne.symm h]
  · simp

lemma cyl_passive [DecidableEq I] (x : SlotPane W A d I) (g : Wire B J K) :
    n.push (Wire.tensor z (1 : Wire A I I) g) (cyl z x J) ≤ cyl z x K := by
  rw [← n.read_le, n.read_push]
  rintro w ⟨v,hv,rfl⟩
  change v ∈ n.read (cyl z x J) at hv
  rw [mem_cyl] at hv ⊢
  intro k
  rw [play_tensor_right]
  exact Submodule.sum_mem _ (fun j _ => tube_passive z n x _ (hv j) _)

end Row
end OAI.NumberTheory.BSD.RADCOM.C02
