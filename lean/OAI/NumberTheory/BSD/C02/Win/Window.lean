module
public import OAI.NumberTheory.BSD.C02.Win.Basic
public import OAI.NumberTheory.HeckeWeil.G.Stack

/-!
# Windows on a web
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A : F} {x y : W A}

/-- Fuse a stack of copied points. -/
def block (I J : Slots) (z : I → W (F.copy J ▣ A)) :
    W (F.copy (I.prod J) ▣ A) :=
  fuse I J A ▷ᵍ stack I z

lemma block_le (I J : Slots) (z t : I → W (F.copy J ▣ A)) :
    block I J z ≤ block I J t ↔ ∀ i, z i ≤ t i :=
  (W.ord (fuse I J A)).le_iff_le.trans (stack_le_iff ..)

lemma block_inj (I J : Slots) : Function.Injective (block I J (W := W) (A := A)) := by
  intro z t e
  exact le_antisymm ((block_le ..).mp e.le) ((block_le ..).mp e.ge)

lemma only_map (I : Slots) (i : I) {X : Sort*} {Y : Sort*} (f : X → Y) (x u : X) :
    (fun j => f (I.only i x u j)) = I.only i (f x) (f u) := by
  funext j
  unfold Slots.only
  split <;> rfl

section box

variable (h : x ≤ y)

lemma val_axis (I J : Slots) (i : I) (z : box h J) :
    ((box h).axis I J i z).val = block I J (I.only i z.val (diag J x)) := by
  change block I J (fun j => (I.only i z ⊥ j).val) = _
  exact congrArg _ (only_map I i (fun x : box h J => x.val) z ⊥)

lemma box_axisInj : (box h).AxisInj := by
  intro I J i z t e
  apply Subtype.ext
  have := congrArg Subtype.val e
  rw [val_axis, val_axis] at this
  simpa [Slots.only] using congrFun (block_inj I J this) i

end box

/-- Bare-slot axis fullness. -/
def Full (W : Web F) [Lat W] [Blocks W] : Prop :=
  ∀ {A : F} (I : Slots) (i : I) {x y : W A} {z : W (F.copy I ▣ A)},
    diag I x ≤ z → z ≤ stack I (I.only i y x) →
    ∃ a, stack I (I.only i a x) = z

lemma full [Windows W] : Full W :=
  fun I i => Windows.axis I i

lemma axis_bounds (I : Slots) (i : I) {a : W A}
    (lo : diag I x ≤ stack I (I.only i a x))
    (hi : stack I (I.only i a x) ≤ stack I (I.only i y x)) :
    a ∈ Set.Icc x y :=
  ⟨by simpa [Slots.only] using (stack_le_iff ..).mp lo i,
   by simpa [Slots.only] using (stack_le_iff ..).mp hi i⟩

lemma Full.box_axisFull (k : Full W) (h : x ≤ y) : (box h).AxisFull := by
  intro I J i z hz
  let e := W.ord (fuse I J A)
  have lo : diag I (diag J x) ≤ e.symm z.val :=
    e.le_symm_apply.mpr ((diag_fuse ..).trans_le z.prop.1)
  have hi : e.symm z.val ≤ stack I (I.only i (diag J y) (diag J x)) := by
    apply e.symm_apply_le.mpr
    exact le_trans (Subtype.coe_le_coe.mpr hz) (val_axis ..).le
  obtain ⟨a, ha⟩ := k I i lo hi
  rw [← ha] at lo hi
  refine ⟨⟨a, axis_bounds I i lo hi⟩, Subtype.ext ?_⟩
  rw [val_axis]
  exact (congrArg e ha).trans (e.apply_symm_apply _)

lemma box_linear [Windows W] (h : x ≤ y) : (box h).Linear where
  full := full.box_axisFull h
  rep := Windows.rep h

section singleton

lemma diag_le (I : Slots) : diag I x ≤ diag I y ↔ x ≤ y := by
  rw [diag, diag, stack_le_iff]
  exact forall_const _

lemma surj_diag [Windows W] (I : Slots) [Subsingleton I]
    (z : Set.Icc (diag I x) (diag I y)) :
    ∃ t : Set.Icc x y, diag I t.val = z.val := by
  let i : I := Classical.ofNonempty
  have eq (a) : stack I (I.only i a x) = diag I a := by
    apply stack_congr
    intro j
    simp [Slots.only, Subsingleton.elim j i]
  obtain ⟨a, ha⟩ := Windows.axis I i z.prop.1 (z.prop.2.trans_eq (eq y).symm)
  rw [eq] at ha
  exact ⟨⟨a, (diag_le I).mp (ha.symm ▸ z.prop.1), (diag_le I).mp (ha.symm ▸ z.prop.2)⟩, ha⟩

variable (h : x ≤ y)

/-- Assemble a block-diagonal member from members of the base interval. -/
def assemble (I : Slots) (z : I → Set.Icc x y) : box h I :=
  ⟨stack I (fun i => (z i).val),
   stack_mono I (fun i => (z i).prop.1), stack_mono I (fun i => (z i).prop.2)⟩

abbrev oneSlot := Slots.of Unit

def repeatSlot (I : Slots) : Set.Icc x y ↪o box h I :=
  OrderEmbedding.ofMapLEIff (fun t => assemble h I fun _ => t) (fun _ _ => diag_le I)

lemma assemble_eq (I : Slots) (z : I → Set.Icc x y) :
    assemble h I z =
      (box h).perm (I.prod oneSlot) I (Equiv.prodPUnit I)
        ((box h).block I oneSlot fun i => repeatSlot h oneSlot (z i)) := by
  apply Subtype.ext
  let g := F.perm (I.prod oneSlot) I (Equiv.prodPUnit I) ⊠ᵍ F.id A
  change stack I _ = g ▷ᵍ block I oneSlot (fun i => diag oneSlot (z i).val)
  unfold diag
  rw [show block I oneSlot _ = stack (I.prod oneSlot) (fun p => (z p.1).val)
        from Blocks.fuse_stack I oneSlot (fun i _ => (z i).val)]
  exact (Blocks.perm_stack (I.prod oneSlot) I (Equiv.prodPUnit I) (fun p => (z p.1).val)).symm

namespace Box.Rep

variable {h} (e : (box h).Rep)

/-- Representation on the underlying interval without slots. -/
def base (z : Set.Icc x y) : Submodule ℚ e.V :=
  Submodule.orderIsoMapComap (LinearEquiv.funUnique Unit ℚ e.V) (e.enc oneSlot (repeatSlot h oneSlot z))

lemma base_le {z t} : e.base z ≤ e.base t ↔ z ≤ t := by
  rw [base, base, OrderIso.le_iff_le, e.enc_le, OrderEmbedding.le_iff_le]

lemma base_lo : e.base ⟨x, le_rfl, h⟩ = ⊥ := by
  rw [base, show repeatSlot _ _ _ = (⊥ : box h oneSlot) from rfl,
    e.enc.map_bot, OrderIso.map_bot]

lemma base_hi : e.base ⟨y, h, le_rfl⟩ = ⊤ := by
  rw [base, show repeatSlot _ _ _ = (⊤ : box h oneSlot) from rfl,
    e.enc.map_top, OrderIso.map_top]

lemma base_inf (z t) : e.base (z ⊓ t) = e.base z ⊓ e.base t := by
  rw [base, base, base, ← OrderIso.map_inf, ← e.enc.map_inf]
  rw [show repeatSlot h oneSlot (z ⊓ t) = repeatSlot h oneSlot z ⊓ repeatSlot h oneSlot t from
    Subtype.ext (Blocks.stack_inf oneSlot (fun _ => z.val) (fun _ => t.val))]

lemma base_sup (z t) : e.base (z ⊔ t) = e.base z ⊔ e.base t := by
  rw [base, base, base, ← OrderIso.map_sup, ← e.enc.map_sup]
  rw [show repeatSlot h oneSlot (z ⊔ t) = repeatSlot h oneSlot z ⊔ repeatSlot h oneSlot t from
    Subtype.ext (Blocks.stack_sup oneSlot (fun _ => z.val) (fun _ => t.val))]

lemma mem_base (z) (v : e.V) :
    v ∈ e.base z ↔ (fun _ : Unit => v) ∈ e.enc oneSlot (repeatSlot h oneSlot z) := by
  change (∃ p ∈ e.enc oneSlot (repeatSlot h oneSlot z), p () = v) ↔ _
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · exact fun hp => ⟨_, hp, rfl⟩

lemma mem_enc_assemble (I : Slots) (z : I → Set.Icc x y) (v : I → e.V) :
    v ∈ e.enc I (assemble h I z) ↔ ∀ i, v i ∈ e.base (z i) := by
  rw [assemble_eq, e.enc.map_perm, e.enc.map_block, mem_perm, mem_block]
  exact forall_congr' fun i => (e.mem_base (z i) (v i)).symm

lemma enc_assemble (I : Slots) (z : I → Set.Icc x y) :
    e.enc I (assemble h I z) = Submodule.pi Set.univ (fun i => e.base (z i)) :=
  Submodule.ext fun v => by rw [e.mem_enc_assemble, Submodule.mem_pi]; simp

end Box.Rep
end singleton
end OAI.NumberTheory.BSD.C02.Win
