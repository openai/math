module
public import OAI.NumberTheory.BSD.C02.Slot
public import OAI.NumberTheory.BSD.C02.Contact.Inputs
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Ops

/-!
# Bell quotient at fixed radius

A small wrapper over ForgeAPI. With row shape fixed, we can pass to the Bell
quotient to make various rewiring identities literal. We call an element a
`Ticket`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

abbrev Spot := Transcendence.Tensor.Plane
abbrev cold := Tariff.cold ℚ

structure Room where
  p : Price Site cold
  t : Spot

def Room.h (R : Room) : ℝ := ‖R.t‖

lemma Room.nn (R : Room) : 0 ≤ R.h := norm_nonneg _

@[ext]
structure Ticket (R : Room) (A : Slot) where
  tone : Bell R.p (A → ℚ)
  valid : ∃ F : Packet ℚ A, F.Lot cold R.h ∧ bell R.p F = tone

namespace Ticket

variable {R : Room} {A B C : Slot}

instance : PartialOrder (Ticket R A) :=
  PartialOrder.lift tone (fun _ _ => Ticket.ext)

def of (R : Room) (A : Slot) (F : Packet ℚ A) (h : F.Lot cold R.h) : Ticket R A :=
  ⟨bell R.p F, F, h, rfl⟩

lemma le_def (x y : Ticket R A) : x ≤ y ↔ x.tone ≤ y.tone := .rfl

lemma of_tone (F : Packet ℚ A) (h : F.Lot cold R.h) :
    (of R A F h).tone = bell R.p F := rfl

@[elab_as_elim]
lemma cases {motive : Ticket R A → Prop} (of : ∀ F h, motive (Ticket.of R A F h))
    (x : Ticket R A) : motive x := by
  obtain ⟨F,h,e⟩ := x.valid
  rw [← show Ticket.of R A F h = x from Ticket.ext e]
  exact of F h

def rep (x : Ticket R A) := x.valid.choose

lemma lot (x : Ticket R A) : x.rep.Lot cold R.h := x.valid.choose_spec.1

lemma bell_rep (x : Ticket R A) : bell R.p x.rep = x.tone := x.valid.choose_spec.2

def vol (x : Ticket R A) : ℝ := x.rep.book R.p (fair A)

def blend (x y : Ticket R A) : ℝ := x.rep.blend y.rep R.p (fair A) R.h

lemma vol_of (F : Packet ℚ A) (f : F.Lot cold R.h) :
    (of R A F f).vol = F.book R.p (fair A) :=
  le_antisymm
    (Feature.book_mono (lot _).toStock f.toStock .fair (bell_rep _).le)
    (Feature.book_mono f.toStock (lot _).toStock .fair (of R A F f).bell_rep.ge)

lemma blend_of (F G : Packet ℚ A) (f : F.Lot cold R.h) (g : G.Lot cold R.h) :
    (of R A F f).blend (of R A G g) = F.blend G R.p (fair A) R.h :=
  le_antisymm
    (Feature.blend_mono R.nn (lot _) (lot _) f g .fair (bell_rep _).le (bell_rep _).le)
    (Feature.blend_mono R.nn f g (lot _) (lot _) .fair
      (of R A F f).bell_rep.ge (of R A G g).bell_rep.ge)

lemma vol_mono {x y : Ticket R A} (e : x ≤ y) : x.vol ≤ y.vol :=
  Feature.book_mono x.lot.toStock y.lot.toStock .fair (by rw [bell_rep, bell_rep]; exact e)

lemma blend_mono {x y z t : Ticket R A} (e : x ≤ y) (f : z ≤ t) :
    x.blend z ≤ y.blend t :=
  Feature.blend_mono R.nn x.lot z.lot y.lot t.lot .fair
    (by rw [bell_rep, bell_rep]; exact e)
    (by rw [bell_rep, bell_rep]; exact f)

lemma blend_triangle (x y z : Ticket R A) :
    x.blend z + y.vol ≤ x.blend y + y.blend z :=
  Feature.blend_triangle R.nn x.lot y.lot z.lot .fair

lemma blend_self (x : Ticket R A) : x.blend x ≤ x.vol + 10 * R.h :=
  Feature.blend_self R.nn x.lot .fair

lemma blend_comm (x y : Ticket R A) : x.blend y = y.blend x :=
  Feature.blend_symm R.h .fair x.lot.toStock y.lot.toStock

def shift (x : Ticket R A) (s : ℝ) : Ticket R A :=
  ⟨x.tone * Bell.cash s, x.rep.shift s, x.lot.shift s,
    by rw [Bell.bell_shift, bell_rep]⟩

lemma shift_of (s : ℝ) (F : Packet ℚ A) (f : F.Lot cold R.h) :
    (of R A F f).shift s = of R A (F.shift s) (f.shift s) :=
  Ticket.ext (Bell.bell_shift ..).symm

lemma vol_shift (x : Ticket R A) (s : ℝ) : (x.shift s).vol = x.vol + s := by
  cases x using Ticket.cases with
  | of F f =>
    rw [shift_of, vol_of, vol_of]
    exact Feature.book_shift f.toStock .fair _

lemma blend_shift (x y : Ticket R A) (s : ℝ) :
    (x.shift s).blend (y.shift s) = x.blend y + s := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  rw [shift_of, shift_of, blend_of, blend_of]
  exact Feature.blend_shift R.nn f g .fair _

lemma shift_eval (x : Ticket R A) (s : ℝ) (L : Feat ((A → ℚ) →ₗ[ℚ] ℚ)) :
    (x.shift s).tone.eval L = x.tone.eval L + s :=
  Bell.eval_cash ..

lemma shift_shift (x : Ticket R A) (s t : ℝ) : (x.shift s).shift t = x.shift (s+t) :=
  Ticket.ext (Bell.ext fun L => by rw [shift_eval, shift_eval, shift_eval, EReal.coe_add,
    add_assoc])

lemma shift_zero (x : Ticket R A) : x.shift 0 = x :=
  Ticket.ext (Bell.ext fun L => by rw [shift_eval, EReal.coe_zero, add_zero])

lemma shift_mono {x y : Ticket R A} (e : x ≤ y) {s t : ℝ} (h : s ≤ t) :
    x.shift s ≤ y.shift t :=
  show (x.shift s).tone ≤ (y.shift t).tone from Bell.le_def.mpr fun L => by
    rw [shift_eval, shift_eval]
    exact add_le_add (Bell.le_def.mp e L) (EReal.coe_le_coe_iff.mpr h)

lemma fair_reix (e : A ≃ B) : fair B = fair A ∘ e.symm := by
  ext; unfold fair Function.comp
  rw [Nat.card_congr e]

def reix (x : Ticket R A) (e : A ≃ B) : Ticket R B :=
  ⟨x.tone.through (LinearMap.pi fun i => LinearMap.proj (e.symm i)),
    x.rep.rows e.symm, x.lot.rows e.symm.injective,
    by rw [← bell_rep x, Bell.through_bell]; rfl⟩

lemma reix_of (e : A ≃ B) (F : Packet ℚ A) (f : F.Lot cold R.h) :
    (of R A F f).reix e = of R B (F.rows e.symm) (f.rows e.symm.injective) :=
  Ticket.ext (Bell.through_bell ..)

lemma reix_mono (e : A ≃ B) {x y : Ticket R A} (h : x ≤ y) :
    x.reix e ≤ y.reix e :=
  Bell.through_mono _ h

lemma vol_reix (x : Ticket R A) (e : A ≃ B) : (x.reix e).vol = x.vol := by
  cases x using Ticket.cases with | of F f =>
  rw [reix_of, vol_of, vol_of, fair_reix e]
  exact Feature.book_rows f.toStock .fair _

lemma blend_reix (x y : Ticket R A) (e : A ≃ B) :
    (x.reix e).blend (y.reix e) = x.blend y := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  rw [reix_of, reix_of, blend_of, blend_of, fair_reix e]
  exact Feature.blend_rows f.toStock g.toStock .fair _ _

lemma reix_reix (x : Ticket R A) (e : A ≃ B) (e' : B ≃ C) :
    (x.reix e).reix e' = x.reix (e.trans e') := by
  cases x using Ticket.cases
  rw [reix_of, reix_of, reix_of]
  rfl

lemma reix_refl (x : Ticket R A) : x.reix (Equiv.refl A) = x := by
  cases x using Ticket.cases
  rw [reix_of]
  rfl

lemma reix_shift (x : Ticket R A) (s : ℝ) (e : A ≃ B) :
    (x.shift s).reix e = (x.reix e).shift s := by
  cases x using Ticket.cases
  rw [shift_of, reix_of, reix_of, shift_of]

lemma fair_tensor (A B : Slot) :
    fair (A * B) = fun i => fair A i.1 * fair B i.2 := by
  ext i
  simp [fair, Nat.card_eq_fintype_card, mul_comm]

def bellTensor (x : Bell R.p (A → ℚ)) (y : Bell R.p (B → ℚ)) :
    Bell R.p ((A * B) → ℚ) :=
  x.through (LinearMap.pi fun i => .proj i.1) * y.through (LinearMap.pi fun i => .proj i.2)

lemma bellTensor_of (R : Room) (F : Packet ℚ A) (G : Packet ℚ B) :
    bellTensor (R := R) (bell R.p F) (bell R.p G) = bell R.p (F.tensor G) := by
  unfold bellTensor
  rw [Bell.through_bell, Bell.through_bell, ← Bell.bell_mul]
  rfl

def tensor (x : Ticket R A) (y : Ticket R B) : Ticket R (A * B) :=
  ⟨bellTensor x.tone y.tone, x.rep.tensor y.rep, x.lot.tensor y.lot,
    by rw [← x.bell_rep, ← y.bell_rep, bellTensor_of]⟩

lemma tensor_of (F : Packet ℚ A) (G : Packet ℚ B) (f : F.Lot cold R.h) (g : G.Lot cold R.h) :
    (of R A F f).tensor (of R B G g) = of R (A * B) (F.tensor G) (f.tensor g) :=
  Ticket.ext (bellTensor_of ..)

lemma tensor_mono {x y : Ticket R A} (h : x ≤ y) {s t : Ticket R B} (k : s ≤ t) :
    x.tensor s ≤ y.tensor t :=
  mul_le_mul' (Bell.through_mono _ h) (Bell.through_mono _ k)

lemma vol_tensor (x : Ticket R A) (y : Ticket R B) :
    (x.tensor y).vol = x.vol + y.vol := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  rw [tensor_of, vol_of, vol_of, vol_of, fair_tensor]
  exact Feature.book_tensor f.toStock g.toStock .fair .fair

lemma blend_tensor (x y : Ticket R A) (z : Ticket R B) :
    (x.tensor z).blend (y.tensor z) = x.blend y + z.vol := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  cases z using Ticket.cases with | of H h =>
  rw [tensor_of, tensor_of, blend_of, blend_of, vol_of, fair_tensor]
  exact Feature.blend_tensor R.nn f g h .fair .fair

lemma tensor_comm (x : Ticket R A) (y : Ticket R B) :
    (x.tensor y).reix (B := B * A) (Equiv.prodComm A B) = y.tensor x := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  rw [tensor_of, tensor_of, reix_of]
  apply Ticket.ext
  rw [of_tone, of_tone]
  refine Bell.eq_congr Prod.swap (Equiv.prodComm _ _).surjective
    (fun _ _ _ => and_comm) (fun i => add_comm (F.s i.1) _) ?_
  exact fun i => funext fun j => mul_comm (F.val i.1 j.2) _

lemma blend_tensor_left (x : Ticket R A) (y z : Ticket R B) :
    (x.tensor y).blend (x.tensor z) = y.blend z + x.vol := by
  rw [← blend_reix _ _ (B := B * A) (Equiv.prodComm A B),
    tensor_comm, tensor_comm, blend_tensor]

lemma reix_tensor {A' B' : Slot} (x : Ticket R A) (y : Ticket R B)
    (i : A ≃ A') (j : B ≃ B') :
    (x.tensor y).reix (Equiv.prodCongr i j) = (x.reix i).tensor (y.reix j) := by
  cases x using Ticket.cases
  cases y using Ticket.cases
  rw [tensor_of, reix_of, reix_of, reix_of, tensor_of]
  rfl

lemma tensor_shift_left (x : Ticket R A) (y : Ticket R B) (s : ℝ) :
    (x.shift s).tensor y = (x.tensor y).shift s := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  rw [shift_of, tensor_of, tensor_of, shift_of]
  apply Ticket.ext
  rw [of_tone, of_tone]
  exact Bell.eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun i => add_right_comm (F.s i.1) s (G.s i.2)) (fun _ => rfl)

lemma tensor_shift_right (x : Ticket R A) (y : Ticket R B) (s : ℝ) :
    x.tensor (y.shift s) = (x.tensor y).shift s := by
  rw [← tensor_comm (y.shift s), tensor_shift_left, reix_shift, tensor_comm]

lemma exchange {D : Slot} (x : Ticket R A) (y : Ticket R B)
    (z : Ticket R C) (w : Ticket R D) :
    ((x.tensor y).tensor (z.tensor w)).reix (Equiv.prodProdProdComm A B C D) =
      (x.tensor z).tensor (y.tensor w) := by
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  cases z using Ticket.cases with | of H h =>
  cases w using Ticket.cases with | of I i =>
  simp only [tensor_of, reix_of]
  apply Ticket.ext
  rw [of_tone, of_tone]
  exact Bell.eq_congr _ (Equiv.prodProdProdComm _ _ _ _).surjective
    (fun _ _ _ => and_and_and_comm)
    (fun j => add_add_add_comm (F.s _) (G.s _) (H.s _) (I.s _))
    (fun j => funext fun k => mul_mul_mul_comm (F.val _ _) (G.val _ _) (H.val _ _) (I.val _ _))

/-- Switch gain against the indicated row change. -/
def swing (x : Ticket R A) (e : A ≃ A) : ℝ :=
  x.blend (x.reix e) - x.vol

lemma swing_tensor (x : Ticket R A) (y : Ticket R B) (e : A ≃ A) :
    (x.tensor y).swing (Equiv.prodCongr e (Equiv.refl B)) = x.swing e := by
  unfold swing
  rw [reix_tensor, reix_refl, blend_tensor, vol_tensor, add_sub_add_right_eq_sub]

lemma swing_congr (x : Ticket R A) (e : A ≃ A) (e' : B ≃ B) (f : A ≃ B)
    (h : f.trans e' = e.trans f) :
    x.swing e = (x.reix f).swing e' := by
  unfold swing
  rw [reix_reix, h, ← reix_reix, blend_reix, vol_reix]

lemma swing_of_le (e : A ≃ A) {x y : Ticket R A} (h : x ≤ y) :
    x.swing e ≤ y.swing e + y.vol - x.vol := by
  unfold swing
  rw [sub_add_cancel]
  exact sub_le_sub_right (blend_mono h (reix_mono _ h)) _

lemma swing_sub_le (x y : Ticket R A) (e : A ≃ A) :
    x.swing e - y.swing e ≤ 2 * x.blend y - x.vol - y.vol := by
  have h := y.blend_triangle (y.reix e) (x.reix e)
  rw [vol_reix, blend_reix, blend_comm y x] at h
  unfold swing
  linarith only [h, x.blend_triangle y (x.reix e)]

lemma swing_bound (e : A ≃ A) {x y z : Ticket R A} (hx : z ≤ x) (hy : z ≤ y) :
    |x.swing e - y.swing e| ≤ x.vol + y.vol - 2 * z.vol + 40 * R.h := by
  calc
    _ ≤ 2 * x.blend y - x.vol - y.vol := by
      refine abs_le.mpr ⟨?_, x.swing_sub_le y e⟩
      rw [blend_comm, sub_right_comm]
      linarith only [y.swing_sub_le x e]
    _ ≤ _ := by
      linarith only [x.blend_triangle z y, x.blend_self, y.blend_self,
        blend_mono (le_refl x) hx, blend_mono hy (le_refl y)]

end Ticket
end OAI.NumberTheory.BSD.C02.Contact
