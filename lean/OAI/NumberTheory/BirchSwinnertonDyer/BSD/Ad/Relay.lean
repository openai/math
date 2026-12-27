module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flags

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Hot relay and small translations

Commutator gadget for a translation driven by an invariant label (*trigger*).
For a shear translating by a small amount, signed at the bottom lattice, the
high-digit jump has exponentially small entropy. Factor the shear into a
high-preserving gate and a trigger driven by this jump.
-/

section Trigger
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Invariance along translations. -/
def Trigger (send : Y →+ X) (read : X → Y) : Prop :=
  ∀ x y, read (x + send y) = read x

namespace Trigger
variable {send : Y →+ X} {read : X → Y}

lemma sub (h : Trigger send read) (x : X) (y : Y) : read (x - send y) = read x := by
  rw [sub_eq_add_neg, ← map_neg, h]

def gate (h : Trigger send read) : Equiv.Perm X where
  toFun x := x + send (read x)
  invFun x := x - send (read x)
  left_inv x := by dsimp only; rw [h,add_sub_cancel_right]
  right_inv x := by dsimp only; rw [h.sub,sub_add_cancel]

variable (h : Trigger send read)

lemma apply (x) : h.gate x = x + send (read x) := rfl
lemma symm_apply (x) : h.gate.symm x = x - send (read x) := rfl

lemma relay :
    h.gate.prodCongr (Equiv.refl Y) =
      ((shearL send).symm.trans (shear read)).trans
        ((shearL send).trans (shear read).symm) := by
  ext ⟨x,y⟩ <;> simp [apply, -map_sub, h.sub]
  rw [h, map_sub]
  abel

end Trigger
end Trigger

open Info Set

namespace decay

lemma shannon_trit {X A : Type*} [Finite X] [Nonempty X] {a b c : A}
    (f : X → A) (hr : ∀ x, f x = a ∨ f x = b ∨ f x = c)
    {B d : ℝ} (hB : 0 ≤ B) (hp : prob (fun x => f x ≠ a) ≤ B * (2:ℝ)^(-d)) :
    shannon f ≤ decay (mismatch B) d := by
  let p x := f x ≠ a ∧ f x = b
  let q x := f x ≠ a ∧ f x = c
  have h : Determines (both p q) f := by
    intro x y hxy
    have hp : p x ↔ p y := iff_of_eq (congrArg Prod.fst hxy)
    have hq : q x ↔ q y := iff_of_eq (congrArg Prod.snd hxy)
    dsimp only [p,q] at hp hq
    grind
  exact h.le.trans ((shannon_both_le ..).trans
    ((add_le_add
      (shannon_bit hB p ((prob_mono (fun _ h => h.1)).trans hp))
      (shannon_bit hB q ((prob_mono (fun _ h => h.1)).trans hp))).trans (add_le ..)))

end decay

namespace Band

lemma jump_tiny (b : Band) (k : ℤ) (x) {s : ℝ} (hs : |s| ≤ 2^k) :
    b.jump k x s = 0 ∨ b.jump k x s = 1 ∨ b.jump k x s = -1 := by
  have hpos : 0 < (2:ℝ)^k := by positivity
  have p (j : ℤ) : b.jump k x (j * 2^k) = j := by
    rw [jump, add_div, mul_div_cancel_right₀ _ hpos.ne', Int.floor_add_intCast]
    omega
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  have hl := (p (-1)).ge.trans (b.jump_mono k x (show ↑(-1:ℤ) * (2:ℝ)^k ≤ s by simpa))
  have hu := (b.jump_mono k x (show s ≤ ↑(1:ℤ) * (2:ℝ)^k by simpa)).trans (p 1).le
  omega

lemma shannon_shift {X : Type*} [Finite X] [Nonempty X] {b : Band} {z : X → b.Label}
    (hz : UniformLaw z) {p q : ℤ} (hp : p ≤ q)
    (f : X → b.Label)
    (hs : ∀ x, ∃ s ∈ dyGrid b.lo, |s| ≤ 2^p ∧ f x = b.encode s) :
    shannon (fun x => (b.upper q).extract b (z x + f x) - (b.upper q).extract b (z x)) ≤
      decay (decay.mismatch 2) (q - p) := by
  by_cases hu : q ≤ b.hi
  swap
  · have h : (b.upper q).lo = (b.upper q).hi := by
      have := b.le
      rw [upper_lo,upper_hi]
      omega
    have := (b.upper q).label_subsingleton h
    exact ((shannon_zero_iff _).mpr (fun _ _ => Subsingleton.elim _ _)).trans_le (decay.nonneg ..)
  have hq : q ≤ (b.upper q).lo := by simp [hu]
  apply decay.shannon_trit (a := 0) (b := 1) (c := -1) _ _ (by norm_num)
  · rw [decay.z_diff, ← mul_div_assoc]
    have hm := mispredict_label (b.split q).right (show 0 ≤ (2:ℝ)^p by positivity) hz
      (z := fun x => z x + f x) (by
        intro x
        obtain ⟨s,hg,ht,e⟩ := hs x
        rw [e]
        refine ⟨-s,by simpa,?_⟩
        rw [upper_hi, sub_neg_eq_add, sub_add_eq_add_sub]
        exact shift_grid hg _)
    refine ((prob_mono ?_).trans hm).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (zpow_right_mono₀ (by norm_num) hq))
    intro x hx e
    exact hx (sub_eq_zero.mpr e.symm)
  · intro x
    obtain ⟨s,hg,ht,e⟩ := hs x
    rw [e, shift_extract (upper_hi ..).le hg, add_sub_cancel_left]
    have ht' : |s| ≤ 2^(b.upper q).lo :=
      ht.trans (zpow_right_mono₀ (by norm_num) (hp.trans hq))
    rcases b.jump_tiny _ (z x) ht' with h|h|h <;> simp [-upper_lo,h]

end Band

namespace Labels
variable {α β : Type*} {b : α → Band}

/-- Translation small modulo the period. -/
def TinyMove (p : ℤ) (y : Labels b) : Prop :=
  ∀ i, ∃ s ∈ dyGrid (b i).lo, |s| ≤ 2^p ∧ y i = (b i).encode s

namespace TinyMove
variable {p q : ℤ} {y : Labels b}

lemma mono (h : TinyMove p y) (le : p ≤ q) : TinyMove q y := by
  intro i
  obtain ⟨s,hg,ht,e⟩ := h i
  exact ⟨s,hg,ht.trans (zpow_right_mono₀ (by norm_num) le),e⟩

lemma of_decode (h : ∀ i, |decode b y i| ≤ 2^p) : TinyMove p y :=
  fun i => ⟨_,(b i).decode_grid _, h i, ((b i).encode_decode _).symm⟩

lemma neg (h : TinyMove p y) : TinyMove p (-y) := by
  intro i
  obtain ⟨s,hg,ht,e⟩ := h i
  exact ⟨-s, neg_mem hg, by simpa,
    by simpa [e] using ((b i).encode_sub 0 hg).symm⟩

lemma low (b : α → Band) (p : ℤ) (y : Labels b) :
    TinyMove p (y - chop b p y) := by
  intro i
  have g := chop_err b p y i
  refine ⟨_, sub_mem (Labels.low b y i) (Labels.low b (chop b p y) i),
    (abs_of_nonneg g.1).trans_le g.2.le, ?_⟩
  rw [(b i).encode_sub _ (Labels.low b _ i), decode_apply, decode_apply]
  simp

lemma run [Fintype α] (h : TinyMove p y)
    {g : Matrix β α ℝ} {B : ℝ} {c : β → Band}
    (hg : PassBands g b c) (hB : ∀ i j, |g i j| ≤ B)
    (hq : Fintype.card α * B * (2:ℝ)^p ≤ 2^q) :
    TinyMove q (run b c g y) := by
  choose s hl hs he using h
  have hl : s ∈ dyPi (lo b) := hl
  rw [show y = encode b s from funext he, run_encode hg.high hl]
  intro i
  exact ⟨_, hg.low.mulVec hl i, (box_mul hB hs i).trans (by rwa [← mul_assoc]), rfl⟩

end TinyMove

/-- For a small shear, factor out a high-preserving gate. -/
lemma factor_small {A : Type*} [Finite A] [AddCommGroup A] [Finite α]
    {p q : ℤ} (hp : p ≤ q) (f : A → Labels b) (hf : ∀ x, TinyMove p (f x)) :
    ∃ send : Labels (above b q) →+ A × Labels b,
    ∃ read : A × Labels b → Labels (above b q), ∃ h : Trigger send read,
    ∃ u : Equiv.Perm (A × Labels b),
      (shear f).symm = h.gate.trans u ∧
      (∀ x, (u x).1 = x.1 ∧
        extract (above b q) b (u x).2 = extract (above b q) b x.2) ∧
      shannon read ≤ decay (errorRate α 2) (q-p) := by
  let g := split_below b q
  let send := (AddMonoidHom.inr A _).comp g.flag.incl
  let r := extract (above b q) b
  let read (x : A × Labels b) := r (x.2 + f x.1) - r x.2
  have r_add y t : r (y + g.flag.incl t) = r y + t := g.add_high y t
  have h : Trigger send read := by
    rintro ⟨x,y⟩ t
    change r (y + g.flag.incl t + f (x+0)) - r (y + g.flag.incl t) =
      r (y + f x) - r y
    rw [add_zero, add_right_comm, r_add, r_add]
    abel
  refine ⟨send, read, h, h.gate.symm.trans (shear f).symm, ?_, ?_, ?_⟩
  · exact Equiv.ext (fun _ => by simp)
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := h.gate.surjective z
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    change x = x + 0 ∧ r (y + f x) =
      r (y + g.flag.incl (r (y + f x) - r y))
    rw [r_add]
    simp
  · let := Fintype.ofFinite α
    rw [errorRate, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (shannon_pi _).trans (decay.sum_same _ (fun i _ => ?_))
    have hz : UniformLaw (fun x : A × Labels b => x.2 i) :=
      (UniformLaw.eval (fun i => (b i).Label) i).comp UniformLaw.snd
    exact Band.shannon_shift hz hp (fun x => f x.1 i) (fun x => hf x.1 i)

/-- Split a small linear shear into a uniformly small translation and a
translation driven by the upper digits. -/
lemma split_shear [Fintype α] {g : Matrix β α ℝ} {c : β → Band}
    (hg : PassBands g b c) {p q : ℤ}
    {B : ℝ} (hB : ∀ i j, |g i j| ≤ B) (ht : Fintype.card α * B * (2:ℝ)^p ≤ 2^q) :
    ∃ (f : Labels b → Labels c) (r : Labels (above b p) → Labels c),
      (∀ x, TinyMove q (f x)) ∧
      ∀ x, run b c g x = f x + r (extract (above b p) b x) := by
  refine ⟨fun x => run b c g (x - chop b p x),
    run b c g ∘ extract b (above b p),
    fun x => (TinyMove.low b p x).run hg hB ht, ?_⟩
  intro x
  rw [Function.comp_apply, ← chop_eq, ← hg.run_add, sub_add_cancel]

end Labels

namespace Trigger
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

lemma of_left (f : X → Y) :
    Trigger (AddMonoidHom.inr X Y) (fun z => f z.1) := by
  intro z y
  simp

lemma of_left_gate (f : X → Y) : (of_left f).gate = (shear f).symm := by
  ext <;> simp [apply]

end Trigger

namespace PadPerm

lemma preserves_second {X Y : Type*} (p : Equiv.Perm (X × Y))
    (h : ∀ z, (p z).2 = z.2) :
    ∃ f, p = controlL f := by
  have h' z : (p.symm z).2 = z.2 := by rw [← h, p.apply_symm_apply]
  let f (y : Y) : Equiv.Perm X :=
    { toFun := fun x => (p (x,y)).1
      invFun := fun x => (p.symm (x,y)).1
      left_inv := by
        intro x
        change (p.symm ((p (x,y)).1,y)).1 = x
        have : ((p (x,y)).1,y) = p (x,y) := Prod.ext rfl (h (x,y)).symm
        rw [this, p.symm_apply_apply]
      right_inv := by
        intro x
        change (p ((p.symm (x,y)).1,y)).1 = x
        have : ((p.symm (x,y)).1,y) = p.symm (x,y) := Prod.ext rfl (h' (x,y)).symm
        rw [this, p.apply_symm_apply] }
  exact ⟨f, Equiv.ext (fun _ => Prod.ext rfl (h _))⟩

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Swap through two accesses and a negation in fresh register. -/
def exchange (send : Y → X) (read : X → Y) : Equiv.Perm (X × Y) :=
  ((shearL send).symm.trans (shear read)).trans
    (((Equiv.refl X).prodCongr (Equiv.neg Y)).trans (shearL send))

lemma exchange_eq (send : Y → X) (read : X → Y) (x : X) (y : Y)
    (h : read (x + send y) = read x + y) :
    exchange send read (x,y) = (x + send y - send (read x), read x) := by
  simp [exchange, h]

end PadPerm

namespace Labels.Split
variable {α : Type*} {b c d : α → Band} (h : Split b c d)
open PadPerm

lemma exchange_left (x : Labels c) (y : Labels d) (z : Labels c) :
    exchange (extract b c) (extract c b) (h.equiv.symm (x,y),z) =
      (h.equiv.symm (z,y),x) := by
  rw [exchange_eq]
  · rw [equiv_symm_apply, equiv_symm_apply, h.low_glue]
    congr 1; abel
  · rw [extract_add (fun i => (h i).lo.ge) (fun i => (h.left i).2),
      extract_comp h.left, extract_self]

lemma exchange_right (x : Labels c) (y z : Labels d) :
    exchange (extract b d) (extract d b) (h.equiv.symm (x,y),z) =
      (h.equiv.symm (x,z),y) := by
  rw [exchange_eq _ _ _ _ (h.add_high ..),
    equiv_symm_apply, equiv_symm_apply, h.high_glue]
  congr 1; abel

end Labels.Split

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
