module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Bin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.YStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaSense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PaceSum

/-!
# Playable colors

Paths use joint masks at short depth to compare probe shifts, and global
arithmetic labels. In transferring to the lengthier Y prefix one must
track which formulas in mixtures yield an actual integer pair with the
right sizes at that prefix and full length — the full integer lift
is perhaps more rigid than data modulo.

This file is the grammar; interpretation (giving the packet) comes later.

The flare constructors/addition echo Posts in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Bead/Send.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
open P5.Lie Bead Y _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2

set_option autoImplicit false

variable {C : Context} {B : Bead C}

/-- Ordered just like a post in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Bead/Send.lean`; raw term now records the
unlabelled motion sum itself. Here are the coded operations at one
depth; joint through all coordinates, and width-preserving up to fee b. -/
inductive Flare (V : Primary) (k : ℕ) (b : Pole) (pred : (V.obj.ι → ℤ) → Prop) :
    (V.obj.ι → B.Blend) → B.steadyRing → Prop where
  | single (m : B.steadyRing) (pay : m.val.Admits b)
      (v : V.obj.ι → ℤ) (hv : pred v)
      (φ : V.obj.ι → Hol.Sec ℤ) (code : ∀ j, V.Codes dyad k v j (φ j)) :
      Flare V k b pred (fun j => daub (φ j) m) m
  | sum {I : Type} [Fintype I] {f : I → V.obj.ι → B.Blend} {m : I → B.steadyRing}
      (h : ∀ i, Flare V k b pred (f i) (m i)) :
      Flare V k b pred (fun j => ∑ i, f i j) (∑ i, m i)

abbrev dropFee (F : Width) (n : ℕ) : Width :=
  F + Finsupp.single (.finite (ratPlace dyad)) ((g n : ℝ) / d n ^ 2)

/-- Generate liftable Y expressions charging q steps of rail.
Only q ≤ 10 will matter.

* Seeds need only be moderately bounded at pace d as a **whole**
  (not each flare summand).
* The expensive extension to the full length will be done here at seeds.
* In contrast to seeds, sums of liftables have an explicit card bound.
* And right multiplication happens at the shorter length; that's why
  its coefficients don't have to come from labels. -/
inductive Lift (r : B.Rail 1) : {I : Type} → (I → ℕ) → ℕ →
    (I → letter.obj.ι → B.Blend) → Prop where
  | start {I : Type} {n : I → ℕ} {f : I → letter.obj.ι → B.Blend}
      {F : Width} (hF : F infinity ≤ 1)
      (flare : ∀ i, ∃ m, Flare letter (g (n i)) (Pole.uniform (dropFee F (n i)))
        (fun _ => True) (f i) m)
      (base : ∀ v, (r.spine dyad).Base (d ∘ n) 1 (fun i => f i v)) :
      Lift r n 1 f
  | mul {I : Type} {n : I → ℕ} {q k : ℕ} {f : I → letter.obj.ι → B.Blend}
      {w : I → B.Blend}
      (h : Lift r n q f) (hw : (r.spine dyad).Base (d ∘ n) k w) :
      Lift r n (q+k) (fun i v => f i v * w i)
  | sum_sigma {I : Type} {n : I → ℕ} {q : ℕ}
      {A : I → Type} [∀ i, Fintype (A i)] {f : ∀ i, A i → letter.obj.ι → B.Blend}
      (hc : Moderate (fun i => d (n i)) (fun i => Fintype.card (A i)))
      (h : Lift r (fun z : Sigma A => n z.1) q (fun z => f z.1 z.2)) :
      Lift r n q (fun i v => ∑ j, f i j v)
  | zero {I : Type} {n : I → ℕ} {q : ℕ} :
      Lift r n q (fun _ _ => 0)
  | add {I : Type} {n : I → ℕ} {q : ℕ} {f k : I → letter.obj.ι → B.Blend}
      (h : Lift r n q f) (hk : Lift r n q k) : Lift r n q (fun i v => f i v + k i v)

namespace Lift

variable {r : B.Rail 1} {I : Type} {n : I → ℕ} {q : ℕ}
  {f k : I → letter.obj.ι → B.Blend}

lemma eqn (h : Lift r n q f) (e : ∀ i v, f i v = k i v) :
    Lift r n q k :=
  (show f=k by funext i v; exact e i v) ▸ h

lemma up {t : ℕ} (h : Lift r n q f) (le : q ≤ t) : Lift r n t f := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  exact (h.mul (k := s) Spine.Pace.one).eqn fun _ _ => mul_one _

lemma neg (h : Lift r n q f) : Lift r n q (fun i v => -f i v) :=
  (h.mul (k := 0) (Spine.Pace.one.neg)).eqn fun _ _ => mul_neg_one _

lemma sub (h : Lift r n q f) (hk : Lift r n q k) : Lift r n q (fun i v => f i v - k i v) := by
  simpa only [sub_eq_add_neg] using h.add hk.neg

lemma sum {J : Type*} (s : Finset J) {f : J → I → letter.obj.ι → B.Blend}
    (h : ∀ j ∈ s, Lift r n q (f j)) : Lift r n q (fun i v => ∑ j ∈ s, f j i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    exact h.1.add (ih h.2)

lemma base (h : Lift r n q f) (v) : (r.spine dyad).Base (d ∘ n) q (fun i => f i v) := by
  induction h with
  | start _ _ b => exact b v
  | mul _ hw ih => exact ih.mul hw
  | sum_sigma hc _ ih => exact Spine.Pace.sum_sigma hc ih
  | zero => exact Spine.Pace.zero
  | add _ _ ih ih' => exact ih.add ih'

end Lift

namespace Flare

variable {V : Primary} {k : ℕ} {b : Pole} {pred : (V.obj.ι → ℤ) → Prop}
  {f g : V.obj.ι → B.Blend} {m m' : B.steadyRing}

lemma add (h : Flare V k b pred f m) (h' : Flare V k b pred g m') :
    Flare V k b pred (fun j => f j + g j) (m + m') := by
  have h₂ (i : Bool) : Flare V k b pred (cond i f g) (cond i m m') := by
    cases i; exact h'; exact h
  simpa using Flare.sum h₂

lemma neg (h : Flare V k b pred f m) : Flare V k b pred (fun j => -f j) (-m) := by
  induction h with
  | single m pay v hv φ code =>
    have e : (fun j => -(daub (φ j) m)) = fun j => daub (φ j) (-m) := by
      funext j; ext γ; rw [LocallyConstant.neg_apply, daub_apply, daub_apply, smul_neg]
    rw [e]
    exact Flare.single _ pay.neg _ hv _ code
  | sum _ ih => simpa only [Finset.sum_neg_distrib] using Flare.sum ih

lemma sub (h : Flare V k b pred f m) (h' : Flare V k b pred g m') :
    Flare V k b pred (fun j => f j - g j) (m - m') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

end Flare
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
