module
public import OAI.NumberTheory.HeckeWeil.EN.Image
public import OAI.NumberTheory.HeckeWeil.EN.Tiny

/-!
# Short exact sequences and laces

Termwise exactness gives our `ShortExact`, as well as section
coordinates. Lay out the carry supply condition to lace probes on
kernel and quotient into one probe on extension.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

variable {s : Scale} {A B C : Reg s}
variable {i : Value A B} {p : Value B C} {g : Gate (C ×ₑ A) B}

namespace SectionCoords

variable (h : SectionCoords i p g)
include h

lemma surj (j) : Function.Surjective (p j) := fun c => ⟨_, h.quo _ c 0⟩

lemma inj (j) : Function.Injective (i j) := by
  intro a b hab
  have k := h.incl j 0 0 a
  rw [hab, h.incl] at k
  simpa using congrArg Prod.snd ((g j).injective k.symm)

lemma zero (j a) : p j (i j a) = 0 := by
  have k := congrArg (p j) (h.incl j 0 0 a)
  simpa [h.add_p, h.quo] using k

lemma shortExact : ShortExact i p where
  monoMap := (Quasi.of_add h.add_i).monoMap h.inj
  onto := (Quasi.of_add h.add_p).onto h.surj
  tiny := Tiny.of_ae_zero (.of_forall fun j => funext (h.zero j))
  rate_eq := by rw [← g.rate_eq]; simp [add_comm]

end SectionCoords

lemma exists_sectionCoords
    (hi : ∀ j x y, i j (x + y) = i j x + i j y)
    (hp : ∀ j x y, p j (x + y) = p j x + p j y)
    (hinj : ∀ j, Function.Injective (i j)) (hs : ∀ j, Function.Surjective (p j))
    (hz : ∀ j b, p j b = 0 ↔ ∃ a, i j a = b) :
    ∃ g, SectionCoords i p g := by
  choose t k using hs
  let f : Value (C ×ₑ A) B := fun j x => t j x.1 + i j x.2
  have q (j c a) : p j (f j (c, a)) = c := by
    have h := (hz j _).mpr ⟨a, rfl⟩
    simp [f, hp, k, h]
  have hb (j) : Function.Bijective (f j) := by
    constructor
    · rintro ⟨c, a⟩ ⟨d, b⟩ h
      obtain rfl : c = d := by rw [← q j c a, h, q]
      exact Prod.ext rfl (hinj j (add_left_cancel h))
    · intro b
      have h := hp j (t j (p j b)) (b - t j (p j b))
      rw [k, add_sub_cancel] at h
      obtain ⟨a, ha⟩ := (hz j _).mp (add_left_cancel (h.symm.trans (add_zero _).symm))
      exact ⟨(p j b, a), by simp [f, ha]⟩
  exact ⟨fun j => Equiv.ofBijective _ (hb j), hi, hp, q,
    fun j c a b => by simp [f, hi, add_assoc]⟩

lemma ShortExact.of
    (hi : ∀ j x y, i j (x + y) = i j x + i j y)
    (hp : ∀ j x y, p j (x + y) = p j x + p j y)
    (hinj : ∀ j, Function.Injective (i j)) (hs : ∀ j, Function.Surjective (p j))
    (hz : ∀ j b, p j b = 0 ↔ ∃ a, i j a = b) :
    ShortExact i p :=
  (exists_sectionCoords hi hp hinj hs hz).choose_spec.shortExact

open OAI.NumberTheory.HeckeWeil.AR

section

variable {G : Geo s} [EmAPI] [ProjLaw G]

/-- Transport a split reading to a group extension (totalized; needs carry). -/
def lace (g : Gate (C ×ₑ A) B) (x : Em G C) (y : Em G A) : Em G B :=
  Em.ofState (g.act (x.val ⊗ₑ y.val))

/-- Carry function in section coordinates. -/
def carry (g : Gate (C ×ₑ A) B) : Value (C ×ₑ C) A :=
  fun i z => (g.symm i (g i (z.1, 0) + g i (z.2, 0))).2

/-- Carry supply implication in contexts at floor a. -/
def CarryOK (g : Gate (C ×ₑ A) B) (a : ℝ) (x : Em G C) (y : Em G A) : Prop :=
  ∀ ⦃D⦄ (u : G D), Lower u a →
  ∀ r t : Value D C, Emit u r x.val → Emit u t x.val →
    Emit u (carry g ∘ₑ r.pair t) y.val

/-- Readings for a successful lace. -/
structure Laced (i : Value A B) (p : Value B C) (g : Gate (C ×ₑ A) B)
    (a b : ℝ) (x : Em G C) (y : Em G A) : Prop where
  cap : InCap a b (lace g x y)
  val : (lace g x y).val = g.act (x.val ⊗ₑ y.val)
  proj : project p (lace g x y) = x
  rest : restrict i (lace g x y) = y
  test {D} (u : G D) (hu : Lower u a) (f : Value D B) :
    Emit u f (lace g x y).val ↔
      Emit u (p ∘ₑ f) x.val ∧ Emit u (Value.snd _ _ ∘ₑ g.symm.val ∘ₑ f) y.val

end

end OAI.NumberTheory.HeckeWeil.Ent
