module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Basic
public import Mathlib.GroupTheory.Congruence.Defs

/-!
# Universal marks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}

def markRel (μ : Type) : AddCon (Stamp μ) where
  r x y := ∀ {C : Ac.{0}} [Abel C] [Measured C] {A : Anch}
    {g : Grid C (Context A μ)} {mass : ℝ} (F : Frame g mass) (u),
    F.box (u + x) = F.box (u + y)
  iseqv := ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun h _ _ _ _ _ _ _ _ => (h _ _).symm,
    fun h k _ _ _ _ _ _ _ _ => (h _ _).trans (k _ _)⟩
  add' {x y z w} h k := by
    intro _ _ _ _ _ _ F u
    rw [← add_assoc, k, add_right_comm, h, add_right_comm, add_assoc]

/-- Box stamps modulo equality in all frames in all backgrounds. -/
def Mark (μ : Type) := (markRel μ).Quotient
  deriving AddCommMonoid

def mark : Stamp μ →+ Mark μ where
  toFun := Quotient.mk''
  map_zero' := rfl
  map_add' _ _ := rfl

@[elab_as_elim, induction_eliminator]
theorem Mark.ind {motive : Mark μ → Prop} (step : ∀ u, motive (mark u)) (x) : motive x :=
  Quotient.inductionOn' x step

def Frame.atMark (F : Frame g mass) : Mark μ → g.Slice :=
  Quotient.lift F.box (fun _ _ h => by simpa using h F 0)

structure Mark.Precedes (x y : Mark μ) : Prop where
  out : ∀ {C : Ac.{0}} [Abel C] [Measured C] {A : Anch}
    {g : Grid C (Context A μ)} {mass : ℝ} (F : Frame g mass) (u),
    F.atMark (u + x) ≤ F.atMark (u + y)

instance : PartialOrder (Mark μ) where
  le := Mark.Precedes
  le_refl _ := by constructor; intros; exact le_rfl
  le_trans _ _ _ h k := by constructor; intros; exact (h.out _ _).trans (k.out _ _)
  le_antisymm x y h k := by
    induction x; induction y
    apply Quotient.sound
    intro _ _ _ _ _ _ F u
    exact le_antisymm (h.1 F (mark u)) (k.1 F (mark u))

instance : IsOrderedAddMonoid (Mark μ) where
  add_le_add_left x y h z := by
    constructor
    intro _ _ _ _ _ _ F u
    rw [add_comm x, add_comm y, ← add_assoc, ← add_assoc]
    exact h.1 F _

lemma Frame.atMono (F : Frame g mass) : Monotone F.atMark :=
  fun _ _ h => by simpa using h.1 F 0

theorem mark_le {x y : Stamp μ}
    (h : ∀ {C : Ac.{0}} [Abel C] [Measured C] {A : Anch}
    {g : Grid C (Context A μ)} {mass : ℝ} (F : Frame g mass) (u),
    F.box (u + x) ≤ F.box (u + y)) :
    mark x ≤ mark y := by
  constructor
  intro _ _ _ _ _ _ F u; induction u; exact h F _

theorem mark_eq {x y : Stamp μ} (h : markRel μ x y) : mark x = mark y :=
  Quotient.sound h

/-- Untwisted stamp. -/
def post : Base μ →+ Stamp μ :=
  AddMonoidHom.inl _ _

/-- Untwisted mark. -/
def tag : Base μ →+ Mark μ := mark.comp post

lemma tag_mono : Monotone (tag (μ := μ)) := by
  intro _ _ h
  apply mark_le
  intro _ _ _ _ _ _ F u
  exact F.mono (add_le_add le_rfl h) _

lemma Frame.atTag (F : Frame g mass) (p) :
    F.atMark (tag p) = g.piece p.full := F.empty p

def press (f : Poly μ) (r : ℚ) : Stamp μ := (0, atom f r)

def dye (f : Poly μ) (r : ℚ) := mark (press f r)

lemma dye_drop {f : Poly μ} (hf : Good f) {r : ℚ} (hr : 0 ≤ r) :
    dye f r ≤ tag (charge f r) := by
  apply mark_le
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  change F.box (p + 0, _) ≤ F.box (_, t + 0)
  rw [add_zero, add_zero]
  exact F.drop p t hf hr

variable {f k : Poly μ} {r s : ℚ}

lemma dye_add (hf : Good f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dye f (r + s) = dye f r + dye f s := by
  unfold dye
  rw [← map_add]
  apply mark_eq
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  simpa [press, Prod.mk_add_mk] using F.split_add p t hf hr hs

lemma dye_mul (hf : Good f) (hk : Good k) (hr : 0 ≤ r) :
    dye (f * k) r = dye f r + dye k r := by
  unfold dye
  rw [← map_add]
  apply mark_eq
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  simpa [press, Prod.mk_add_mk] using F.split_mul p t hf hk hr

lemma dye_zero (hf : Good f) : dye f 0 = 0 := by
  rw [← map_zero mark]
  apply mark_eq
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  simpa [press, Prod.mk_add_mk] using F.atom_zero p t hf

lemma dye_one (hr : 0 ≤ r) : dye (1 : Poly μ) r = 0 := by
  rw [← map_zero mark]
  apply mark_eq
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  simpa [press, Prod.mk_add_mk] using F.atom_one p t hr

lemma dye_scalar {a : K} (ha : IsIntegral ℤ a) (hn : a ≠ 0) (hr : 0 ≤ r) :
    dye (μ := μ) (MvPolynomial.C a) r = tag (spot ((r : ℝ) • Pin.log a)) := by
  apply mark_eq
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  change F.box (p + 0, _) = F.box (_, t + 0)
  rw [add_zero, add_zero]
  exact F.scalar p t ha hn hr

lemma dye_marker [Finite μ] (i : μ) (hr : 0 ≤ r) :
    dye (MvPolynomial.X i) r = tag (point i r) := by
  apply mark_eq
  rintro _ _ _ _ _ _ F ⟨p, t⟩
  change F.box (p + 0, _) = F.box (_, t + 0)
  rw [add_zero, add_zero]
  exact F.marker p t i hr

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
