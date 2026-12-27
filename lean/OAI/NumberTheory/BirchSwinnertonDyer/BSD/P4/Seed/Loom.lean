module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye

/-!
# Windows of fixed duration

Convenient viewpoint for a singleton width at p; later
assemble into a band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory Category P2 P3 Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} {p : Nat.Primes}

/-- Fixed axis-name and window width at p. -/
structure Loom (R : Realization) (p : Nat.Primes) where
  x : ℝ
  d : ℝ
  h : 0 ≤ d

/-- The allowance at p when moving from s to t. -/
def Allows (p : Nat.Primes) (a : Pole) (s t : ℝ) : Prop :=
  ∀ y : AbsPlace, y.base = Place.finite p → a (.inl y) ≤ s - t

namespace Allows

variable {a b : Pole} {s t u : ℝ}

lemma mono (h : Allows p b s t) (le : a ≤ b) : Allows p a s t :=
  fun _ hy => (le _).trans (h _ hy)

lemma zero (h : t ≤ s) : Allows p 0 s t :=
  fun _ _ => sub_nonneg.mpr h

lemma add (h : Allows p a s t) (k : Allows p b t u) : Allows p (a+b) s u := by
  intro y hy
  rw [Pole.add_apply]
  linarith [h y hy, k y hy]

end Allows

namespace Loom

variable (w : Loom R p)
variable {a b : Pole} {s t u : ℝ}

abbrev dir := realAxis w.x

abbrev pane (s) := Pane.band (Place.finite p) s (s+w.d)

lemma end_ge (s) : s ≤ s + w.d := le_add_of_nonneg_right w.h

lemma move (h : Allows p a s t) : (w.pane s).CanMove a (w.pane t) := by
  constructor
  · simp [pane]
  · intro y _
    have : a y.lab ≤ _ := h y.1 y.2
    simp [pane]
    linarith
  · intro y _
    have : a y.lab ≤ _ := h y.1 y.2
    simp [pane,w.end_ge]
    linarith

variable [R.World]

abbrev pocket (s) := (w.pane s).obj (R.sWire w.dir)

abbrev win (s) := (w.pocket s).raw

abbrev see (n : ℕ) (s) := (R.eye p n).obj (w.win s)

def run (s t : ℝ) :
    R.OSat w.dir a →+ (w.win s ⟶ w.win t) where
  toFun f := (f.onPane (w.pane s) (w.pane t)).raw
  map_zero' := by rw [Sat.onPane_zero, Proj.Hom.raw_zero]
  map_add' _ _ := by rw [Sat.onPane_add, Proj.Hom.raw_add]

variable (f : R.OSat w.dir a) (g : R.OSat w.dir b)

lemma run_apply :
    w.run s t f = (f.onPane (w.pane s) (w.pane t)).raw := rfl

lemma run_over {S : Set ℝ} (h : w.x ∈ S) :
    (w.run s t f).over (R.live S) :=
  fun i j => R.live_of_mem h ((f.onPane (w.pane s) (w.pane t)).raw_over i j)


lemma run_comp (h : Allows p a s t) (k : Allows p b t u) :
    w.run s u (f.comp g) = w.run s t f ≫ w.run t u g := by
  rw [run_apply, run_apply, run_apply, Sat.onPane_comp
    (R.binary_sWire _) (R.binary_sWire _) _ _ (w.move h) (w.move k),
    Proj.Hom.raw_comp]

lemma run_relax (h : a ≤ b) (k : Allows p b s t) :
    w.run s t (f.relax h) = w.run s t f := by
  rw [run_apply, run_apply, Sat.onPane_relax (R.binary_sWire _) _ _ (w.move k)]

abbrev pipe (s t) : w.win s ⟶ w.win t :=
  (Pane.crop (.finite p) (R.sWire w.dir) s (s+w.d) t (t+w.d)).raw

lemma pipe_over {S : Set ℝ} (h : w.x ∈ S) :
    (w.pipe s t).over (R.live S) :=
  fun i j => R.live_of_mem h (Proj.Hom.raw_over (Pane.crop _ _ _ _ _ _) i j)

lemma run_id (h : t ≤ s) :
    w.run s t (Sat.id _) = w.pipe s t := by
  rw [run_apply, Sat.onPane_id, pipe, Pane.crop_move _ (R.binary_sWire _) h]

lemma pipe_self (s) : w.pipe s s = 𝟙 _ := by
  rw [pipe, Pane.crop_id _ (R.binary_sWire _)]
  rfl


variable {I : Type} {B : Budget I} {ws : I → Loom R p}

def OK (B : Budget I) (ws : I → Loom R p) : Prop :=
  ScaledModerate B.v B.T (fun i => (ws i).d)

omit [R.World] in
lemma OK.width (h : OK B ws) (s : I → ℝ) :
    WidthOK B (fun i => ((ws i).pane (s i)).τ) := by
  apply WidthOK.band_iff.mpr
  exact ScaledModerate.congr h (fun i => by rw [add_sub_cancel_left,
    posPart_eq_self.mpr (ws i).h])

lemma OK.pipe (h : OK B ws) (s t : I → ℝ) :
    R.plot.Good B (fun i => ((ws i).pipe (s i) (t i)).matrix) :=
  (R.tidy_sWire B _).crop (h.width s) (h.width t)

lemma OK.run (h : OK B ws) {s t : I → ℝ} {a : I → Pole}
    {f : ∀ i, R.OSat (ws i).dir (a i)}
    (hf : TidySat R.plot B f) (g : ∀ i, Allows p (a i) (s i) (t i)) :
    R.plot.Good B (fun i => ((ws i).run (s i) (t i) (f i)).matrix) :=
  hf.onPane (R.tidy_sWire B _) (h.width s) (h.width t)
    (fun i => (ws i).move (g i))

end Loom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
