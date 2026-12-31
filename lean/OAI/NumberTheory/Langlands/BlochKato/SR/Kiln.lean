module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Peg
public import OAI.NumberTheory.Langlands.BlochKato.SR.Shine
import OAI.NumberTheory.Langlands.BlochKato.SR.Peel

/-!
# Solar observations throughout a marker forest

Signed bulbs and thermometer readings at one lantern.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {I F : Type} {U : UFrame I}

structure Kiln (T : Screen B S) (U : UFrame I)
    (G : Grove (Blocks n T.top)) extends Lantern T U where
  forest : Forest toRig G

namespace Kiln
variable {G : Grove (Blocks n T.top)} (p : Kiln T U G)

abbrev score (t : Probes (p.reg a)) : G.X a → ℝ :=
  p.w.J (p.forest.frame a) t

abbrev sun (a : T.R) := p.w.sun (p.forest.frame a)

abbrev Trace (F : Type) := ∀ i, T.Trace (p.i i) F

variable (e : F ↪ a.ι) (d : p.Trace F)

abbrev socket : Ports (p.reg a) F p.Letter :=
  fun i => T.socket _ e (d i)

abbrev bulb (s : ℝ) : Probes (p.reg a) := fun i => T.bulb _ e (d i) s

abbrev fire (s : ℝ) : Probes (p.reg a) := fun i => T.fire _ e (d i) s

abbrev ice (s : ℝ) : Probes (p.reg a) := fun _ => T.ice _ e s

structure Valid : Prop extends p.toLantern.Valid where
  timber : p.forest.Valid

structure Lit : Prop extends p.toLantern.Illuminated where
  timber : p.forest.Valid

lemma Lit.valid {p : Kiln T U G} (h : p.Lit) : p.Valid :=
  ⟨h.toValid, h.timber⟩

def InTune (t u : Probes (p.reg a)) (c : ℝ) :=
  ∀ i, Cal.Beam (p.X i) (t i) (u i) c

def Dose (t : Probes (p.reg a)) (c : ℝ) :=
  p.InTune t t c

lemma bulb_pos {s} (hs : 0 ≤ s) : p.bulb e d s = p.fire e d s :=
  funext fun _ => T.bulb_pos _ _ _ hs

lemma bulb_neg {s} (hs : 0 ≤ s) : p.bulb e d (-s) = p.ice e s :=
  funext fun _ => T.bulb_neg _ _ _ hs

lemma fire_nonneg {s} (hs : 0 ≤ s) : 0 ≤ p.fire e d s := by
  intro i x y
  unfold fire Screen.fire Tone.single
  split <;> simp [hs]

variable {p e d}
variable {t u : Probes (p.reg a)} {c g k : ℝ}

lemma Dose.le (h : p.Dose t c) (i) :
    dist ((t i).state (p.X i)) 0 ≤ √c :=
  Real.le_sqrt_of_sq_le (h i).self.le

lemma Dose.calm (h : p.Dose t c) : Calm U p.X t :=
  ⟨_,Eventually.of_forall h.le⟩

lemma InTune.eq (h : p.InTune t u k) (ht : p.Dose t c) (hu : p.Dose u g) (i) :
    dist ((t i).state (p.X i)) ((u i).state (p.X i))^2 = c+g-2*k := by
  rw [(h i).eq,(ht i).self,(hu i).self]

namespace Valid
variable (h : p.Valid)
include h

lemma law (a : T.R) : (p.sun a).Law :=
  h.watch.law (h.timber.metric _)

lemma lip (ht : p.Dose t c) (x y) :
    |p.score t x - p.score t y| ≤ dist x y * √c :=
  h.watch.lip (h.timber.metric _) (Eventually.of_forall ht.le) y x

lemma reading (ht : p.Dose t c) : (p.sun a).Reading c (p.score t) :=
  h.watch.reading (h.timber.metric _) (Eventually.of_forall fun i => (ht i).self.le)

lemma mixed (ht : p.Dose t c) (hu : p.Dose u g) (b : p.InTune t u k) (x y) :
    |p.score t x - p.score t y - (p.score u x - p.score u y)| ≤ dist x y * √(c+g-2*k) :=
  h.watch.mixed (h.timber.metric _) ht.calm hu.calm (Eventually.of_forall
    fun i => Real.le_sqrt_of_sq_le (b.eq ht hu i).le) y x

lemma ins {b z : T.R} (j : Join a b z) (ht : p.Dose t c) (hn : 0 ≤ t)
    {v : Probes (p.reg z)} (hv : p.Dose v g)
    (k : ∀ i, v i = Tone.pull (A := p.reg z i) (B := p.reg a i) (fun x => (x.1, x.2 ∘ j.left)) (t i))
    (x y P Q) :
    p.score v (G.ins j x P) - p.score v (G.ins j y Q) =
      p.score t x - p.score t y := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.watch.reads_close (h.timber.metric _) hv.calm
      (h.timber.ins j y Q) (h.timber.ins j x P))
    (h.watch.reads (h.timber.metric _) ht.calm y x) ?_
  refine Eventually.of_forall fun i => ?_
  simp only [Watch.K]
  rw [k,(T.peelIns ..).J (h.watch.ok i) (ht i).left (hn i),
    (T.peelIns ..).J (h.watch.ok i) (ht i).left (hn i)]

section
variable [Fintype F]

lemma bulb (e : F ↪ a.ι) (d : p.Trace F) (s t : ℝ) :
    p.InTune (p.bulb e d s) (p.bulb e d t) (s*t*grain n F) :=
  fun _ => h.toGood.run.bulb ..

lemma bulbDose (e : F ↪ a.ι) (d : p.Trace F) (s : ℝ) :
    p.Dose (p.bulb e d s) (s^2 * grain n F) := by
  rw [sq]; exact h.bulb _ _ _ _

lemma fire (e : F ↪ a.ι) (d : p.Trace F) {s} (hs : 0 ≤ s) :
    p.Dose (p.fire e d s) (s^2 * grain n F) := by
  rw [←p.bulb_pos e d hs]; exact h.bulbDose _ _ _

lemma ice (e : F ↪ a.ι) {s} (hs : 0 ≤ s) :
    p.Dose (p.ice e s) (s^2 * grain n F) := by
  rw [←p.bulb_neg e 0 hs,← neg_sq s]; exact h.bulbDose _ _ _

lemma fire_ins {b z : T.R} (j : Join a b z) (e : F ↪ a.ι) (d : p.Trace F)
    {s} (hs : 0 ≤ s) (x y P Q) :
    let v := p.fire (e.trans j.left) d s
    let t := p.fire e d s
    p.score v (G.ins j x P) - p.score v (G.ins j y Q) =
      p.score t x - p.score t y :=
  h.ins j (h.fire e d hs) (p.fire_nonneg e d hs) (h.fire _ _ hs) (fun _ => rfl) ..

end

lemma fire_unit (e : Entries n ↪ a.ι) (d : p.Trace _) {s} (hs : 0 ≤ s) :
    p.Dose (p.fire e d s) (s^2) := by
  simpa only [T.entries_grain,mul_one] using (h.fire e d hs)

lemma fire_lip (e : Entries n ↪ a.ι) (d : p.Trace _) {s} (hs : 0 ≤ s) (x y) :
    p.score (p.fire e d s) x - p.score (p.fire e d s) y ≤ s * dist x y := by
  have b := h.lip (h.fire_unit e d hs) x y
  rw [Real.sqrt_sq hs,mul_comm] at b; exact le_trans (le_abs_self _) b

lemma fire_temp (e : Entries n ↪ a.ι) (d : p.Trace _) {s t}
    (hs : 0 ≤ s) (ht : s ≤ t) (x y) :
    let f := fun u => p.score (p.fire e d u)
    f t x - f t y - (f s x - f s y) ≤ (t-s) * dist x y := by
  have b := h.bulb e d t s
  rw [p.bulb_pos _ _ hs,p.bulb_pos _ _ (hs.trans ht),T.entries_grain,mul_one] at b
  have v := h.mixed (h.fire_unit e d (hs.trans ht)) (h.fire_unit e d hs) b x y
  rw [show t^2+s^2-2*(t*s)=(t-s)^2 by ring,Real.sqrt_sq (by linarith),mul_comm] at v
  exact le_trans (le_abs_self _) v

end Valid
end Kiln
end OAI.NumberTheory.Langlands.BlochKato.SR
