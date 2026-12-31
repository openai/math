module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo

/-!
# Light: off-place increments

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- Pole disjoint from the given place. -/
def Off (v : Place ℚ) (a : Pole K) : Prop := Pole.pin K (Pin.base v) ⊓ a = 0

variable {v : Place ℚ} {c c' : Bool → Pole K} {a b : Pole K} {h : ℝ}

lemma coin_nonneg (p : 0 ≤ h) : 0 ≤ coin K v h :=
  (Pole.pin_nonneg _).mpr (smul_nonneg p (Pin.base_nonneg _))

lemma coin_width : Pole.width (coin K v h) = h := by simp [coin]

lemma coin_nonneg_iff : 0 ≤ coin K v h ↔ 0 ≤ h :=
  ⟨fun p => by simpa only [coin_width] using Pole.width_nonneg p,coin_nonneg⟩

lemma pin_base_nonneg : 0 ≤ Pole.pin K (Pin.base v) :=
  (Pole.pin_nonneg _).mpr (Pin.base_nonneg v)

namespace Off

lemma nonneg (s : Off v a) : 0 ≤ a := Beam.posR s

lemma vanishes (s : Off v a) (x : PinPoint) (p : x.rational = v) : a.1 x = 0 := by
  have e := congrArg (fun z : Pole K => z.1 x) s
  simp [p] at e
  rcases le_total 1 (a.1 x) with t|t
  · rw [min_eq_left t] at e
    exact (one_ne_zero e).elim
  rwa [min_eq_right t] at e

lemma coin_of (n : 0 ≤ a) (s : ∀ x : PinPoint, x.rational = v → a.1 x = 0)
    (p : 0 ≤ h) : coin K v h ⊓ a = 0 := by
  refine Prod.ext ?_ (inf_eq_left.mpr n.2)
  change (h • Pin.base v) ⊓ a.1 = 0
  ext x
  by_cases t : x.rational = v
  · simp [t,s x t,p]
  · simp [t]
    exact n.1 x

lemma coin_inf (s : Off v a) (p : 0 ≤ h) : coin K v h ⊓ a = 0 :=
  coin_of s.nonneg s.vanishes p

lemma of (n : 0 ≤ a) (s : ∀ x : PinPoint, x.rational = v → a.1 x = 0) : Off v a := by
  simpa [coin,Off] using coin_of n s zero_le_one

lemma zero : Off v (0 : Pole K) := inf_eq_right.mpr pin_base_nonneg

lemma add (s : Off v a) (t : Off v b) : Off v (a + b) :=
  of (add_nonneg s.nonneg t.nonneg) (fun x p =>
    show a.1 x + b.1 x = 0 by rw [s.vanishes x p,t.vanishes x p,add_zero])

end Off

lemma Away.off (p : Away v c) (i) : Off v (c i) := p i
lemma Away.nonneg (p : Away v c) : 0 ≤ c := fun i => (p.off i).nonneg
lemma Away.zero : Away v (0 : Bool → Pole K) := fun _ => Off.zero
lemma Away.add (p : Away v c) (q : Away v c') : Away v (c+c') :=
  fun i => (p.off i).add (q.off i)

lemma Off.single (p : Off v a) (i : Bool) : Away v (Pi.single i a) := by
  intro j
  by_cases s : j = i
  · simpa [Off,s] using p
  · simpa [Off,s] using (Off.zero (v := v) (K := K))

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
