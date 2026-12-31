module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Film.Feature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Toggle

/-!
# Making section columns robust

Finish the robustness argument. Add to each column
a single polynomial tap (except fixed columns), low
amplitude; `good` and `replaces` by jet bounds.
`robust`: can thus perturb entries within the wide
matrix, so Toggle makes this well-conditioned. Choosing
noise level first to ensure requested precision in
the short jets.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open Literal Panel Filter BLine

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
open Study

lemma jet_add {P : Panel p} {x : Pt P} {f g : Pt P → Cp p} {b : Pin p}
    (hf : b.On x f) (hg : b.On x g) (c : Cp p) (n i : ℕ) :
    b.jet x c n (fun y => f y + g y) i = b.jet x c n f i + b.jet x c n g i := by
  unfold Pin.jet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold Pin.coef
  rw [diskCoeff_add hf hg, add_div, add_mul]

lemma control_add {P : Panel p} {f g : Pt P → Cp p} {G M E}
    (hf : Control G M E f) (hg : Control G M E g) :
    Control G M E (fun x => f x + g x) :=
  ⟨fun _ h => Ultra.add (hf.bound h) (hg.bound h),
   fun _ h k => E.add_mem (hf.over h k) (hg.over h k),
   fun a b c => Arena.add _ (hf.reg a b c) (hg.reg a b c)⟩

namespace Film

variable (F : Film U V)

/-- High-frequency taps of amplitude a^k. -/
structure Grain where
  a : Cp p
  nz : a ≠ 0
  sm : ‖a‖ ≤ 1
  blue : ∀ᶠ E in stages p, a ∈ E
  tap : ∀ k, F.Labels k → Option (F.Labels k)
  none_of (k j) : j ∈ F.fixed k → tap k j = none

namespace Grain

variable {F} (g : F.Grain)

@[expose] def noise : F.Columns := fun k j =>
  match g.tap k j with
  | none => fun _ => 0
  | some i => fun y => F.power (F.allRows k i) y * g.a ^ k

@[expose] def columns : F.Columns := fun k j y => F.echoes k j y + g.noise k j y

lemma noise_ok :
    ∀ᶠ E in stages p, ∀ k i, Control F.deck (‖g.a‖^k) E (g.noise k i) := by
  filter_upwards [fields F.c, g.blue] with E e a k i
  unfold noise
  split
  · exact Control.const E.zero_mem (by rw [norm_zero]; positivity)
  next j _ =>
    simpa using (F.power_control e.2.1 (F.allRows k j)).mul
      (Control.const (E.pow_mem a k) (norm_pow ..).le)

lemma good : F.Good g.columns := by
  filter_upwards [F.echoes_good, g.noise_ok] with E e n k i
  exact control_add (e k i) ((n k i).mono (by rfl)
    ((pow_le_one₀ (norm_nonneg _) g.sm).trans (F.cap_one _)))

lemma read {x} (hx : x ∈ F.deck) (k) (j) (n i : ℕ) :
    F.c.pin.jet x (star F.c).z n (g.columns k j) i =
      F.c.pin.jet x (star F.c).z n (F.echoes k j) i +
      F.c.pin.jet x (star F.c).z n (g.noise k j) i := by
  obtain ⟨_, h⟩ := F.echoes_good.exists
  obtain ⟨_, h'⟩ := g.noise_ok.exists
  exact jet_add ((h k j).small F.guard hx).reg ((h' k j).small F.guard hx).reg ..

lemma quiet (k j) (n : g.tap k j = none) : g.columns k j = F.echoes k j := by
  funext y
  simp [columns, noise, n]

lemma wide (k j) :
    (F.wide g.columns k).col j =
      (F.wide F.echoes k).col j + Toggle.tap (g.a ^ k) (g.tap k j) := by
  funext i
  change F.Labels k at i j
  change F.c.pin.jet _ _ _ _ _ = _ + _
  cases e : g.tap k j with
  | none => rw [g.quiet k j e, Toggle.tap, Pi.zero_apply, add_zero]; rfl
  | some j' =>
    rw [g.read F.star_in]
    congr 1
    obtain ⟨_, _, h⟩ := (fields F.c).exists
    have p := (F.power_control h.1 (F.allRows k j')).small F.guard F.star_in
    rw [noise, e]
    change F.c.pin.jet _ _ _ (fun y => _ * _) _ = _
    rw [Pin.jet_mul_const p.reg]
    unfold power
    rw [filler _ _ _ _ _ (F.allRows k j').isLt]
    simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, Toggle.tap, Pi.single_apply]
    split <;> simp

lemma replaces (b : ℝ)
    (low : ∀ᶠ k in atTop, ‖g.a‖^k * F.c.pin.R ^ F.short k ≤ Real.exp (b*k)) :
    Replaces F.c.pin (star F.c) F.v F.c.points b (F.scene g.columns) := by
  obtain ⟨d, s⟩ := F.safe_scene g.good
  refine ⟨block_pos _ _, fun x hx => (s x hx).blue, ⟨d, fun x hx => (s x hx).bound⟩,
    .id _, seg_id_blue, ⟨0, .id⟩, fun x hx => ?_⟩
  have xdeck : x ∈ F.deck := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact F.inside hz.1
  have e : (Ink.id _).seq (F.scene g.columns x) = F.scene g.columns x :=
    funext fun _ => Matrix.mul_one _
  rw [e]
  constructor
  · rw [← F.scene_echoes x]
    intro r hr
    obtain ⟨_, n⟩ := g.noise_ok.exists
    filter_upwards [low] with k low i j
    change ‖F.c.pin.jet _ _ _ _ _ - F.c.pin.jet _ _ _ _ _‖ ≤ _
    rw [g.read xdeck, add_sub_cancel_left]
    exact le_trans (((n k j).small F.guard xdeck).jet (star F.c).norm_z ..)
      (low.trans (by gcongr))
  · intro k i j
    calc
      _ = F.scene F.echoes x k i (0, j) := by
        change F.c.pin.jet _ _ _ _ _ = _
        rw [g.quiet k _ (g.none_of k _ rfl)]
        rfl
      _ = _ := by rw [F.scene_echoes]; exact readings_fills _ _ _ _ k i j

end Grain

/-- Choose a grain making the long center readout invertible, even at
precision below b in the short-jet effects. -/
theorem robust (b : ℝ) :
    ∃ (g : F.Grain) (t : ℝ), F.Good g.columns ∧ Tune (F.wide g.columns) t ∧
      Replaces F.c.pin (star F.c) F.v F.c.points b (F.scene g.columns) := by
  obtain ⟨r, r0, cost⟩ := F.costs
  have sm : ‖F.c.pin.a‖ < 1 := F.c.small.trans_le F.c.unit
  obtain ⟨m, tiny⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (b-r)) sm
  let a := F.c.pin.a ^ m
  have nz : a ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp F.c.pin.pos)
  have a1 : ‖a‖ ≤ 1 := by
    rw [show a = _ ^ m from rfl, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) sm.le
  have step (k) := Toggle.excellent (F.wide F.echoes k) (a^k) (F.fixed k)
    (F.wide_fixed k) (pow_ne_zero _ nz)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a1)
  choose B allowed success using step
  unfold Toggle.AllowedAll Toggle.Allowed at allowed
  choose tap quiet eq using allowed
  let g : F.Grain := {
    a := a
    nz := nz
    sm := a1
    blue := (fields F.c).mono fun E e => E.pow_mem e.1.scale m
    tap := tap
    none_of := quiet
  }
  obtain ⟨d, s⟩ := F.safe_wide g.good
  have e (k) : B k = F.wide g.columns k := Matrix.ext fun i j =>
    congrFun ((eq k j).trans (g.wide k j).symm) i
  obtain ⟨t, tune⟩ := Toggle.tuned _ s.blue s.bound a nz fun k => e k ▸ success k
  refine ⟨g, t, g.good, tune, g.replaces b ?_⟩
  filter_upwards [cost] with k cost
  calc
    _ ≤ Real.exp (b-r)^k * Real.exp (r*k) := by
      apply mul_le_mul _ _ (pow_nonneg F.c.pin.R_pos.le _) (by positivity)
      · refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
        exact (norm_pow _ _).le.trans tiny.le
      · refine le_trans ?_ (cost _ (F.short_le_long k))
        exact le_mul_of_one_le_left (pow_nonneg F.c.pin.R_pos.le _) (F.cap_one _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end Film

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
