module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Means
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldConvex

/-!
# Synchronize off-center profiles at raw worlds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Assembly World

variable [Engine] {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite L] [Finite X]
variable {D : Stage p N (.fixed L)} {u : World D}
variable {a : Apt N} {t : ℝ} {x : L → X} {r : Reading p X}

-- As in Mask.Roof
lemma collapsed (hn : ¬ D.rawData.Proper u) (y : D.model.A u t) : y = 0 := by
  simp only [Data.Proper,not_forall,not_not] at hn
  obtain ⟨s,hs⟩ := hn
  have hz : (1 : D.model.A u t) = 0 := by
    refine Means.one.null_iff.mp fun b => ⟨live_one,?_⟩
    have h : u.Read (0,s) 1 (2*b) := (hs _).2
    convert h.vertical_interp (t := 2*t-s) read_one (r := 1/2) ⟨by norm_num,by norm_num⟩ using 2 <;> ring
  rw [← mul_one y,hz,mul_zero]

open scoped Classical in
def direct (u : World D) (a : Apt N) (t : ℝ) (x : L → X) (r : Reading p X) :=
  if h : D.rawData.Proper u then (D.model.spectrum h).profile a t x r else ⊤

variable [Nonempty L] [VerticalSystem] [VerticalSystem.Law] [VenueAPI]
variable (hx : Bits u.Holds (0,t) x)

def scene (u : World D) := (backdrop D).spectrum (aperture u).state

include hx

omit [Nontrivial N] [Nonempty L] [VerticalSystem] [VerticalSystem.Law] [VenueAPI] in
lemma lifted : (backdrop D).Held (aperture u).state (0,t) x :=
  (held_iff ..).mpr hx

lemma grade_sync (P : UpgradeProgram p X) (r b) :
    Grade (P.output (scene u) a t x r) b ↔ Grade (u.value P a t x r) b := by
  let z n := (VerticalSystem.upgrade (D.c n) P a t r b).pull x
  constructor
  · intro h
    have g : u.Allows z := (allows_iff ..).mpr ((VerticalSystem.free_upgrade_iff D.thick).mpr
      ⟨(backdrop D).held_iff.mp (lifted hx),h⟩)
    exact (allows_upgrade.mp g).2
  · intro h
    have g : u.Allows z := allows_upgrade.mpr ⟨hx,h⟩
    exact VerticalSystem.detect_upgrade D.thick ((allows_iff ..).mp g)

open Page Reading

variable [DigitLaws] [ProfileAPI]

lemma cell_sync (a : Apt N) (c : Chart) (b k) (y : X → AinfC p) :
    (∀ q ∈ c.cell, ENNReal.ofReal b ≤ (scene u).profile a t x (digit k y) q) ↔
    (∀ q ∈ c.cell, ENNReal.ofReal b ≤ direct u a t x (digit k y) q) := by
  obtain ⟨h,hr⟩ := (ready p k b).exists
  obtain ⟨z,hcl⟩ := exists_close h k y
  rw [decode _ _ _ (lifted hx) hcl le_rfl hr]
  simp_rw [grade_sync hx]
  unfold direct
  split_ifs with hn
  · rw [decode _ _ _ hx hcl le_rfl hr]
    rfl
  · exact ⟨fun _ _ _ => le_top,fun _ i _ => by
      rw [collapsed hn (u.value _ a t x _)]
      exact grade_zero⟩


open scoped ENNReal

omit hx [Engine] [VerticalSystem] [VerticalSystem.Law] [VenueAPI] [DigitLaws] [ProfileAPI] in
private lemma recover_le {f g : Plane → ℝ≥0∞} (hf : LowerSemicontinuous f)
    (le : ∀ (c : Chart) b, (∀ q ∈ c.cell, ENNReal.ofReal b ≤ f q) →
      ∀ q ∈ c.cell, ENNReal.ofReal b ≤ g q)
    {q} (hq : q ≠ 0) : f q ≤ g q := by
  refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
  obtain ⟨b,-,hz,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  obtain ⟨c,hc,e⟩ := exists_chart hq (hf q _ hb)
  exact hz.le.trans (le c b (fun _ h => (e h).le) q hc)

lemma digit_sync (a : Apt N) (k) (y : X → AinfC p) {q} (hq : q ≠ 0) :
    (scene u).profile a t x (digit k y) q = direct u a t x (digit k y) q := by
  apply le_antisymm
  · exact recover_le ((scene u).profile_lsc _ _ _ (valid_digit k y))
      (fun c b => (cell_sync hx a c b k y).mp) hq
  · refine recover_le ?_ (fun c b => (cell_sync hx a c b k y).mpr) hq
    unfold direct
    split_ifs with h
    · exact (D.model.spectrum h).profile_lsc _ _ _ (valid_digit k y)
    · exact lowerSemicontinuous_const


theorem sync (a : Apt N) (hr : r.Valid) {q} (hq : q ≠ 0) :
    (scene u).profile a t x r q = direct u a t x r q := by
  suffices h : ∀ b, ENNReal.ofReal b ≤ (scene u).profile a t x r q ↔
      ENNReal.ofReal b ≤ direct u a t x r q by
    by_contra! hn
    rcases hn.lt_or_gt with hl|hl
    · obtain ⟨b,-,h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hl
      exact h1.not_ge ((h b).mpr h2.le)
    · obtain ⟨b,-,h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hl
      exact h1.not_ge ((h b).mp h2.le)
  intro b
  obtain ⟨_,_,k,y,he⟩ := hr.model' b
  have e {holds : Book N → Set L → Prop} (S : Spectrum p holds) :
      ENNReal.ofReal b ≤ S.profile a t x r q ↔
      ∀ i, ENNReal.ofReal b ≤ S.profile a t x (digit (k i) (y i)) q :=
    Capacity.depth_model (e := fun _ => b) _ hr (fun i => valid_digit (k i) (y i)) (he _ le_rfl)
  rw [e]
  simp_rw [digit_sync hx _ _ _ hq]
  unfold direct
  split_ifs
  · exact (e _).symm
  · simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
