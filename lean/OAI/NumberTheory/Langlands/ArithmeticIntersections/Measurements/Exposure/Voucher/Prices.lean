module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Owning records and tests

Criteria for records (W:copy), and for purchases implementing W tests,
assuming a voucher allowance as for polynomial grades.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open scoped ENNReal
open Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N X L : Type} [Finite X]
variable {D : Data p N L} [Law D] {u : D.W} {M : Model D} [M.Good] {x : L → X}
variable [Nontrivial N] [VerticalSystem]

namespace Voucher
open Reading Page
open scoped RealInnerProductSpace

variable {ok : ShopItem p N X → Prop} (w : Voucher M u x ok)

/-- `measurements:W:copy` criteria. -/
structure Copied (M : Model D) [M.Good] (u : D.W)
    (x : L → X) (a : Apt N) (t : ℝ) (v : Plane) : Prop where
  digit : Bits (D.Holds u) (a.atTime t v) x ↔
    ∀ hu : D.Proper u, ∀ i : X, ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤
      (M.spectrum hu).profile a t x (Reading.digit 1 (({i} : Set X).indicator 1)) q
  physical : Bits (D.Holds u) (a.atTime t v) x ↔
    ∀ hu : D.Proper u, ∀ i : X, ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤
      (M.spectrum hu).profile a t x (Reading.physical (({i} : Set X).indicator 1)) q
  profile : Bits (D.Holds u) (a.atTime t v) x → ∀ hu : D.Proper u, ∀ r : Reading p X, r.Valid →
    ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ (M.spectrum hu).profile a t x r q

variable [DigitLaws]
include w

-- As `copying_of_profile` in Landmarks.
theorem copied [ProfileAPI] {t} (hx : Bits (D.Holds u) (0,t) x) (a : Apt N) (v : Plane) :
    Copied M u x a t v := by
  classical
  by_cases h : ¬ D.Proper u
  · have h' : Bits (D.Holds u) (a.atTime t v) x := fun V =>
      Model.SpectrumLaw.copy (M := M) (hx V) fun _ _ _ =>
        (grade_proper ..).mpr fun hu => (h hu).elim
    exact ⟨by simp [h,h'], by simp [h,h'], fun _ hu => (h hu).elim⟩
  have hu := of_not_not h
  let S := M.spectrum hu
  refine ⟨⟨fun h _ _ => S.profile_site hx h (valid_digit ..), ?_⟩,
    ⟨fun h _ _ => S.profile_site hx h (valid_physical ..), ?_⟩,
    fun h _ _ => S.profile_site hx h⟩
  · intro h
    refine w.letters fun i => (S.digit_copy a v (hx _)).mpr fun q => ?_
    rw [← S.evalDigit_indicator hx, ← S.profile_digit]
    exact h hu i q
  · intro h
    let := Fintype.ofFinite X
    refine w.letters fun i => S.copy (hx _) fun c r hr => ?_
    let y : X → unitBall (Cp p) := ({i} : Set X).indicator 1
    have e : S.signal t x (fun j => y j) = S.bit t (x ⁻¹' {i}) := by
      rw [Spectrum.signal_def, finsum_eq_sum_of_fintype, Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj; simp [y,hj]
      simp
    rw [← e, S.physical_cell hx]
    intro q hq
    exact (ENNReal.ofReal_le_ofReal (hr q hq)).trans (h hu i q)

variable [VerticalSystem.Law] (a : Apt N) (t : ℝ)

section
variable [ProfileAPI]

private theorem ok_digit (d : Patch) (k) (y : X → AinfC p) :
    ok (fun c => c.test a t (digit k y) d.depth) ↔
      Bits (D.Holds u) (0,t) x ∧ ∀ hu : D.Proper u,
        (M.spectrum hu).Accepts a t x (digit k y) d.depth := by
  obtain ⟨h,hr⟩ := (ready p k d.b).exists
  obtain ⟨z,hz⟩ := exists_close h k y
  simp_rw [test_eq_stage _ _ _ _ hr hz,stage]
  rw [w.sup,w.rec_id,w.all]
  refine and_congr_right fun hx => ?_
  simp only [w.upgrade,hx,true_and, d.accepts, decode _ _ _ hx hz le_rfl hr]
  rw [forall_comm]
  simp [Fin.forall_iff]

theorem patch {r : Reading p X} (hr : r.Valid) (d : Patch) :
    ok (fun c => c.test a t r d.depth) ↔
      Bits (D.Holds u) (0,t) x ∧ ∀ hu : D.Proper u,
        (M.spectrum hu).Accepts a t x r d.depth := by
  obtain ⟨_,_,k,y,he⟩ := hr.model' d.b
  simp_rw [test_model _ _ _ _ hr k y (he _ le_rfl)]
  rw [w.sup,w.rec_id,w.all]
  have e (C : Capacity p (X → AinfC p)) :=
    C.depth_model (e := fun _ => d.b) hr (fun i => valid_digit (k i) (y i)) (he _ le_rfl)
  simp_rw [w.ok_digit,d.accepts,Spectrum.profile,e]
  exact and_congr_right fun hx =>
    ⟨fun g hu => ⟨hx,fun q hq i => ((g i).2 hu).2 q hq⟩,
      fun g i => ⟨hx, fun hu => ⟨hx, fun q hq => (g hu).2 q hq i⟩⟩⟩
end

variable [TestAPI]
variable {I J : Type} {R : Request p N X I J}

theorem agrees (h : R.Valid) (g : ok R.exactObs) :
    (∀ j, Bits (D.Holds u) (R.a.atTime R.t (R.v j)) x) ∧
      ∀ hu : D.Proper u, R.Agrees (M.spectrum hu) x := by
  have records (j) := (w.rec_id _).mp (w.mono g fun c =>
    le_sup_of_le_left (le_iSup (fun j => c.D.record (R.a.atTime R.t (R.v j)) id) j))
  refine ⟨records, fun hu => (Request.agrees_iff h).mpr ⟨records,fun z => ?_⟩⟩
  refine ((w.patch _ _ (h.read _) z.val.2).mp (w.mono g fun c => ?_)).2 hu
  rw [Request.exact_eq _ h]
  exact le_sup_of_le_right (le_iSup (R.clip c) z)

variable [Finite J]

/-- Voucher criterion for a request. -/
theorem request (h : R.Managed) :
    ok R.exactObs ↔ (∀ j, Bits (D.Holds u) (R.a.atTime R.t (R.v j)) x) ∧
      ∀ hu : D.Proper u, R.Agrees (M.spectrum hu) x := by
  refine ⟨w.agrees h.toValid, fun g => w.approx fun ε he => ?_⟩
  have rec0 : Bits (D.Holds u) (0,R.t) x := by
    obtain ⟨j,hj⟩ := h.zero
    simpa [hj,Apt.atTime] using g.1 j
  obtain ⟨T,hT⟩ := h.approx ε he
  refine ⟨_,?_,hT⟩
  have e (c) : T.sup (R.clip c) = ⨆ z : T, R.clip c z := by
    simp [Finset.sup_eq_iSup, iSup_subtype]
  simp_rw [Request.rough, Request.recs, e]
  rw [w.sup,w.all,w.all]
  exact ⟨fun j => (w.rec_id _).mpr (g.1 j),
    fun z => (w.patch _ _ (h.read _) z.val.val.2).mpr
      ⟨rec0, fun hu => ((Request.agrees_iff h.toValid).mp (g.2 hu)).2 z.val⟩⟩

end Voucher
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
