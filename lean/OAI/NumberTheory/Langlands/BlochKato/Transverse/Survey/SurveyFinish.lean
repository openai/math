module

public import OAI.NumberTheory.Langlands.BlochKato.Surveyed
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine.DetectAPI
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey.Engine
import OAI.NumberTheory.Langlands.BlochKato.InvariantMean

/-!
# Global survey

Use a common mean on widths in all workspaces. Charges coexist:
each phase-local gap charges the nilpotent part for a shift at that
prime; at every different prime it is fully surviving. This permits
summing, by induction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey

open Probability.Langlands

open Section Fam _root_.MeasureTheory
open Filter hiding map_sup map_inf
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes}


open InvariantMean Topology

/-! ### Total gaps from an invariant mean -/

variable (A : Average Width)

def Honors : Prop :=
  ∀ f a, (∀ v, Tendsto (fun t => f (path v t)) atTop (𝓝 a)) → A.val f = a

section
variable {D} (F : Fam D)

def overall : Sensor (slides F) where
  gap := {
    run x y := A.val (fun w => F.ell w x y)
    zero h := by simp only [(F.ell _).zero h, A.const]
    add h k := by rw [← A.add]; exact congrArg A.val (funext fun w => (F.ell w).add h k)
    sup x y := congrArg A.val (funext fun w => (F.ell w).sup x y)
    inf x y := congrArg A.val (funext fun w => (F.ell w).inf x y)
  }
  cut d x y := by
    change A.val (fun w => F.ell w (F.cut d x) (F.cut d y)) = A.val (fun w => F.ell w x y)
    simp only [F.ell_cut, sub_eq_add_neg]
    exact A.shift _ (fun w => F.ell w x y)

lemma total_overall (h : Honors A) : Total (overall A F).gap where
  cut := (overall A F).cut
  aut σ x y := congrArg A.val (funext fun w => σ.ell w x y)
  limit k := h _ _ k

end

variable (c : Corner F p)

lemma along : (overall A F).Along c.inc.hom (overall A c.world) :=
  fun x y => congrArg A.val (funext fun w => c.inc.ell w x y)

lemma along_dead : ((overall A F).dead (key F p)).Along c.inc.hom
    ((overall A c.world).dead (key c.world p)) := by
  refine (along A c).dead (fun n x => ?_)
  change c.world.cut _ _ = c.inc.hom (F.cut (n • B.pole false p 1) x)
  rw [c.inc.cut, map_nsmul, B.pushP_pole]
  rfl

/-! ### Restrict to base -/

def back (j : Gap c.world) : Gap F where
  run x y := j (c.inc.hom x) (c.inc.hom y)
  zero h := j.zero (c.inc.le_iff.mpr h)
  add h k := j.add (c.inc.le_iff.mpr h) (c.inc.le_iff.mpr k)
  sup _ _ := by rw [map_sup, j.sup]
  inf _ _ := by rw [map_inf, j.inf]

lemma scan_back (h : Honors A) {j} (s : Scan (p := p) (overall A c.world).gap j) :
    Scan (overall A F).gap (fun z => back c (j z)) where
  total := total_overall A F h
  cut z d x y := by
    change j z (c.inc.hom _) (c.inc.hom _) = _
    rw [c.inc.cut, c.inc.cut, s.cut]
    rfl
  meas x y := s.meas _ _
  cost x y := (s.cost ..).trans_eq (along A c x y)
  off i a ha := by
    filter_upwards [s.off i ((B.pushSide p).nonneg ha)] with z hz he x
    change j z _ (c.inc.hom _) = _
    rw [c.inc.cut, B.pushP_ax]
    exact hz (by simpa) _

/-- Readings at a prime. -/
structure Shot (J : Sensor (slides F)) (j : PhasePair G p → Gap F) : Prop where
  scan : Scan J.gap j
  bill (x y) : ∫⁻ z, j z x y ∂(legMeasure G p) ≤ (J.dead (key F p)).gap x y
  corner : ∃ J' j', Scan J' j' ∧ ∀ z x y, j' z (c.inc.hom x) (c.inc.hom y) = j z x y
  aut (z) {σ τ} (h : c.Over σ τ) (x y) : j z (σ x) (σ y) = j z x y
  rect {M : F.Model} (hM : M.FiniteChi) {x y} (h : F.Cell x y)
      (z) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    j z (M.sect x y) (F.rect p a b (M.sect x y)) =
      ENNReal.ofReal ((rk y - rk x) * a * b)

lemma exists_shot [SecondCountableTopology G] [PointLift.API.{0}] [Machine.API]
    [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
    (h : Honors A) : ∃ j, Shot c (overall A F) j := by
  have hw := total_overall A c.world h
  obtain ⟨j,s,b,u,r⟩ := corner_gaps _ c.split hw
  refine ⟨_,scan_back A c h s,
    fun x y => (b ..).trans_eq (along_dead A c x y),
    ⟨_,_,s,fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro z σ τ e x y
    change j z (c.inc.hom _) (c.inc.hom _) = _
    rw [e, e, u]
    rfl
  · intro M hM x y e z a b ha hb
    change j z (c.inc.hom _) (c.inc.hom _) = _
    rw [Fam.rect, map_sup, c.monoCut, c.monoCut]
    exact r (section_pane c hw hM e) z ha hb

/-! ### Coexistence -/

lemma charge_shift {J : Gap F} {j} (s : Scan (p := p) J j) {q} (hne : p ≠ q)
    (n : ℕ) (x y) :
    ∫⁻ z, j z x y ∂(legMeasure G p) ≤
      ∫⁻ z, j z (F.cut (n • (key F q).val) x) y ∂(legMeasure G p) := by
  apply lintegral_mono_ae
  have hu := (B.prime q).nonneg (Mask.const.nonneg (Nat.cast_nonneg n))
  filter_upwards [s.off false hu] with z hz
  apply (j z).mono_left_zero
  change j z _ (F.cut (n • B.pole false q 1) _) = _
  rw [← map_nsmul, nsmul_eq_mul, mul_one]
  exact hz (by simp [hne]) x

lemma collect (c : Corners F) {J} (Jok : Total J.gap)
    (j : (p : Nat.Primes) → PhasePair G p → Gap F)
    (h : ∀ p, Shot (c.atPrime p) J (j p)) :
    Survey c c.Lifts J.gap j where
  total := Jok
  scan hp := (h ⟨_,hp⟩).scan
  aut := by
    intro p hp z σ hs
    obtain ⟨_,he⟩ := hs ⟨_,hp⟩
    exact (h ⟨_,hp⟩).aut z he
  corner p := (h p).corner
  rect hM _ _ e _ hp := (h ⟨_,hp⟩).rect hM e
  cost x y := by
    classical
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    induction t using Finset.induction_on generalizing x with
    | empty => simp
    | @insert q t hq ih =>
      rw [Finset.sum_insert hq, ← J.live_add_dead (key F q), add_comm]
      refine add_le_add ?_ ((h q).bill x y)
      rw [Sensor.live_gap]
      refine le_iInf fun n => le_trans (Finset.sum_le_sum fun p hp => ?_) (ih _)
      exact charge_shift (h p).scan (fun e => hq ((show p = q from Subtype.ext e) ▸ hp)) n x y

public theorem exists_survey [SecondCountableTopology G] [PointLift.API.{0}] [Machine.API]
    [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
    (c : Corners F) : ∃ J j, Survey c c.Lifts J j := by
  classical
  obtain ⟨A,h⟩ := exists_average atTop (fun t : ℝ => (fun _ => t : Width))
  have ha : Honors A := h
  choose j hj using fun p => exists_shot A (c.atPrime p) ha
  let all (p : Nat.Primes) : PhasePair G p → Gap F :=
    if hp : p ∈ B.good then j ⟨p,hp⟩ else fun _ => (overall A F).gap
  refine ⟨_,_,collect c (total_overall A F ha) all (fun p => ?_)⟩
  simpa only [all, dite_eq_left p.prop] using hj p

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey
