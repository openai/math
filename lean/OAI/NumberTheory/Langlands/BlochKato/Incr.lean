module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Reduction
public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Billing
public import OAI.NumberTheory.Langlands.BlochKato.Surveyed
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Part
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Move

/-!
# Pull increments for calibrated gauges

For boxed models the pull is legitimate (only finitely many leg
contributions). Pull of a change specializes to the corresponding
splice change; single-slot formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Transverse Section Fam Model _root_.MeasureTheory _root_.Filter Gauge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes} {M N : F.Model} {d : B.D} {x : F.Generic}

lemma Transverse.eye_quasi (i) :
    Measure.QuasiMeasurePreserving (eye i) (legMeasure G p) (phaseMeasure G p) := by
  cases i
  · exact Measure.quasiMeasurePreserving_fst
  · exact Measure.quasiMeasurePreserving_snd

namespace Radar

def incr (R : Radar F) (z : PhasePair G p) (s : ℝ) (x : F.Generic) (M N : F.Model) :=
  R.pull p s z x N - R.pull p s z x M

lemma incr_trans (R : Radar F) (z : PhasePair G p) (s x M P N) :
    R.incr z s x M P + R.incr z s x P N = R.incr z s x M N := by
  unfold incr; abel

namespace Calibrated

local notation "ν" => legMeasure G p
local notation "κ" => TimeGroup.kappa G
local notation "leg" => phaseLeg (p := p) (B.phi p)

variable {c : Corners F} {R : Radar F} (k : R.Calibrated c)

include k

lemma portion (h : Step d M N) : Part (B.age d) (delta R.rel M N) where
  meas := (k.relFit.delta_int ..).aemeasurable
  bounds := (k.relFit.delta_le h.bound).mono fun _ hz => ⟨k.relFit.delta_nn h.le _,hz⟩

lemma part {f} (h : Step (B.rel f) M N) : Part f (delta R.rel M N) := by
  simpa using k.portion h

lemma axis_zero (hp : p ∈ B.good) (i) (h : Step d M N) (off : B.strip i p d = 0) :
    ∀ᵐ z ∂ν, delta (R.axis i p) M N (eye i z) = 0 := by
  filter_upwards [(eye_quasi i).ae ((k.axisFit i hp).delta_le h.bound)] with z hz
  rw [← B.strip_eq,off] at hz
  exact le_antisymm hz ((k.axisFit i hp).delta_nn h.le _)

variable [F.Sound] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]

omit k in
lemma free_read {g : Gauge F} (hg : g.Reads) (x) : g.J x F.free = 0 := by
  rw [Gauge.J,hg.pt_free,hg.valid.sf.J_zero_right]

lemma pull_free (hp : p ∈ B.good) (z : PhasePair G p) (s x) : R.pull p s z x F.free = 0 :=
  (B.rayPull_congr z s
    (h' := 0) (v' := 0) (g := 0)
    (free_read ((k.axisFit false hp).reads _) x)
    (free_read ((k.axisFit true hp).reads _) x)
    (fun _ => free_read (k.relFit.reads _) x)).trans (B.rayPull_zero ..)

variable [SecondCountableTopology G]

omit k [F.Sound] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] in
lemma onlegs {P : TimeGroup G → Prop} (h : ∀ᵐ y ∂κ, P y) :
    ∀ᵐ z ∂ν, ∀ n, P (leg n z) :=
  ae_all_iff.mpr fun _ => (quasiMeasurePreserving_phaseLeg ..).ae h

lemma finite (hm : M.Boxed) :
    ∀ᵐ z ∂ν, ∀ x, B.FiniteLegs z (fun y => (R.rel y).J x M) := by
  obtain ⟨d,hd,hc,h₁,h₂⟩ := hm.bound Boxed.free
  filter_upwards [onlegs (B := B) (k.relFit.val d)] with z hz x
  refine (B.finiteLegs_of_compact z hc).of_vanish ?_
  intro n hn
  have hg := k.relFit.reads (leg n z)
  let pt := (R.rel (leg n z)).scope.pt
  have e (P) : pt P = pt (twist d P) := by
    apply eq_of_le_of_rk_ge (hg.pt_mono (twist_ge hd P))
    rw [hg.rk_pt, hg.rk_pt,hg.twist,hz,hn,add_zero]
  have eq : pt M = pt F.free :=
    le_antisymm ((hg.pt_mono h₁).trans_eq (e _).symm) ((hg.pt_mono h₂).trans_eq (e _).symm)
  rw [← free_read hg x,Gauge.J,Gauge.J]
  exact congrArg _ eq

lemma incr_prefix (hp : p ∈ B.good) (h : Move M N) (hx : F.Actual x) :
    ∀ᵐ z ∂ν, ∀ s, R.incr z s x M N =
      B.rayPull z s (delta (R.axis false p) M (M.spec N x))
        (delta (R.axis true p) M (M.spec N x))
        (delta R.rel M (M.spec N x)) := by
  filter_upwards [k.finite h.left.box,k.finite h.right.box] with z hm hn s
  unfold incr pull
  rw [← B.rayPull_sub _ _ _ _ _ _ (hn x) (hm x)]
  exact B.rayPull_congr _ _
    (((k.axisFit false hp).reads _).J_spec h.le hx)
    (((k.axisFit true hp).reads _).J_spec h.le hx)
    (fun _ => (k.relFit.reads _).J_spec h.le hx)

lemma incr_top (hp : p ∈ B.good) (h : Move M N) :
    ∀ᵐ z ∂ν, ∀ s, R.incr z s ⊤ M N =
      B.rayPull z s (delta (R.axis false p) M N) (delta (R.axis true p) M N)
        (delta R.rel M N) := by
  have e : M.spec N ⊤ = N := by
    ext; simpa using spec_prefix h.le ⊤
  simpa [e] using k.incr_prefix hp h F.actual_top

lemma incr_nn (hp : p ∈ B.good) (h : Move M N) (hx : F.Actual x) :
    ∀ᵐ z ∂ν, ∀ {s}, 0 ≤ s → 0 ≤ R.incr z s x M N := by
  filter_upwards [k.incr_prefix hp h hx] with z hz s hs
  rw [hz]
  exact B.rayPull_nonneg z hs
    ((k.axisFit false hp).delta_nn (le_spec ..) _) ((k.axisFit true hp).delta_nn (le_spec ..) _)
    (fun _ => k.relFit.delta_nn (le_spec ..) _)

lemma incr_spec [AxisAPI] [RRAPI] (hp : p ∈ B.good) (h : Move M N) (hx : F.Regular x) :
    ∀ᵐ z ∂ν, ∀ s, R.incr z s x M N = R.incr z s ⊤ M (M.spec N x) := by
  filter_upwards [k.incr_prefix hp h (F.rr.regular_good hx).1,
    k.incr_top hp (h.spec hx).1] with z hz e s
  rw [hz,e]

lemma incr_twist (a : F.AdmFacts) (hp : p ∈ B.good) (hm : M.Tame) (hd : Cap d) :
    ∀ᵐ z ∂ν, ∀ s, R.incr z s ⊤ M (twist d M) = B.foot z s d := by
  filter_upwards [k.incr_top hp (Hop.scalar a hd hm).toMove,
    (eye_quasi false).ae ((k.axisFit false hp).delta_twist d M),
    (eye_quasi true).ae ((k.axisFit true hp).delta_twist d M),
    onlegs (B := B) (k.relFit.delta_twist d M)] with z hz u v w s
  rw [hz]
  exact B.rayPull_congr z s u v w

lemma incr_rel (hp : p ∈ B.good) {a f}
    (h : Hop (B.rel f) M N) (hf : Short a f) :
    ∀ᵐ z ∂ν, ∀ s, R.incr z s ⊤ M N =
      Surface.rayFactor s (B.focal a z) * delta R.rel M N (B.focal a z) := by
  filter_upwards [k.incr_top hp h.toMove,
    k.axis_zero hp false h.toStep (by simp),k.axis_zero hp true h.toStep (by simp),
    onlegs (B := B) ((k.part h.toStep).off hf (p := p))] with z hz u v w s
  simp only [eye_false,eye_true] at u v
  rw [hz,B.rayPull_focal a z _ _ _ w,u,v,mul_zero,zero_add,zero_add]

lemma incr_lane (hp : p ∈ B.good) {i q t} (h : Hop (B.lane i q t) M N) :
    ∀ᵐ z ∂ν, ∀ s, R.incr z s ⊤ M N =
      factor i s * delta (R.axis i p) M N (eye i z) := by
  have g := k.portion h.toStep
  rw [B.age_lane] at g
  filter_upwards [k.incr_top hp h.toMove,k.axis_zero hp (!i) h.toStep
    (B.strip_lane_ne _ _ (.inl (by simp)) _), onlegs (B := B) g.bounds] with z hz off e s
  have w (n) : delta R.rel M N (leg n z) = 0 := le_antisymm (e n).2 (e n).1
  rw [hz]
  cases i <;> simp at off <;> simp [Surface.rayPull, w, factor, off]

end Calibrated
end Radar

end OAI.NumberTheory.Langlands.BlochKato
