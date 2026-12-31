module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shade
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Projection
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Haze
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RollTrail
public import OAI.NumberTheory.Langlands.BlochKato.Ding

/-!
# Moving between losses

Compare against outputs lying between bounded translates of a
triangle: changing the input by a move, the second coefficient
changes by a pull increment. For scalar lines over free the
free part of the output is haze-equivalent to the rail translated
by the footprint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}

structure Current (R : Radar F) (p : Nat.Primes) (L : PointLift (legMeasure G p)) : Prop where
  good : p ∈ B.good
  adm : F.AdmFacts
  jet : R.JetLaws
  proj : ProjectionLaws R
  hasCal : ∃ c, R.Calibrated c
  day {s : ℝ} (hs : 0 < s) : Day R p s L

def cone (p : Nat.Primes) (s : ℝ) (M : F.Model) (t) :=
  F.triangle p s t M.val

def Inside (p : Nat.Primes) (s : ℝ) (N : F.Model) (A : ℝ → F) :=
  ∃ a b, ∀ t, cone p s N (t+a) ≤ A t ∧ A t ≤ cone p s N (t+b)

lemma Inside.cone : Inside p s N (cone p s N) := ⟨0,0,by simp⟩

def coast (A : ℝ → F) := fun t => A t ⊓ F.free.val

lemma Trail.coast {g : Gap F} {A} {x : F} {r d}
    (hx : x ≤ F.free.val) (h : Trail s (fun t => g x (A t)) r d) :
    Trail s (fun t => g x (coast A t)) r d :=
  h.transfer (Eventually.of_forall fun _ => g.trim_inf hx _)

lemma Haze.coast_trail {g : Gap F} {A T} {x : F} {r d} (hs : 0 < s)
    (k : Haze s g T (coast A))
    (hx : x ≤ F.free.val) (h : Trail s (fun t => g x (T t)) r d) :
    Trail s (fun t => g x (A t)) r d :=
  (k.trail hs h).transfer (Eventually.of_forall fun _ => (g.trim_inf hx _).symm)

lemma Below.trail (hs : 0 < s) {f d} (hd : 0 ≤ d) (lo : Below s f (e+ d))
    (hi : ∀ t, 0 ≤ t → f t ≤ e+ (t/s) * e+ d) : Trail s f 0 d := by
  have e := Trail.line hs hd
  obtain ⟨c,hc,l⟩ := lo
  refine Trail.absorb hs e e (Trail.const hc.ne) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [ENNReal.ofReal_mul (by positivity)]
    exact l t ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hi t ht

def Damage (g : Gap F) (s : ℝ) (M : F.Model) (x : F.Generic) (A : ℝ → F) (d : ℝ) :=
  Trail s (fun t => g (M.tip x) (A t)) (rk x) d

namespace Current

variable (k : Current R p L)
include k

lemma cal : R.Calibrated k.hasCal.choose := k.hasCal.choose_spec

lemma free : F.free.Tame := .free k.adm

lemma scalar (hd : Cap d) : Move F.free (twist d F.free) :=
  (Hop.scalar k.adm hd k.free).toMove

variable [F.Sound] [RRAPI] [OrdinaryAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [SecondCountableTopology G]

lemma move_slope (hs : 0 < s) (h : Move M N) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, ∀ {A}, Inside p s N A →
      Trail s (fun t => loss (R.j p z) (M.tip x) (N.tip x) (A t)) 0 (R.incr z s x M N) := by
  filter_upwards [k.proj.lower k.good h hx,k.proj.upper k.good h hx,
    k.cal.incr_nn k.good h (F.rr.regular_good hx).1] with z lo hi nn A inside
  let f := loss (R.j p z) (M.tip x) (N.tip x)
  have T : Trail s (fun t => f (cone p s N t)) 0 (R.incr z s x M N) :=
    (lo hs).trail hs (nn hs.le) fun _ ht =>
      (loss_anti _ _ _ (F.triangle_mono p s _ (tip_le ..))).trans (hi hs ht)
  obtain ⟨a,b,e⟩ := inside
  exact Trail.squeeze hs ((T.shift b).cast rfl (by ring)) ((T.shift a).cast rfl (by ring))
    (Eventually.of_forall fun t => loss_anti _ _ _ (e t).2)
    (Eventually.of_forall fun t => loss_anti _ _ _ (e t).1)

lemma change (hs : 0 < s) (h : Move M N) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, ∀ {A}, Inside p s N A → ∀ {v : ℝ},
      Damage (R.j p z) s M x A (-(v - R.pull p s z x M)) ↔
      Damage (R.j p z) s N x A (-(v - R.pull p s z x N)) := by
  filter_upwards [k.move_slope hs h hx] with z hz A inside v
  specialize hz inside
  have eq (t) := (R.j p z).split' (tip_change h.le x) (A t)
  unfold Damage
  constructor
  · exact fun t => ((hz.add t).transfer (Eventually.of_forall eq)).cast
      (zero_add _) (by unfold Radar.incr; ring)
  · exact fun t => (t.drop hz (Eventually.of_forall fun _ => (eq _).trans (add_comm ..))).cast
      (sub_zero _) (by unfold Radar.incr; ring)

lemma from_free (hs : 0 < s) (h : Move F.free N) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, ∀ {A}, Inside p s N A → ∀ {v : ℝ},
      Damage (R.j p z) s F.free x A (-v) ↔
      Damage (R.j p z) s N x A (-(v - R.pull p s z x N)) := by
  simpa only [k.cal.pull_free k.good,sub_zero] using k.change hs h hx

lemma reading (hs : 0 < s) (h : Move F.free N) (m : Move M N) (hx : F.Regular x)
    {T} (ht : F.Track p s T) :
    ∀ᵐ z ∂legMeasure G p, ∀ {A}, Inside p s N A → Haze s (R.j p z) T (coast A) →
      Damage (R.j p z) s M x A
        (-(R.shade p s z x ((R.ray p s z).pt T) - R.pull p s z x M)) := by
  filter_upwards [k.from_free hs h hx,k.change hs m hx,(k.day hs).shade_trail hx ht]
    with z hz hk tr A inside haze
  exact (hk inside).mpr ((hz inside).mp (haze.coast_trail hs (tip_le ..) tr))

omit [RRAPI] in
lemma pull_scalar (hd : Cap d) :
    ∀ᵐ z ∂legMeasure G p, R.pull p s z ⊤ (twist d F.free) = B.foot z s d := by
  filter_upwards [k.cal.incr_twist k.adm k.good k.free hd] with z hz
  simpa [Radar.incr,k.cal.pull_free k.good] using hz s

variable [AxisAPI] [BasicAPI]

lemma whole_free (hs : 0 < s) (h : Move F.free N) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z F.free.val (cone p s N t)) 1 (-R.pull p s z ⊤ N) := by
  filter_upwards [k.from_free hs h F.rr.regular_top] with z hz
  specialize hz Inside.cone (v := R.pull p s z ⊤ N)
  simp only [Damage,tip_top,F.basic.rk_top,sub_self,neg_zero] at hz
  exact hz.mpr ((k.jet.film_model k.good z h.right.adm).intrinsic hs)

/-- Scalar comparison. -/
lemma coast_scalar (hs : 0 < s) (hd : Cap d) :
    ∀ᵐ z ∂legMeasure G p,
      Haze s (R.j p z) (F.rail p s (B.foot z s d)) (coast (cone p s (twist d F.free))) := by
  have h := k.scalar hd
  filter_upwards [k.whole_free hs h,k.pull_scalar (s := s) hd,
    k.jet.contact_all h.right.adm hd k.good] with z trail e contact
  rw [e] at trail
  refine Haze.of_contact ((k.jet.film_model k.good z k.free.adm).rail hs _)
    (trail.coast le_rfl) (fun _ => inf_le_right) fun t => ?_
  specialize contact hs (t-B.foot z s d)
  rw [sub_add_cancel,twist_neg] at contact
  exact (R.j p z).inf_zero.mpr ⟨contact,(R.j p z).zero (F.triangle_le ..)⟩

end Current
end OAI.NumberTheory.Langlands.BlochKato.Transverse
