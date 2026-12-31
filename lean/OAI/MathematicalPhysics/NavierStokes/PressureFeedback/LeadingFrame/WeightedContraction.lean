module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedPairGeometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProofsFilm
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Weighted contraction of the transverse remainder

The small skew may be amplified by two inverse frames, but the
vertical index required on it pays for this loss. Thus **retarded**
feedback through this skew, even when it spends the vertical index
on the integrated side, is weak. We give real-time and arc estimates.
Weights are very coarse in tilt powers.

This module is also for existence/uniqueness of clearances.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LeadingFrame
open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise
variable [Scale]

open scoped FastMatrix

variable {r : River} {d : Test r} {p : Path} {n : 𝓡 → AsymptoticVector3}
variable {h c e C D : ℝ} {flex : Prop} {t : 𝓡}

/-- A coarse unit for a vector entry. -/
def bare (r : River) (t) (i : Fin 3) :=
  (r.R t * liftCost (r.Y t) i)⁻¹

def Priced (r : River) (n : 𝓡 → AsymptoticVector3) (t : 𝓡) (C : ℝ) : Prop :=
  ∀ i, ‖n t i‖ ≤ C * bare r t i

def Quoted (d : Test r) (n : 𝓡 → AsymptoticVector3) (C : ℝ) : Prop :=
  ∀ i, Fare (fun z => n (d.τ z) i) (C * bare r d.t i)

/-- Operates a Picard step on a rate n. -/
abbrev react (p : Path) (k : AsymptoticVector3) (t : 𝓡) :=
  (Stroke.mk (fun t => (p t).1) k 0).L t

theorem River.OK.uIcc (hr : r.OK) (ht : t ∈ r.D) : Set.uIcc r.a t ⊆ r.D :=
  hr.convex.uIcc_subset hr.start ht

theorem River.OK.bare_pos (hr : r.OK) (ht : t ∈ r.D) (i) : 0 < bare r t i := by
  unfold bare liftCost
  split <;> trop [hr.one_le _ ht]

theorem Test.cost (d : Test r) (i) : 1 ≤ liftCost d.Y i ∧ liftCost d.Y i ≤ d.Y :=
  fee_range d.depth _

theorem Test.earlier (d : Test r) {s} (hs : s ∈ uIcc r.a d.t) (i) :
    bare r s i ≤ r.b^8 * bare r d.t i := by
  have b := d.ok.one_lt
  have a := d.depth
  have c := d.ok.one_le _ (d.ok.uIcc d.mem hs)
  have k : d.R ≤ r.b^2 * r.R s := by
    rcases lt_or_ge (r.b^5) (d.R^4) with g | g
    · trop [b, c, d.ok.deep _ d.mem g _ hs]
    · trop [a, b, c, g]
  unfold bare liftCost
  split <;> trop [a, b, c, k]

lemma Quoted.center (hn : Quoted d n C) : Priced r n d.t C :=
  fun i => by simpa using (hn i).bound zero_mem_slit

lemma Priced.point (hn : Priced r n t C) (hr : r.OK) (ht : t ∈ r.D) :
    Quoted (hr.point _ ht) n C :=
  fun i => ((LineExtensionBound.const _ _).mono (hn i)).congr (by simp [EqOn, Test.τ, River.OK.point])

lemma Quoted.mono (hn : Quoted d n C) (hc : C ≤ D) : Quoted d n D :=
  fun i => (hn i).mono (mul_le_mul_of_nonneg_right hc (d.ok.bare_pos d.mem i).le)

/-! ## Time integration -/

theorem Test.fare_intervalIntegral (d : Test r)
    {f : 𝓡 → 𝓡} (hn : NearlyInternalOn f r.D)
    (hf : Fare (fun z => f (d.τ z)) C)
    (he : ∀ t ∈ uIcc r.a d.t, ‖f t‖ ≤ C) :
    Fare (fun z => intervalIntegral r.a (d.τ z) f) C := by
  exact (TwinFare.primitive d.ok.convex d.ok.start hn hf d.move he
    (d.ok.diameter _ d.ok.start _ d.mem) le_rfl d.span).fare

private theorem Quoted.intervalIntegral_quote (hn : Quoted d n C) (hc : 0 ≤ C)
    (he : ∀ t ∈ uIcc r.a d.t, Priced r n t C) (ng : NearlyInternalOn n r.D) :
    Quoted d (fun t => intervalIntegral r.a t n) (C * r.b^8) := by
  have here := hn.mono (show C ≤ C * r.b^8 by trop [d.ok.one_lt, hc])
  intro i
  apply (d.fare_intervalIntegral (ng.apply i) (here i) ?_).congr
  · exact fun _ hz => (intervalIntegral_eval (ng.mono (d.ok.uIcc (d.move _ hz))) i).symm
  · intro t ht
    rw [mul_assoc]
    exact (he t ht i).trans (mul_le_mul_of_nonneg_left (d.earlier ht i) hc)

/-! ## Through L -/

private def Offered (d : Test r) (g : 𝓡 → AsymptoticVector3) (C : ℝ) : Prop :=
  ∀ i, Fare (fun z => g (d.τ z) i) (C / d.Y * liftCost d.Y i)

private lemma vertical (d : Test r) (v : 𝓡) :
    Offered d (fun _ => v • asymptoticUnitVec 2) ‖v‖ := by
  intro i
  refine (LineExtensionBound.const ..).mono ?_
  simp only [Pi.smul_apply, asymptoticUnitVec, Pi.single_apply, liftCost, smul_eq_mul]
  split <;> simp <;> trop [d.depth]

/-- Coupling with a zero horizontal block. -/
structure Leakage (B : AsymptoticMatrix3) (e : ℝ) : Prop where
  size : ‖B‖ ≤ e
  block (i j) (hi : i ≠ 2) (hj : j ≠ 2) : B i j = 0

variable {B : AsymptoticMatrix3}

private lemma Leakage.offer (hb : Leakage B e) (hn : Quoted d n C) (hc : 0 ≤ C) :
    Offered d (fun t => B *ᵥ n t) (e * C) := by
  intro i
  have ep := (norm_nonneg _).trans hb.size
  have pos : 0 ≤ e * C / d.Y * liftCost d.Y i := by trop [hc, ep, d.cost i]
  refine LineExtensionBound.sum (s := Finset.univ) (F := fun j z => B i j * n (d.τ z) j) pos ?_
  intro j _
  refine ((LineExtensionBound.const ..).mul (hn j)).mono ?_
  have entry : ‖B i j‖ ≤ e := Matrix.norm_le_iff ep |>.mp hb.size i j
  unfold bare
  rcases eq_or_ne i 2 with rfl | hi
  · rw [show liftCost d.Y 2 = d.Y by simp [liftCost]]
    trop [entry, hc, d.depth, d.cost j]
  rcases eq_or_ne j 2 with rfl | hj
  · rw [show liftCost (r.Y d.t) 2 = d.Y by simp [liftCost, Test.Y]]
    trop [entry, hc, d.depth, d.cost i]
  rwa [hb.block i j hi hj, norm_zero, zero_mul]

theorem River.OK.uniform (hr : r.OK) :
    ∃ d > 0, ∀ t ∈ r.D, ∀ i, d ≤ bare r t i := by
  obtain ⟨R, h⟩ := hr.bounded
  have rp := (hr.one_le _ hr.start).trans (h _ hr.start)
  refine ⟨(R * rise (r.b^2) R)⁻¹, by trop [rp], fun t ht i => ?_⟩
  unfold bare liftCost
  split <;> trop [hr.one_le _ ht, h _ ht]

namespace Wear

variable [Geo.SectorTheory] (hp : Wear r p h c flex)
include hp

lemma projector (d : Test r) (k : AsymptoticVector3) :
    Fare (fun z => Stroke.projector ((p (d.τ z)).1⁻¹ᵀ *ᵥ k)) 1 := by
  obtain ⟨u, v⟩ := (hp.film d).pole k
  exact ((LineExtensionBound.const _ _).sub (v.smul (u.vecMulVec u))).mono (by trop [])

variable (hc : c ≤ r.b)
include hc

lemma row (d : Test r) (i) :
    Fare (fun z => (p (d.τ z)).1⁻¹ᵀ *ᵥ asymptoticUnitVec i)
      (d.R * r.b^4 / liftCost d.Y i) :=
  ((hp.film d).pole _).1.mono (by
    dsimp only
    rw [d.path_center, show r.b^4 = r.b^2 * r.b^2 by ring]
    apply Crate.row d.ok.one_lt.le d.depth _ (hp.det _ d.mem) (by trop [d.ok.one_lt])
    exact (hp.size _ d.mem).toBill.relax (by trop [d.depth])
      (hp.h_le.trans hc) (mul_le_mul_of_nonneg_right hc (by trop [d.depth])))

private lemma react_quote {g : 𝓡 → AsymptoticVector3}
    (hg : Offered d g C) (hC : 0 ≤ C) (k : AsymptoticVector3) :
    Quoted d (fun t => react p k t *ᵥ g t) (C * r.b^8) := by
  have rd := hp.row hc d
  let cost := C / d.Y * (d.R * r.b^4)
  have v := fare_columns (C := cost) rd hg (fun i => by
    dsimp only [cost]; trop [hC, d.cost i, d.depth, d.ok.one_lt])
  intro i
  have out := (rd i).dot ((hp.projector d k).mulVec v)
  refine (out.mono ?_).congr (fun z _ => ?_)
  · dsimp only [cost, bare]
    trop [d.depth, d.cost i, d.ok.one_lt, hC]
  · dsimp only [react, Stroke.L, Stroke.K]
    symm
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      asymptoticUnitVec, single_one_dotProduct]

lemma vertical_quote (d : Test r) (k : AsymptoticVector3) (v : 𝓡) :
    Quoted d (fun t => react p k t *ᵥ (v • asymptoticUnitVec 2)) (‖v‖ * r.b^8) :=
  hp.react_quote hc (vertical d v) (norm_nonneg _) k

private lemma feedback (k : AsymptoticVector3) (hb : Leakage B e)
    (hn : Quoted d n C) (hC : 0 ≤ C)
    (he : ∀ t ∈ uIcc r.a d.t, Priced r n t C) (ng : NearlyInternalOn n r.D) :
    Quoted d (fun t => react p k t *ᵥ (B *ᵥ intervalIntegral r.a t n)) (e * r.b^16 * C) := by
  have cn : 0 ≤ C * r.b ^ 8 := by positivity
  have v := hb.offer (hn.intervalIntegral_quote hC he ng) cn
  have ep := (norm_nonneg _).trans hb.size
  exact (hp.react_quote hc v (mul_nonneg ep cn) k).mono (by trop [ep, hC, d.ok.one_lt])

/-- Thus the retarded coupling saves powers. A one-power version
for Picard. -/
lemma shrink (hr : r.OK) (k : AsymptoticVector3)
    (hb : Leakage B e) (he : e ≤ (r.b^10000)⁻¹)
    (ng : NearlyInternalOn n r.D) (ht : t ∈ r.D)
    (hn : ∀ s ∈ uIcc r.a t, Priced r n s C) (hC : 0 ≤ C) :
    Priced r (fun t => -(react p k t *ᵥ (B *ᵥ intervalIntegral r.a t n))) t (C / r.b) := by
  have v := hp.feedback hc k hb ((hn _ right_mem_uIcc).point hr ht) hC hn ng
  have u := (v.mono (show _ ≤ C / r.b by trop [hC, he, hr.one_lt])).center
  intro i
  simpa only [River.OK.point, Pi.neg_apply, norm_neg] using u i

end Wear

/-! ## Absorption -/

private def Budget (d : Test r) (n : 𝓡 → AsymptoticVector3) (C : ℝ) :=
  Quoted d n C ∧ ∀ t ∈ uIcc r.a d.t, Priced r n t C

private lemma budget_test : AbsorptionTest (Budget d n) := by
  refine .both (.all fun i => ?_) (.all fun t => .all fun ht => .all fun i => ?_)
  · exact LineExtensionBound.priceTest.scaleRight (d.ok.bare_pos d.mem i).le
  · exact (AbsorptionTest.bound _).scaleRight (d.ok.bare_pos (d.ok.uIcc d.mem ht) i).le

private lemma budget_some (ng : NearlyInternalOn n r.D)
    (hf : HasLineExtensionBound solo (fun z => n (d.τ z))) :
    ∃ C, Budget d n C := by
  obtain ⟨A, h⟩ := hf
  obtain ⟨b, bp, bill⟩ := d.ok.uniform
  obtain ⟨x, -, hx⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc (ng.mono (d.ok.uIcc d.mem))
  refine ⟨max A ‖n x‖ / b, fun i =>
    (h.apply i).mono (by trop [bp, bill _ d.mem i]), fun t ht i => ?_⟩
  trop [norm_le_pi_norm (n t) i, hx _ ht, bp, bill _ (d.ok.uIcc d.mem ht) i]

namespace Wear

variable [Geo.SectorTheory] {v : 𝓡} {k : AsymptoticVector3}
  (hp : Wear r p h c flex) (hc : c ≤ r.b)
  (hb : Leakage B e) (he : e ≤ (r.b^10000)⁻¹)
  (ng : NearlyInternalOn n r.D)

include hp hc hb he ng

private lemma paid
    (eqn : ∀ t ∈ r.D, n t = react p k t *ᵥ (v • asymptoticUnitVec 2 - B *ᵥ intervalIntegral r.a t n))
    (hf : HasLineExtensionBound solo (fun z => n (d.τ z))) :
    Budget d n (‖v‖ * r.b^8) := by
  have ep := (norm_nonneg _).trans hb.size
  have p : 0 ≤ ‖v‖ * r.b^8 := by positivity
  have q : e * r.b^16 < 1 := by trop [d.ok.one_lt, he, ep]
  refine budget_test.absorb_max p q (budget_some ng hf) (fun C hC cost => ?_)
  have cn := p.trans hC.le
  have step {a : Test r} (q : Budget a n C) :
      Quoted a n (max (‖v‖ * r.b^8) (e * r.b^16 * C)) := by
    intro i
    rw [max_mul_of_nonneg _ _ (a.ok.bare_pos a.mem i).le]
    refine ((hp.vertical_quote hc a k v i).sub
      (hp.feedback hc k hb q.1 cn q.2 ng i)).congr (fun z hz => ?_)
    dsimp only
    rw [eqn _ (a.move z hz), mulVec_sub]
    rfl
  refine ⟨step cost, fun t ht => ?_⟩
  exact (step ⟨(cost.2 t ht).point d.ok (d.ok.uIcc d.mem ht),
    fun s hs => cost.2 s (uIcc_subset_uIcc_left ht hs)⟩).center

theorem no_feedback (hr : r.OK)
    (eqn : ∀ t ∈ r.D, n t = -(react p k t *ᵥ (B *ᵥ intervalIntegral r.a t n))) :
    ∀ t ∈ r.D, n t = 0 := by
  intro t ht
  have z := hp.paid (d := hr.point _ ht) (v := 0) (k := k) hc hb he ng
    (fun s hs => by simpa [mulVec_neg] using eqn s hs)
    (by simpa [Test.τ, River.OK.point] using (LineExtensionBound.const solo (n t)).filed)
  funext i
  simpa [River.OK.point] using z.1.center i

end Wear

namespace Cast

variable {q : Path} {s : Shot} (hcast : Cast r p q s n h c e flex)
include hcast

theorem le_b : c ≤ r.b := by
  trop [hcast.gap, hcast.one_le, hcast.h_le]

theorem ni : NearlyInternalOn n r.D := hcast.good.nreg.ni

/-- Coarse price, with an e factor for the deviation from an
instantaneous response. -/
theorem coarse [Geo.SectorTheory] (d : Test r) :
    Quoted d n (‖s.v‖ * r.b^8) ∧
    Quoted d (fun t => n t - react p s.k t *ᵥ s.g) (e * ‖s.v‖ * r.b^24) := by
  obtain ⟨B, hB, shape, eqn⟩ := hcast.equation
  have hb : Leakage B e := ⟨hB, shape⟩
  change ∀ t ∈ r.D, n t = react p s.k t *ᵥ
    (s.v • asymptoticUnitVec 2 - B *ᵥ intervalIntegral r.a t n) at eqn
  have u := hcast.toWear.paid (d := d) hcast.le_b hb hcast.tiny hcast.ni eqn
    (hcast.filed _ d.mem _ d.dir)
  refine ⟨u.1, fun i => ?_⟩
  rw [show e * ‖s.v‖ * r.b^24 = e * r.b^16 * (‖s.v‖ * r.b^8) by ring]
  exact ((hcast.toWear.feedback hcast.le_b s.k hb u.1 (by positivity) u.2 hcast.ni) i).neg.congr
    fun z hz => by simp [eqn _ (d.move z hz), mulVec_sub, Shot.g]

end Cast
end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
