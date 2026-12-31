module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash.PlaneTame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Infinitesimal boost for the separated kernel

At the central pair of rays we use a Ward identity: moving the probes by
a boost preserves both plane radii infinitesimally, hence preserves the
cutoff symbol exactly to first order (even at alignment). We integrate by
parts with respect to the second probe, using that spinor boosts preserve
volume.

* `wing`: average pairing with second leg on a central ray.
* `identity`: derivative of this average in the first width, in terms
  of variations of wholly central kernels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash

set_option autoImplicit false

noncomputable section

open ZoomCalc Plane Wave
open scoped FastAdd

variable [Zoom]

section IBP

open KSpin

def unit (i : Fin 4) : Sp := Pi.single i 1

lemma mat_trace (M : CMat 2) :
    ∑ i, spMat M (unit i) i = 2*((M 0 0).re + (M 1 1).re) := by
  rw [Fin.sum_univ_four]
  simp [spMat, asReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, asSpin, unit]
  ring

lemma boost_trace (b) : ∑ i, spBoost b (unit i) i = 0 := by
  simp only [spBoost, spSigma_eq, Pi.smul_apply, ← Finset.smul_sum, mat_trace]
  simp [psigma, Fin.sum_univ_three, pauli, mat2]

variable [GenericTheory] [IntegrationTheory] [KCartDiff] [ArcTheory]

lemma column {g : Sp → KC} (hg : Tame g) (hs : BoundSupportZ g) (L : Sp →ₗ[K] K) (v : Sp) :
    (∫ᶻ w, L v • g w + L w • difZ g w v) = 0 := by
  have d (w) := (HasDifZ.id.linear L).smul ((hg.hol w).hasDifZ v)
  have l : Lifts (fun w => L w) := LiftsOn.id.linear L
  have hi := (l.smul hg.lifts).integrable_volumeZ (by
    obtain ⟨p, s⟩ := hs
    exact ⟨p, fun w h => s w (fun e => h (by simp only [e, smul_zero]))⟩)
  exact volumeZ_dif hi (integrableZ_volumeZ_dif hi
    (((LiftsOn.const _).smul hg.lifts).add (l.smul (hg.dif (.const v)).lifts)) d) d

lemma boost_div {g : Sp → KC} (hg : Tame g) (hs : BoundSupportZ g) (b : Fin 3 → K) :
    (∫ᶻ w, difZ g w (spBoost b w)) = 0 := by
  have decomp (v : Sp) : ∑ i, v i • unit i = v := by ext; simp [unit, Pi.single_apply]
  have eq (w) : difZ g w (spBoost b w) = ∑ i, (spBoost b (unit i) i • g w +
      spBoost b w i • difZ g w (unit i)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, boost_trace, zero_smul, zero_add]
    simp only [← (hg.hol w).difZ_dir_smul, ← (hg.hol w).difZ_dir_sum, decomp]
  rw [funext eq, integralZ_sum]
  exact Finset.sum_eq_zero (fun i _ => column hg hs
    ((LinearMap.proj i).comp (free_spBoost.toBilin b)) _)

lemma boost_ibp {p : ℝ} {f : Sp → KC} (hf : AngBand p f) (b : Fin 3 → K)
    {G : Sp → K} (h : Tame G) :
    (∫ᶻ w, difZ G w (spBoost b w) • f w) = ∫ᶻ w, G w • densityBoost b f w := by
  have t := Tame.band hf.band
  have m : Tame (fun w => G w • f w) := fun _ s => (h s).smul (t s)
  have s : BoundSupportZ (fun w => G w • f w) :=
    ⟨-p, fun w h => hf.band.support w (fun e => h (by simp only [e, smul_zero]))⟩
  rw [← sub_eq_zero, ← integralZ_sub, ← boost_div m s b]
  apply integralZ_congr
  intro w _
  simp only [(h.hol w).difZ_smul (t.hol w), densityBoost, spBoost, smul_neg, sub_neg_eq_add]

end IBP

/-! ## Ward identity -/

section
variable [GenericTheory] [PlaneTheory] [ElemTheory] [SpinTheory] [ArcTheory]

def beam (T q' : K) (ζ : Sp) (v : K × K × Sp × Sp) : K :=
  symbolCut T (twLoc v.1 v.2.1 (v.2.2.1, ζ)) (twBroad q' v.2.2.2)

variable {Z : Zond}

omit [SpinTheory] [ArcTheory] in
lemma tame_beam (T q' : K) (ζ : Sp) : Tame (beam T q' ζ) :=
  (.symbol (.loc Tame.id.fst Tame.id.snd.fst (.pair Tame.id.snd.snd.fst (.const ζ)))
    (.broad (.const q') Tame.id.snd.snd.snd) T)

omit [SpinTheory] in
lemma spin_zero (T : K) (X Y : KC) (a b : K) :
    difZ (fun p : KC × KC => fCut T p.1.abs p.2.abs / 2) (X, Y)
      (-KC.I * a * X, -KC.I * b * Y) = 0 := by
  have d (x : KC) (c : K) :
      HasDifZ (fun t => KC.phase (-c*t) * x) 0 1 (-KC.I * c * x) := by
    simpa using (((HasDifZ.const (-c)).mul (HasDifZ.id (x := 0) (v := 1))).phase.mul (.const x))
  have e := (((d X a).pair (d Y b)).comp ((tame_scalar T).hol _)).difZ.symm
  simpa [KC.abs_mul] using e

lemma ward (T q q' : K) (hz : Z.1 ≠ 0) (w : Sp) :
    difZ (beam T q' Z.2) (q, 0, Z.1, w) (boostVel q q' Z w) = 0 := by
  have e := (hasDifZ_twX_boost q q' hz w).pair (hasDifZ_twY_boost q q' hz w)
  unfold beam symbolCut
  rw [(e.comp ((tame_scalar T).hol _)).difZ]
  simp only [twLoc, zero_smul]
  exact spin_zero ..

end

public lemma loc_zero (q : K) (Z : Zond) :
    twLoc q 0 Z = twBroad q Z.1 := by
  simp only [twLoc, twBroad, zero_smul]

lemma dline (z u : Sp) : HasDifZ (fun t : K => z + t • u) 0 1 u := by
  simpa using (HasDifZ.const z).add ((HasDifZ.id (x := (0 : K)) (v := 1)).smul (.const u))

lemma split_dir [ArcTheory]
    {F : K × K × Sp × Sp → K} {q : K} {z w : Sp}
    (h : HolAt F (q, 0, z, w))
    {s t c : K} {u v : Sp} (e : difZ F (q, 0, z, w) (-t, s, (-c) • u, -v) = 0) :
    s • difZ (fun a => F (q, a, z, w)) 0 1 =
      t • difZ (fun k => F (k, 0, z, w)) q 1 +
      c • difZ (fun k : K => F (q, 0, z+k • u, w)) 0 1 +
      difZ (fun y => F (q, 0, z, y)) w v := by
  have line := (HasDifZ.const q).pair ((HasDifZ.const (0 : K)).pair ((dline z u).pair (.const w)))
  have hline := (line.comp (g := F) (by simpa only [zero_smul, add_zero])).difZ
  have d2 := (HasDifZ.id (x := q) (v := 1)).pair (.const ((0 : K), z, w))
  have d4 := (HasDifZ.const q).pair ((HasDifZ.const (0 : K)).pair
    ((HasDifZ.const z).pair (HasDifZ.id (x := w) (v := v))))
  rw [(((HasDifZ.const q).pair ((HasDifZ.id (x := (0 : K)) (v := 1)).pair (.const (z, w)))).comp h).difZ,
      (d2.comp h).difZ, hline, zero_smul, add_zero, (d4.comp h).difZ]
  rw [← sub_eq_zero,
    ← h.difZ_dir_smul, ← h.difZ_dir_smul, ← h.difZ_dir_smul, ← h.difZ_dir_add,
    ← h.difZ_dir_add, ← h.difZ_dir_sub]
  refine Eq.trans (congrArg _ ?_) e
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

@[expose] public def wing (T q q' : K) (Z : Zond) (f : Sp → KC) (a : K) : KC :=
  ∫ᶻ w, symbolCut T (twLoc q a Z) (twBroad q' w) • f w

variable [GenericTheory] [IntegrationTheory] [PlaneTheory] [ElemTheory] [SpinTheory]
  [ArcTheory] [KCartDiff]

public theorem identity (T q q' : K) {Z : Zond} (hz : Z.1 ≠ 0)
    {p : ℝ} {f : Sp → KC} (hf : AngBand p f) :
    (q-q').sin • difZ (wing T q q' Z f) 0 1 =
      ((q-q').sin * twTime Z) • difZ (fun k => focus T k q' Z.1 f) q 1 +
      (q-q').cos • difZ (fun k : K => focus T q q' (Z.1 + k • spBoost (twImpact Z) Z.1) f) 0 1 +
      focus T q q' Z.1 (densityBoost (twImpact Z) f) := by
  have a : Tame (fun x : K × Sp =>
      symbolCut T (twLoc q x.1 Z) (twBroad q' x.2)) :=
    .symbol (.loc (.const q) Tame.id.fst (.const Z)) (.broad (.const q') Tame.id.snd) T
  have t : Tame (fun x : K × Sp =>
      symbolCut T (twBroad x.1 Z.1) (twBroad q' x.2)) :=
    .symbol (.broad Tame.id.fst (.const _)) (.broad (.const q') Tame.id.snd) T
  have ℓ : Tame (fun x : K × Sp => Z.1 + x.1 • spBoost (twImpact Z) Z.1) :=
    fun _ _ => (SmoothZ.const _).add (SmoothZ.id'.fst.smul (.const _))
  have c := ((Tame.const q).broad ℓ).symbol (.broad (.const q') Tame.id.snd) T
  have g : Tame (fun w => symbolCut T (twBroad q Z.1) (twBroad q' w)) :=
    .symbol (.const _) (.broad (.const q') .id) T
  have i : IntegrableZ f volumeZ := hf.band.lifts.integrable_volumeZ ⟨_, hf.band.support⟩
  unfold wing focus
  rw [(a.derivative i _).difZ, (t.derivative i _).difZ, (c.derivative i _).difZ,
      ← boost_ibp hf _ g]
  simp only [← integralZ_smul, ← integralZ_add]
  apply integralZ_congr
  intro w _
  have e := ward T q q' hz w
  rw [boostVel, neg_mul] at e
  have d := split_dir ((tame_beam ..).hol _) e
  simp only [beam, Prod.mk.eta, loc_zero, smul_eq_mul] at d
  simp only [← mul_smul, ← add_smul]
  exact congrArg (· • f w) d

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash
