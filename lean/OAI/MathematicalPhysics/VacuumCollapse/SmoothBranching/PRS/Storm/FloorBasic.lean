module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringAct

/-!
# Basic transposition facts

Profiles and periodicity. Time reversal calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ha Ground WJ MeasureTheory _root_.Set

open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped _root_.ContDiff ENat

sb_fix_matrix

variable {P : ℝ} {k j : ℕ∞} {I : Type}

/-! ## Reversal -/

theorem revSign_mul (i : Fin 4) : revSign i * revSign i = 1 := by
  unfold revSign
  split <;> simp

/-- Reverse through a time interval (P usually zero or the period). -/
@[expose] def revertTime {E : Type*} (P : ℝ) (u : Ground E) : Ground E :=
  fun t => u (P - t)

/-- Time reversal on V 4. -/
@[expose] def revT (P : ℝ) (z : V 4) : V 4 := tx (P - z 0) (sp z)

private def revLin : V 4 →L[ℝ] V 4 :=
  .pi fun i => revSign i • ContinuousLinearMap.proj i

private theorem revT_eq (P : ℝ) :
    revT P = fun z => tx P 0 + revLin z := by
  funext z i
  change revT P z i = tx P 0 i + revSign i * z i
  unfold revSign revT
  cases i using Fin.cases
  · simp [sub_eq_add_neg]
  · simp
    rfl

theorem contDiff_revT (P : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (revT P) := by
  rw [revT_eq]
  exact contDiff_const.add revLin.contDiff

theorem revT_tx (P t : ℝ) (x : V 3) : revT P (tx t x) = tx (P - t) x := by
  simp [revT]

theorem uncurry_revertTime {E : Type*} (P : ℝ) (u : Ground E) :
    (revertTime P u).uncurry = u.uncurry ∘ revT P := by
  funext z
  simp [revT, Ground.uncurry]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V 4 → E} {z : V 4}

theorem pd_revT (i : Fin 4) (h : DifferentiableAt ℝ f (revT P z)) :
    pd i (f ∘ revT P) z = revSign i • pd i f (revT P z) := by
  have hd : HasFDerivAt (revT P) revLin z := by
    rw [revT_eq]
    exact revLin.hasFDerivAt.const_add _
  have e : revLin (Pi.single i 1) = revSign i • Pi.single i 1 := by
    funext j
    change revSign j * (Pi.single i 1 : V 4) j = revSign i * (Pi.single i 1 : V 4) j
    by_cases hj : j = i
    · rw [hj]
    · simp [Pi.single_eq_of_ne hj]
  unfold pd
  rw [(h.hasFDerivAt.comp z hd).fderiv, ContinuousLinearMap.comp_apply, e, map_smul]

theorem hess_revT (i j : Fin 4) (h : ContDiffAt ℝ 2 f (revT P z)) :
    hess (f ∘ revT P) z i j =
      (revSign i * revSign j) • hess f (revT P z) i j := by
  have hc : ContinuousAt (revT P) z :=
    (contDiff_revT P (n := 0)).continuous.continuousAt
  have e : pd j (f ∘ revT P) =ᶠ[nhds z] revSign j • (pd j f ∘ revT P) := by
    filter_upwards [hc.eventually (h.eventually (by decide))] with y hy
    exact pd_revT _ (hy.differentiableAt (by decide))
  unfold hess
  rw [e.pd_eq, pd_const_smul,
    pd_revT _ ((h.pd j (m := 1) le_rfl).differentiableAt (by decide)), smul_smul, mul_comm]

theorem profile_revertTime {u : Ground E} (P : ℝ) (hu : Profile k u) :
    Profile k (revertTime P u) where
  cd := by
    rw [uncurry_revertTime]
    exact hu.cd.comp (contDiff_revT P)
  per _ := hu.per _

end

theorem profile_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (hu : Profile k u) :
    Profile k (fun t => u (-t)) := by
  rw [show (fun t => u (-t)) = revertTime 0 u by funext t; exact congrArg _ (zero_sub _).symm]
  exact profile_revertTime _ hu

theorem periodic_reverse {E : Type*} {u : ℝ → E} (hu : Function.Periodic u P) :
    Function.Periodic (fun t => u (-t)) P := by
  intro t
  change u (-(t + P)) = u (-t)
  rw [neg_add, ← sub_eq_add_neg]
  exact hu.sub_eq _

/-! ## Local coefficient profiles -/

theorem contDiff_flipA {n : ℕ∞ω} : ContDiff ℝ n flipA :=
  contDiff_matrix.mpr fun i m => contDiff_const.mul
    (contDiff_matrix.mp contDiff_id i m)

section profiles
variable [Fintype I]

section
variable {a : Ground (Mat 4 4)}

theorem periodic_divA (h : Function.Periodic a P) :
    Function.Periodic (divA a) P := by
  intro t
  change (fun x j => ∑ i, (a.j1 (t + P) x).2 i i j) = _
  rw [periodic_j1 h]
  rfl

theorem profile_divA (h : Profile (k + 1) a) : Profile k (divA a) := by
  exact h.j1.comp (g := fun v j => ∑ i, v.2 i i j) (contDiff_pi.mpr fun j =>
    ContDiff.sum fun i _ => contDiff_matrix.mp (contDiff_pi.mp contDiff_snd i) i j)

private theorem profile_div_stem [DecidableEq I] (h : Profile (k + 1) a) :
    Profile k (fun t x i => divA a t x i • (1 : Matrix I I ℝ)) :=
  (profile_divA h).comp (g := fun z i => z i • 1)
    (contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).smul contDiff_const)

end

namespace DivLC
variable {q : DivLC I}

theorem Nice.of_le (h : q.Nice P k) (hj : j ≤ k) : q.Nice P j :=
  ⟨h.profileA.of_le hj, h.profileB.of_le hj, h.profileC.of_le hj,
   h.periodicA, h.periodicB, h.periodicC⟩

theorem Nice.profile_divB (h : q.Nice P (k + 1)) : Profile k q.divB :=
  h.profileB.j1.comp (g := fun v => ∑ i, v.2 i i)
    (ContDiff.sum fun i _ => contDiff_pi.mp (contDiff_pi.mp contDiff_snd i) i)

theorem Nice.periodic_divB (h : q.Nice P k) : Function.Periodic q.divB P := by
  intro t
  change (fun x => ∑ i, (q.b.j1 (t + P) x).2 i i) = _
  rw [periodic_j1 h.periodicB]
  rfl

theorem Nice.adj (h : q.Nice P (k + 1)) : q.adj.Nice P k where
  profileA := h.profileA.of_le le_self_add
  profileB := (h.profileB.of_le le_self_add).comp (g := fun z i => -(z i)ᵀ)
    (contDiff_pi.mpr fun i => (contDiff_apply ℝ _ i).matrix_transpose.neg)
  profileC := ((h.profileC.of_le le_self_add).sub h.profile_divB).comp
    (contDiff_id.matrix_transpose)
  periodicA := h.periodicA
  periodicB t := by unfold DivLC.adj; dsimp; rw [h.periodicB]
  periodicC t := by unfold DivLC.adj; dsimp; rw [h.periodicC, h.periodic_divB]

theorem Nice.flip (h : q.Nice P k) : q.flip.Nice P k where
  profileA := profile_reverse (h.profileA.comp contDiff_flipA)
  profileB := profile_reverse (h.profileB.comp (g := fun z i => revSign i • z i)
    (contDiff_pi.mpr fun i => (contDiff_const (c := revSign i)).smul (contDiff_apply ℝ _ i)))
  profileC := profile_reverse h.profileC
  periodicA := periodic_reverse (u := fun t x => flipA (q.a t x))
    fun t => by dsimp; rw [h.periodicA]
  periodicB := periodic_reverse (u := fun t x i => revSign i • q.b t x i)
    fun t => by dsimp; rw [h.periodicB]
  periodicC := periodic_reverse h.periodicC

theorem Nice.back (h : q.Nice P (k + 1)) : q.back.Nice P k :=
  h.adj.flip

variable [DecidableEq I]

theorem Nice.profile_lc_add (h : q.Nice P k) (ha : Profile (k + 1) q.a) :
    Profile k q.lc :=
  h.profileA.prodMk ((h.profileB.add (profile_div_stem ha)).prodMk h.profileC)

theorem Nice.profile_lc (h : q.Nice P (k + 1)) : Profile k q.lc :=
  (h.of_le le_self_add).profile_lc_add h.profileA

theorem Nice.profile_lc_back (h : q.Nice P (k + 1)) :
    Profile k q.back.lc :=
  h.back.profile_lc_add h.flip.profileA

theorem Nice.periodic_lc (h : q.Nice P k) : Function.Periodic q.lc P := by
  intro t
  funext x
  unfold lc
  rw [h.periodicA, h.periodicB, h.periodicC, periodic_divA h.periodicA]

end DivLC

theorem nice_toDiv [DecidableEq I] {L : Ground (LC I ℝ)}
    (h : Profile (k + 1) L) (hp : Function.Periodic L P) :
    (toDiv L).Nice P k := by
  have ha := h.comp contDiff_fst
  have ha' : Function.Periodic (fun t x => (L t x).a) P := fun t => by dsimp; rw [hp]
  have h' : Profile k L := h.of_le le_self_add
  refine ⟨ha.of_le le_self_add, (h'.comp contDiff_snd.fst).sub (profile_div_stem ha),
    h'.comp contDiff_snd.snd, ha', fun t => ?_, fun t => ?_⟩ <;>
    (unfold toDiv; dsimp; rw [hp])
  rw [periodic_divA ha']

section
variable {a : Ground (Mat 4 4)} {t : ℝ} {x : V 3}

theorem pd_flipA (ha : DifferentiableAt ℝ a.uncurry (tx (-t) x)) (i : Fin 4) :
    pd i (Ground.uncurry (fun t x => flipA (a (-t) x))) (tx t x) =
      revSign i • flipA (pd i a.uncurry (tx (-t) x)) := by
  let z := tx t x
  have e : revT 0 z = tx (-t) x := by rw [revT_tx, zero_sub]
  have h : DifferentiableAt ℝ (flipA ∘ a.uncurry) (revT 0 z) :=
    e.symm ▸ (contDiff_flipA.differentiable (n := 1) (by decide) _).comp _ ha
  rw [show Ground.uncurry (fun t x => flipA (a (-t) x))
      = (flipA ∘ a.uncurry) ∘ revT 0 by funext p; simp [revT, Ground.uncurry],
      pd_revT _ h]
  rw [e] at h ⊢
  congr 1
  ext j l
  rw [← pd_matrix_elem h]
  change pd i ((revSign j * revSign l) • (fun u => a.uncurry u j l)) _ = _
  rw [pd_const_smul, pd_matrix_elem ha]
  rfl

theorem divA_flipA (ha : DifferentiableAt ℝ a.uncurry (tx (-t) x)) (i : Fin 4) :
    divA (fun t x => flipA (a (-t) x)) t x i = revSign i * divA a (-t) x i := by
  unfold divA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_flipA ha]
  change revSign j * (revSign j * revSign i * _) = revSign i * _
  rw [← mul_assoc, ← mul_assoc, revSign_mul, one_mul]

end

end profiles

theorem DivLC.flip_lc_b [DecidableEq I] {q : DivLC I} {t : ℝ} {x : V 3}
    (h : DifferentiableAt ℝ q.a.uncurry (tx (-t) x)) (i : Fin 4) :
    (q.flip.lc t x).b i = revSign i • (q.lc (-t) x).b i := by
  change revSign i • q.b (-t) x i +
    divA (fun t x => flipA (q.a (-t) x)) t x i • 1 = revSign i • (_ + _)
  rw [divA_flipA h, mul_smul, smul_add]

/-! ## Feedback profiles -/

section
variable {p : ℝ} {E : Type*} [Zero E] {u : Ground E}

private theorem slab_reflect (hP : 0 < P) {t : ℝ}
    (ht : 0 < -t - slabNo P (-t) * P) :
    t - slabNo P t * P = P - (-t - slabNo P (-t) * P) := by
  rw [show slabNo P t = -(slabNo P (-t)) - 1 by
    apply (slabNo_eq_iff hP).mpr
    push_cast
    constructor
    · linarith only [lt_slabNo_add hP (-t)]
    · linarith only [ht]]
  push_cast
  ring

theorem early_reverse (h : Late P p u) (hP : 0 < P) (hp : 0 < p) :
    Early P p (fun t => u (-t)) := by
  intro t x hx
  obtain ⟨h₁, h₂⟩ := h _ x hx
  rw [slab_reflect hP (lt_of_lt_of_le (by positivity) h₁)]
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem late_reverse (h : Early P p u) (hP : 0 < P) (hp : 0 < p) :
    Late P p (fun t => u (-t)) := by
  intro t x hx
  obtain ⟨h₁, h₂⟩ := h _ x hx
  rw [slab_reflect hP (hp.trans_le h₁)]
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem footprint_reverse {Y : Set (V 3)}
    (h : footprint u ⊆ sp ⁻¹' Y) : footprint (fun t => u (-t)) ⊆ sp ⁻¹' Y := by
  rintro z ⟨hz, hx⟩
  have hr : revT 0 z ∈ tsupport u.uncurry := by
    rw [show (fun t => u (-t)) = revertTime 0 u by
      funext t; exact congrArg _ (zero_sub _).symm, uncurry_revertTime] at hz
    exact closure_minimal (s := Function.support (u.uncurry ∘ revT 0))
      (fun y hy => show revT 0 y ∈ tsupport u.uncurry from subset_closure hy)
       ((isClosed_tsupport u.uncurry).preimage
        (contDiff_revT 0 (n := 0)).continuous) hz
  have hsp : sp (revT 0 z) = sp z := sp_tx ..
  rw [mem_preimage, ← hsp]
  exact h ⟨hr, by rwa [mem_preimage, hsp]⟩

end

namespace FIR
variable {d d' : FIR I} {Ω Ω' : Set (V 4)} {r s : ℝ} {X : Set (V 3)}

theorem Held.mono (h : d.Held Ω) (hs : Ω ⊆ Ω') : d.Held Ω' :=
  ⟨fun i => (h.sensor i).trans hs, fun i => (h.sender i).trans hs⟩

theorem Held.back (h : d.Held (actRegion r X)) : d.back.Held (actRegion r X) :=
  let S := {x | rad x < r ∧ x ∉ X}
  ⟨fun i => footprint_reverse (Y := S) (h.sender i),
   fun i => footprint_reverse (Y := S) (h.sensor i)⟩

theorem Held.grow (h : d.Held (actRegion r X)) (hrs : r ≤ s) :
    d.Held (actRegion s ∅) :=
  h.mono fun _ hx => ⟨hx.1.trans_le hrs, notMem_empty _⟩

variable [Fintype I] {C ε : ℝ}

theorem Nice.of_le (h : d.Nice P k) (hj : j ≤ k) : d.Nice P j :=
  ⟨fun i => (h.profileSensor i).of_le hj, fun i => (h.profileSender i).of_le hj,
    h.periodicSensor, h.periodicSender, h.early, h.late, h.zero⟩

theorem Nice.back (h : d.Nice P k) (hP : 0 < P) : d.back.Nice P k where
  profileSensor i := profile_reverse (h.profileSender i)
  profileSender i := profile_reverse (h.profileSensor i)
  periodicSensor i := periodic_reverse (h.periodicSender i)
  periodicSender i := periodic_reverse (h.periodicSensor i)
  early i := (h.late i).imp fun _ hp => ⟨hp.1, early_reverse hp.2 hP hp.1⟩
  late i := (h.early i).imp fun _ hp => ⟨hp.1, late_reverse hp.2 hP hp.1⟩
  zero i hi := ⟨funext fun t => congrFun (h.zero i hi).2 (-t),
    funext fun t => congrFun (h.zero i hi).1 (-t)⟩

theorem Close.back (h : d.Close d' ε) : d.back.Close d'.back ε :=
  ⟨h.count, fun i t => h.sender i (-t), fun i t => h.sensor i (-t)⟩

theorem Bounded.mono (h : d.Bounded C) (he : C ≤ ε) : d.Bounded ε :=
  ⟨h.count.trans he, fun i t x => (h.sensor i t x).trans he,
    fun i t x => (h.sender i t x).trans he⟩

theorem Bounded.back (h : d.Bounded C) : d.back.Bounded C :=
  ⟨h.count, fun i t => h.sender i (-t), fun i t => h.sensor i (-t)⟩

theorem Bounded.nonneg (h : d.Bounded C) : 0 ≤ C :=
  (Nat.cast_nonneg _).trans h.count

theorem Bounded.close (h : d.Bounded C) (he : d.Close d' ε) : d'.Bounded (ε + C) where
  count := by
    rw [he.count]
    exact h.count.trans (le_add_of_nonneg_left ((norm_nonneg _).trans (he.sensor 0 0 0)))
  sensor i t x :=
    (norm_le_norm_sub_add ..).trans (add_le_add (he.sensor i t x) (h.sensor i t x))
  sender i t x :=
    (norm_le_norm_sub_add ..).trans (add_le_add (he.sender i t x) (h.sender i t x))

universe u

private theorem profile_bounded {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ground E} (h : Profile k f) (hp : Function.Periodic f P) (hP : 0 < P) :
    ∃ C : ℝ, ∀ t x, ‖f t x‖ ≤ C := by
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + P)).prod isCompact_cube
  obtain ⟨C,hC⟩ := (hk.image (continuous_fst.tx continuous_snd)).exists_bound_of_continuousOn
    h.cd.continuous.continuousOn
  refine ⟨C, fun t x => ?_⟩
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico hP t 0).exists
  obtain ⟨n,hn⟩ := cube_shift x
  simpa only [uncurry_tx, hp.zsmul m t, h.per t x n] using
    hC _ ⟨(t + m • P, _), ⟨Ico_subset_Icc_self hm, hn⟩, rfl⟩

theorem Nice.bounded (h : d.Nice P k) (hP : 0 < P) : ∃ C, d.Bounded C := by
  choose b hb using fun i => profile_bounded (h.profileSensor i) (h.periodicSensor i) hP
  choose c hc using fun i => profile_bounded (h.profileSender i) (h.periodicSender i) hP
  let s := Finset.range d.count
  obtain ⟨C,hC⟩ := (insert (d.count : ℝ) (s.image b ∪ s.image c)).exists_le
  have hcount := hC _ (Finset.mem_insert_self ..)
  refine ⟨C, hcount, fun i t x => ?_, fun i t x => ?_⟩ <;> by_cases hi : d.count ≤ i
  · simpa only [(h.zero i hi).1, Pi.zero_apply, norm_zero] using (Nat.cast_nonneg _).trans hcount
  · exact (hb i t x).trans (hC _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (not_le.mp hi))))))
  · simpa only [(h.zero i hi).2, Pi.zero_apply, norm_zero] using (Nat.cast_nonneg _).trans hcount
  · exact (hc i t x).trans (hC _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (not_le.mp hi))))))

theorem Nice.timed (h : d.Nice P k) :
    ∃ p > 0, (d.toDelay P).Timed p := by
  choose a ha ea using h.early
  choose b hb lb using h.late
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.range (d.count + 1))
    (fun i => min (a i) (b i)) ⟨d.count, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  refine ⟨_, lt_min (ha j) (hb j), fun i => ?_, fun i => ?_⟩
  · suffices Early P (min (a j) (b j)) (d.sensor i) from this.of_zero fun t x e =>
      Prod.ext e rfl
    rcases le_or_gt i d.count with hi|hi
    · exact (ea i).mono ((hj i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        (min_le_left ..))
    · rw [(h.zero i hi.le).1]
      exact Early.zero
  · change Late _ _ (d.sender i)
    rcases le_or_gt i d.count with hi|hi
    · exact (lb i).mono ((hj i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        (min_le_right ..))
    · rw [(h.zero i hi.le).2]
      exact Late.zero

theorem Nice.profileDelay (h : d.Nice P k) (i : ℕ) :
    Profile k ((d.toDelay P).sensor i) :=
  (h.profileSensor i).prodMk Profile.zero

theorem Nice.periodicDelay (h : d.Nice P k) (i : ℕ) :
    Function.Periodic ((d.toDelay P).sensor i) P :=
  fun t => funext fun x => Prod.ext (congrFun (h.periodicSensor i t) x) rfl

end FIR

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
