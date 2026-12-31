module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Ray
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Persistence of transport decay

`persist_decay`: Decay on a periodic spacetime domain persists
under singular perturbations; cf. V L7.3 (last paragraph). Potential
doesn't affect ray transports; we ask for contrast only after erasing
it on both sides. This is also convenient for applications with
potential included in the contrast (`contrast_erase`).

* On each fixed block, take unit-covector-normalized rays staying in
  the domain. Compactness and ray/transport convergence
  (`Contrast.transport`) give convergence to a reference transport
  (in the ultrafilter sense) — `leg_limit`.
* Hence contraction over sufficiently long blocks. For arbitrarily many
  turns, shift & restart the transport by periodicity; use block lengths
  ranging between N and 2N to absorb the remainder (`Bound.add`,
  `of_blocks`). No separate short-time estimate needed.

Here decay means uniform convergence to zero of transports over n
periods along staying rays, n tending to infinity (`Aug.Decay`);
working one level at a time. `decay_congr`: depends only on the
equation on the domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Wave Aug
open Ray (Phase event)
open scoped Accelerate Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {K : Scale}
variable {D : Set (X 4)} {L B : LinearEq ι}
variable {a : ℋ (LinearEq ι)} {P j : ℝ}

lemma contrast_erase (h : Contrast K D a L) :
    Contrast K D (noPot a) (noPot L) := by
  refine contrast_iff.mpr fun p => ?_
  obtain ⟨z, hz, hu⟩ := contrast_iff.mp h p
  refine ⟨z, hz, fun x hx xc => ?_⟩
  have g := hu x hx xc
  refine ⟨g.fst, Pw.prodMk g.snd.fst (Pw.pi ?_)⟩
  rintro (_ | i)
  · refine Pw.zero.congr (Ev.all ?_)
    intro
    change 0 = (_ : ℝ) • (0 - (0 : ι → ι → ℝ))
    rw [sub_self, smul_zero]
  · exact g.snd.snd.eval (some i)

variable {e : Bool} {s t : ℝ} {z : Phase 3}

namespace Leg

lemma stays (h : Leg D L e s t z) : Stays D L.prin s t e z :=
  ⟨h.tr.start_ne, h.tr.flows, fun r hr => h.here r (Icc_subset_uIcc hr)⟩

lemma of_stays (h : Stays D L.prin s t e z) (hl : Article D P 2 L) (ht : s ≤ t) :
    Leg D L e s t z := by
  obtain ⟨-, hf, h⟩ := h
  rw [← uIcc_of_le ht] at h
  exact ⟨.of_flows hf (fun r hr => hl.smooth _ (h r hr)) (fun r hr => hl.good _ (h r hr)), h⟩

variable [DecidableEq ι]

lemma move (h : Leg D L e s t z) (v : ℝ) (hb : COn 2 B D)
    (he : ∀ x ∈ D, x + X.cons v 0 ∈ D ∧ see B (x + X.cons v 0) = see L x) (j : ℝ) :
    Leg D B e (s+v) (t+v) z ∧
    weightedTransport B e j (s+v) (t+v) z = weightedTransport L e j s t z := by
  have g := h.tr.shift (M := B) v 0 fun r hr => by
    obtain ⟨hx, he⟩ := he _ (h.here r hr)
    obtain ⟨hv, hd⟩ := Prod.mk.inj he
    have hg := hb _ hx
    exact ⟨hg.lower (by decide), hg.fst, congrArg Coeff.p hv, hd, congrArg Coeff.b hv⟩
  simp only [add_zero, Prod.mk.eta] at g
  refine ⟨⟨g.1, ?_⟩, (g.2 t right_mem_uIcc).2.2 j⟩
  intro r
  obtain ⟨r, rfl⟩ : ∃ r', r = r'+v := ⟨_, (sub_add_cancel _ _).symm⟩
  intro hr
  replace hr : r ∈ uIcc s t := by simpa [mem_uIcc] using hr
  rw [(g.2 r hr).1, event, ← add_zero (traj ..).1, X.cons_add]
  exact (he _ (h.here r hr)).1

end Leg

lemma Article.lower {k k' : ℕ} (h : Article D P k L) (hk : k' ≤ k) :
    Article D P k' L :=
  ⟨h.smooth.lower (by exact_mod_cast hk), h.periodic, h.good⟩

lemma per_n {α : Type*} {f : X 4 → α} (hp : Function.Periodic f (X.cons P 0)) (n : ℕ) :
    Function.Periodic f (X.cons ((n : ℝ) * P) 0) := by
  have h : X.cons ((n : ℝ) * P) 0 = n • X.cons P (0 : X 3) := by
    simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using X.cons_smul n P (0 : X 3)
  rw [h]
  exact hp.nsmul n

variable [DecidableEq ι]

theorem decay_congr (hd : Posture D P) (hl : Article D P 2 L)
    (hb : Article D P 2 B) (he : EqOn L B D) (h : Decay D P L j) :
    Decay D P B j := by
  intro ε hε
  refine (h ε hε).mono fun n hn e z hz => ?_
  have g := (Leg.of_stays hz hb (mul_nonneg (by positivity) hd.pos.le)).move
    0 hl.smooth (fun x hx => by
      have m := match_on hd.unique (hl.smooth.lower (by decide)) (hb.smooth.lower (by decide)) he hx
      simpa using And.intro hx m) j
  simp only [add_zero] at g
  rw [← g.2]
  exact hn e z g.1.stays

def size (ι : Type) [Fintype ι] : ℝ := max 1 (Fintype.card ι)

omit [DecidableEq ι] in
lemma size_one : 1 ≤ size ι := le_max_left ..

omit [DecidableEq ι] in
lemma cost_mul (A B : Matrix ι ι ℝ) :
    size ι * ‖A*B‖ ≤ (size ι * ‖A‖) * (size ι * ‖B‖) := by
  rw [mul_assoc, mul_left_comm ‖A‖]
  have hs : 0 ≤ size ι := zero_le_one.trans size_one
  apply mul_le_mul_of_nonneg_left _ hs
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  calc
    _ ≤ ∑ k : ι, ‖A‖ * ‖B‖ :=
      norm_sum_le_of_le _ fun k _ => (norm_mul_le ..).trans (mul_le_mul
        (Matrix.norm_entry_le_entrywise_sup_norm ..) (Matrix.norm_entry_le_entrywise_sup_norm ..)
        (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, size]
      exact mul_le_mul_of_nonneg_right (le_max_right ..)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Transport bound (using size factor to get submultiplicativity
for the elementwise norm). -/
def Bound (D : Set (X 4)) (P : ℝ) (L : LinearEq ι) (j : ℝ) (n : ℕ) (r : ℝ) :=
  ∀ e z, Leg D L e 0 (n*P) z → size ι * ‖weightedTransport L e j 0 (n*P) z‖ ≤ r

lemma Bound.add (hd : Posture D P) (hl : Article D P 2 L)
    {n m : ℕ} {r s : ℝ} (hn : Bound D P L j n r) (hm : Bound D P L j m s) :
    Bound D P L j (n+m) (r*s) := by
  intro e z h
  have tn := mul_nonneg (Nat.cast_nonneg n) hd.pos.le
  have tm := mul_nonneg (Nat.cast_nonneg m) hd.pos.le
  simp only [Nat.cast_add, add_mul] at h ⊢
  have cut := mem_uIcc_of_le tn (le_add_of_nonneg_right tm)
  rw [← (h.mono cut).tr.weight_change h.tr, mul_comm r s]
  have f := hn e z (h.mono cut)
  have g := (h.cut cut).move (-(n*P)) hl.smooth (fun x hx => by
    rw [show X.cons (-(n*P)) (0 : X 3) = -X.cons (n*P) 0 by simpa using X.cons_neg (n*P) (0 : X 3)]
    have hD := (per_n hd.per n).neg x
    have hv := (per_n hl.periodic n).neg
    exact ⟨hD.mpr hx, periodic_see hv x⟩) j
  rw [add_right_comm, add_neg_cancel, zero_add] at g
  refine (cost_mul ..).trans ?_
  rw [← g.2]
  have hs : 0 ≤ size ι := zero_le_one.trans size_one
  have e' := hm _ _ g.1
  exact mul_le_mul e' f (by positivity) (le_trans (by positivity) e')

lemma of_blocks (hd : Posture D P) (hl : Article D P 2 L)
    {N : ℕ} (hN : 0 < N) (h : ∀ n ∈ Icc N (2*N), Bound D P L j n (1/2)) :
    Decay D P L j := by
  have mult (r : ℕ) (hr : r < N) (k : ℕ) :
      Bound D P L j (r+N*(k+1)) ((1/2)^(k+1)) := by
    induction k with
    | zero => simpa using h (r+N) ⟨by omega, by omega⟩
    | succ k ih =>
        rw [mul_add N (k+1), mul_one, ← add_assoc, pow_succ]
        exact Bound.add hd hl ih (h N ⟨le_rfl, by omega⟩)
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop ((m+1)*N)] with n hn e z hz
  have hm' := (Nat.le_div_iff_mul_le hN).mpr hn
  have h' : Bound D P L j n ((1/2)^(n/N)) := by
    have g := mult (n%N) (Nat.mod_lt n hN) (n/N - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.mod_add_div] at g
  exact (le_mul_of_one_le_left (norm_nonneg _) size_one).trans
    ((h' e z (.of_stays hz hl (mul_nonneg (by positivity) hd.pos.le))).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hm')).trans hm.le))

lemma leg_limit (hd : Posture D P) (hl : Article D P 2 L) (ha : Ev (Article D P 2 a))
    (hc : Contrast K D (noPot a) (noPot L)) (ht : s ≤ t)
    (z : ℋ (Phase 3)) (hz : Ev (Leg D a e s t z)) (j : ℝ) :
    ∃ Z, Stays D L.prin s t e Z ∧
      Cv (weightedTransport a e j s t z) (weightedTransport L e j s t Z) := by
  let E := D ∩ slab (Icc s t)
  have cp := hd.compact s t
  let w : ℋ (Phase 3) := Ray.dil ‖z.2‖⁻¹ z
  have hv : Ev (Leg E a e s t w ∧
      weightedTransport a e j s t w = weightedTransport a e j s t z ∧
      w ∈ (X.tail '' E) ×ˢ Metric.sphere 0 1) := by
    evt [hz]
    have hne := norm_pos_iff.mpr hz.stays.1
    have h := hz.dil (inv_pos.mpr hne)
    have g : Leg E a e s t w :=
      ⟨h.tr, fun r hr => ⟨h.here r hr, (show r ∈ Icc s t from (uIcc_of_le ht) ▸ hr)⟩⟩
    refine ⟨g, hz.tr.weight_dil (inv_pos.mpr hne) _, ⟨?_, ?_⟩⟩
    · have u := g.here s left_mem_uIcc
      rw [traj_self] at u
      exact ⟨_, u, X.tail_cons ..⟩
    · simpa [w, Ray.dil, norm_smul] using inv_mul_cancel₀ hne.ne'
  obtain ⟨Z, ⟨-, hZ⟩, cv⟩ := exists_cv_mem
    ((cp.image X.continuous_tail).prod (isCompact_sphere ..)) (hv.mono fun h => h.2.2)
  have ne : Z.2 ≠ 0 := by intro h; simp [h] at hZ
  obtain ⟨hf, he, -, hwt⟩ := (contrast_mono hc (V := E) (Ev.all (fun h => h.1))).transport cp
    (ha.mono fun h => ⟨fun x hx => h.smooth x hx.1, fun x hx => h.good x hx.1⟩)
    ⟨fun x hx => hl.smooth x hx.1, fun x hx => hl.good x hx.1⟩ cv_const cv_const cv ne e
    (hv.mono fun h => h.1.tr.flows) (hv.mono fun h => h.1.here)
  exact ⟨Z, ⟨ne, hf, fun r hr => (he r (Icc_subset_uIcc hr)).1⟩,
    (hwt j j cv_const).congr_ev (hv.mono fun h => h.2.1)⟩

/-- Decay over many turns persists under singular perturbations. -/
theorem persist_decay (hd : Posture D P) (hl : Article D P 2 L) (ha : Ev (Article D P 2 a))
    (hc : Contrast K D (noPot a) (noPot L)) (h : Decay D P L j) :
    Ev (Decay D P a j) := by
  have hs : 0 < size ι := one_pos.trans_le size_one
  obtain ⟨N, hp, hh⟩ : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ e z, Stays D L.prin 0 (n*P) e z →
      ‖weightedTransport L e j 0 (n*P) z‖ ≤ (1/4) / size ι := by
    obtain ⟨N, hn⟩ := eventually_atTop.mp (h ((1/4) / size ι) (by positivity))
    exact ⟨N+1, Nat.succ_pos _, fun n h => hn n (Nat.le_of_lt h)⟩
  suffices g : Ev (∀ n ∈ Icc N (2*N), Bound D P a j n (1/2)) by
    evt [g, ha]
    exact of_blocks hd ha hp g
  apply (eventually_all_finite (finite_Icc ..)).mpr
  intro n hn
  apply eventually_all.mpr
  intro e
  refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
  obtain ⟨Z, hZ, cv⟩ := leg_limit hd hl ha hc (mul_nonneg (Nat.cast_nonneg n) hd.pos.le) z hz j
  refine (cv.norm.const_mul (size ι)).eventually (ge_mem_nhds ?_)
  exact ((le_div_iff₀' hs).mp (hh n hn.1 e Z hZ)).trans_lt (by norm_num)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction
