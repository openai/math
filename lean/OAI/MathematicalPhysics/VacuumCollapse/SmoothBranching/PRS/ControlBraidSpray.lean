module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import Mathlib.Topology.UnitInterval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.CycDensity
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# A spray on the road

For preparing the WKB construction: smooth an evolving family of
Cartesian fields with a prescribed accuracy. At road joints we must
heed the *shorter* echo period but the *higher* regularity requirement;
we arrange this directly. Use both for geometry and auxiliary fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

noncomputable section

open Cyl
open scoped ContDiff Topology

/-- A jointly continuous spray, smoothing a raw path at precision `exp(-K)`. -/
public structure Spray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (pitch : ℕ → ℕ)
    (raw : ℕ → unitInterval → V 4 → E)
    (g : ℕ → unitInterval → ℝ → V 4 → E) : Prop where
  join (n : ℕ) (K : ℝ) : g n 1 K = g (n+1) 0 K
  echo (n t K) : Echo (pitch n) (g n t K)
  smooth (n t K) : IsCd ∞ (g n t K)
  cont (j n t K) : (cdGauge j).Tendsto (fun z : unitInterval × ℝ => g n z.1 z.2) (𝓝 (t,K)) (g n t K)
  error (n t K) : cdGauge (k+n) (g n t K - raw n t) (Real.exp (-K))

open Set Filter

/-!
We use continuous selection in the product of all the gauge spaces,
with diagonal constraints. This handles gluing at knees and continuity of
the approximation in the finer topology. The local selections entering
the theorem are simply constants.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Album (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ j : ℕ, (cdGauge_valid (n := 4) (E := E) j).Space

private def acceptable (p k : ℕ) (f : V 4 → E) (ε : ℝ) (a : Album E) : Prop :=
  (∀ j, (a j).val = (a 0).val) ∧
    Echo p (a 0).val ∧ IsCd ∞ (a 0).val ∧ cdGauge k ((a 0).val - f) ε

private theorem convex_ball {F : Type} [AddCommGroup F] [Module ℝ F]
    {p : Gauge F} (hp : p.Valid) (f : F) (ε : ℝ) :
    Convex ℝ {x | p (x - f) ε} := by
  intro x hx y hy a b ha hb hab
  have h := hp.add (hp.smul a hx) (hp.smul b hy)
  rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul,
    smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul] at h
  exact h

private theorem convex_acceptable (p k : ℕ) (f : V 4 → E) (ε : ℝ) :
    Convex ℝ {a | acceptable p k f ε a} := by
  rintro a ⟨da, ea, sa, ha⟩ b ⟨db, eb, sb, hb⟩ α β hα hβ h
  refine ⟨fun j => ?_, ?_, (sa.const_smul α).add (sb.const_smul β),
    convex_ball (cdGauge_valid k) f ε ha hb hα hβ h⟩
  · change α • (a j).val + β • (b j).val = _
    rw [da, db]; rfl
  · exact (ea.prodMk eb).post fun x => α • x.1 + β • x.2

private theorem accept_one [CompleteSpace E] {p k : ℕ} {f : V 4 → E} {ε : ℝ}
    (hp : 0 < p) (he : Echo p f) (hm : (cdGauge k).mem f) (hε : 0 < ε) :
    ∃ a, acceptable p k f ε a := by
  obtain ⟨_, hf⟩ := hm
  let x := Cyc.of hp he hf.isCd
  obtain ⟨y, hxy, hy⟩ := Metric.dense_iff.mp (Cyc.dense_smooth hp) x ε hε
  change IsCd ∞ y.val at hy
  refine ⟨(fun j => ⟨y.val, y.echo.cd_mem hp (hy.of_le (WithTop.coe_le_coe.mpr le_top))⟩),
    fun _ => rfl, y.echo, hy, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have approx := (y - x).norm_le.mp hxy.le
  rw [Cyc.val_sub, show x.val = f from Cyc.val_of ..] at approx
  exact approx

/- Use a real coordinate along the road with one segment per unit interval. -/

private def strip (n : ℕ) : Set ℝ := Icc n ((n+1 : ℕ) : ℝ)

private def tick (n : ℕ) (x : ℝ) : unitInterval := projIcc 0 1 zero_le_one (x - n)

private theorem eventually_strip (x : ℝ × ℝ) {P : ℕ → ℝ × ℝ → Prop}
    (h : ∀ n, x.1 ∈ strip n → ∀ᶠ y in 𝓝 x, P n y) :
    ∀ᶠ y in 𝓝 x, ∀ n, y.1 ∈ strip n → P n y := by
  obtain ⟨N, hN⟩ := exists_nat_gt x.1
  have hn : ∀ᶠ y in 𝓝 x, ∀ n ∈ Iic N, y.1 ∈ strip n → P n y := by
    refine (eventually_all_finite (finite_Iic _)).mpr fun n _ => ?_
    by_cases hx : x.1 ∈ strip n
    · exact (h n hx).mono fun _ hy _ => hy
    · have hf : IsClosed (strip n) := isClosed_Icc
      exact ((hf.preimage continuous_fst).isOpen_compl.eventually_mem hx).mono fun _ hy h' =>
        (hy h').elim
  filter_upwards [hn, continuousAt_fst.eventually (gt_mem_nhds hN)] with y hn hN n hy
  exact hn n (Nat.cast_le.mp (hy.1.trans hN.le)) hy

private theorem strip_match {F : Type}
    {pitch : ℕ → ℕ} {raw : ℕ → unitInterval → F}
    (hd : ∀ n, pitch n ∣ pitch (n+1)) (hj : ∀ n, raw n 1 = raw (n+1) 0)
    {x : ℝ} {m n : ℕ} (h : m ≤ n) (hm : x ∈ strip m) (hn : x ∈ strip n) :
    pitch m ∣ pitch n ∧ raw m (tick m x) = raw n (tick n x) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨dvd_refl _, rfl⟩
  have he : m+1 = n := le_antisymm h (Nat.cast_le.mp (hn.1.trans hm.2))
  subst n
  rw [hm.2.antisymm hn.1, tick, tick, sub_self, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, projIcc_right, projIcc_left]
  exact ⟨hd _, hj _⟩

private def test (k : ℕ) (pitch : ℕ → ℕ) (raw : ℕ → unitInterval → V 4 → E)
    (x ε : ℝ) (a : Album E) : Prop :=
  ∀ n, x ∈ strip n → acceptable (pitch n) (k+n) (raw n (tick n x)) ε a

variable {k : ℕ} {pitch : ℕ → ℕ} {raw : ℕ → unitInterval → V 4 → E}

/- Feasibility at a point: combine the shortest period and highest level. -/

private theorem test_here [CompleteSpace E]
    (hp : ∀ n, 0 < pitch n) (hd : ∀ n, pitch n ∣ pitch (n+1))
    (hj : ∀ n, raw n 1 = raw (n+1) 0) (he : ∀ n t, Echo (pitch n) (raw n t))
    (hm : ∀ n t, (cdGauge (k+n)).mem (raw n t))
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, test k pitch raw x ε a := by
  let s := {n | x ∈ strip n}
  by_cases hs : s.Nonempty
  · obtain ⟨N, hN⟩ := exists_nat_gt x
    have hb : BddAbove s := ⟨N, fun _ hn => Nat.cast_le.mp (hn.1.trans hN.le)⟩
    have h₀ := Nat.sInf_mem hs
    have h₁ := Nat.sSup_mem hs hb
    have hx := hm (sSup s) (tick (sSup s) x)
    rw [← (strip_match hd hj (Nat.sInf_le h₁) h₀ h₁).2] at hx
    obtain ⟨a, da, ea, sa, ha⟩ := accept_one (hp (sInf s)) (he _ _) hx hε
    refine ⟨a, fun n hn => ?_⟩
    obtain ⟨hdvd, heq⟩ := strip_match hd hj (Nat.sInf_le (show n ∈ s from hn)) h₀ hn
    rw [← heq]
    exact ⟨da, ea.of_dvd hdvd, sa, CdBall.lower ha (Nat.add_le_add_left (le_csSup hb hn) k)⟩
  · exact ⟨0, fun n hn => (hs ⟨n, hn⟩).elim⟩

/- Hence local constant selections (slack plus continuity). -/

private theorem test_near
    (hc : ∀ n t, (cdGauge (k+n)).Tendsto (raw n) (𝓝 t) (raw n t))
    {r : ℝ × ℝ → ℝ} (hr : Continuous r) {x : ℝ × ℝ} {ε : ℝ} (hle : ε < r x)
    {a : Album E} (ha : test k pitch raw x.1 ε a) :
    ∀ᶠ y in 𝓝 x, test k pitch raw y.1 (r y) a := by
  obtain ⟨r', h₀, h₁⟩ := exists_between hle
  unfold test
  refine eventually_strip x fun n hn => ?_
  obtain ⟨da, ea, sa, hb⟩ := ha n hn
  have ht : Continuous fun y : ℝ × ℝ => tick n y.1 :=
    continuous_projIcc.comp (continuous_fst.sub continuous_const)
  filter_upwards [ht.continuousAt.eventually (hc n _ _ (sub_pos.mpr h₀)),
    hr.continuousAt.eventually (lt_mem_nhds h₁)] with y hy hr'
  have bound := (cdGauge_valid _).sub hb hy
  rw [sub_sub_sub_cancel_right, add_sub_cancel] at bound
  exact ⟨da, ea, sa, CdBall.mono bound hr'.le⟩

/-- By continuous selection we can extend the smoothing to the entire path,
including joints where period or regularity change. -/
public theorem SprayAPI.exists_spray [CompleteSpace E]
    (k : ℕ) (pitch : ℕ → ℕ) (raw : ℕ → unitInterval → V 4 → E)
    (hp : ∀ n, 0 < pitch n) (hd : ∀ n, pitch n ∣ pitch (n+1))
    (hj : ∀ n, raw n 1 = raw (n+1) 0) (he : ∀ n t, Echo (pitch n) (raw n t))
    (hm : ∀ n t, (cdGauge (k+n)).mem (raw n t))
    (hc : ∀ n t, (cdGauge (k+n)).Tendsto (raw n) (𝓝 t) (raw n t)) :
    ∃ g, Spray k pitch raw g := by
  obtain ⟨f, hf⟩ : ∃ f : C(ℝ × ℝ, Album E),
      ∀ x, test k pitch raw x.1 (Real.exp (-x.2)) (f x) := by
    refine exists_continuous_forall_mem_convex_of_local_const
      (t := fun x : ℝ × ℝ => {a | test k pitch raw x.1 (Real.exp (-x.2)) a}) ?_ ?_
    · intro x a ha b hb α β hα hβ h n hn
      exact convex_acceptable _ _ _ _ (ha n hn) (hb n hn) hα hβ h
    · intro x
      obtain ⟨_, h₀, h₁⟩ := exists_between (Real.exp_pos (-x.2))
      obtain ⟨a, ha⟩ := test_here hp hd hj he hm x.1 h₀
      exact ⟨a, test_near hc continuous_snd.neg.rexp h₁ ha⟩
  let F (n : ℕ) (t : unitInterval) (K : ℝ) := f (n + t, K)
  have hF (n : ℕ) (t : unitInterval) (K : ℝ) :
      acceptable (pitch n) (k+n) (raw n t) (Real.exp (-K)) (F n t K) := by
    have hn : (n : ℝ) + t ∈ strip n := by
      simp only [strip, Nat.cast_add, Nat.cast_one, mem_Icc, add_le_add_iff_left]
      exact ⟨le_add_of_nonneg_right t.property.1, t.property.2⟩
    have ht : tick n (n + t) = t := by
      rw [tick, add_sub_cancel_left, projIcc_of_mem _ t.property]
    simpa only [ht] using hf (n + t, K) n hn
  refine ⟨fun n t K => (F n t K 0).val,
    { join := fun n K => by simp [F]
      echo := fun n t K => (hF n t K).2.1
      smooth := fun n t K => (hF n t K).2.2.1
      error := fun n t K => (hF n t K).2.2.2
      cont := fun j n t K => ?_ }⟩
  have hj : Continuous fun z : unitInterval × ℝ => F n z.1 z.2 j :=
    (continuous_apply j).comp (f.continuous.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  have ht := (cdGauge_valid _).tendsto_iff.mp (hj.tendsto (t,K))
  simpa only [show ∀ u v, (F n u v j).val = _ from fun u v => (hF n u v).1 j] using ht

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
