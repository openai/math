module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.TapeApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Kernel extension

Prove density of the effective anchor poles in the nonnegative
profiles for mass-norm, extend the prior-cut assignment by Lipschitz
continuity, and verify the laws used in [Kernel](../Kernel.lean).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Topology

namespace BSD.P2.Tape.Extend
open H SharedCat Film
open scoped Profile.MassTopology

variable {A : Arith} (T : Tape A) [T.Base] {p q : Profile} {P Q : Pole}

/-- A pole as a profile (forgetting place values). -/
def prof (P : Pole) : Profile where
  toFun z := P (.inr z)
  level' := by obtain ⟨F,hF⟩ := P.exists_atLevel; exact ⟨F,hF.time⟩
  meas _ := P.measurable.comp (measurable_inr.comp (by fun_prop))
  tail := by
    obtain ⟨C,-,h⟩ := P.exists_timeBound
    obtain ⟨D,-,g⟩ := P.exists_bound
    exact Profile.Tail.of_compact ⟨C,fun z hz => (h z hz).le⟩ ⟨D,fun _ => g _⟩

lemma prof_nonneg (h : 0 ≤ P) : 0 ≤ prof P := fun _ => h _

lemma mu_prof (h : P.IsAnchor) : (prof P).mu = P.width :=
  (P.anchor_width.symm.trans (congrArg _ h.anchor_eq))

lemma step_anchor {F : Level} {m : Mesh} (s : Step F m) :
    ∃ P, 0 ≤ P ∧ P.IsAnchor ∧ prof P = s.prof := by
  refine ⟨∑ i ∈ s.supp, s.h i • (m.stripe i).cell.pole, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => smul_nonneg (s.nn i) (TimeCell.pole_nonneg _)
  · exact Pole.IsAnchor.sum fun i _ => (TimeCell.isAnchor _).smul _
  · ext z
    simp only [prof, Pole.sum_apply, Pole.smul_apply, Step.prof, Profile.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TimeCell.pole_inr, Stripe.packet, Profile.smul_apply, TimeCell.profile_apply]
    rfl

lemma approx (hp : 0 ≤ p) :
    ∃ P : ℕ → Pole, (∀ n, 0 ≤ P n) ∧ (∀ n, (P n).IsAnchor) ∧
      Tendsto (fun n => prof (P n)) atTop (𝓝 p) := by
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨s,hs,-⟩ := Profile.exists_steps hp hF Mesh.tendsto_test
  choose P hP aP e using fun n => step_anchor (s n)
  exact ⟨P,hP,aP,hs.congr (fun n => (e n).symm)⟩

lemma prof_sup : prof (P ⊔ Q) = prof P ⊔ prof Q := Profile.ext (fun _ => rfl)

lemma dir_cut (w) (hP : 0 ≤ P) (aP : P.IsAnchor) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) :
    dirDist (T.cut w P) (T.cut w Q) ≤ (prof Q - prof P)⁺.mu := by
  have he : (prof Q - prof P)⁺ = prof (P ⊔ Q) - prof P := by
    rw [prof_sup, sup_sub, sub_self, sup_comm]
    rfl
  rw [he, Profile.mu_sub, mu_prof (aP.sup aQ), mu_prof aP, dirDist, ← T.cut_sup w hP hQ,
    T.size_cut w hP, T.size_cut w (hP.trans le_sup_left), sub_le_iff_le_add]
  exact max_le
    (by linarith only [le_posPart (w - (P ⊔ Q).width)])
    (add_nonneg (sub_nonneg.mpr (Pole.width_le_width le_sup_left)) (posPart_nonneg _))

lemma dist_cut (w) (hP : 0 ≤ P) (aP : P.IsAnchor) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) :
    dist (T.cut w P) (T.cut w Q) ≤ dist (prof P) (prof Q) := by
  rw [dist_eq_dirDist_add, add_comm, Profile.dist_mass,
    ← posPart_add_negPart, Profile.mu_add]
  rw [← posPart_neg, neg_sub]
  exact add_le_add (dir_cut T w hQ aQ hP aP) (dir_cut T w hP aP hQ aQ)

lemma kernel_spec (w : ℝ) (hp : 0 ≤ p) :
    ∀ P : Pole, 0 ≤ P → P.IsAnchor → dist (T.kernel w p) (T.cut w P) ≤ dist p (prof P) := by
  let spec := fun s => ∀ P : Pole, 0 ≤ P → P.IsAnchor → dist s (T.cut w P) ≤ dist p (prof P)
  change spec (Classical.epsilon spec)
  apply Classical.epsilon_spec
  obtain ⟨Q,hQ,aQ,g⟩ := approx hp
  have c : CauchySeq (fun n => T.cut w (Q n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp g.cauchySeq ε hε
    exact ⟨N, fun i hi j hj => (dist_cut T w (hQ _) (aQ _) (hQ _) (aQ _)).trans_lt (hN i hi j hj)⟩
  obtain ⟨s,t⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨s, fun P hP aP =>
    le_of_tendsto_of_tendsto' (t.dist tendsto_const_nhds) (g.dist tendsto_const_nhds)
      (fun _ => dist_cut T w (hQ _) (aQ _) hP aP)⟩

lemma kernel_limit (w : ℝ) (hp : 0 ≤ p)
    {Q : ℕ → Pole} (hQ : ∀ n, 0 ≤ Q n) (aQ : ∀ n, (Q n).IsAnchor)
    (g : Tendsto (fun n => prof (Q n)) atTop (𝓝 p)) :
    Tendsto (fun n => T.cut w (Q n)) atTop (𝓝 (T.kernel w p)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp g))
  intro n
  rw [dist_comm, dist_comm (prof _)]
  exact kernel_spec T w hp _ (hQ _) (aQ _)

public theorem dist_kernel_le (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    dist (T.kernel w p) (T.kernel w q) ≤ |p - q|.mu := by
  obtain ⟨Q,hQ,aQ,g⟩ := approx hq
  change _ ≤ dist p q
  exact le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.dist (kernel_limit T w hq hQ aQ g))
    (tendsto_const_nhds.dist g) (fun _ => kernel_spec T w hp _ (hQ _) (aQ _))

public theorem kernel_eq_cut (w : ℝ) (hp : 0 ≤ p) (hP : 0 ≤ P) (ha : P.IsAnchor)
    (he : p.toFun =ᵐ[volume] fun z => P (.inr z)) :
    T.kernel w p = T.cut w P := by
  rw [← dist_le_zero]
  apply (kernel_spec T w hp _ hP ha).trans
  change ∫ z, |p z - P (.inr z)| ≤ 0
  exact (integral_eq_zero_of_ae (he.mono fun z hz => by simp [hz])).le

public theorem kernel_zero (w : ℝ) : T.kernel w 0 = ⊤ :=
  (kernel_eq_cut T w le_rfl le_rfl Pole.IsAnchor.zero (.of_forall (fun _ => rfl))).trans
    (T.cut_zero w)

public theorem size_kernel (w : ℝ) (hp : 0 ≤ p) :
    size (T.kernel w p) = (w - p.mu)⁺ := by
  obtain ⟨Q,hQ,aQ,g⟩ := approx hp
  apply tendsto_nhds_unique (continuous_size.tendsto' _ _ rfl |>.comp
    (kernel_limit T w hp hQ aQ g))
  refine (((Profile.continuous_mu.tendsto _).comp g).const_sub w |>.max tendsto_const_nhds).congr
    (fun n => ?_)
  change (w - (prof (Q n)).mu)⁺ = size (T.cut w (Q n))
  rw [T.size_cut w (hQ n), mu_prof (aQ n)]

public theorem kernel_sup (w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    T.kernel w (p ⊔ q) = T.kernel w p ⊓ T.kernel w q := by
  obtain ⟨P,hP,aP,f⟩ := approx hp
  obtain ⟨Q,hQ,aQ,g⟩ := approx hq
  have h : Tendsto (fun n => prof (P n ⊔ Q n)) atTop (𝓝 (p ⊔ q)) := by
    simp_rw [prof_sup]
    exact f.sup_nhds g
  exact tendsto_nhds_unique
    (kernel_limit T w (hp.trans le_sup_left)
      (fun n => (hP n).trans le_sup_left) (fun n => (aP n).sup (aQ n)) h)
    (((kernel_limit T w hp hP aP f).inf_nhds (kernel_limit T w hq hQ aQ g)).congr
      (fun n => (T.cut_sup w (hP n) (hQ n)).symm))

public theorem pull_incl_kernel {w v : ℝ} (hP : 0 ≤ P) (ha : P.IsPin)
    (hv : v = w + P.width) (hp : 0 ≤ p) :
    pullCut (T.incl w v P) (T.kernel v p) = T.kernel w p := by
  obtain ⟨Q,hQ,aQ,g⟩ := approx hp
  refine tendsto_nhds_unique ?_ (kernel_limit T w hp hQ aQ g)
  exact (((continuous_pullCut _).tendsto _).comp (kernel_limit T v hp hQ aQ g)).congr
    (fun n => T.pull_incl_cut_anchor ⟨hP,ha,hv⟩ (hQ n) (aQ n))

public theorem pull_radix_kernel {w v : ℝ} (r : Nat.Primes) (h : w ≤ v) (hp : 0 ≤ p) :
    pullCut (T.radix r w v) (T.kernel v p) = T.kernel w p := by
  have d := Pole.radix_drop r h
  exact pull_incl_kernel T d.nonneg d.isPin d.eq hp

public theorem kernel_inf {w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : (p ⊔ q).mu ≤ w) :
    T.kernel w (p ⊓ q) = T.kernel w p ⊔ T.kernel w q := by
  have le {r : Profile} (hr : 0 ≤ r) (hr' : p ⊓ q ≤ r) :
      T.kernel w r ≤ T.kernel w (p ⊓ q) := by
    have h := kernel_sup T w (le_inf hp hq) hr
    rw [sup_eq_right.mpr hr'] at h
    exact h.le.trans inf_le_left
  have sz {r : Profile} (hr : 0 ≤ r) (hr' : r ≤ p ⊔ q) :
      size (T.kernel w r) = w - r.mu := by
    rw [size_kernel T _ hr, posPart_eq_self]
    exact sub_nonneg.mpr ((Profile.mu_mono hr').trans hw)
  symm
  apply eq_of_le_of_size_eq (sup_le (le hp inf_le_left) (le hq inf_le_right))
  have h := size_inf_add_size_sup (T.kernel w p) (T.kernel w q)
  rw [← kernel_sup T w hp hq, sz (hp.trans le_sup_left) le_rfl,
    sz hp le_sup_left, sz hq le_sup_right] at h
  rw [sz (le_inf hp hq) (inf_le_left.trans le_sup_left)]
  have hm := congrArg Profile.mu (inf_add_sup p q)
  rw [Profile.mu_add, Profile.mu_add] at hm
  linarith only [h, hm]

end BSD.P2.Tape.Extend

end OAI.NumberTheory.BirchSwinnertonDyer
