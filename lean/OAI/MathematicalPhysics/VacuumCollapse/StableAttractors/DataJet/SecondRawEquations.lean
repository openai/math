module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySpacetime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntHOnSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Raw spacetime jets from spatial jets

Pointwise even when derivative costs or field sizes vary widely nearby.

In both the raw and linear cases, to derive qualitative regularity we
apply `quasilinear_spacetime` (slice regularity implies spacetime
regularity), on small balls chosen separately at each ultrafilter
index. No control on radius needed. Then improve to the desired
bounds at the given point by the time mask induction. The key input is a symbolic
estimate of ∂₀² at cost L², assuming bounds with one fewer
time index; in the raw (Einstein) case we use homogeneity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped EO
open Filter Topology ER Wave

variable {G : Gauge} {k : ℕ∞} {x : ℋ (X 4)} {L w : ℋ ℝ}

-- begin internal

section
open Set MeasureTheory

/-! ### Qualitative regularity via slice-to-spacetime -/

section
open scoped Dominance
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def SliceGood (n : ℕ) (h : X 4 → E) (x : X 4) : Prop :=
  ∃ B ≥ (0 : ℝ), ∀ᶠ y in 𝓝 x, CAt n (slice h (y 0)) (X.tail y) ∧
    ∀ u : List (Fin 3), u.length ≤ n → ‖pds u (slice h (y 0)) (X.tail y)‖ ≤ B

lemma sliceGood {U : ℋ (Set (X 4))} (hU : Ev (U ∈ 𝓝 x)) (hn : n ≤ k)
    {h : ℋ (X 4 → E)}
    (hs : ∀ y : ℋ (X 4), Ev (y ∈ U) →
      G.Sym k (slice h (y 0)) (X.tail y) (fun _ => L) w) :
    Ev (SliceGood n h x) := by
  obtain ⟨c, hc, _⟩ := Gauge.Dom.exists_big G
  have aux : Ev (∀ y ∈ U, CAt n (slice h (y 0)) (X.tail y) ∧
      ∀ i : List (Fin 3), i.length ≤ n →
        ‖pds i (slice h (y 0)) (X.tail y)‖ ≤ |c| * |w * (1+|L|)^n|) := by
    refine Ev.forall_imp.mpr fun y hy => Ev.and ((hs y hy).uc n hn)
      (Ev.forall_words fun i hi => ?_)
    exact (((hs y hy).decost hn (fun j hj => by dominance only [hj])).bound_one i
      (by exact_mod_cast hi)).factor_big hc
  evt [hU, aux]
  exact ⟨_, by positivity, eventually_mem_set.mpr hU |>.mono aux⟩

lemma loc_slices (hn : n ≤ k) {h : ℋ (X 4 → E)} (hl : Locally G k h x) :
    Ev (SliceGood n h x ∧ SliceGood (n-1) (pd 0 h) x) := by
  obtain ⟨U, hU, L, w, hs⟩ := hl
  unfold Spatial at hs
  exact (sliceGood hU hn (fun y hy => (hs y hy).fst)).and
    (sliceGood hU ((Nat.cast_le.mpr (Nat.sub_le ..)).trans hn) (fun y hy => (hs y hy).snd))

variable [CompleteSpace E]

open scoped Real

lemma SliceGood.on {h : X 4 → E} {x : X 4} (hs : SliceGood n h x) :
    ∀ᶠ (M : ℝ) in atTop, ∀ᶠ U in (𝓝 x).smallSets, ∀ t,
      let s := {z | X.cons t z ∈ interior U}
      MemH n (slice h t) s ∧ hNorm n (slice h t) s ≤ M := by
  obtain ⟨A, ha, hA⟩ := hs
  let D := Metric.closedBall (X.tail x) 1
  have hd : ∀ᶠ y in 𝓝 x, X.tail y ∈ D :=
    X.continuous_tail.continuousAt (Metric.closedBall_mem_nhds _ zero_lt_one)

  filter_upwards [eventually_ge_atTop (√(hWords 3 n).card * √(volume.real D) * A)] with M hM
  filter_upwards [(hA.and hd).smallSets] with U hU t
  intro s
  have aux (z) (hz : z ∈ s) := hU (X.cons t z) (interior_subset hz)
  simp only [X.tail_cons, X.cons_zero] at aux
  have sub : s ⊆ D := fun z hz => (aux z hz).2
  obtain ⟨m, b⟩ := hOn_jet (isCompact_closedBall ..) sub ha (fun z hz => (aux z hz).1)
  exact ⟨m.1, b.trans hM⟩

end

lemma jet_ev {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {n : ℕ}
    (hf : CAt n f x) : ∀ᶠ M in atTop, ∀ᶠ y in 𝓝 x, JetBound n f y M := by
  have h : ∀ᶠ M in atTop, ∀ i : Fin (n+1), ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ i.val f y‖ ≤ M := by
    refine eventually_all.mpr fun i => (eventually_gt_atTop _).mono fun _ hm =>
      (hf.continuousAt_iteratedFDeriv ?_).norm.eventually (ge_mem_nhds hm)
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  filter_upwards [h] with M hm
  filter_upwards [hf.ev_nat, eventually_all.mpr hm] with y hy b
  exact ⟨hy, fun i hi => b ⟨i, Nat.lt_succ_of_le hi⟩⟩

lemma qualitative {ι : Type} [Fintype ι] {Q : QEq ι} {u f : X 4 → ι → ℝ}
    {x : X 4} {n m : ℕ} (hn : 6 ≤ n) (hm : m+3 ≤ n)
    (eqn : ∀ᶠ y in 𝓝 x, pds [0, 0] u y = Q.acc u y + f y)
    (low : CAt 2 u x) (hf : CAt n f x)
    (hp : CAt n Q.wp (x, u x))
    (hq : CAt n Q.low (x, jet u (pd 0 u) x))
    (sp : SliceGood n u x ∧ SliceGood (n-1) (pd 0 u) x) :
    CAt m u x := by
  obtain ⟨D, hD, d⟩ := (hf.lower (Nat.cast_le.mpr (Nat.sub_le n 2))).hAt
  have hj := (CAt.jet (n := 1) low (low.pd 0 le_rfl)).continuousAt

  -- For large enough common bound M, all the inputs to the estimate
  -- are controlled by M on sufficiently small sets.
  suffices ∀ᶠ (_ : ℝ) in atTop, CAt m u x from this.exists.choose_spec
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (hNorm (n-2) f D),
    jet_ev (n := 2) low,
    jet_ev (hp.lower (Nat.cast_le.mpr (Nat.sub_le n 1))),
    jet_ev (hq.lower (Nat.cast_le.mpr (Nat.sub_le n 2))),
    sp.1.on, sp.2.on] with M hM hf hu hp hq su sv

  suffices ∀ᶠ s in (𝓝 x).smallSets, s ∈ 𝓝 x → (∃ L, HGeom s L) → HAt n u x by
    obtain ⟨r, hr, hr'⟩ := this.exists_mem_basis_of_smallSets Metric.nhds_basis_ball
    exact (hr' (Metric.ball_mem_nhds _ hr)
      ((lipDomain_ball _ hr).hGeom Metric.isBounded_ball)).cAt (by omega)
  have sub : ∀ᶠ s in (𝓝 x).smallSets, s ⊆ D :=
    eventually_smallSets.mpr ⟨D, hD, fun _ => id⟩
  filter_upwards [sub, eqn.smallSets, hu.smallSets, su, sv,
    ((continuousAt_id.prodMk low.continuousAt).eventually hp).smallSets,
    ((continuousAt_id.prodMk hj).eventually hq).smallSets] with s sub eq u2 su sv hp hq hs
  rintro ⟨_, geom⟩
  obtain ⟨_, _, _, wave⟩ := quasilinear_spacetime ι n hn
  have sol := wave geom Q hM
    (fun _ hy => eq _ (interior_subset hy))
    (fun _ hy => u2 _ (interior_subset hy))
    (fun _ hy => hp _ (interior_subset hy))
    (fun _ hy => hq _ (interior_subset hy))
    (fun t => ⟨(su t).1, (su t).2, sv t⟩)
    (d.mem.mono sub) ((d.mem.norm_mono sub).trans hf)
  exact ⟨s, hs, sol.1, fun _ hy => (u2 _ hy).smooth.continuousAt.continuousWithinAt⟩

lemma regular {ι : Type} [Fintype ι] {Q : ℋ (QEq ι)}
    {u f : ℋ (X 4 → ι → ℝ)}
    (low : Ev (CAt 2 u x))
    (loc : Locally G (k+10) u x)
    (eqn : Ev (∀ᶠ y in 𝓝 x, pds [0, 0] u y = Q.acc u y + f y))
    (q : ∀ n : ℕ, n ≤ k+10 → Ev (Q.Reg n x (u x)))
    (hf : UCAt (k+10) f x) :
    UCAt k u x := by
  intro m hm
  have hn : ((m+6 : ℕ) : ℕ∞) ≤ k+10 := by enat_omega
  evt [low, loc_slices hn loc, eqn, q _ hn, hf _ hn] with lo sp eq r hf
  exact qualitative (by omega) (by omega) eq lo hf r.wp (r.low _ rfl) sp

section
variable {ι : Type} [Fintype ι]

def toQ (A : LinearEq ι) : QEq ι where
  wp z := (A z.1).p
  low z := (A z.1).lower z.2

lemma toQ_reg {x : X 4} {u : ι → ℝ} {A : LinearEq ι} (ha : CAt k A x) :
    (toQ A).Reg k x u where
  wp := (ha.chain (f := Prod.fst) contDiffAt_fst).fst
  low _ _ := (Cauchy.lower ℝ ι).isBoundedBilinearMap.contDiff.comp₂_contDiffAt
    (ha.chain (f := Prod.fst) contDiffAt_fst).snd contDiffAt_snd

end

/-! ### Quantitative recovery -/

open Gauge Wave.TimeMask
variable {n j : ℕ}

lemma cost (large : Ev (1 ≤ L)) : G.Dom (1 : ℋ ℝ) L :=
  .of_le (large.mono fun h => by rw [norm_one]; exact h.trans (le_abs_self _))

lemma Spatial.start {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℋ (X 4 → E)} (sp : Spatial G (k+10) h x L w)
    (large : Ev (1 ≤ L)) (reg : UCAt k h x) (hn : n ≤ k) :
    G.Sym n h x (fun _ => L) w (mask 1) := by
  unfold Spatial at sp
  have hpair := sp.lower (hn.trans le_self_add)
  refine TimeMask.start (reg.lower hn) hpair.fst fun _ =>
    (hpair.snd.lower (Nat.cast_le.mpr (Nat.sub_le ..))).mono ?_
  simpa only [mul_one] using (cost (G := G) large).mul_left w

/-!
#### The nonlinear case

Write the acceleration as the residual minus the residual with
the 00 Hessian entry zeroed out. The latter depends only on lower
jets; for a bound at cost L, apply the Einstein symbol calculus
to the inputs divided by L to the power of their weight.
-/

def cut (j : Inp ℝ) : Inp ℝ :=
  Inp.mk j.g j.p (fun i k => if i = 0 ∧ k = 0 then 0 else j.q i k) j.data

lemma cut_slot (j : Inp ℝ) : (cut j).slot = j.slot := by
  unfold Inp.slot slotOf
  refine congrArg (Wave.Slot.make _) ?_
  funext i k
  have e : (cut j).q = (fun i k => if i = 0 ∧ k = 0 then 0 else j.q i k) := rfl
  simp [e]

lemma sub_cut {j : Inp ℝ} (h : Temporal (unpack j.g)) :
    j.localF - (cut j).localF = j.q 0 0 := by
  unfold Inp.localF
  have z : (cut j).q 0 0 = 0 := rfl
  rw [Inp.F_eq_rhs h, Inp.F_eq_rhs (j := cut j) h, cut_slot, z,
    show (cut j).data = j.data from rfl, sub_sub_sub_cancel_right, sub_zero]

def small (L : ℝ) (j : Inp ℝ) := (cut j).scale L⁻¹

lemma save {j : Inp ℝ} (ht : Temporal (unpack j.g)) {L : ℝ} (hl : 1 ≤ L) :
    j.localF - L^2 • (small L j).localF = j.q 0 0 := by
  rw [← sub_cut ht]
  unfold small Inp.localF Inp.u Inp.r
  rw [Inp.scale_g, Inp.F_scale, smul_smul, ← mul_pow,
    mul_inv_cancel₀ (zero_lt_one.trans_le hl).ne', one_pow, one_smul]

lemma small_bound {d : ℋ Frozen} {h : ℋ TenF}
    (large : Ev (1 ≤ L)) (hn : 2 ≤ n)
    (ih : G.Sym n h x (fun _ => L) 1 (mask (j+1)))
    (hd : G.Sym (n-2 : ℕ) d.data x (fun _ => L) 1 (mask j)) :
    G.Sym (n-2 : ℕ) (small L ∘ d.input h) x (fun _ => L) 1 (mask j) := by
  apply Sym.pi
  intro i
  suffices G.Sym (n-2 : ℕ) (fun y => cut (d.input h y) i)
      x (fun _ => L) (1 * L^i.weight) (mask j) by
    refine ((Sym.const (Dom.refl (a := L⁻¹ ^ i.weight))).mul this).mono (.of_le ?_)
    evt [large]
    rw [one_mul, ← mul_pow, inv_mul_cancel₀ (zero_lt_one.trans_le large).ne', one_pow]
    exact le_rfl
  cases i with
  | g i => exact (lower_jet hn ih [] (by simp) (by simp)).apply i
  | p a i => exact (lower_jet hn ih [a] (by simp) List.count_le_length).apply i
  | q a b i =>
    change G.Sym _ (fun y => (if a = 0 ∧ b = 0 then 0 else pds [a, b] h y) i) _ _ _ _
    split_ifs with e
    · exact Sym.zero
    refine (lower_jet hn ih [a, b] le_rfl ?_).apply i
    by_cases ha : a = 0
    · simp [ha, show b ≠ 0 from fun hb => e ⟨ha, hb⟩]
    · simpa [ha] using (List.count_le_length (a := 0) (l := [b]))
  | data i =>
    apply (hd.apply i).mono
    simpa only [one_pow, one_mul] using (cost (G := G) large).pow (IdI.data i).weight

lemma acceleration {d : ℋ Frozen} {h : ℋ TenF}
    (large : Ev (1 ≤ L)) (adm : G.Adm (tensor h x)) (hn : 2 ≤ n)
    (ih : G.Sym n h x (fun _ => L) 1 (mask (j+1)))
    (hd : G.Sym (n-2 : ℕ) d.data x (fun _ => L) 1 (mask j))
    (hf : G.Sym (n-2 : ℕ) (d.F h) x (fun _ => L) 1 (mask j)) :
    G.Sym (n-2 : ℕ) (pds [0, 0] h) x (fun _ => L) (1*L^2) (mask j) := by
  have hadm : G.Adm (unpack (small L (d.input h x)).g) := by
    simp only [small, Inp.scale_g]
    exact adm
  have b := (Inp.F_twin (small_bound large hn ih hd).twin hadm hadm).left
  have b' := (Sym.const (Dom.refl (a := L^2))).smul b
  have c := (cost (G := G) large).pow 2
  simp only [mul_one, one_mul, one_pow] at b' c ⊢
  refine ((hf.mono c).sub b').congr ?_
  evt [adm.temporal, ih.uc.ev_nat, large] with ht reg hl
  exact (reg.continuousAt.eventually (temporal_eventually ht)).mono fun y hy =>
    (save (j := d.input h y) hy hl).symm

end

-- end internal

public section

/-- Recover spacetime symbol bounds for the reduced metric. Assumes
spatial bounds at cost L; only local, qualitative spatial bounds
needed off-point. -/
theorem raw
    {d : ℋ Frozen} {h f : ℋ TenF}
    (low : Ev (CAt 2 h x))
    (safe : ∃ g, Cv (h x) g ∧ Temporal (unpack g))
    (eqn : Ev (d.F h =ᶠ[𝓝 x] f))
    (large : Ev (1 ≤ L))
    (loc : Locally G (k+10) h x)
    (space : Spatial G (k+10) h x L 1)
    (data : G.Sym (k+10) d.data x (fun _ => L) 1)
    (force : G.Sym (k+10) f x (fun _ => L) 1) :
    G.Sym k h x (fun _ => L) 1 := /-impl-/ by
  obtain ⟨_, c, t⟩ := safe
  have temp := c.ev (temporal_eventually t)
  have adm : G.Adm (tensor h x) :=
    ⟨temp, ((c.post continuous_unpack.continuousAt).post t.temporalSize_cont).dom.of_ordinary⟩
  have reg : UCAt k h x := by
    refine regular (Q := d.qeq) low loc ?_ ?_ force.uc
    · evt [eqn, low, temp]
      filter_upwards [eqn, low.ev_nat, low.continuousAt.eventually (temporal_eventually temp)]
        with y e lo t
      rw [← e, d.F_eq_acc t lo, add_sub_cancel]
      rfl
    · intro n hn
      evt [data.uc n hn, temp] with hd ht
      exact Frozen.qeq_reg hd ht
  refine .of_fin fun n hn => TimeMask.reach (space.start large reg hn) fun j le ih => ?_
  have hlow : ((n-2 : ℕ) : ℕ∞) ≤ k+10 := by enat_omega
  exact acceleration large adm le ih ((data.lower hlow).mask le_top)
    (((force.congr eqn).lower hlow).mask le_top)

/-- Similar recovery for linear waves. -/
theorem linear {ι : Type} [Fintype ι]
    {A : ℋ (LinearEq ι)} {h f : ℋ (X 4 → ι → ℝ)}
    (low : Ev (CAt 2 h x))
    (eqn : Ev (∀ᶠ y in 𝓝 x, pds [0, 0] h y = (A y).acc h y + f y))
    (large : Ev (1 ≤ L))
    (loc : Locally G (k+10) h x)
    (space : Spatial G (k+10) h x L w)
    (coeff : G.Sym (k+10) A x (fun _ => L) 1)
    (force : G.Sym (k+10) f x (fun _ => L) w) :
    G.Sym k h x (fun _ => L) w := /-impl-/ by
  have reg := regular (Q := toQ A) low loc eqn
    (fun n hn => (coeff.uc n hn).mono fun h => toQ_reg h) force.uc
  apply Gauge.Sym.of_fin
  intro n hn
  have hlow : ((n-2 : ℕ) : ℕ∞) ≤ k+10 := by enat_omega
  refine TimeMask.linear_reach (space.start large reg hn) ?_
    (coeff.lower hlow) (force.lower hlow) (cost large)
  exact eqn.mono fun h =>
    subset_closure (mem_interior_iff_mem_nhds.mpr (h.mono fun _ e => e.symm))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet
