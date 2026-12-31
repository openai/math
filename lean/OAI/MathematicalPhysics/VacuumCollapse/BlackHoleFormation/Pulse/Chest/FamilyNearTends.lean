module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Pt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Joint closeness by convergence

Ordinary convergence suffices. So does convergence after power pullback
(on AP slabs; on scri tails we always ask for ordinary convergence). Here
we use a joint map of a depth variable with the other variables so we can
extract conormal jets at any small depth by *slicing*, avoiding estimates
for singular changes of variables.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching SmoothBranching.Extensions
variable {k m : ℕ} {Z a : ℝ} {ι : Type*} {l : Filter ι}
    {c : ι → Param → Chest} {d : Param → Chest}

lemma JetNear.of_tends {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {g : E → F} {S : Set E}
    (h : TendsCOn k l f g S) (hs : IsCompact S) (ha : 0 < a) :
    ∀ᶠ i in l, ∀ x ∈ S, JetNear k (f i) g x a := by
  have h₁ := h.eventually_contDiffAt hs le_rfl (by simp)
  have h₂ := (h.tendsto_jnorm_sub hs le_rfl).eventually (ge_mem_nhds ha)
  filter_upwards [h₁.all_of_nhdsSet, h₂.all_of_nhdsSet] with i hi hj x hx
  exact ⟨(hi x hx).sub (h x hx).contDiffAt, hj x hx⟩

/-! ### The slab fields -/

private abbrev P := ℝ × Param × Pt

private def fac (m : ℕ) (x : P) : ℝ :=
  1 + x.2.2.w - x.1 ^ m

private def setW (z : Param × Pt) (w : ℝ) : Param × Pt :=
  (z.1, ((z.2.v, w), z.2.u))

private def focus (m : ℕ) (x : P) : Param × Pt :=
  setW x.2 (x.1 ^ m * fac m x)

private def start (m : ℕ) (z : Param × Pt) : P :=
  (z.2.w ^ (m : ℝ)⁻¹, z)

def ram (m : ℕ) (z : Param × Pt) : Param × Pt :=
  (z.1, z.2.power m)

private lemma focus_tends (hm : 0 < m)
    (h : TendsCOn k l (fun i => field (c i) ∘ ram m) (field d ∘ ram m)
      (ram m ⁻¹' (params ×ˢ (late Z).set))) {z : Param × Pt}
    (hz : z ∈ params ×ˢ (late Z).set) :
    TendsCAt k l (fun i => field (c i) ∘ focus m) (field d ∘ focus m) (start m z) := by
  let x := start m z
  have hw : x.1 ^ m = z.2.w := Real.rpow_inv_natCast_pow hz.2.2.1.1 hm.ne'
  have hf : fac m x = 1 := by
    rw [fac, hw]
    exact add_sub_cancel_right ..
  let focus' (y : P) := setW y.2 (y.1 * fac m y ^ (m : ℝ)⁻¹)
  have hc : ContDiffAt ℝ k (fac m) x :=
    (contDiffAt_const.add contDiffAt_snd.snd.fst.snd).sub (contDiffAt_fst.pow m)

  have hf0 : 0 < fac m x := hf.symm ▸ zero_lt_one
  have hd : ContDiffAt ℝ k focus' x :=
    contDiffAt_snd.fst.prodMk ((contDiffAt_snd.snd.fst.fst.prodMk
      (contDiffAt_fst.mul (hc.rpow_const_of_ne hf0.ne'))).prodMk contDiffAt_snd.snd.snd)
  have he : ∀ᶠ y in 𝓝 x, ram m (focus' y) = focus m y := by
    filter_upwards [hc.continuousAt.eventually (le_mem_nhds hf0)] with y hy
    change setW y.2 ((y.1 * fac m y ^ (m:ℝ)⁻¹) ^ m) = _
    rw [mul_pow, Real.rpow_inv_natCast_pow (show 0 ≤ fac m y from hy) hm.ne']
    rfl
  have he0 : ram m (focus' x) = z := by
    rw [he.self_of_nhds, focus, hf, mul_one, hw]
    rfl
  have h' := hd.tendsCAt.andThen
    (h (focus' x) (by rw [mem_preimage, he0]; exact hz))
  exact h'.congr
    ((tendsto_snd.eventually he).mono fun y hy => congrArg (field (c y.1)) hy)
    (he.mono fun _ hy => congrArg (field d) hy)

private def quads := {q : Q | ‖q‖ ∈ Icc (1/2 : ℝ) 2}

private lemma compact_quads : IsCompact quads :=
  (isCompact_closedBall (0 : Q) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
    (fun q h => by rw [Metric.mem_closedBall, dist_zero_right]; exact h.2)

private lemma quads_ne {q : Q} (h : q ∈ quads) : q ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le h.1)

private def slabNear (k : ℕ) (Z : ℝ) (c d : Param → Chest) (a : ℝ) : Prop :=
  ∀ z ∈ params, ∀ p ∈ (late Z).set, p.u ∈ quads →
    JetNear k (lensed c p) (lensed d p) (z,p) a

private lemma slabNear_ram (hm : 0 < m)
    (h : TendsCOn k l (fun i => field (c i) ∘ ram m) (field d ∘ ram m)
      (ram m ⁻¹' (params ×ˢ (late Z).set)))
    (ha : 0 < a) : ∀ᶠ i in l, slabNear k Z (c i) d a := by
  let S : Set (Param × Pt) :=
    params ×ˢ ((Icc 0.01 Z ×ˢ Icc 0 0.65) ×ˢ quads)
  have hs : IsCompact S :=
    isCompact_params.prod ((isCompact_Icc.prod isCompact_Icc).prod compact_quads)
  have ht : IsCompact (start m '' S) :=
    hs.image ((continuous_snd.fst.snd.rpow_const fun _ => Or.inr
      (inv_nonneg.mpr (Nat.cast_nonneg _))).prodMk continuous_id)
  have hf : TendsCOn k l (fun i => field (c i) ∘ focus m) (field d ∘ focus m)
      (start m '' S) := by
    rintro _ ⟨x, ⟨hz,⟨hv,hw⟩,hu⟩, rfl⟩
    exact focus_tends hm h ⟨hz,hv,hw,quads_ne hu⟩

  filter_upwards [JetNear.of_tends hf ht ha] with i hi z hz p hp hu
  let x := start m (z,p)
  have hw : x.1 ^ m = p.w := Real.rpow_inv_natCast_pow hp.2.1.1 hm.ne'
  have he (s) : lensed s p = fun y => (field s ∘ focus m) (x.1,y) := by
    funext y
    change _ = field s (setW y (x.1 ^ m * (1 + y.2.w - x.1 ^ m)))
    rw [hw]
    rfl
  rw [he, he]
  exact (hi x ⟨(z,p),⟨hz,⟨hp.1,hp.2.1⟩,hu⟩,rfl⟩).slice

private lemma ram_one : ram 1 = id := by
  funext y
  rw [ram,Pt.power,pow_one]
  rfl

private lemma slabNear_tends
    (h : TendsCOn k l (fun i => field (c i)) (field d) (params ×ˢ (late Z).set))
    (ha : 0 < a) : ∀ᶠ i in l, slabNear k Z (c i) d a :=
  slabNear_ram Nat.one_pos (by rw [ram_one]; exact h) ha

lemma FamilyNear.of_ram (hm : 0 < m)
    (h : TendsCOn k l (fun i => field (c i) ∘ ram m) (field d ∘ ram m)
      (ram m ⁻¹' (params ×ˢ (late Z).set)))
    (he : TendsCOn k l (fun i => ending (c i)) (ending d)
      (params ×ˢ (Icc 0 1 ×ˢ {0}ᶜ)))
    (ha : 0 < a) : ∀ᶠ i in l, FamilyNear k Z (c i) d a := by
  have he' : TendsCOn k l (fun i => ending (c i)) (ending d)
      (params ×ˢ (Icc 0 1 ×ˢ quads)) := by
    rintro x ⟨hz,hv,hq⟩
    exact he x ⟨hz,hv,quads_ne hq⟩
  filter_upwards [slabNear_ram hm h ha, JetNear.of_tends he'
    (isCompact_params.prod (isCompact_Icc.prod compact_quads)) ha] with i hi ht
  exact ⟨ha.le, fun hz => hi _ hz _, fun hz hv hq => ht _ ⟨hz,hv,hq⟩⟩

lemma FamilyNear.of_tends
    (h : TendsCOn k l (fun i => field (c i)) (field d) (params ×ˢ (late Z).set))
    (he : TendsCOn k l (fun i => ending (c i)) (ending d)
      (params ×ˢ (Icc 0 1 ×ˢ {0}ᶜ)))
    (ha : 0 < a) : ∀ᶠ i in l, FamilyNear k Z (c i) d a :=
  FamilyNear.of_ram Nat.one_pos (by rw [ram_one]; exact h) he ha

lemma Near.of_tends {c : ι → Chest} {d : Chest}
    (h : TendsCOn k l (fun i => (c i).u) d.u (late Z).set)
    (he : TendsCOn k l (fun i => Scri.tail (c i).S) (Scri.tail d.S)
      (Icc 0 1 ×ˢ {0}ᶜ))
    (ha : 0 < a) : ∀ᶠ i in l, Near k Z (c i) d a := by
  have hf : ∀ᶠ i in l, FamilyNear k Z (fun _ => c i) (fun _ => d) a :=
    FamilyNear.of_tends
      (fun _ hx => contDiffAt_snd.tendsCAt.andThen (h _ hx.2))
      (fun _ hx => contDiffAt_snd.tendsCAt.andThen (he _ hx.2)) ha
  exact hf.mono fun _ hi => hi.at zero_mem_params

/-! ### Quiet endings -/

lemma tail_zero_of {c : ℝ} {S : Beam} {p : Sky} (hp : p.1 < c)
    (h : ∀ v, 1/c ≤ v → S (v,p.2) = 0) : tail S p = 0 := by
  unfold tail
  split_ifs with hp'
  · have hv : 1/c < p.1⁻¹ := by rw [←one_div]; exact one_div_lt_one_div_of_lt hp' hp
    have hd : dvS S (p.1⁻¹, p.2) = 0 := by
      have he : (fun v => S (v,p.2)) =ᶠ[𝓝 p.1⁻¹] (fun _ => (0 : ℂ)) :=
        (le_mem_nhds hv).mono h
      exact he.deriv_eq.trans (deriv_const ..)
    rw [hd,zero_div]
  · rfl

lemma tail_zero {S : Beam} {p : Sky} (hp : p.1 < 2)
    (h : ∀ v, 1/2 ≤ v → S (v,p.2) = 0) : tail S p = 0 :=
  tail_zero_of hp h

def QuietEnding (d : Param → Chest) : Prop :=
  ∀ᶠ z in 𝓝ˢ params, ∀ v ≥ 1/2, ∀ q ≠ 0, (d z).S (v,q) = 0

lemma QuietEnding.zero (hd : QuietEnding d)
    {z : Param} (hz : z ∈ params) {p : Sky} (hp : p.1 ≤ 1) (hq : p.2 ≠ 0) :
    ending d =ᶠ[𝓝 (z,p)] 0 := by
  have h₁ : Tendsto Prod.fst (𝓝 (z,p)) (𝓝ˢ params) :=
    continuousAt_fst.tendsto.mono_right (nhds_le_nhdsSet hz)
  have h₂ : ∀ᶠ x in 𝓝 (z,p), x.2.1 < 2 :=
    continuousAt_snd.fst.eventually (gt_mem_nhds (hp.trans_lt (by norm_num)))
  filter_upwards [h₁.eventually hd, h₂, continuousAt_snd.snd.eventually_ne hq] with x hx hp hq
  exact tail_zero hp fun v hv => hx v hv _ hq

lemma FamilyNear.of_quiet
    (h : TendsCOn k l (fun i => field (c i)) (field d) (params ×ˢ (late Z).set))
    (hc : ∀ᶠ i in l, QuietEnding (c i)) (hd : QuietEnding d)
    (ha : 0 < a) : ∀ᶠ i in l, FamilyNear k Z (c i) d a := by
  filter_upwards [slabNear_tends h ha, hc] with i hi he
  refine ⟨ha.le, fun hz => hi _ hz _, fun {z p} hz hp hu => ?_⟩
  have hq := quads_ne hu
  have he' : ending (c i) - ending d =ᶠ[𝓝 (z,p)] 0 := by
    simpa using (he.zero hz hp.2 hq).sub (hd.zero hz hp.2 hq)
  exact ⟨contDiffAt_const.congr_of_eventuallyEq he',
    by rw [jnorm_congr he', jnorm_zero_fun]; exact ha.le⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
