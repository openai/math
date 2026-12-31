module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Model-based stability of the gas renderer

`StabilityAPI`: Absolute nonstandard bounds for the renderer, when the
metric is modeled by periodic gentle metrics at every scale.

* At `Gate ℓ j d`, we have (eventually) all the qualitative properties
  and uniform C estimates with `j` output derivatives, including for
  differences between inputs at the gate.
* Locality at the gate: if two inputs as above differ by pointwise
  infinitesimals, their outputs agree to infinitesimals locally in
  the C norm. Similarly for the linearized map, with also a growth
  statement for directions with some polynomial growth.
* For the Sobolev estimates, a tame bound: on frequency scale `B`,
  extra-output-derivative estimates costing powers of `B` at unit rate.

This implies the classical cutsets in `Core` and `Bounds`.

In C bounds with radii, the radius already controls the entire jet,
not just the top derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Input gate -/

structure Gate (ℓ j : ℕ) (d : Hy Seed) : Prop where
  kind : ℓ = 1 ∨ ℓ = 2
  modeled : Modeled (Gentle (j+8)) d.1
  src : d ≲g[srcG ℓ (j+8)] 1

variable {k ℓ l i j : ℕ} {d d' e e' : Hy Seed}

section

variable {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}

theorem lower_src (h : GBound R (srcG ℓ j) d r) (hij : i ≤ j) :
    GBound R (srcG ℓ i) d r :=
  h.map (.of_forall fun _ => srcG_lower hij)

theorem src_fst (h : GBound R (srcG ℓ j) d r) : GBound R (cdGauge j) d.1 r :=
  h.map (.of_forall fun _ h => h.1)

theorem src_snd (h : GBound R (srcG ℓ j) d r) : GBound R (phaseGauge ℓ j) d.2 r :=
  h.map (.of_forall fun _ h => h.2)

theorem src_iff {b : Budget} [GRel R b] :
    GBound R (srcG ℓ j) d r ↔
      GBound R (cdGauge j) d.1 r ∧ GBound R (phaseGauge ℓ j) d.2 r :=
  (cdGauge_valid j).evValid.prod_iff phaseGauge_valid.evValid

variable {u : Hy (Light × Tensor)}

theorem lower_out (h : GBound R (outG j) u r) (hij : i ≤ j) :
    GBound R (outG i) u r :=
  h.map (.of_forall fun _ => outG_lower hij)

theorem out_fst (h : GBound R (outG j) u r) : GBound R (phaseGauge 2 j) u.1 r :=
  h.map (.of_forall fun _ h => h.1)

theorem out_snd (h : GBound R (outG j) u r) : GBound R (cdGauge j) u.2 r :=
  h.map (.of_forall fun _ h => h.2)

theorem out_iff {b : Budget} [GRel R b] :
    GBound R (outG j) u r ↔
      GBound R (phaseGauge 2 j) u.1 r ∧ GBound R (cdGauge j) u.2 r :=
  phaseGauge_valid.evValid.prod_iff (cdGauge_valid j).evValid

end

variable {g g' : Hy Tensor}

theorem lower_modeled (h : Modeled (Gentle k) g) (hjk : j ≤ k) :
    Modeled (Gentle j) g := h.mono (fun _ hh => hh.of_le hjk)

theorem modeled_of_close {P : Tensor → Prop} (h : Modeled P g)
    (hg : g' - g ≺₀g[cdGauge 2] 1) : Modeled P g' := by
  intro m
  obtain ⟨z, hz, hc⟩ := h m
  refine ⟨z, hz, fun x hx => ?_⟩
  have t : TendsCOn 2 uf (fun _ => recenter m (g' - g)) 0 X :=
    of_cd_small (k := 2) fun ε hε =>
      Ev.mono ((cdGauge_valid 2).evValid.little_one.mp hg ε hε)
        fun hb => CdBall.recenter hb m
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add]
    using (t x hx).add (hc x hx)

theorem Gate.of_higher (hℓ : ℓ = 1 ∨ ℓ = 2) (hm : Modeled (Gentle k) d.1)
    (hd : d ≲g[srcG ℓ l] 1) (hjk : j+8 ≤ k) (hjl : j+8 ≤ l) : Gate ℓ j d :=
  ⟨hℓ, lower_modeled hm hjk, lower_src hd hjl⟩

theorem Gate.lower (h : Gate ℓ j d) (hij : i ≤ j) : Gate ℓ i d :=
  .of_higher h.kind h.modeled h.src (by omega) (by omega)

theorem Gate.mem (h : Gate ℓ j d) : Ev ((srcG ℓ 8).mem d) :=
  (h.lower (Nat.zero_le j)).src.mem

theorem Gate.of_close (h : Gate ℓ j d) (hd : d' - d ≺₀g[srcG ℓ (j+8)] 1) :
    Gate ℓ j d' where
  kind := h.kind
  modeled := modeled_of_close h.modeled (src_fst (lower_src hd (i := 2) (by omega)))
  src := (srcG_valid.evValid.add hd.bound h.src).congr (.of_forall (sub_add_cancel ..))

theorem Gate.add_small (h : Gate ℓ j d) (he : e ≺₀g[srcG ℓ (j+8)] 1) :
    Gate ℓ j (d + e) :=
  h.of_close (he.congr (.of_forall (add_sub_cancel_left d e).symm))

section

variable [TransferAPI]

theorem Anchor.modeled {g : Tensor} (h : Anchor k g) (hg : IsCd 2 g) :
    Modeled (Gentle k) g := by
  obtain ⟨p, hp, he⟩ := h.echo
  apply Modeled.of_cdGauge stableGentle h.gentle hp he hg
  exact (cdGauge_valid 2).tendsto_uf_iff.mpr (by
    simp only [sub_self]; exact (cdGauge_valid 2).evValid.zero)

theorem Anchor.gate {d : Seed} (h : Anchor k d.1) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hd : (srcG ℓ l).mem d) (hjk : j+8 ≤ k) (hjl : j+8 ≤ l) : Gate ℓ j d := by
  obtain ⟨_, hg⟩ := (srcG_mem.mp hd).1
  exact .of_higher hℓ (h.modeled (CdBall.lower (l := 2) hg (by omega)).1)
    (srcG_valid.bound_const hd) hjk hjl

variable {K : Set Seed}

theorem Harbor.modeled (h : Harbor k ℓ l K) (hd : Ev (d ∈ K)) (hl : 2 ≤ l) :
    Modeled (Gentle k) d.1 := by
  obtain ⟨d₀, hd₀, he⟩ := h.compact.lim (u := ultra) hd
  obtain ⟨_, hg⟩ := (srcG_mem.mp (h.compact.mem hd₀)).1
  exact modeled_of_close ((h.anchor hd₀).modeled (CdBall.lower hg hl).1)
    (src_fst (lower_src (srcG_valid.tendsto_uf_iff.mp he) hl))

omit [TransferAPI] in
theorem Harbor.src (h : Harbor k ℓ l K) (hd : Ev (d ∈ K)) :
    d ≲g[srcG ℓ l] 1 :=
  let ⟨C, hc⟩ := h.compact.bound srcG_valid
  ⟨C, hd.mono (fun hd => hc _ hd), Budget.base.of_bound (.const _)⟩

theorem Harbor.gate (h : Harbor k ℓ l K) (hd : Ev (d ∈ K))
    (hjk : j+8 ≤ k) (hjl : j+8 ≤ l) : Gate ℓ j d :=
  .of_higher h.kind (h.modeled hd (by omega)) (h.src hd) hjk hjl

theorem Harbor.gate_tube (h : Harbor k ℓ l K) {δ : Hy ℝ} (hδ : δ ≺₀ 1)
    (hd : Ev (d ∈ tube ℓ (j+8) K δ)) (hjk : j+8 ≤ k) (hjl : j+8 ≤ l) : Gate ℓ j d := by
  change Ev (∃ a ∈ K, srcG ℓ (j+8) (d - a) δ) at hd
  obtain ⟨a, ha⟩ := ev_exists.mp hd
  obtain ⟨ha, ht⟩ := ev_and.mp ha
  exact (h.gate ha hjk hjl).of_close ⟨δ, ht, Budget.little_base.mpr hδ⟩

end

/-! ## API -/

/-- Agreement to infinitesimals, pointwise at standard points. -/
def Close (d d' : Hy Seed) : Prop :=
  (∀ x : V 4, ‖d.1 x - d'.1 x‖ ≺₀ 1) ∧
    ∀ y p : V 3, d.2 y p - d'.2 y p ≺₀ 1

/-- Local agreement to infinitesimals, through order `j`. -/
def Match (j : ℕ) (u v : Hy (Light × Tensor)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ≠ 0) → ell x ≲ 1 →
    (∀ p : Hy (V 3), pnorm j (u.1 - v.1) x p ≺₀ 1) ∧ cnorm j (u.2 - v.2) x ≺₀ 1

def SrcGrowth (j : ℕ) (d : Hy Seed) (r : Hy ℝ) : Prop :=
  (∀ x : Hy (V 4), Ev (x ≠ 0) → cnorm j d.1 x ≲ r * (1 + |ell x|)) ∧
    ∀ y p : Hy (V 3), Ev (y ≠ 0) → pnorm j d.2 y p ≲ r * (1 + |ell y|)

def OutGrowth (j : ℕ) (u : Hy (Light × Tensor)) (r : Hy ℝ) : Prop :=
  ∀ x : Hy (V 4), Ev (x ≠ 0) →
    (∀ p : Hy (V 3), pnorm j u.1 x p ≲ r * (1 + |ell x|)) ∧
      cnorm j u.2 x ≲ r * (1 + |ell x|)

class StabilityAPI : Prop where
  sound {k : ℕ} {g : Hy Tensor} : 8 ≤ k → Modeled (Gentle k) g →
    Ev ((cdGauge 8).mem g) → Ev (Sound k g)
  ev_bounds {ℓ j : ℕ} {d : Hy Seed} : Gate ℓ j d → ∃ C : ℝ, Ev (Bounds ℓ j d C)
  ev_lipBounds {ℓ j : ℕ} {d d' : Hy Seed} :
    Gate ℓ j d → Gate ℓ j d' → ∃ C : ℝ, 0 < C ∧ Ev (LipBounds ℓ j d d' C)
  matches_out {ℓ j : ℕ} {d d' : Hy Seed} :
    Gate ℓ j d → Gate ℓ j d' → Close d d' → Match j (output ℓ d) (output ℓ d')
  matches_d {ℓ j : ℕ} {d d' e e' : Hy Seed} :
    Gate ℓ j d → Gate ℓ j d' → Close d d' →
    e ≲g[srcG ℓ (j+8)] 1 → e' ≲g[srcG ℓ (j+8)] 1 → Close e e' →
    Match j (dOutput ℓ d e) (dOutput ℓ d' e')
  growth {ℓ j : ℕ} {d e : Hy Seed} {r : Hy ℝ} :
    Gate ℓ j d → Ev ((srcG ℓ (j+8)).mem e) → SrcGrowth (j+8) e r →
    OutGrowth j (dOutput ℓ d e) r
  tame {ℓ j : ℕ} {d d' : Hy Seed} {B r : Hy ℝ} :
    ℓ = 1 ∨ ℓ = 2 → Ev (1 ≤ B) →
    Modeled (Gentle (j+8)) d.1 → Modeled (Gentle (j+8)) d'.1 →
    (∀ i : ℕ, i ≤ j+8 → d ≲g[srcG ℓ i] B ^ (i-2)) →
    (∀ i : ℕ, i ≤ j+8 → d' ≲g[srcG ℓ i] B ^ (i-2)) →
    (∀ i : ℕ, i ≤ j+8 → d' - d ≲g[srcG ℓ i] r * B ^ i) →
    output ℓ d' - output ℓ d ≲g[outG j] r * B ^ (j+3)

/-! ## Consequences -/

private theorem const_mul_b {r s : Hy ℝ} (C : ℝ) (h : r ≲[Budget.base] s) :
    C * r ≲[Budget.base] s :=
  Budget.base.of_bound ((Budget.bound_base.mp h).const_mul C)

variable [StabilityAPI]

namespace Gate

export StabilityAPI (ev_bounds ev_lipBounds matches_out matches_d growth)

theorem sound (h : Gate ℓ j d) : Ev (Sound (j+8) d.1) :=
  StabilityAPI.sound (by omega) h.modeled (filter_all _ => (srcG_mem.mp ¡(h.mem)).1)

theorem law (h : Gate ℓ j d) : Ev (OutputLaw (j+8) ℓ d) :=
  let ⟨_, hb⟩ := h.ev_bounds
  filter_all _ => (¡hb).law

theorem bound (h : Gate ℓ j d) : output ℓ d ≲g[outG j] 1 :=
  let ⟨C, hb⟩ := h.ev_bounds
  ⟨C, filter_all _ => (¡hb).bound, Budget.base.of_bound (.const _)⟩

variable {r s : Hy ℝ}

theorem d_bound (h : Gate ℓ j d) (he : Ev ((srcG ℓ 8).mem e))
    (hr : e ≲g[srcG ℓ (j+3)] r) : dOutput ℓ d e ≲g[outG j] r :=
  let ⟨C, hb⟩ := h.ev_bounds
  let ⟨a, ha, ha'⟩ := hr
  ⟨C * a, filter_all _ => (¡hb).d_bound ¡he ¡ha, const_mul_b C ha'⟩

theorem lip (h : Gate ℓ j d) (h' : Gate ℓ j d') (hr : d' - d ≲g[srcG ℓ (j+3)] r) :
    output ℓ d' - output ℓ d ≲g[outG j] r :=
  let ⟨C, _, hb⟩ := h.ev_lipBounds h'
  let ⟨a, ha, ha'⟩ := hr
  ⟨C * a, filter_all _ => (¡hb).lip ¡ha, const_mul_b C ha'⟩

theorem quad (h : Gate ℓ j d) (h' : Gate ℓ j d') (hr : d' - d ≲g[srcG ℓ (j+3)] r) :
    output ℓ d' - output ℓ d - dOutput ℓ d (d' - d) ≲g[outG j] r ^ 2 :=
  let ⟨C, _, hb⟩ := h.ev_lipBounds h'
  let ⟨a, ha, ha'⟩ := hr
  ⟨C * a ^ 2, filter_all _ => (¡hb).quad ¡ha, const_mul_b C
    (by simpa only [sq] using ha'.mul ha')⟩

theorem d_lip (h : Gate ℓ j d) (h' : Gate ℓ j d') (hr : d' - d ≲g[srcG ℓ (j+3)] r)
    (he : Ev ((srcG ℓ 8).mem e)) (hs : e ≲g[srcG ℓ (j+3)] s) :
    dOutput ℓ d' e - dOutput ℓ d e ≲g[outG j] r * s :=
  let ⟨C, _, H⟩ := h.ev_lipBounds h'
  let ⟨a, ha, ha'⟩ := hr
  let ⟨b, hb, hb'⟩ := hs
  ⟨(C * a) * b, filter_all _ => (¡H).d_lip ¡ha ¡he ¡hb, (const_mul_b C ha').mul hb'⟩

theorem quad_add (h : Gate ℓ j d) (he : Gate ℓ j (d + e))
    (hr : e ≲g[srcG ℓ (j+3)] r) :
    output ℓ (d + e) - output ℓ d - dOutput ℓ d e ≲g[outG j] r ^ 2 := by
  simpa only [add_sub_cancel_left] using
    h.quad he (hr.congr (.of_forall (add_sub_cancel_left d e).symm))

private theorem cross_aux (h : Gate ℓ j d) (h' : Gate ℓ j d')
    (he : Gate ℓ j (d + e)) (he' : Gate ℓ j (d' + e))
    (hr : d' - d ≲g[srcG ℓ (j+3)] r) (hs : e ≲g[srcG ℓ (j+3)] s) (hsr : s ≲ r) :
    output ℓ (d' + e) - output ℓ d' - (output ℓ (d + e) - output ℓ d) ≲g[outG j] r * s := by
  have hm : Ev ((srcG ℓ 8).mem e) := by
    filter_upwards [he.mem, h.mem] with i he h
    simpa only [add_sub_cancel_left] using srcG_valid.sub_mem he h
  have hv := (outG_valid (k := j)).evValid
  have hq := hv.sub (h'.quad_add he' hs) (h.quad_add he hs)
  have hmul : s ^ 2 ≲ r * s := by simpa only [sq] using hsr.mul (.refl s)
  refine (hv.add (hq.trans_base hmul) (h.d_lip h' hr hm hs)).congr ?_
  exact .of_forall (by intro; abel)

/-- Second secant, estimating the two small parameters separately. -/
theorem cross (h : Gate ℓ j d) (h' : Gate ℓ j d')
    (he : Gate ℓ j (d + e)) (he' : Gate ℓ j (d' + e))
    (hr : d' - d ≲g[srcG ℓ (j+3)] r) (hs : e ≲g[srcG ℓ (j+3)] s) :
    output ℓ (d' + e) - output ℓ d' - (output ℓ (d + e) - output ℓ d) ≲g[outG j] r * s := by
  rcases bound_total s r with ht | ht
  · exact h.cross_aux h' he he' hr hs ht
  have hswap (x y z : Seed) : x + z + (y - x) = y + z := by abel
  have ha := h.cross_aux he (e := d' - d) (by simpa only [add_sub_cancel] using h')
    (by simpa only [hswap] using he') (by simpa only [add_sub_cancel_left] using hs) hr ht
  refine (ha.trans_base (.of_ev_eq (.of_forall (mul_comm s r)))).congr ?_
  apply Ev.of_forall
  intro
  rw [hswap, add_sub_cancel]
  abel

end Gate

/-! ## Recovering classical statements -/

omit [StabilityAPI] in
theorem exists_large_scale :
    ∃ N : Hy ℝ, (∀ c : ℝ, Ev (c ≤ N)) ∧ Ev (0 < N) ∧ N⁻¹ ≺₀ 1 := by
  let N : Hy ℝ := UIdx.index
  have h (c : ℝ) : Ev (c ≤ N) := by
    obtain ⟨n, hn⟩ := exists_nat_gt c
    exact filter_all _ => hn.le.trans (Nat.cast_le.mpr ¡(ev_index n))
  have hp : Ev (0 < N) := Ev.mono (h 1) fun hn => one_pos.trans_le hn
  refine ⟨N, h, hp, fun ε hε => ?_⟩
  filter_upwards [hp, h ε⁻¹] with i hi hε'
  rw [abs_one, mul_one, abs_of_pos (inv_pos.mpr hi)]
  exact (inv_le_comm₀ hi hε).mpr hε'

variable [TransferAPI]

theorem makeCoreAPI : CoreAPI where
  sound_of_echo := by
    intro k hk p hp g he hi hg
    apply ev_const.mp
    refine StabilityAPI.sound hk ((Anchor.of_echo hp he hg).modeled ?_)
      (.of_forall (Echo.cd_mem he hp hi))
    exact hi.of_le (by norm_num)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gas.makeCoreAPI

theorem makeBoundsAPI : BoundsAPI where
  stability := by
    intro k ℓ l K h j hjk hjl
    obtain ⟨N, hN, hp, ht⟩ := exists_large_scale
    let S : Hy (Set Seed) := tube ℓ (j+8) K N⁻¹
    have hg (d : Hy Seed) (hd : Ev (d ∈ S)) : Gate ℓ j d :=
      h.gate_tube ht hd hjk hjl
    have hb : Ev (∀ d ∈ S, Bounds ℓ j d N) := by
      refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
      obtain ⟨C, hc⟩ := (hg d hd).ev_bounds
      exact filter_all _ => (¡hc).mono ¡(hN C)
    have hl : Ev (∀ d d', d ∈ S → d' ∈ S → LipBounds ℓ j d d' N) := by
      refine ev_forall.mpr fun d => ev_forall.mpr fun d' =>
        ev_imp.mpr fun hd => ev_imp.mpr fun hd' => ?_
      obtain ⟨C, _, hc⟩ := (hg d hd).ev_lipBounds (hg d' hd')
      exact filter_all _ => (¡hc).mono ¡(hN C)
    apply ev_const.mp
    filter_upwards [hp, hb, hl] with i hp hb hl
    exact ⟨N⁻¹, inv_pos.mpr hp, N, hp, fun _ => hb _, fun _ _ => hl _ _⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gas.makeBoundsAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
