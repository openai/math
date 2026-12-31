module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Service
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectQuad
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ensemble
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.FieldSecant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Handoff for a mold

Quantitative interface between molds and prototypes. We choose the same
error bound and the same export operator (sending chests to Kerr inputs)
for the mold and all its sufficiently close realizations.

If `ρ` is the precision of the mold and `a` its spin, the mold chest
is within `ρ * ‖a‖` of its comparison target. We use the handoff at
twice this error bound, so there is room to accommodate approximation.
The handoff constant applies both in the target error bound and in
a Lipschitz estimate; the latter will be used for *different* comparisons
(approximation of the prototype; variation with the parameters; variation
with a perturbation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter Optics Kerr SmoothBranching.Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

structure Exporter where
  g : Chest → V 4 → Mat 4 4
  C : ℝ
  b : ℝ
  F : ADM.Expansion

namespace Exporter
open Handoff
variable {N : ℕ} (E : Exporter)

def α : ℝ := E.b + E.b

def proto (M : Mold N) : Prototype N :=
  ⟨M.edge, E.g M.c, tx 0 M.a, E.C * E.α, M.τ⟩

/-- Domain where we use the export operator. -/
def Safe (n : ℕ) (A : ℝ) (M : Mold N) (c : Chest) : Prop :=
  Chest.Approx n (7*A) c ∧ Chest.Near n (7*A) c M.c E.b

structure Sends (k n : ℕ) (A : ℝ) (M : Mold N) : Prop where
  const_pos : 0 < E.C
  buffer : 0 < E.b
  center : E.Safe n A M M.c
  courier : Courier k n A E.C M.a E.α E.F E.g
  adm {c} : E.Safe n A M c → Admissible n A M.a E.α c

lemma supply [CourierAPI] (k : ℕ) :
    ∀ᶠ A in (atTop : Filter ℝ), ∃ n ≥ k, ∀ ε > 0, ∃ ρ > 0,
      ∀ {N} {t : Template N} {M : Mold N} {l}, n ≤ l → M.Good l (7*A) t ρ →
      ∃ E : Exporter, E.Sends k n A M ∧ (E.proto M).Approximates k t ε := by
  obtain ⟨F,hF⟩ := CourierAPI.build
  filter_upwards [hF k] with A ⟨n, C, δ, hn, hC, hδ, build⟩
  refine ⟨n, hn, fun ε hε => ?_⟩
  obtain ⟨ρ, hρ, hρ₁, hρδ, hρε, hρC⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2*ρ ≤ δ ∧ ρ ≤ ε/2 ∧ C * (2*ρ) ≤ ε/2 := by
    refine ⟨min (min 1 (δ/2)) (min (ε/2) (ε/2/(2*C))), by positivity,
      (min_le_left ..).trans (min_le_left ..),
      (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp ((min_le_left ..).trans (min_le_right ..)),
      (min_le_right ..).trans (min_le_left ..), ?_⟩
    rw [← mul_assoc, mul_comm C 2, ← le_div_iff₀' (by positivity : 0 < 2*C)]
    exact (min_le_right ..).trans (min_le_right ..)
  refine ⟨ρ, hρ, ?_⟩
  intro N t M l hl hm
  have hρε' : ρ ≤ ε := by linarith
  have hτ₁ := hm.τ.2.trans hρ₁
  have haρ : ‖M.a‖ ≤ ρ := hm.a.2.trans (mul_le_of_le_one_right hρ.le hτ₁)
  have haτ : ‖M.a‖ ≤ M.τ := hm.a.2.trans (mul_le_of_le_one_left hm.τ.1.le hρ₁)
  let b := ρ * ‖M.a‖
  have hb : 0 < b := mul_pos hρ hm.a.1
  have hbρ : b ≤ ρ := mul_le_of_le_one_right hρ.le (haρ.trans hρ₁)
  have hsq : ‖M.a‖ ^ 2 ≤ b+b := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right haρ (norm_nonneg _)).trans
      (le_add_of_nonneg_right hb.le)
  obtain ⟨g, hg⟩ := build M.a (b+b) (by positivity) (by linarith) hsq
  let U : Exporter := ⟨g, C, b, F⟩

  have adm {c} (hc : U.Safe n A M c) : Admissible n A M.a (b+b) c :=
    ⟨hc.1, hc.2.trans (hm.near.mono hl le_rfl)⟩
  have hcenter : U.Safe n A M M.c := by
    have hn' : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine ⟨⟨hm.late.lower hn', 1, zero_lt_one, ?_⟩, Chest.Near.self.weaken hb.le⟩
    exact fun _ h => ⟨M.c, hm.late, Chest.Near.self.weaken h.le, rfl, fun _ _ _ => rfl⟩
  have hU : U.Sends k n A M :=
    ⟨hC, hb, hcenter, hg, fun h => adm h⟩
  refine ⟨U, hU, ?_⟩
  have he : C*(b+b) ≤ ε/2 * ‖M.a‖ := calc
    _ = (C*(2*ρ)) * ‖M.a‖ := by dsimp [b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hρC (norm_nonneg _)
  have hs : Model.spin (U.proto M).p = M.a := by simp [proto, Model.spin]
  refine { reg := hm.reg
           input := (hg.single _ (adm hcenter)).2.2
           η_pos := mul_pos hC (add_pos hb hb)
           τ_pos := hm.τ.1
           τ_le := hm.τ.2.trans hρε'
           tiny := ?_
           aligned := ?_
           band := by rw [hs]; exact hm.band
           shape :=
             ⟨fun _ h => (hm.matches_template.f_est _ h).trans hρε',
              fun _ h => (hm.matches_template.A_est _ h).trans hρε'⟩ }
  · change ‖tx 0 M.a‖ + C*(b+b) ≤ ε * M.τ
    rw [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
    calc
      _ ≤ ε/2 * M.τ + ε/2 * M.τ := add_le_add
        (hm.a.2.trans (mul_le_mul_of_nonneg_right hρε hm.τ.1.le))
        (he.trans (mul_le_mul_of_nonneg_left haτ (by positivity)))
      _ = _ := by ring
  · rw [hs]
    exact he.trans (mul_le_mul (by linarith) (norm_le_rad _) (norm_nonneg _) hε.le)

end Exporter

def Exporter.run (E : Exporter) {N : ℕ} (M : Mold N) (m : Manifest) : Optics.Run :=
  ⟨m.patterns M.a, fun z => E.g (m.c z)⟩

namespace Exporter

/-- The chests stay eligible for handoff throughout a family,
and depend slowly on the parameters. -/
structure Mobile (E : Exporter) (n : ℕ) (A : ℝ) {N : ℕ} (M : Mold N)
    (m : Manifest) (L : ℝ) : Prop where
  adm (z) : z ∈ params → Handoff.Admissible n A M.a E.α (m.c z)
  slow (z z') : z ∈ params → z' ∈ params →
    Chest.Near n (7*A) (m.c z) (m.c z') (L * dist z z')
  runs : m.tank.Runs 7 (7*A) m.cargo.inlet m.c

variable {A : ℝ} {k n j N : ℕ} {M : Mold N} {E : Exporter} {u : Tilt N} {m : Manifest}

lemma relax {g g' : V 4 → Mat 4 4} {δ δ' : ℝ}
    (h : InClose k g g' δ) (hle : δ ≤ δ') :
    InClose k g g' δ' :=
  fun z hz => (h z hz).trans hle

lemma get_tol {δ : ℝ} (hE : E.Sends k n A M) (hd : 0 < δ) :
    ∃ tol > 0, tol ≤ E.b ∧ tol ≤ δ ∧ E.C * tol ≤ δ :=
  ⟨_, lt_min hE.buffer (lt_min hd (div_pos hd hE.const_pos)), min_le_left ..,
    (min_le_right ..).trans (min_le_left ..),
    (le_div_iff₀' hE.const_pos).mp ((min_le_right ..).trans (min_le_right ..))⟩

lemma Sends.near [Edge.TankAPI] (hE : E.Sends k n A M)
    (hZ : 6 < 7*A) (hj : 10 ≤ j) (hjn : n+1 ≤ j)
    {tol δ : ℝ} (hs : tol ≤ E.b) (ht : tol ≤ δ) (ht' : E.C * tol ≤ δ)
    {d} (h : m.Good j (7*A) d M.a)
    (hn : m.NearMold j (7*A) M u tol)
    (ha : ∀ z ∈ params, Chest.Approx n (7*A) (m.c z)) :
    E.Mobile n A M m tol ∧ (E.run M m).Near k (E.proto M) u δ := by
  have close {z} (hz : z ∈ params) : Chest.Near n (7*A) (m.c z) M.c tol :=
    (hn.chest.at hz).mono (by omega) le_rfl
  have hm : E.Mobile n A M m tol :=
    ⟨fun z hz => hE.adm ⟨ha z hz,(close hz).weaken hs⟩,
      fun _ _ => (hn.chest.mono hjn le_rfl).slow, h.runs.lower (by omega)⟩
  refine ⟨hm,h.reg hj hZ,
    fun z hz => (hE.courier.single _ (hm.adm z hz)).2.2, hn.shape.raise ht,
    fun z hz => relax (hE.courier.lip _ _ (hm.adm _ hz) (hE.adm hE.center) _ (close hz)) ht',
    fun z hz z' hz' =>
      relax (hE.courier.lip _ _ (hm.adm _ hz) (hm.adm _ hz') _
        (hm.slow _ _ hz hz')) ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ht' dist_nonneg

/-! ### Secants through the handoff -/

private lemma short {θ : Quad} {w : Hy (Four → Param)}
    (hw : θ.Smooth w) (a b : Four) (e : a.1 = b.1) :
    dist (w a) (w b) ≲ θ.ε := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  change i = j at e
  subst j
  cases a <;> cases b
  · simp only [dist_self]; exact Bound.zero
  · simpa only [← dist_eq_norm_sub, dist_comm] using hw.rate i
  · simpa only [← dist_eq_norm_sub] using hw.rate i
  · simp only [dist_self]; exact Bound.zero

lemma shrink_test {p : Hy (ℝ → Prop)} (h : ∀ r : ℝ, 0 < r → Ev (p r)) :
    ∃ r : Hy ℝ, Ultra.Near (𝓝 0) r ∧ Ev (0 < r) ∧ Ev (p r) := by
  obtain ⟨d,hd,h⟩ := overspill (fun d => p (1 / (d+1))) (fun _ => h _ (by positivity))
  exact ⟨1 / (d+1), hd.map tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall (by intro; change 0 < (1 : ℝ) / (d+1); positivity), h⟩

lemma Sends.regular (hE : E.Sends k n A M) (hZ : 6 < 7*A)
    {ι : Type} {l : Filter ι} {ms : ι → Manifest} {L : ℝ} (hL : 0 ≤ L)
    (hm : E.Mobile n A M m L) (hs : ∀ᶠ s in l, E.Mobile n A M (ms s) L)
    (hc : ∀ e > 0, ∀ᶠ s in l, Manifest.Close n (7*A) M.a (ms s) m e) :
    RegularRun k l (fun s => E.run M (ms s)) (E.run M m) where
  close η hη := by
    obtain ⟨tol, ht, -, ht₁, ht₂⟩ := get_tol hE hη
    filter_upwards [hc tol ht, hs] with _ hc hs
    exact ⟨hc.shape.raise ht₁, fun z hz =>
      relax (hE.courier.lip _ _ (hs.adm z hz) (hm.adm z hz) _ (hc.chest.at hz)) ht₂⟩
  smooth t ht θ w hw hw' z hz := by
    obtain ⟨r, hr, hp, hc'⟩ := shrink_test
      (p := fun r => ∀ i, Manifest.Close n (7*A) M.a (ms (t i)) m r)
      (fun e he => eventually_all.mpr fun i => (ht i).ev (hc e he))
    have hc := eventually_all.mp hc'
    have hs := fun i => (ht i).ev hs
    let cs : Hy (Four → Chest) := fun a => (ms (t a.1)).c (w a)
    have htest := Chest.tests_smooth le_rfl hZ hm.runs
      (c := fun i => (ms (t i)).c) (r := fun _ => r) (fun _ => hr) (fun _ => hp)
      (fun i => by filter_upwards [hc i] with _ h using h.tests) hw hw'
    refine hE.courier.calm (c := cs) ?_ ⟨?_,htest.1,?_⟩ z hz
    · apply eventually_all.mpr
      intro a
      filter_upwards [hs a.1,hw' a] with _ hs ha using hs.adm _ ha
    · intro a b
      let d : Hy ℝ := L * dist (w a) (w b)
      have hd : Ultra.Near (𝓝 0) d := by
        simpa only [dist_self,mul_zero] using!
          tendsto_const_nhds (x := L) |>.mul ((hw.near a).tendsto.dist (hw.near b).tendsto)
      have hn : Ev (0 ≤ d) :=
        .of_forall (mul_nonneg hL dist_nonneg)
      by_cases e : a.1 = b.1
      · refine ⟨θ.ε + d, ⟨?_, θ.small.add (near_zero_iff.mp hd),
          fun _ => Bound.add .rfl ((short hw a b e).const_mul L)⟩, ?_⟩
        · filter_upwards [θ.pos,hn] with _ he hd using add_pos_of_pos_of_nonneg he hd
        · filter_upwards [hs b.1,hw' a,hw' b,θ.pos] with _ hb ha' hb' he
          unfold cs
          rw [e]
          exact (hb.slow _ _ ha' hb').weaken (le_add_of_nonneg_left he.le)
      · refine ⟨r + d + r, ⟨?_, ((near_zero_iff.mp hr).add
          (near_zero_iff.mp hd)).add (near_zero_iff.mp hr), fun he => (e he).elim⟩, ?_⟩
        · filter_upwards [hp,hn] with _ ha hd using
            add_pos (add_pos_of_pos_of_nonneg ha hd) ha
        · filter_upwards [hc a.1,hc b.1,hw' a,hw' b] with _ h₁ h₂ ha hb using
            ((h₁.chest.at ha).trans (hm.slow _ _ ha hb)).trans (h₂.chest.at hb).symm
    · intro p hp'
      simpa only [show 7*A/7 = A by ring] using
        htest.2 p ((show 0 ≤ 5*A by linarith).trans hp'.1) hp'.2

lemma Sends.solo (hE : E.Sends k n A M) (hZ : 6 < 7*A)
    {L : ℝ} (hL : 0 ≤ L) (hm : E.Mobile n A M m L) :
    (E.run M m).Solo := by
  exact (hE.regular (l := (⊤ : Filter Unit)) (ms := fun _ => m) hZ hL hm
    (.of_forall (fun _ => hm)) (fun e he => .of_forall fun _ => .self _ _ he)).smooth
    (fun _ => ()) (fun _ => tendsto_top)

end Exporter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
