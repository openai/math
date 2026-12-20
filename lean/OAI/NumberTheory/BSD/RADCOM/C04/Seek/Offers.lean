module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Expedition
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Watch
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Smooth

/-!
# First upper prices on the full filter
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Expedition.Ok

open Filter Real OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {E : Curve} {g : ℕ} {e : Expedition E g} (h : e.Ok)
include h

lemma wt_pos [Bins] :
    ∀ᶠ i in seekFilter g, 0 < e.weight i :=
  h.ready.mono fun _ hi => Play.weight_pos hi _

lemma rank_anti [Bins] :
    ∀ᶠ i in seekFilter g, Antitone (e.rank i) := by
  filter_upwards [h.ready, h.wt_pos] with i hi hp
  exact fun _ _ hz => div_le_div_of_nonneg_right
    (len_mono (Play.peak_anti hi _ hz)) hp.le

lemma watch_anti [Bins] (f : Target E g) (u : ℝ) :
    ∀ᶠ i in seekFilter g, Antitone (e.watch f u i) :=
  h.ready.mono fun _ hi => Play.watch_anti hi _ u

variable [Navigate] [Advance]

omit h [Navigate] [Advance] in
private lemma via_discount {r b : SeekIdx g → ℝ} {a : ℝ} (d : ℕ)
    (hb : Tendsto b (seekFilter g) (𝓝 a))
    (h : ∀ᶠ i in seekFilter g, discount i.2 ^ d * r i ≤ b i + 1 / i.2) :
    r ≤ᵃ[seekFilter g] (fun _ => a) := by
  have big := high (g := g)
  have hd : Tendsto (fun i => discount i.2 ^ d) (seekFilter g) (𝓝 1) := by
    unfold discount
    simpa using ((tendsto_const_nhds (x := 1)).sub
      ((tendsto_const_nhds (x := 1)).div_atTop (tendsto_sqrt_atTop.comp big))).pow d
  have lim : Tendsto (fun i => (b i + 1 / i.2) / discount i.2 ^ d) (seekFilter g) (𝓝 a) := by
    simpa only [add_zero, div_one] using!
      (hb.add (tendsto_const_nhds.div_atTop big)).div hd one_ne_zero
  exact ALE.trans (ALE.of_eventually ((h.and (hd.eventually (lt_mem_nhds zero_lt_one))).mono
    fun _ hi => (le_div_iff₀' hi.2).mpr hi.1)) lim.ale

private lemma watch_bound {f : Target E g} (hf : f.Allowed e.W)
    (z : ℝ) {b : ℕ} (hb : 0 < b) :
    ∀ᶠ i in seekFilter g, ∀ u, 0 ≤ u →
      discount i.2 ^ (g+1) * smooth b (g+1) (e.watch f u i) z ≤
        exp (-z) * (1 - Cube.moment 1 Finset.univ (f.β e.W i.2) u) + 1 / i.2 := by
  have hz := tendsto_log_atTop.comp (high (g := g))
  filter_upwards [h.ready, h.route hf,
    hz.eventually (eventually_ge_atTop |z|), hz.eventually (eventually_ge_atTop (b:ℝ))]
    with i hi hr hz hb' u hu
  have hstep := Advance.bound _ hi _ hr.1 _ hr.2 b hb hb' z hz u hu
  have hcard : (e.panel f i).todo.card = g + 1 := by simp [Axis]
  rw [hcard] at hstep
  exact hstep

/-- Initial price for normalized gap; exponential width discount on calls. -/
lemma first_offer {f : Target E g} (hf : f.Allowed e.W) {u : ℝ} (hu : 0 ≤ u) :
    Offer (seekFilter g) (g+1) (e.watch f u) (1 - exp (-f.width) * f.call e.W u) := by
  rw [← hf.moment_gamma h.wpos hu]
  intro z ε hε
  filter_upwards [eventually_gt_atTop 0] with b hb
  refine via_discount (g+1) ?_ ((h.watch_bound hf z hb).mono fun i hi => hi u hu) ε hε
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
    ((f.moment_beta e.W u).comp tendsto_snd_findUF))

/-- Price for rank, by sending the strike to infinity within each component. -/
lemma rank_offer : Offer (seekFilter g) (g+1) e.rank 1 := by
  obtain ⟨f, hf⟩ := Target.exists_allowed E g h.W
  intro z ε hε
  filter_upwards [eventually_gt_atTop 0] with b hb
  refine via_discount (g+1) tendsto_const_nhds ?_ ε hε
  filter_upwards [h.watch_bound hf z hb] with i hi
  have t : Tendsto (fun u => smooth b (g+1) (e.watch f u i) z) atTop
      (𝓝 (smooth b (g+1) (e.rank i) z)) :=
    smooth_tendsto fun _ => Play.tendsto_watch (e.panel f i) _
  refine le_of_tendsto (tendsto_const_nhds.mul t) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  exact (hi u hu).trans (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_self _ Cube.moment_nonneg) (exp_pos _).le) le_rfl)

end OAI.NumberTheory.BSD.RADCOM.Find.Expedition.Ok
