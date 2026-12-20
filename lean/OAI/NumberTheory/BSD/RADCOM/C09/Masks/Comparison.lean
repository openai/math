module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Fan
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible

/-! # Finite-mesh comparison

At a given mesh, star comparison identifies a trial rank with an
augmented capacity limit at late shifts; at clear data, already with
capacity at zero shift. And this capacity is within controlled error
of true (non-augmented) pressure. Thus:

1. At clear data, trial rank is close to true pressure.
2. Comparing trials at any two meshes, at a common late shift,
   the pressure cancels. Taking the shifts late enough, all we need
   on the data is regularity. And then even this can be dropped by
   density, since both trial ranks are continuous in the cut inputs.

Uniformity in these estimates will be crucial for saturation:
the error **per unit opposite rank** depends only on center width,
portions, and mesh, tending to zero.

See `mesh_compare`, `clear_compare`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
open Filter Topology
variable [W.Core] {R : Rotor W G} {T : Kernel W G} {m n : ℕ}
variable [Finite I] [Fintype J]

namespace Portions
variable (p : Portions J) (v : Venue L I)

/-- Select masks of the portions. -/
def select (d : ℝ → ℝ → W.G.Cut) (j : J) := d (p.l j) (p.r j)

/-- Rank of trial selection. -/
def trial (T : Kernel W G) (d : ℝ → ℝ → W.G.Cut) (M : W.G.Cut) (C : J → W.G.Cut) :=
  len (v.play T (p.select d) M C)

/-- True pressure, using opposite domain with shift z and
the corresponding scale. -/
def target (M : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) (z : Z G) :=
  p.value z.R v.obj (v.domain M z) C t

variable [L.Ready] (a : Reel R T n)

/-- Capacity at finite mesh, with the same shift. -/
private def cap (M : W.G.Cut) (C : J → W.G.Cut) (z : Z G) :=
  let N := a.net v M (p.targets n v.obj C)
  W.capAt z.R N.obj (N.kernel (a.profiles v) z) T.width

variable {M : W.G.Cut} {C : J → W.G.Cut}

private lemma cap_le [SoftHard.Service.{0}]
    (hm : W.Reg v.obj M) (z : Z G) (hb : Light v.obj (host v.obj) z.R)
    (hc : ∀ j, Light v.obj (C j) z.R) :
    |p.cap v a M C z - p.target v M C T.width z| ≤
      p.err T.width n * W.r v.obj := by
  have he : ∀ i, W.Reg v.obj (p.targets n v.obj C i) :=
    p.spread_all hb.reg (fun j => (hc j).reg)
  simp only [cap]
  rw [a.cap_net v hm he]
  exact p.estimate z.R_pos (v.domain_le hm.le z) hb hc
    (T := a.tile) (Z := a.kernel z) a.apart (a.cell z) _

private lemma cap_late [SoftHard.Service.{0}]
    (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    ∀ᶠ t in atTop,
      |p.cap v a M C (Z.tau t) - p.target v M C T.width (Z.tau t)| ≤
        p.err T.width n * W.r v.obj := by
  have hz : Tendsto (fun t => (Z.tau t : Z G).R) atTop atTop := Real.tendsto_exp_atTop
  filter_upwards [hz.eventually (eventually_light hm.bundle.reg_full),
    hz.eventually (eventually_all.mpr fun j => eventually_light (hc j))]
  exact fun t => p.cap_le v a hm _

variable [C08.AlgebraTheory]

omit [Fintype J] in
private lemma rank_eq (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    p.trial v T a.mask M C =
      len ((a.net v M (p.targets n v.obj C)).diag T (host T.obj) (a.profiles v)) := by
  have he : ∀ i, W.Reg v.obj (p.targets n v.obj C i) :=
    p.spread_all hm.bundle.reg_full hc
  rw [a.net_diag v he]
  exact a.len_play v p hm.le (fun j => (hc j).le)

variable [W.Scaled] [R.Law] [R.HasTapes] [C08.StarTheory.{0}]

omit [Fintype J] in
private lemma cap_tendsto (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    Tendsto (fun t => p.cap v a M C (Z.tau t)) atTop (𝓝 (p.trial v T a.mask M C)) := by
  have he : ∀ i, W.Reg v.obj (p.targets n v.obj C i) :=
    p.spread_all hm.bundle.reg_full hc
  have h := a.center.star_spec.late Profile.lsc_zero
    (by rw [a.center.ker_zero]; exact a.center.neutral.bundle.reg_full)
    (a.net_input v hL hx hm he) (a.profiles_lsc v)
  rw [a.center.ker_zero,
      show len (W.η.ob T.obj).full = T.width from a.center.rank_eq] at h
  rw [p.rank_eq v a hm hc]
  exact h

variable [SoftHard.Service.{0}]

lemma clear_compare (hL : L.Normal R) (hx : W.Neutral v.X)
    (hm : W.Clear v.obj M) (hc : ∀ j, W.Clear v.obj (C j)) :
    |p.trial v T a.mask M C - p.target v M C T.width 1| ≤ p.err T.width n * W.r v.obj := by
  have hb := hm.neutral.clear_full
  have he : ∀ i, W.Clear v.obj (p.targets n v.obj C i) := p.spread_all hb hc
  have h : p.cap v a M C 1 = p.trial v T a.mask M C := by
    rw [p.rank_eq v a hm.reg (fun j => (hc j).reg)]
    exact a.center.star_spec.clear (a.net_input v hL hx.bundle hm.reg (fun i => (he i).reg))
      (a.net_clear v hx hm he) (a.profiles_lsc v) 1
  have e : (1 : Z G).R = 1 := by simp
  rw [← h]
  exact p.cap_le v a hm.reg _ (e.symm ▸ light_one hb) (e.symm ▸ fun j => light_one (hc j))

variable (b : Reel R T m)

private lemma regular_compare (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    |p.trial v T a.mask M C - p.trial v T b.mask M C| ≤
      (p.err T.width n + p.err T.width m) * W.r v.obj := by
  apply le_of_tendsto (((p.cap_tendsto v a hL hx hm hc).sub
    (p.cap_tendsto v b hL hx hm hc)).abs)
  filter_upwards [p.cap_late v a hm hc, p.cap_late v b hm hc] with t ha hb
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ha ((abs_sub_comm ..).trans_le hb))

lemma mesh_compare [W.Dense] (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : M ≤ host v.obj) (hc : ∀ j, C j ≤ host v.obj) :
    |p.trial v T a.mask M C - p.trial v T b.mask M C| ≤
      (p.err T.width n + p.err T.width m) * W.r v.obj := by
  have approx {X} (h : X ≤ host v.obj) :
      ∃ x, (∀ k : ℕ, W.Reg v.obj (x k)) ∧ Tendsto x atTop (𝓝 X) :=
    mem_closure_iff_seq_limit.mp (Coh.Dense.visible ⟨v.bundle hx, h⟩).mem_closure
  obtain ⟨x, hx', hxM⟩ := approx hm
  choose c hc' hcC using fun j => approx (hc j)
  have cont (d) :
      Tendsto (fun k => p.trial v T d (x k) (fun j => c j k))
        atTop (𝓝 (p.trial v T d M C)) := by
    unfold trial Venue.play Weaver.trialCut Coh.cyl
    refine (continuous_len.tendsto _).comp ?_
    apply Tendsto.meets
    · exact tendsto_const_nhds.inf_nhds (tendsto_const_nhds.mul hxM)
    · exact fun j => Tendsto.obCross _ _ tendsto_const_nhds (hcC j)
  exact le_of_tendsto' ((cont _).sub (cont _)).abs fun k =>
    p.regular_compare v a b hL hx (hx' k) (fun j => hc' j k)

end Portions
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
