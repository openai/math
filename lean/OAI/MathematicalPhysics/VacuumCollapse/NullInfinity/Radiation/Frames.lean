module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label.Offset
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Round
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Switch
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Law
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label.Estimate

/-!
# Change of marking for incoming news

This assembles `FramesAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

section

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching.Cartan SmoothBranching.NP.G

namespace Frames.Label
open SmoothBranching

variable {f f' σ σ' : News} {l r : Label}

lemma carry_zero (l : Label) (h : Primitive σ f) : EarlyZero (l.carry σ) := by
  intro n hn
  have ht : Tendsto (fun t => l.b n * t + l.c n) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (l.pos hn))
  let m := l.a n • l.actL n
  have k := (m.continuous.tendsto _).comp ((h.1 _ (l.sky_ψ.1 hn)).comp ht)
  rw [map_zero] at k
  exact k.congr (fun t => (l.carry_tx σ hn t).symm)

@[expose] public def Normalized (l : Label) : Prop :=
  ∀ p ∈ cyl, l.offset p = 0

lemma normalize (h : Primitive σ f) (h' : Primitive σ' f')
    (e : ∀ p ∈ cyl, σ' p - l.carry σ p = l.offset p) :
    l.Normalized := by
  intro p hp
  have t := (h'.1 _ hp).sub (l.carry_zero h _ hp)
  rw [sub_zero] at t
  exact l.offset_zero hp (t.congr (fun _ => e _ (tx_mem_cyl.mpr hp)))

lemma primitive (h : Primitive σ f) (ha : Angular σ) (ha' : Angular σ')
    (e : EqOn σ' (l.carry σ) cyl) :
    Primitive σ' (l.pull f) := by
  constructor
  · exact fun n hn => (l.carry_zero h n hn).congr (fun _ => (e (tx_mem_cyl.mpr hn)).symm)
  intro p hp
  obtain ⟨t, n, rfl⟩ : ∃ t n, tx t n = p := ⟨_, _, tx_sp p⟩
  have hn := tx_mem_cyl.mp hp
  have df := (ha _ (l.mem hp)).cd.differentiableAt infinity
  let m := l.a n • l.actL n
  have d := m.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_tx_left (df.comp _ (l.df hp)))
  have et : (fun x => σ' (tx x n)) = m ∘ (fun x => (σ ∘ l.map) (tx x n)) := funext fun x => by
    rw [e (tx_mem_cyl.mpr hn), l.carry_eq _ (tx_mem_cyl.mpr hn), sp_tx]; rfl
  rw [← et, l.pd0_comp hp df, sp_tx] at d
  have d' := hasDerivAt_tx_left ((ha' _ hp).cd.differentiableAt infinity)
  rw [d'.unique d, l.pull_eq _ hp, sp_tx, h.2 _ (l.mem hp)]
  change l.actL n _ = _ • l.a n • l.actL n _
  rw [map_smul, map_smul, a, inv_smul_smul₀ (l.pos hn).ne']

variable [GeometryAPI] [YMAPI] [GAPI]

public lemma pull_mark (hl : l.Admissible) (hn : l.Normalized) {c : Collar} (hx : c.Valid f)
    {w v v'}
    (h : Round c.g c.Ω c.z w v)
    (hs : Shear c.g c.z w v σ) (hp : Primitive σ f)
    (h' : Round c.g c.Ω (c.z ∘ l.map) (l.weight w) v') :
    Shear c.g (c.z ∘ l.map) (l.weight w) v' (l.carry σ) ∧
      Primitive (l.carry σ) (l.pull f) ∧
      ({ c with z := c.z ∘ l.map }).Valid (l.pull f) := by
  have hz := hx.parametrizes
  have hz' := hl.parametrizes hz
  have ha : Angular σ := fun _ h => (hs _ h).1
  have hs' : Shear c.g (c.z ∘ l.map) (l.weight w) v' (l.carry σ) := by
    obtain ⟨σ', hs'⟩ := shear_exists hx hz' h'
    intro p hm
    have d := shear_law hx hz h hs hz' h' hs' hl (fun _ _ => ⟨rfl, rfl⟩) p hm
    have k : σ' p = l.carry σ p :=
      (sub_eq_zero.mp (d.trans (hn p hm))).trans (l.carry_eq _ hm).symm
    obtain ⟨a, b⟩ := hs' _ hm
    exact ⟨⟨l.cd_carry ha hm, k ▸ a.symm, k ▸ a.tangent, k ▸ a.trace⟩, k ▸ b⟩
  have pr := primitive hp ha (fun p h => (hs' p h).1) (fun _ _ => rfl)
  exact ⟨hs', pr, { hx with
    parametrizes := hz'
    mark := ⟨_, _, _, h', hs', pr⟩ }⟩

lemma pull_valid (hl : l.Admissible) (hn : l.Normalized) {c : Collar} (hx : c.Valid f) :
    ({ c with z := c.z ∘ l.map }).Valid (l.pull f) := by
  obtain ⟨w, v, σ, h, hs, hp⟩ := hx.mark
  obtain ⟨v', h'⟩ := Conformal.round hl.left hx h
  exact (pull_mark hl hn hx h hs hp h').2.2

public lemma good (hl : l.Admissible) (hn : l.Normalized) (hi : LeftInvOn r.map l.map cyl) :
    Frames.Good l.pull where
  continuous := l.continuous_pull
  sub := l.pull_sub
  smooth := hl.smooth_pull
  bound := pull_bounded hi
  band := pull_band hi
  power hf hg e p hp := by rw [hl.power_pull hf hp, hl.power_pull hg hp, e _ (l.mem hp)]
  memory hf cf hg cg e n hn := by
    rw [l.pull_memory hf cf hn, l.pull_memory hg cg hn, e _ (l.sky_ψ.1 hn)]
  valid hx := ⟨_, pull_valid hl hn hx⟩

lemma switch {c : Collar} {z : V 4 → V 4} (hf : Smooth f) (hf' : Smooth f')
    (hx : c.Valid f) (hx' : ({ c with z }).Valid f') :
    ∃ l : Label, EqOn z (c.z ∘ l.map) cyl ∧
      ∀ r : Label, InvOn r.map l.map cyl cyl →
      l.Admissible ∧ Frames.Good l.pull ∧ l.pull f = f' := by
  obtain ⟨w, v, σ, h, hs, hp⟩ := hx.mark
  obtain ⟨w', v', σ', h', hs', hp'⟩ := hx'.mark
  have hz := hx.parametrizes
  have hz' : Parametrizes z := hx'.parametrizes

  let := switchAPI
  obtain ⟨l, hl, e⟩ := SwitchAPI.switch isOpen_univ (convex_univ ..) univ_nonempty
    (valid_face hx) hz h (fun _ hmem _ => weak_of_round hz' h' hmem)
  refine ⟨l, fun _ hmem => (e _ hmem trivial).1, fun r hi => ?_⟩
  have k := admissible_of_inv hl hi
  have d (p) (hm : p ∈ cyl) : σ' p - l.carry σ p = l.offset p := by
    rw [l.carry_eq _ hm]
    exact shear_law hx hz h hs hz' h' hs' k (fun _ hmem => e _ hmem trivial) _ hm
  have hn := normalize hp hp' d
  refine ⟨k, good k hn hi.1, ?_⟩
  have ec : EqOn σ' (l.carry σ) cyl :=
    fun p hmem => sub_eq_zero.mp ((d p hmem).trans (hn p hmem))
  have hpp := primitive hp (fun p h => (hs p h).1) (fun p h => (hs' p h).1) ec
  exact smooth_ext (k.smooth_pull hf) hf' fun p h => (hpp.2 p h).trans (hp'.2 p h).symm

omit [GeometryAPI] [YMAPI] [GAPI] in
lemma inv {z z' : V 4 → V 4} (hz' : Parametrizes z')
    (e : EqOn z' (z ∘ l.map) cyl) (e' : EqOn z (z' ∘ r.map) cyl) :
    LeftInvOn r.map l.map cyl :=
  fun _ hp => hz'.bij.injOn (r.mem (l.mem hp)) hp ((e' (l.mem hp)).symm.trans (e hp).symm)

end Frames.Label

open Frames

public theorem makeFramesAPI [GeometryAPI] [YMAPI] [GAPI] : FramesAPI where
  change {f g c z} hf hg hx hx' := by
    obtain ⟨l, e, h⟩ := Label.switch hf hg hx hx'
    obtain ⟨r, e', h'⟩ := Label.switch (z := c.z) hg hf hx' hx
    have hi : InvOn r.map l.map cyl cyl :=
      ⟨Label.inv hx'.parametrizes e e', Label.inv hx.parametrizes e' e⟩
    obtain ⟨kl, gl, eq⟩ := h r hi
    obtain ⟨kr, gr, _⟩ := h' l hi.symm
    exact ⟨_, _, gl, gr, fun _ => kr.inverse kl hi.2, fun _ => kl.inverse kr hi.1, eq⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Radiation.makeFramesAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation
