module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Shoot

/-!
# The red phase reading theorem

To finish the reading theorem we show smooth persistence of the
unit-normalized slots over plotting tests. We use shooting: given a
base solution (constructed in Fill), there are nearby solutions, by
implicit function. By local uniqueness of the recurrent phase and
uniqueness of alignment, they are the prescribed readings.

Other normalizations follow by the dilation formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ}

lemma Red.results {P : ℝ} {g : Met} {e : Phase} {r : Rates}
    (h : Red a P g e r) : RedFacts a P g e r where
  unique := h.unique
  read_eq := h.read_eq
  present := h.present
  lives := h.lives_all
  outward := h.outward_all
  echo := h.echo
  echo_turn := h.echo_turn
  reg := h.reg
  slow_ok := h.slow_ok
  slow_diag := h.slow_spec.2
  slow_unique := h.slow_unique
  slow_positive := h.positive_all h.slow_ok
  slow_taut := h.slow_taut' h.slow_ok
  slow_ortho := h.slow_ortho' h.slow_ok
  slow_isotropic := h.slow_isotropic' h.slow_ok
  slow_dual := h.slow_dual' h.slow_ok
  contact_eigen := h.contact_eigen
  hyperbolic := h.hyperbolic
  isolated := h.isolated
  nsmul := h.repeat
  slow_nsmul := h.slow_nsmul
  slots hr := h.slots hr

section
variable {P : ℝ} {g : Met} {e : Phase} {r : Rates}

/-- Unit-normalized alignment. -/
abbrev unitSlots (a : ℕ) (P : ℝ) (g : Met) (e : Phase) :=
  readSlots a P g e unitNorms

def root (a : ℕ) (P : ℝ) (g : Met) (e : Phase) : Shot a :=
  (unitSlots a P g e 0, read a P g e)

/-- Success of alignment reading. -/
structure Locks (a : ℕ) (P : ℝ) (g : Met) (e : Phase) : Prop where
  aligned : Aligned P g (read a P g e) (unitSlots a P g e)
  at_seam : seam (unitSlots a P g e) = e
  norms : (unitSlots a P g e 0).norms = unitNorms

lemma locks (h : Present a P g e) (hg : RayReg P g e (a+2 : ℕ)) : Locks a P g e :=
  let ⟨ha, he, hn⟩ := h.slots hg unitNorms_OK
  ⟨ha, he, hn⟩

namespace Locks

variable (h : Locks a P g e)
include h

lemma pt (t : ℝ) : (unitSlots a P g e t).pt t = point g e t :=
  (h.aligned.pt t).trans (by rw [h.at_seam])

lemma zero : residualOf P g unitNorms (root a P g e) = 0 := by
  simpa only [h.norms] using! h.aligned.shot_zero

lemma arc (t : ℝ) : arcOf g (root a P g e) t = unitSlots a P g e t :=
  (h.aligned.base_arc t).2

lemma dilate {d : Rates} (hd : d.normsOK) (t : ℝ) :
    readSlots a P g e d t = (unitSlots a P g e t).dilate d := by
  have hh := congrFun (h.aligned.readSlots_dilate hd) t
  have he : d.ratio unitNorms = d := by simp [Rates.ratio, unitNorms, Rates.κ, Rates.b, Rates.ω]
  rw [h.at_seam, h.norms, he] at hh; exact hh

lemma identify {p : Shot a}
    (ha : Aligned P g p.2 (arcOf g p))
    (he : seam (arcOf g p) = e)
    (hn : (arcOf g p 0).norms = unitNorms) :
    p = root a P g e := by
  have hu := h.aligned.unique ha (he.trans h.at_seam.symm) (hn.trans h.norms.symm)
  have hr := ha.red.read_eq
  rw [he] at hr
  exact Prod.ext ((arcOf_zero g p).symm.trans (congrFun hu 0)) hr.symm

end Locks
end

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : Anchor ι} {x : E} {m k : ℕ}
  {P : ι → E → ℝ} {g : ι → E → Met} {e : ι → E → Phase}

namespace Track

variable (h : Track A a m P g e x)
include h

local notation "P₀" => P A.o x
local notation "g₀" => g A.o x
local notation "e₀" => e A.o x
local notation "p₀" => root a (P₀) (g₀) (e₀)

lemma lock (hm : a + 2 ≤ m) :
    ∀ᶠ z in A.l ×ˢ 𝓝 x, Locks a (P z.1 z.2) (g z.1 z.2) (e z.1 z.2) := by
  filter_upwards [(h.stable (k := a) hm).1] with _ hz
  exact locks hz.1 (fun t ht => (hz.2 t ht).of_le (Nat.cast_le.mpr hm))

lemma locked (hm : a + 2 ≤ m) : Locks a P₀ g₀ e₀ := A.at_base (h.lock hm)

lemma trial (hk : 1 ≤ k) (hm : a + max k 2 ≤ m) :
    A.T k (fun i y => residualOf (P i y.1) (g i y.1) unitNorms y.2) (x,p₀) ∧
    ∀ᶠ z in A.l ×ˢ 𝓝 (x,p₀), P z.1 z.2.1 ∈ existsTo (g z.1 z.2.1) z.2.2 := by
  have h₀ := h.locked (by omega)
  have hz := tendsCAt_id (x := (x,p₀)) (n := k) (l := A.l)
  have hg (t : ℝ) := (h.plot_all t).precomp (tendsCAt_id (x := (x,p₀))).fst
  obtain ⟨hd, hl⟩ := shot_tends (g' := fun i y => g i y.1) (x := (x,p₀))
    A h₀.aligned (fun t => by rw [h₀.pt]; exact hg t) hk hm hz.snd rfl
    (hz.fst.andThen (h.tends_period.of_le (Nat.cast_le.mpr (by omega))))
  exact ⟨(hd.sub hz.snd.fst).prodMk
    ((hz.snd.fst.post Slot.contDiff_norms.contDiffAt).sub tendsCAt_fixed), hl⟩

lemma tends_root (hk : 1 ≤ k) (hm : a + max k 2 ≤ m) :
    A.T k (fun i y => root a (P i y) (g i y) (e i y)) x := by
  have ham : a+2 ≤ m := by omega
  have h₀ := h.locked ham
  obtain ⟨hd, hex⟩ := h.trial hk hm
  obtain ⟨q, hq, hx, he, -⟩ := A.exists_implicit hd (by exact_mod_cast hk)
    h₀.zero (h₀.aligned.invertible unitNorms)
  apply A.congr hq
  have ht := hq.tendsto
  rw [hx] at ht
  have ho := h₀.aligned.ok 0
  have hc : ContinuousAt (fun x : Slot a => normed x.ray) p₀.1 :=
    (cd_normed (n := 1) ho.rayNe).continuousAt.comp (f := Slot.ray)
      (Slot.cd_ray (k := 1) contDiffAt_id ho).continuousAt
  have hl : Tendsto (fun z => seam (arcOf (g z.1 z.2) (q z.1 z.2)))
      (A.l ×ˢ 𝓝 x) (𝓝 e₀) := by
    simp only [seam, arcOf_zero]
    have hq₀ : normed p₀.1.ray = e₀ := h₀.at_seam
    rw [← hq₀]
    exact hc.tendsto.comp ht.fst_nhds
  obtain ⟨C, him⟩ := h.residual (by omega)
  filter_upwards [he, h.lock ham,
    (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ht)).eventually hex,
    ht.snd_nhds.eventually h₀.aligned.valid.eventually,
    (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds hl)).eventually him]
    with z he hs hex hv him
  obtain ⟨ha, hn⟩ := aligned_of_root hs.aligned.pos hs.aligned.periodic_g hv hex he
  refine hs.identify ha ?_ hn
  have hh := him.2
  rw [ha.fixed.fixed, dist_self, mul_zero] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

lemma unit_high (hk : 1 ≤ k) (hm : a + max k 2 ≤ m) (t : ℝ) :
    A.T k (fun i y => unitSlots a (P i y.1) (g i y.1) (e i y.1) y.2) (x,t) := by
  have h₀ := h.locked (by omega)
  have hz := tendsCAt_id (x := (x,t)) (n := k) (l := A.l)
  have hg (u : ℝ) := (h.plot_all u).precomp (tendsCAt_id (x := (x,t))).fst
  obtain ⟨hd, -⟩ := shot_tends (g' := fun i y => g i y.1) (x := (x,t))
    A h₀.aligned (fun u => by rw [h₀.pt]; exact hg u) hk hm
    (hz.fst.andThen (h.tends_root hk hm)) rfl hz.snd
  apply A.congr hd
  filter_upwards [(tendsto_fst.prodMk hz.fst.tendsto).eventually (h.lock (by omega))]
    with z hs using hs.arc z.2.2

lemma slots (hm : a + max k 2 ≤ m)
    {d : ι → E → Rates} (hd : A.T k d x) (ho : (d A.o x).normsOK) (t : ℝ) :
    A.T k (fun i y =>
      readSlots a (P i y.1) (g i y.1) (e i y.1) (d i y.1) y.2) (x,t) := by
  have hu := (h.unit_high (k := max k 1) (le_max_right ..) (by omega) t).of_le
    (Nat.cast_le.mpr (le_max_left ..))
  have hx := (tendsCAt_id (x := (x,t)) (n := k) (l := A.l)).fst
  have hr := hx.andThen hd
  have hs := (hu.prodMk hr).post (Slot.cd_dilate contDiffAt_fst contDiffAt_snd)
  apply A.congr hs
  filter_upwards [(tendsto_fst.prodMk hx.tendsto).eventually (h.lock (by omega)),
    hr.tendsto.eventually ho.eventually] with z hl hv using (hl.dilate hv _).symm

end Track

open Anchor

lemma Follow.results {l : Filter ι} {P' : E → ℝ} {g' : E → Met} {e' : E → Phase}
    (h : Follow a m l P g e P' g' e' x) (hm : 2 ≤ m) :
    FollowFacts a m l P g e P' g' e' x := by
  have ht := plus_track h
  have hs := (ht.stable (k := 0) hm).1
  have h₀ := (augment l).at_limit hs
  have h₁ := Anchor.restrict hs
  obtain ⟨C, hc⟩ := ht.residual hm
  have hi := tendsto_some l
  exact
    { present_near := h₀.mono fun _ => And.left
      eventually_present := h₁.mono fun _ => And.left
      rayReg := h₀.mono fun _ => And.right
      eventually_rayReg := h₁.mono fun _ => And.right
      plot_all t := (ht.plot_all t).reindex hi
      tends_e hk := (ht.phase hm hk).reindex hi
      tends_read hk := (ht.stable hk).2.1.reindex hi
      tends_slow hk := (ht.stable hk).2.2.reindex hi
      tends_slots hk := fun {di d} hd ho t =>
        (ht.slots hk (d := plus di d) (add_limit hd) ho t).reindex hi
      residual := ⟨C, Anchor.restrict hc⟩ }

theorem readingImpl : ReadingAPI where
  red := Red.results
  aligned := Aligned.results
  follow := Follow.results
  continue_seed := seed_follow
  frame_variation := response

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.readingImpl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
