module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Realign -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Undisturbed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedChart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

-- internal

/-!
# Polynomial propagation and reconstruction

Background lemmas for spectral exclusion [V M].

* Propagate polynomial tests (`World.prop`, `prop_lab`, `free`). Using
  the polynomial host estimates from L.
* `World.holds`: off the axis, reconstruct free propagation including
  forcing from a solution of the linear wave.

For causality (also in `World`) see `WorldAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Dominance

open Focus Aug Set Cyl
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)}

/-! ## Polynomial cost -/

namespace Test

variable {k m : ℕ} {x y : ℋ (State c)}

theorem bd (hx : Test K k x) : Ev (x.Bd k (x.norm k)) := /-impl-/ hx.has.mono fun h => h.bd

theorem of_bd {b : ℋ ℝ} (hb : K.Modt b) (hx : Ev (x.Bd k b)) : Test K k x := /-impl-/ by
  have he : Ev (|x.norm k| ≤ b) := hx.mono fun h => by
    rw [abs_of_nonneg ((Aug.level c).norm_nonneg _ _)]
    exact h.norm_le
  exact ⟨hx.mono fun h => h.has, by dominance only [he, hb]⟩

theorem lower (hx : Test K k x) (hm : m ≤ k) : Test K m x := /-impl-/
  of_bd hx.norm (hx.bd.mono fun h => h.lower (by exact_mod_cast hm))

theorem zero : Test (c := c) K k 0 := /-impl-/
  of_bd (b := 0) (by dominance only) (Ev.all ((Aug.level c).bd_zero _))

theorem add (hx : Test K k x) (hy : Test K k y) : Test K k (x+y) := /-impl-/
  of_bd (b := x.norm k + y.norm k) (by dominance only [hx.norm, hy.norm])
    ((hx.bd.and hy.bd).mono fun h => h.1.add h.2)

theorem sub (hx : Test K k x) (hy : Test K k y) : Test K k (x-y) := /-impl-/
  of_bd (b := x.norm k + y.norm k) (by dominance only [hx.norm, hy.norm])
    ((hx.bd.and hy.bd).mono fun h => h.1.sub h.2)

theorem smul (hx : Test K k x) {b : ℋ ℂ} (hb : K.Modt b) : Test K k (b • x) := /-impl-/
  of_bd (b := ‖b‖ * x.norm k) (by dominance only [hx.norm, hb]) (hx.bd.mono fun h => h.smul _)

end Test

open ER

section Force

variable {k : ℕ} {f : Field} {r : ℝ}

theorem force_admits (p : Play c) (hf : CBd (k+500) f r) :
    p.AdmitsC k (.ofForce f) := /-impl-/
  ⟨⟨⟨Source.Valid.zero, _, hf.clm (.piMap fun _ => Complex.reCLM)⟩, Or.inl rfl⟩,
   ⟨⟨Source.Valid.zero, _, hf.clm (.piMap fun _ => Complex.imCLM)⟩, Or.inl rfl⟩⟩

theorem force_bound (hf : CBd k f r) : Feed.Bound c ∅ k r (.ofForce f) := /-impl-/ by
  have h : Feed.Bound c ∅ k r (0 : Feed ℂ) := Feed.Bound.zero.mono hf.nonneg
  exact ⟨h.speed, h.support, h.profile, hf⟩

end Force

open Gauge
section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
  {k : ℕ} {f : ℋ (E → F)} {r : ℋ ℝ}

/-- From symbol bounds at every point to a global smoothness bound,
with factor `K` slack. -/
theorem cb_sym [Finite ι] (hf : ∀ x : ℋ E, K.g.Sym k f x 1 r)
    (hr : Ev (0 ≤ r)) :
    Ev (CBd k f (K.val * r)) := /-impl-/ by
  obtain ⟨M, hM, h⟩ := cb_of_sym hf
  have e : Ev (M ≤ K.val * r) := by dominance only [hM, hr]
  exact (h.and e).mono fun he => he.1.mono he.2

end

namespace World
variable [c.Ready] (h : World v K p)
include h

theorem fleet : PolyHost K j.base.toStage p := /-impl-/ h.polyHost h.size

theorem valid : j.base.toStage.Valid := /-impl-/ h.fleet.valid

theorem host : Ev p.Host := /-impl-/ h.fleet.host

theorem stage : Ev (p.toStage = j.base.toStage) := /-impl-/ h.fleet.stage

theorem positive : 0 < j.root.L := /-impl-/ h.valid.pos

/-- Transfer of forcing bounds into the lab chart. -/
theorem give_cb (k : ℕ) :
    Ev (∀ (f : Field) (r : ℝ), CBd k f r → CBd k (f ∘ p.psi) (K.val * r)) := /-impl-/
  Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hf =>
    cb_sym (fun x => (Sym.of_cb hf _).comp (((h.full x).psi.lower le_top).fits_one))
      (hf.mono fun hf => hf.nonneg)

variable {k : ℕ} {x : ℋ (State c)} {a b : ℋ ℝ}

theorem charge_lab (hk : Working c k) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (∀ free a b, p.Window free a b → a ≤ b →
      ∀ (f : Field) (x : State c) r, CBd (k+500) f r → x.Bd k r →
        (p.prop free a b (.ofForce f) x).Bd k (M*r)) := /-impl-/ by
  obtain ⟨M, hm, hc⟩ := h.fleet.cost .empty hk
  refine ⟨M, hm, ?_⟩
  evt [hc]
  intro free a b hw hab f x r hf hx
  have hf' := force_admits p hf
  exact (hc _ _ _ hw hab _ x r ⟨hf'.1.toReg, hf'.2.toReg⟩ (fun _ => rfl) (force_bound hf) hx).1

/-- Propagate polynomial tests with polynomial lab-chart force. -/
theorem prop_lab (hk : Working c k) {f : ℋ Field}
    (hf : Tail.CMod K (k+500) f) (hx : Test K k x)
    {free : Bool} (hw : Ev (p.Window free a b)) (hab : Ev (a ≤ b)) :
    Test K k (p.prop free a b (.ofForce f) x) := /-impl-/ by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨M, hm, hc⟩ := h.charge_lab hk
  refine Test.of_bd (b := M * max r (x.norm k)) (by dominance only [hm, hr, hx.norm]) ?_
  evt [hc, hw, hab, hf, hx.bd] with hc hw hab hf hx
  exact hc _ _ _ hw hab _ _ _ (hf.mono (le_max_left ..)) (hx.mono (le_max_right ..))

theorem into_lab {f : ℋ Field} (hf : Tail.CMod K k f) :
    Tail.CMod K k (f ∘ p.psi) := /-impl-/ by
  obtain ⟨r, hr, hf⟩ := hf
  refine ⟨K.val*r, by dominance only [hr], ?_⟩
  evt [h.give_cb k, hf] with he hf
  exact he _ _ hf

theorem short (hab : Ev (a ≤ b ∧ b ≤ a + j.root.L)) :
    Ev (a ≤ b ∧ p.Window true a b) := /-impl-/ by
  evt [hab, h.stage] with hab he
  exact ⟨hab.1, ⟨by rw [he]; exact hab.2, by simp⟩⟩

/-- Propagate polynomial tests with polynomial aligned-chart force. -/
theorem prop (hk : Working c k) {f : ℋ Field}
    (hf : Tail.CMod K (k+500) f) (hx : Test K k x)
    (hab : Ev (a ≤ b ∧ b ≤ a + j.root.L)) :
    Test K k (p.prop true a b (give p f) x) := /-impl-/
  h.prop_lab hk (h.into_lab hf) hx ((h.short hab).mono And.right) ((h.short hab).mono And.left)

theorem free (hk : Working c k) (hx : Test K k x)
    (hab : Ev (a ≤ b ∧ b ≤ a + j.root.L)) :
    Test K k (p.freeProp a b x) := /-impl-/
  h.prop hk (f := 0) ⟨0, by dominance only, Ev.all CBd.zero⟩ hx hab

end World

/-! ## Reconstruction off the axis -/

-- begin internal

open Filter Topology

/- Real or imaginary part solves the real free system.

Here we know the wave jet vanishes on the axis. This is why we
can keep the slots fixed: slot velocity has zero variation.
And then there is no cusp variation or chart correction to the
remainder. -/

private theorem parts [c.Ready] {p : Play c} (h : p.Host)
    {I : Set ℝ} {u f : Field} (hu : COn c.W u (p.slab I))
    (he : EqOn (forward p.alignedEqn u) f (p.slab I))
    (hz : ∀ t ∈ I, JEq (X.cons t focus) c.W u (fun _ => 0))
    (L : ℂ →L[ℝ] ℝ) :
    let B := ContinuousLinearMap.piMap fun _ : IdS => L
    let w := B ∘ u ∘ p.psi
    let F := Feed.ofForce (B ∘ f ∘ p.psi)
    p.Free I F (w, 0) ∧ EqOn (p.linTail F (w, 0)) (B ∘ u) (p.slab I) := by
  intro B w F
  have hc := h.solves.charts
  have hb y := (hc.psi_reg y).lower (Nat.cast_le.mpr c.W_mid)
  have hcL := B.contDiff (n := (c.W : ℕ∞))
  have hw : w ∘ p.phi = fun x => B (u x) := by
    funext x; simp only [w, Function.comp_apply, hc.psi_phi]
  have hr : COn c.W w (p.lab I) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : p.psi (p.phi x) ∈ p.slab I := (hc.psi_phi x).symm ▸ hx
    exact hcL.contDiffAt.comp _ ((hu _ hx').comp _ (hb _))
  have hn (t) (ht : t ∈ I) : JEq (p.ray t) c.W w (fun _ => 0) := by
    have hx := hz t ht
    rw [← hc.psi_phi (X.cons t focus)] at hx
    simpa only [Function.comp_apply, map_zero] using! (hx.pre (hb _)).post hcL.contDiffAt
  refine ⟨⟨⟨fun _ _ => CAt.const _, hr⟩, ?_, ?_⟩, ?_⟩
  · rw [ite_eq_left rfl]
    rintro _ ⟨x, hx, rfl⟩
    change p.frozen.linF p.g w (p.phi x) = B (f (p.psi (p.phi x)))
    have h₂ := (hu x hx).lower c.two_W
    rw [← h.solves.realign hx.1 ((hr _ ⟨x, hx, rfl⟩).lower c.two_W), hw, hc.psi_phi, ← he hx]
    exact (p.alignedEqn x).lhs_clm L h₂
  · intro t ht
    rw [h.linVelocity_zero (hn t ht)]
    exact hasDerivAt_const _ _
  · intro x hx
    exact (p.linTail_fixed _ rfl (hn _ hx.2).value).trans (congrFun hw x)

/- Thus the wave gives a complex free solution with the expected
snapshot on each slice. Use vanishing on the slab to get vanishing
jets, including at boundary times since the slab is thick. -/

private theorem flight [c.Ready] {p : Play c} (h : p.Host) {a b : ℝ} (hab : a < b)
    {u f : Field} (hu : COn c.W u (p.slab (Icc a b)))
    (he : EqOn (forward p.alignedEqn u) f (p.slab (Icc a b)))
    (hz : ∀ t ∈ Icc a b,
      X.cons t focus ∉ closure (p.slab (Icc a b) ∩ Function.support u)) :
    let w := ((u ∘ p.psi, 0) : Run c ℂ)
    p.FreeC (Icc a b) (give p f) w ∧
    ∀ t ∈ Icc a b, Snap.Agree (p.slice t) (p.linSnapC (give p f) w t) (.fromPair 0 u t) := by
  intro w
  have thick : p.slab (Icc a b) ⊆ closure (interior (p.slab (Icc a b))) := by
    rw [(h.stage.lip_Icc hab).closure_interior]
    exact subset_closure
  have hj (t) (ht : t ∈ Icc a b) : JEq (X.cons t focus) c.W u (fun _ => 0) := by
    have hm : X.cons t focus ∈ p.slab (Icc a b) := ⟨h.stage.ray _, by simpa using ht⟩
    refine .of_closure (hu _ hm) (CAt.const _) (thick_nhds (thick hm) ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hz t ht)] with x hx hmem
    exact of_not_not fun hu => hx (subset_closure ⟨hmem, hu⟩)
  obtain ⟨hr, hr'⟩ := parts h hu he hj Complex.reCLM
  obtain ⟨hi, hi'⟩ := parts h hu he hj Complex.imCLM
  have hw : p.FreeC _ (give p f) w := ⟨hr, hi⟩
  have reg := h.linTailC_reg (u := give p f) Source.Valid.zero Source.Valid.zero hw.reg
  have eq : EqOn (p.linTailC (give p f) w) u (p.slab (Icc a b)) :=
    fun _ hx => funext fun i => Complex.ext (congrFun (hr' hx) i) (congrFun (hi' hx) i)
  refine ⟨hw, fun t ht => ⟨rfl, fun x hx => ?_⟩⟩
  have hm : X.cons t x ∈ p.slab (Icc a b) := ⟨hx, by simpa using ht⟩
  have j := JEq.of_closure (reg _ hm) (hu _ hm)
    (closure_mono (interior_mono (fun _ hy => eq hy)) (thick hm))
  exact Prod.ext j.value (j.jets [0] (le_trans (by decide) c.two_W))

-- end internal

namespace World
variable [c.Ready] (h : World v K p) {k : ℕ}
include h

/-- A wave vanishing near the axis reproduces the free evolution.

The ordinary wave gives an actual solution of the free linearized
system; apply the short propagation theorem to it. -/
theorem holds (hk : Working c k) :
    Ev (∀ (a b : ℝ), a < b → b ≤ a + j.root.L →
      ∀ (f u : Field), (∃ r, CBd (k+500) f r) → COn c.W u (j.base.slab (Icc a b)) →
        EqOn (forward p.alignedEqn u) f (j.base.slab (Icc a b)) →
        (∀ t ∈ Icc a b, j.D.axis t ∉ closure (j.base.slab (Icc a b) ∩ Function.support u)) →
        ∀ x : State c, x.Has k →
          Snap.Agree (j.base.slice a) (.fromPair 0 u a) x.decode →
          j.base.Holds k b (.fromPair 0 u b) (p.prop true a b (give p f) x)) := /-impl-/ by
  have hδ : j.D.o = focus := h.soundD.center
  evt [h.host, h.stage, h.give_cb (k+500)] with hp hs hc
  rw [← hs]
  intro a b hab hb f u hf hu he hz x hx h₀
  obtain ⟨hy, hh⟩ := flight hp hab hu he (by rw [← hδ]; exact hz)
  obtain ⟨r, hf⟩ := hf
  have hw : p.Window true a b := ⟨by rw [hs]; exact hb, by simp⟩
  obtain ⟨hr, hf, hy⟩ := hp.holdsC hk hw hab (force_admits p (hc _ _ hf)) hx hy
    ((hh _ (left_mem_Icc.mpr hab.le)).trans h₀) (right_mem_Icc.mpr hab.le)
  exact ⟨hr, hf, (hh _ (right_mem_Icc.mpr hab.le)).symm.trans hy⟩

end World

/-- Twisted periodicity means negligibility of a pairing repeats. -/
theorem Shade.Valid.periodic_negl {D : Shade j K p} (h : D.Valid v)
    (t : ℋ ℝ) (y : ℋ (State c)) :
    Function.Periodic (fun a : ℝ => K.Negl (D.ℓ (t+a) y)) j.root.L := /-impl-/ by
  intro a
  refine propext ⟨fun hn => (h.lower.mul_negl hn).congr ?_, fun hn b => (hn b).mono_left ?_⟩
  · evt [h.twist, h.disk] with ht hd
    rw [← add_assoc, ht]
    exact inv_mul_cancel_left₀ hd.1 _
  · evt [h.twist, h.disk] with ht hd
    rw [← add_assoc, ht, LinearMap.smul_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hd.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
