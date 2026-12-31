module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SecantTool
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefect.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.LocalTwin

/-!
# Local regularity of the spatial solution operator

Step 1: By extraction, ordinary bounds at a small standard radius.
Step 2: Use these even for pairs at arbitrarily small relative distance.
This gives local bounds on a quadruple and its secants.
Step 3: The limit secant defect at any finite point vanishes. We use
one-wing defect uniqueness (past, then future after changing gauges).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Pulse.Spatial

open SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Secant
open SmoothBranching

open Set Filter

/-- Ordinary pair bounds (at a fixed admissible radius). -/
def fee (A : ℝ) (w : Wing) (a : V 3) (d : ℝ) (k : ℕ) (W : Bool → Wings) : Prop :=
  ∃ H : Bool → Crit,
    (critCost d k H).holds 1 ∧
    (interiorCost w (w.domain A) a d k H (fun i => (W i).raw w)).holds 1

def Output (R : SeamTheory) (A : ℝ) (a : V 3) (d : ℝ) (k : ℕ)
    (c : Bool → Chest) (W : Bool → Wings) : Prop :=
  (∀ i, Wings.Fits A (c i) (W i)) ∧
  (∀ i, Wings.Back R A a (W i)) ∧
  fee A .past a d k W ∧ fee A .future (-a) d k W

variable {R : SeamTheory} {A : ℝ} {F : V 3 → Chest → Wings} {n k : ℕ}

def WorksAt (R : SeamTheory) (n k : ℕ) (A : ℝ) (F : V 3 → Chest → Wings) (δ : ℝ) : Prop :=
  ∀ a d c, ‖a‖^2 ≤ δ → (0 < d ∧ d ≤ 1) →
    Enter n A a d δ c → Output R A a d k c (fun i => F a (c i))

lemma worksAt (h : TwinSolver R n k A F) :
    ∃ δ > 0, WorksAt R n k A F δ := by
  obtain ⟨δ,hd⟩ := exists_near (𝓝[>] (0:ℝ))
  have pos : Ev (0 < δ) := hd.mem self_mem_nhdsWithin
  have small := hd.mono nhdsWithin_le_nhds
  have use_one {e : Hy Estimate} (he : Estimate.O δ e) : Ev (e.holds 1) := by
    obtain ⟨C,hC⟩ := he
    have nd := (Near.const C).mul small.norm
    rw [norm_zero, mul_zero] at nd
    filter_upwards [hC, nd.ev_lt (.const 1) zero_lt_one] with _ hC lt
    exact e.mono lt.le hC
  have hd : Ev (WorksAt R n k A F δ) := by
    unfold WorksAt
    refine ev_forall.mpr fun a => ev_forall.mpr fun d => ev_forall.mpr fun c =>
      ev_imp.mpr fun ha => ev_imp.mpr fun pair => ev_imp.mpr fun en => ?_
    have base : BaseRegime a d δ :=
      ⟨pair, pos, near_zero_iff.mp small, .of_le (.of_forall (sq_nonneg _)) ha⟩
    obtain ⟨ok,back,H,K,hH,hK,p,f⟩ := h base en
    exact ok.and (back.and ((ev_exists.mpr ⟨H,(use_one hH).and (use_one p)⟩).and
      (ev_exists.mpr ⟨K,(use_one hK).and (use_one f)⟩)))

  obtain ⟨i,hp⟩ := (pos.and hd).exists_point
  exact ⟨@δ i, hp⟩

variable {a : V 3} {θ : Quad} {c : Hy (Four → Chest)}

structure Book (R : SeamTheory) (A : ℝ) (a : V 3) (k : ℕ)
    (θ : Quad) (c : Hy (Four → Chest)) (W : Hy (Four → Wings)) : Prop where
  large : 3 ≤ A
  order : 16 ≤ k
  pair (i j) : ∃ d : Hy ℝ, θ.Pace i j d ∧
    Ev (Output R A a d k (fun b => c (cond b j i)) (fun b => W (cond b j i)))

lemma book {δ : ℝ} (ha : 3 ≤ A) (hk : 16 ≤ k)
    (h : WorksAt R n k A F δ) (hp : 0 < δ) (hs : ‖a‖^2 ≤ δ)
    (hc : Ev (∀ i, Test n A a δ (c i))) (ready : Handoff.Ready θ n A c) :
    Book R A a k θ c (fun i => F a (c i)) := by
  refine ⟨ha, hk, fun i j => ?_⟩
  obtain ⟨d, pace, near⟩ := ready.tame i j
  have pace' := pace.const_mul (inv_pos.mpr hp)
  refine ⟨_, pace', ?_⟩
  filter_upwards [hc, near, pace'.pos, (near_zero_iff.mpr pace'.small).ev_lt
    (.const 1) zero_lt_one] with _ hc near pos le
  exact h _ _ _ hs ⟨pos,le.le⟩
    ⟨fun _ => (hc _).1, fun _ => (hc _).2, by rw [mul_inv_cancel_left₀ hp.ne']; exact near⟩

variable {W : Hy (Four → Wings)} (h : Book R A a k θ c W)
include h

namespace Book

lemma fits : Ev (∀ i, Wings.Fits A (c i) (W i)) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨_,_,p⟩ := h.pair i i
  exact p.mono (fun p => p.1 false)

lemma back : Ev (∀ i, Wings.Back R A a (W i)) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨_,_,p⟩ := h.pair i i
  exact p.mono (fun p => p.2.1 false)

variable [AP.KP.ModelTheory] [TwinDefect.Tool]

omit h [AP.KP.ModelTheory] [TwinDefect.Tool] in
lemma cost_one {e : Hy Estimate} (h : Ev (e.holds 1)) : Estimate.O 1 e :=
  ⟨1, by simpa using h⟩

abbrev raws (w : Wing) (W : Hy (Four → Wings)) : Hy (Four → Raw) :=
  fun i => (W i).raw w

def Common (w : Wing) (A : ℝ) (θ : Quad) (W : Hy (Four → Wings)) : Prop :=
  ∀ p ∈ w.core A, θ.SmoothAt 10 (raws w W) (Quad.limitFn (raws w W)) p.ap

lemma wing (w : Wing)
    (band : ∀ p, w.band A p → θ.Smooth (fun i => (W i).raw w p.ap))
    (scri : ∀ p, TwinDefect.Scri w A p → θ.Smooth (fun i => (W i).raw w p.ap)) :
    Common w A θ W := by
  refine TwinDefect.Tool.smoothAt {
    a := lt_of_lt_of_le (by norm_num) h.large
    order := by decide
    works := h.fits.mono fun f i => ⟨(f i).works w, (f i).safe w⟩
    scri := scri
    collar := fun p hp b q => band p ⟨Wing.core_domain hp, by
      cases w
      · exact (b rfl).le
      · exact (q rfl).le⟩
    bounds := ?_ }
  intro i j
  obtain ⟨d,pace,pair⟩ := h.pair i j
  obtain ⟨a',cost⟩ : ∃ a' : V 3, Ev (fee A w a' d k (fun b => W (cond b j i))) := by
    cases w
    · exact ⟨_,pair.mono fun p => p.2.2.1⟩
    · exact ⟨_,pair.mono fun p => p.2.2.2⟩
  obtain ⟨H,cost⟩ := ev_exists.mp cost
  refine ⟨d, pace, fun z hz p hp dom => ?_⟩
  refine (twin_local (cost_one cost.right) (cost_one cost.left)
    (h.fits.mono fun h _ => (h _).equiv w) hp ?_
    (dom.mono fun hp => ⟨Wing.core_domain hp,hp.2.1.1⟩) ?_).of_le
      ((by decide : 10+1 ≤ 16).trans h.order)
  · exact hz.elim (fun e => e.2.2) (fun e => e.2.2.2)
  · intro hw
    exact hz.elim (fun e => e.2.1.1)
      (fun e => by have := e.1; rw [hw] at this; contradiction)

lemma past (ready : Handoff.Ready θ n A c) : Common .past A θ W := by
  apply h.wing
  · intro p hp
    exact (ready.calm _ (toChest_mem h.large hp)).congr fun i =>
      h.fits.mono fun f => ((f i).collar p hp).symm
  · rintro p ⟨-,hp,hx,hq⟩
    have hd : (Real.exp p.t + 4*A,p.q) ∈ Ici (5*A) ×ˢ ({0}ᶜ : Set AP.Q) :=
      ⟨show 5*A ≤ Real.exp p.t + 4*A by linarith, hq⟩
    refine (ready.resumed _ hd).congr fun i => h.fits.mono fun f => ?_
    rw [Pt.ap,hx,zero_mul]
    exact ((f i).scri _ _ hp.le hq).symm

lemma calm (ready : Handoff.Ready θ n A c) : CalmWings θ A W := by
  have past := h.past ready
  have bridge := SeamTheory.smooth (self := R) (k := 2)
    (h.back.mono fun b i => (b i).robust)
    (fun p ht hx hq => past p ⟨ht,hx,hq⟩)
  have future : Common .future A θ W := by
    refine h.wing _ (fun p hp => ?_) (fun _ e => nomatch e.1)
    exact (bridge p hp).1.smooth.congr fun i =>
      h.back.mono fun b => ((b i).collar p hp).symm
  refine ⟨fun w p hp => ?_, fun p hp => ?_⟩
  · cases w
    · exact (past p hp).of_le (by decide)
    · exact (future p hp).of_le (by decide)
  · exact ((bridge p hp).2.congr fun i y _ =>
      h.back.mono fun b => congrFun (b i).seam.symm y).canon

end Book
end Secant

public theorem niceProvider [AP.KP.ModelTheory] [TwinDefect.Tool] : NiceProvider where
  nice ha hk h := by
    obtain ⟨δ,hp,hd⟩ := Secant.worksAt h
    exact ⟨δ, hp, fun _ hs _ _ hc r => (Secant.book ha hk hd hp hs hc r).calm r⟩

end Pulse.Spatial
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Spatial.niceProvider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
