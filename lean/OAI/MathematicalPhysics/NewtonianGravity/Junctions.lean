module

public import Mathlib.NumberTheory.Real.Irrational
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.LingerBuild
public import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Dilation
import OAI.MathematicalPhysics.NewtonianGravity.Convergence

/-!
# The junctions between the matching arguments

Shared passage lemmas followed by the key internal props in the proof
of §J.

* `Flex`: spiralling of a dwell.
* `Attachment`: join Euler dwell to arm; `Late` is deduced from this.
* `Connection`: odd-order transition from Lagrange ejection to stable Euler.
* `Jet`, `ConeJets`: Lagrange-ejection germs and the odd crossing conclusion
  obtained by combining attachment and connection.
* `JoinJets`: gluing such Lagrange germs.
* `ConeJets` and `JoinJets` will combine to give the `Fountain` structure.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler Filter Real
open scoped Topology ContDiff FastNormed FastBox

/-!
## Lemmas for the legs

Continue a fixed physical passage near specified data. "Outer" is from a cut
to the seam (spin varies); "inner" between cuts (energy varies). Also, scaling
of the inner passage; a precise transverse factorization in the collinear case
for outer passage.
-/

section Legs
open Triple ContinuousLinearMap

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CAt.jThen {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    {n : ℕ∞ω} {f : X → Y} {g : Y → Z} {x}
    (hf : CAt n f x) (hg : CAt n g (f x)) : CAt n (fun x => g (f x)) x :=
  hg.comp x hf

/-- Smooth factorization through the first variable. -/
theorem first_factor {X Y Z : Type} [FastBox X] [FastBox Y] [FastBox Z]
    {y : Y} {f : X × Y → Z} (hf : CAt ∞ f (0, y))
    (h0 : ∀ᶠ t in 𝓝 y, f (0, t) = 0) :
    ∃ A : X × Y → X →L[ℝ] Z, CAt ∞ A (0, y) ∧
      (∀ v, fderiv ℝ f (0, y) v = A (0, y) v.1) ∧
      ∀ᶠ x in 𝓝 (0, y), f x = A x x.1 := by
  let g (q : Y × X) := f (q.2, q.1)
  have hg : CAt ∞ g (y, 0) := (cAt_snd.prodMk cAt_fst).jThen hf
  let A (q : X × Y) := hdmd g (q.2, q.1)
  have hs : CAt ∞ (fun x : X × Y => (x.2, x.1)) (0, y) := cAt_snd.prodMk cAt_fst
  have hA : CAt ∞ A (0, y) := hs.jThen (hg.hdmd (by decide))
  have e : f =ᶠ[𝓝 (0, y)] (fun x => A x x.1) := by
    filter_upwards [hs.continuousAt.eventually (ContDiffAt.eventually_hdmd_apply hg.contDiffAt
      (by decide)),
      continuousAt_snd.eventually h0] with x h h0
    change A x x.1 = f x - f (0, x.2) at h
    rw [h, h0, sub_zero]
  refine ⟨A, hA, fun v => ?_, e⟩
  rw [e.fderiv_eq, fderiv_clm_apply (hA.differentiableAt (by decide)) differentiableAt_fst,
    fderiv_fst, Prod.fst, map_zero, add_zero]
  rfl

/-! ### Shared notation -/

abbrev Safe (S : Station) : ℝ × W → Prop := S.main.safe 2 S.m S.h
abbrev quay (S : Station) (s : Side) : ℝ × W → RPt 2 := S.main.shore 2 s S.m S.h
abbrev seam (S : Station) := quay S .future

variable {S : Station} {o o' : PFrame} {R R' j : ℝ} {w z : W}
variable {P : Type*} [TopologicalSpace P]

theorem tendsto_safe {ι : Type*} {l : Filter ι} {f : ι → ℝ × W} {p : ℝ × W}
    (hf : Tendsto f l (𝓝 p)) (hp : Safe S p) :
    ∀ᶠ i in l, Safe S (f i) :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hf)).eventually
    ((S.main.isOpen_safe 2).mem_nhds hp)

theorem tendsto_on {ι : Type*} {l : Filter ι} {r h k : ι → ℝ} {x : ι → W} {a}
    (ho : o.Good) (hw : o.On R a j w)
    (hr : Tendsto r l (𝓝 R)) (hh : Tendsto h l (𝓝 a))
    (hk : Tendsto k l (𝓝 j)) (hx : Tendsto x l (𝓝 w)) :
    ∀ᶠ i in l, o.On (r i) (h i) (k i) (x i) :=
  (hr.prodMk_nhds (hh.prodMk_nhds (hk.prodMk_nhds hx))).eventually
    (ho.open_on.mem_nhds hw)

theorem station_slice (ho : o.Good) (hm : o.m = S.m) (hw : o.On R S.h j w) :
    SliceAt ∞ S.m S.h (PFrame.sliceForm R) (o.slice .future R S.h) (j, w) := by
  rw [← hm]
  exact (ho.sliceAt _ hw).mono (by decide) le_top

/-! ### Outer leg -/

/-- A passage from cut to seam, with the spin allowed to vary. -/
structure Outer (S : Station) (o : PFrame) (R : ℝ) (w : W) (δ : Pair)
    (K : ℝ × W → W) : Prop where
  good : o.Good
  mass : o.m = S.m
  on_cut : o.On R S.h 0 w
  safe : Safe S (0, K (0, w))
  smooth : CAt ∞ K (0, w)
  goes : ∃ e : ℝ × W → Pair, e (0, w) = δ ∧
    ∀ᶠ u in 𝓝 (0, w), ContinuousAt e u ∧ Hop S.m S.h (o.slice .future R S.h u)
      (seam S (u.1, K u)) (e u) ∧ 0 < (e u).1

namespace Outer
variable {δ : Pair} {K : ℝ × W → W}

theorem make (ho : o.Good) (hm : o.m = S.m) (hw : o.On R S.h 0 w)
    (hz : Safe S (0, z))
    (hp : Hop S.m S.h (o.slice .future R S.h (0, w)) (seam S (0, z)) δ)
    (hd : 0 < δ.1) : ∃ K, Outer S o R w δ K ∧ K (0, w) = z := by
  obtain ⟨K, e, rfl, rfl, hK, he, h⟩ := (station_slice ho hm hw).exists_continuation
    (S.main.slice hz _) hp
  refine ⟨K, ⟨ho, hm, hw, hz, hK, e, rfl, ?_⟩, rfl⟩
  filter_upwards [he.ev, h, he.continuousAt.fst.eventually (lt_mem_nhds hd)] with u hu hp hd
  exact ⟨hu.continuousAt, hp, hd⟩

variable (k : Outer S o R w δ K)
include k

theorem safe_eventually : ∀ᶠ u in 𝓝 (0, w), Safe S (u.1, K u) :=
  tendsto_safe (continuousAt_fst.tendsto.prodMk_nhds k.smooth.continuousAt) k.safe

theorem flows : FlowsAlong (𝓝 (0, w)) (fun _ => S.m) (fun _ => S.h)
    (o.slice .future R S.h) (fun u => seam S (u.1, K u)) := by
  obtain ⟨e, _, h⟩ := k.goes
  exact ⟨e, h⟩

theorem agree {ι : Type*} {l : Filter ι} {x : ι → ℝ × W} {y : ι → W} {a : ι → Pair}
    (hx : Tendsto x l (𝓝 (0, w))) (hy : Tendsto y l (𝓝 (K (0, w)))) (ha : Tendsto a l (𝓝 δ))
    (hp : ∀ᶠ i in l, Hop S.m S.h (o.slice .future R S.h (x i)) (seam S ((x i).1, y i)) (a i)) :
    ∀ᶠ i in l, K (x i) = y i := by
  obtain ⟨e, rfl, h⟩ := k.goes
  have ht := (h.self_of_nhds.1.tendsto.comp hx).sub ha
  rw [sub_self] at ht
  exact ((S.main.slice k.safe _).unique hx.fst_nhds (k.smooth.continuousAt.tendsto.comp hx) hy ht
    ((hx.eventually h).mono fun _ h => h.2.1) hp).1

theorem inverse : ∃ L : ℝ × W → W, CAt ∞ L (0, K (0, w)) ∧
    ∀ᶠ u in 𝓝 (0, w), L (u.1, K u) = u.2 := by
  have cut := station_slice k.good k.mass k.on_cut
  obtain ⟨e, _, h⟩ := k.goes
  have hp := h.self_of_nhds.2.1.symm cut.pos cut.hd
  obtain ⟨L, a, hL0, ha0, hL, ha, h'⟩ := (S.main.slice k.safe _).exists_continuation cut hp
  refine ⟨L, hL, ?_⟩
  have t := continuousAt_fst.tendsto.prodMk_nhds k.smooth.continuousAt
  have tL := hL.continuousAt.tendsto.comp t
  rw [hL0] at tL
  have ta := (ha.continuousAt.tendsto.comp t).sub h.self_of_nhds.1.tendsto.neg
  rw [ha0, sub_self] at ta
  exact (cut.unique t.fst_nhds tL continuousAt_snd ta (t.eventually h')
    (h.mono fun _ h => h.2.1.symm cut.pos cut.hd)).1

private theorem collinear (hr : o.IsReal) (hw : w.1 = 0) (hz : (K (0, w)).1 = 0)
    (hd : δ.2 = 0) :
    ∀ᶠ y in 𝓝 w.2, (K (0, 0, y)).1 = 0 := by
  rcases w with ⟨_, b⟩
  dsimp only at hw
  subst hw
  obtain ⟨e, rfl, h⟩ := k.goes
  have tx : Tendsto (fun y => ((0 : ℝ), (0 : Pair), y)) (𝓝 b) (𝓝 (0, 0, b)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have tk := k.smooth.continuousAt.tendsto.comp tx
  have ty := tk.fst_nhds.neg.prodMk_nhds tk.snd_nhds
  rw [neg_eq_self.mpr hz, Prod.mk.eta] at ty
  have te := h.self_of_nhds.1.tendsto.comp tx
  have ta := te.fst_nhds.prodMk_nhds te.snd_nhds.neg
  rw [neg_eq_self.mpr hd, Prod.mk.eta] at ta
  refine (k.agree tx ty ta ?_).mono fun y he => neg_eq_self.mp (congrArg Prod.fst he.symm)
  have st := station_slice k.good k.mass k.on_cut
  have hx := tendsto_on k.good k.on_cut tendsto_const_nhds tendsto_const_nhds
    tx.fst_nhds tx.snd_nhds
  filter_upwards [tx.eventually h, hx, tx.eventually k.safe_eventually] with y hp hx hy
  have a := hp.2.1.meridian st.pos st.hd
  rw [← k.good.slice_mirror _ hr hx, ← S.main.shore_meridian hy, neg_zero] at a
  rw [show W.mirror (0, y) = (0, y) from Prod.ext neg_zero rfl] at a
  exact a

/-- The transverse factor in the final leg to the seam. -/
theorem factor (hr : o.IsReal) (hw : w.1 = 0) (hz : (K (0, w)).1 = 0) (hd : δ.2 = 0) :
    ∃ A : W → Pair →L[ℝ] Pair, ContinuousAt A w ∧ Function.Surjective (A w) ∧
      ∀ᶠ x in 𝓝 w, (K (0, x)).1 = A x x.1 := by
  rcases w with ⟨_, b⟩
  dsimp only at hw
  subst hw
  let f (x : W) := K (0, x)
  have hf : CAt ∞ f (0, b) := (CAt.const.prodMk .id).jThen k.smooth
  obtain ⟨A, hA, dA, e⟩ := first_factor hf.fst (k.collinear hr rfl hz hd)
  refine ⟨A, hA.continuousAt, ?_, e⟩
  have tx : Continuous (fun x : W => ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
  have pass := k.flows.comp (tx.tendsto (0, b)) (.of_forall fun _ => tx.continuousAt)
  obtain ⟨diff, _, h⟩ := pass.tangent differentiableAt_id hf.continuousAt
    (station_slice k.good k.mass k.on_cut) (S.main.slice k.safe _)
  let L := fderiv ℝ f (0, b)
  have s : Function.Surjective L := by
    refine LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp ?_
    refine (injective_iff_map_eq_zero L).mpr fun a ha => ?_
    rw [fderiv_id] at h
    exact (h a).mp ha
  intro v
  obtain ⟨x, hx⟩ := s (v, 0)
  refine ⟨x.1, ?_⟩
  rw [← dA x, diff.hasFDerivAt.fst.fderiv]
  exact congrArg Prod.fst hx

end Outer

/-- Extend an outer leg germ (for joining Emit surfaces). -/
theorem Outer.extend {p : P} {x y : P → W}
    (ho : o.Good) (hm : o.m = S.m)
    (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hw : o.On R S.h 0 (x p)) (hz : Safe S (0, y p))
    (hp : FlowsAlong (𝓝 p) (fun _ => S.m) (fun _ => S.h)
      (fun q => o.slice .future R S.h (0, x q)) (fun q => seam S (0, y q))) :
    ∃ K δ, Outer S o R (x p) δ K ∧ ∀ᶠ q in 𝓝 p, K (0, x q) = y q := by
  obtain ⟨a, h⟩ := hp
  obtain ⟨ha, hp, hd⟩ := h.self_of_nhds
  obtain ⟨K, k, e⟩ := Outer.make ho hm hw hz hp hd
  exact ⟨K, _, k, k.agree (tendsto_const_nhds.prodMk_nhds hx) (e.symm ▸ hy.tendsto) ha
    (h.mono fun _ h => h.2.1)⟩

/-! ### Inner leg -/

/-- A map between two cuts at fixed spin; energy parameter varies near zero. -/
structure Bridge (o o' : PFrame) (s : Side) (R R' j : ℝ) (w : W)
    (K : ℝ × W → W) : Prop where
  pos : o.m.Pos
  mass : o.m = o'.m
  analytic : AnalyticAt ℝ K (0, w)
  flows : FlowsAlong (𝓝 (0, w)) (fun _ => o.m) Prod.fst
    (fun u => o.slice s R u.1 (j, u.2))
    (fun u => o'.slice .future R' u.1 (j, K u))

namespace Bridge
variable {s : Side} {δ : Pair}

private lemma aim (s) (ho : o.Good) (hw : o.On R 0 j w) :
    AimAt ω (fun _ => o.m) id (fun _ => j) (o.slice s R) 0 w := by
  refine ⟨.const, .id, .const, ?_, ?_⟩
  · exact (CAt.const.prodMk (cAt_fst.prodMk (CAt.const.prodMk cAt_snd))).jThen (x := (0, w))
      (AnalyticAt.cAt (ho.analytic_slice s hw))
  · have t : Tendsto id (𝓝 ((0 : ℝ), w)) _ := tendsto_id
    exact (tendsto_on ho hw tendsto_const_nhds t.fst_nhds tendsto_const_nhds t.snd_nhds).mono
      fun _ h => ⟨_, ho.sliceAt _ h⟩

theorem make (ho : o.Good) (ho' : o'.Good) (hm : o.m = o'.m)
    (hw : o.On R 0 j w) (hz : o'.On R' 0 j z)
    (hp : Hop o.m 0 (o.slice s R 0 (j, w)) (o'.slice .future R' 0 (j, z)) δ)
    (hd : 0 < δ.1) :
    ∃ K, Bridge o o' s R R' j w K ∧ K (0, w) = z ∧
      ∃ a : W → Pair, a w = δ ∧ DifferentiableAt ℝ a w ∧
        ∀ᶠ x in 𝓝 w,
          Hop o.m 0 (o.slice s R 0 (j, x)) (o'.slice .future R' 0 (j, K (0, x))) (a x) := by
  have hx := aim s ho hw
  have hy : AimAt ω (fun _ => o.m) id (fun _ => j) (o'.slice .future R') 0 z := by
    rw [hm]
    exact aim _ ho' hz
  have hy := AimAt.comp (q := (0, w)) cAt_fst hy
  obtain ⟨K, e, hk, rfl, hK, he, h⟩ := hy.exists_continuation hx.joint
    (hx.eventually_slice.mono fun _ ⟨_, h⟩ => ⟨h.good, h.regJ_eq⟩) hp
  have a : CAt ω (fun x => e (0, x)) w := (CAt.const.prodMk .id).jThen he
  refine ⟨K, ⟨ho.central.pos, hm, hK.contDiffAt.analyticAt, e, ?_⟩, hk, _, rfl,
    a.differentiableAt (by decide), ?_⟩
  · filter_upwards [he.ev, h, he.continuousAt.fst.eventually (lt_mem_nhds hd)] with u hu hp hd
    exact ⟨hu.continuousAt, hp, hd⟩
  · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

theorem extend {p : P} {x y : P → W}
    (ho : o.Good) (ho' : o'.Good) (hm : o.m = o'.m)
    (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hw : o.On R 0 j (x p)) (hz : o'.On R' 0 j (y p))
    (hp : FlowsAlong (𝓝 p) (fun _ => o.m) (fun _ => 0)
      (fun q => o.slice s R 0 (j, x q)) (fun q => o'.slice .future R' 0 (j, y q))) :
    ∃ K, Bridge o o' s R R' j (x p) K ∧ ∀ᶠ q in 𝓝 p, K (0, x q) = y q := by
  obtain ⟨δ, h⟩ := hp
  obtain ⟨ha, hp, hd⟩ := h.self_of_nhds
  obtain ⟨K, k, hk, a, ea, da, h'⟩ := make ho ho' hm hw hz hp hd
  have tk := k.analytic.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hx)
  rw [hk] at tk
  have ta := (da.continuousAt.tendsto.comp hx).sub ha
  rw [ea, sub_self] at ta
  have st := ho'.sliceAt .future hz
  rw [← hm] at st
  exact ⟨K, k, (st.unique tendsto_const_nhds tk hy ta (hx.eventually h')
    (h.mono fun _ h => h.2.1)).1⟩

theorem scale {K} (k : Bridge o o' s R R' j w K) (h : ℝ)
    {l : Filter P} {x : P → W} {a : P → ℝ}
    (ht : Tendsto (fun p => (h * (a p) ^ 2, x p)) l (𝓝 (0, w)))
    (hc : ∀ᶠ p in l, ContinuousAt x p ∧ ContinuousAt a p ∧ 0 < a p) :
    FlowsAlong l (fun _ => o.m) (fun _ => h)
      (fun p => o.slice s (a p * R) h (a p * j, x p))
      (fun p => o'.slice .future (a p * R') h (a p * j, K (h * (a p) ^ 2, x p))) := by
  obtain ⟨e, he⟩ := k.flows.comp ht (hc.mono fun _ h =>
    (continuousAt_const.mul (h.2.1.pow _)).prodMk_nhds h.1)
  refine ⟨fun p => ((a p) ^ 3 * (e p).1, (e p).2), ?_⟩
  filter_upwards [hc, he] with p h₁ h₂
  obtain ⟨_, ca, ha⟩ := h₁
  obtain ⟨ce, hp, hd⟩ := h₂
  refine ⟨((ca.pow _).mul ce.fst).prodMk_nhds ce.snd, ?_, mul_pos (pow_pos ha _) hd⟩
  have t := (hop_dilation_iff k.pos ha).mpr hp
  have e₁ := o.slice_scale k.pos s R (h * (a p) ^ 2) j (x p) ha
  have e₂ := o'.slice_scale (k.mass ▸ k.pos) .future R' (h * (a p) ^ 2) j
    (K (h * (a p) ^ 2, x p)) ha
  rw [← k.mass] at e₂
  rw [← e₁, ← e₂, mul_div_cancel_right₀ _ (pow_pos ha _).ne'] at t
  exact t

end Bridge

/-! ### Germs along varying parameters -/

/-- Parameter germ for all sufficiently large indices. -/
abbrev patch (p : P) : Filter (ℕ × P) := atTop ×ˢ 𝓝 p

variable {p : P}

theorem near_patch {A : ℕ × P → Prop} (h : ∀ᶠ t in patch p, A t) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ t in patch q, A t := by
  obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp h
  exact hb.eventually_nhds.mono fun _ hq => eventually_prod_iff.mpr ⟨a, ha, b, hq, h⟩

theorem at_patch {A : ℕ × P → Prop} (h : ∀ᶠ t in patch p, A t) :
    ∀ᶠ t in patch p, ∀ᶠ v in 𝓝 t.2, A (t.1, v) := by
  obtain ⟨_, ha, _, hb, h⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨_, ha, _, hb.eventually_nhds,
    fun {_} ha {_} hb => hb.mono fun _ => h ha⟩

variable {Q : Type*} [TopologicalSpace Q]

theorem uncur_cont {f : ℕ → P → Q} {t : ℕ × P} (h : ContinuousAt (f t.1) t.2) :
    ContinuousAt (fun u => f u.1 u.2) t :=
  continuousAt_index (F := fun n u => f n u.2) continuousAt_fst (h.comp continuousAt_snd)

/-- Filter convergence where we also want eventual continuity (to compose
maps carrying passage data). -/
structure CTend (f : P → Q) (l : Filter P) (d : Filter Q) : Prop where
  tends : Tendsto f l d
  cont : ∀ᶠ p in l, ContinuousAt f p

namespace CTend
variable {l : Filter P} {d : Filter Q}
  {T : Type*} [TopologicalSpace T] {m : Filter T}
  {f : P → Q} {g : P → T} {q : Q} {t : T}

theorem index {a : ℕ → Q} (ha : Tendsto a atTop d) :
    CTend (fun t => a t.1) (patch p) d :=
  ⟨ha.comp tendsto_fst, .of_forall fun _ =>
    continuous_of_discreteTopology.continuousAt.comp continuousAt_fst⟩

theorem num : CTend Prod.fst (patch p) atTop :=
  index tendsto_id

theorem pair (hf : CTend f l d) (hg : CTend g l m) :
    CTend (fun p => (f p, g p)) l (d ×ˢ m) :=
  ⟨hf.tends.prodMk hg.tends, (hf.cont.and hg.cont).mono fun _ h => h.1.prodMk_nhds h.2⟩

theorem prod (hf : CTend f l (𝓝 q)) (hg : CTend g l (𝓝 t)) :
    CTend (fun p => (f p, g p)) l (𝓝 (q, t)) := by
  rw [nhds_prod_eq]
  exact hf.pair hg

end CTend

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ∞ω} {f : X → Y} {x : X}

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CAt.ctJ (hf : CAt n f x) :
    CTend f (𝓝 x) (𝓝 (f x)) :=
  ⟨hf.continuousAt, hf.ev.mono fun _ h => h.continuousAt⟩

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CConv.ctJ {g : ℕ → X → Y} (hg :
    CConv n atTop x g f) :
    CTend (fun t => g t.1 t.2) (patch x) (𝓝 (f x)) :=
  ⟨hg.tendsto, hg.eventually_contDiffAt.mono fun _ h => uncur_cont h.continuousAt⟩

end

/-- A passage from cut to seam. -/
structure Trip (S : Station) (o : PFrame) (l : Filter P) (r j : P → ℝ)
    (x y : P → W) : Prop where
  on_cut : ∀ᶠ p in l, o.On (r p) S.h (j p) (x p)
  safe : ∀ᶠ p in l, Safe S (j p, y p)
  flows : FlowsAlong l (fun _ => S.m) (fun _ => S.h)
    (fun p => o.slice .future (r p) S.h (j p, x p))
    (fun p => seam S (j p, y p))

theorem Outer.trip {K δ} (k : Outer S o R w δ K) :
    Trip S o (𝓝 (0, w)) (fun _ => R) Prod.fst Prod.snd K :=
  ⟨tendsto_on k.good k.on_cut tendsto_const_nhds tendsto_const_nhds
      continuousAt_fst continuousAt_snd, k.safe_eventually, k.flows⟩

namespace Trip
section
variable {l : Filter P} {r j : P → ℝ} {x y : P → W} (h : Trip S o l r j x y)
include h

theorem comp {g : Q → P} {d : Filter Q} (hg : CTend g d l) :
    Trip S o d (fun q => r (g q)) (fun q => j (g q)) (fun q => x (g q)) (fun q => y (g q)) :=
  ⟨hg.tends.eventually h.on_cut, hg.tends.eventually h.safe, h.flows.comp hg.tends hg.cont⟩

theorem congr {r' j' x' y'}
    (hf : ∀ᶠ p in l, r p = r' p ∧ j p = j' p ∧ x p = x' p ∧ y p = y' p) :
    Trip S o l r' j' x' y' := by
  refine ⟨?_, ?_, h.flows.congr ?_ ?_⟩
  · exact (hf.and h.on_cut).mono fun _ ⟨⟨a, b, c, _⟩, h⟩ => by rwa [← a, ← b, ← c]
  · exact (hf.and h.safe).mono fun _ ⟨⟨_, b, _, d⟩, h⟩ => by rwa [← b, ← d]
  · exact hf.mono fun _ ⟨a, b, c, _⟩ => by dsimp only; rw [a, b, c]
  · exact hf.mono fun _ ⟨_, b, _, d⟩ => by dsimp only; rw [b, d]

theorem prepend {r' x'} (hm : S.m.Pos)
    (hx : ∀ᶠ p in l, o'.On (r' p) S.h (j p) (x' p))
    (hf : FlowsAlong l (fun _ => S.m) (fun _ => S.h)
      (fun p => o'.slice .future (r' p) S.h (j p, x' p))
      (fun p => o.slice .future (r p) S.h (j p, x p))) :
    Trip S o' l r' j x' y :=
  ⟨hx, h.safe, hf.trans h.flows (.of_forall fun _ => hm) (.inl rfl)⟩

theorem reverse (ho : o.Good) (hm : S.m.Pos) :
    FlowsAlong l (fun _ => S.m) (fun _ => S.h)
      (fun p => quay S .past (-j p, (y p).rev))
      (fun p => o.slice .past (r p) S.h (-j p, (x p).rev)) :=
  (h.flows.rev (.of_forall fun _ => hm) (.inl rfl)).congr
    (h.safe.mono fun _ h => (S.main.shore_rev h .future).symm)
    (h.on_cut.mono fun _ h => (ho.slice_rev _ h).symm)

end

theorem eventually {r j x y} (h : Trip S o (𝓝 p) r j x y) :
    ∀ᶠ q in 𝓝 p, Trip S o (𝓝 q) r j x y := by
  filter_upwards [h.on_cut.eventually_nhds, h.safe.eventually_nhds, h.flows.eventually]
    with q a b c using ⟨a, b, c⟩

theorem near {r j x y} (h : Trip S o (patch p) r j x y) :
    ∀ᶠ q in 𝓝 p, Trip S o (patch q) r j x y := by
  obtain ⟨a, b, e, c⟩ := h
  filter_upwards [near_patch a, near_patch b, near_patch c]
    with q a b c using ⟨a, b, e, c⟩

theorem localization {r j x y} (h : Trip S o (patch p) r j x y) :
    ∀ᶠ t in patch p, Trip S o (𝓝 t.2)
      (fun v => r (t.1, v)) (fun v => j (t.1, v)) (fun v => x (t.1, v)) (fun v => y (t.1, v)) := by
  obtain ⟨a, b, e, c⟩ := h
  filter_upwards [at_patch a, at_patch b, at_patch c] with t a b c
  refine ⟨a, b, fun v => e (t.1, v), c.mono fun v hv => ⟨?_, hv.2⟩⟩
  exact hv.1.comp (continuousAt_const.prodMk_nhds continuousAt_id)

theorem kernel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {x y}
    (h : Trip S o (𝓝 p) (fun _ => R) (fun _ => j) x y)
    (ho : o.Good) (hm : o.m = S.m)
    (hx : DifferentiableAt ℝ x p) (hy : ContinuousAt y p) :
    ∀ v, fderiv ℝ y p v = 0 ↔ fderiv ℝ x p v = 0 :=
  (h.flows.tangent hx hy (station_slice ho hm h.on_cut.self_of_nhds)
    (S.main.slice h.safe.self_of_nhds _)).2.2

end Trip
end Legs

/-! ## Interfaces -/

variable {L E : PFrame} {t u : ℝ}

/-! ### Spreading of directions -/

/-- Every nonzero vector is an accumulation point up to positive scaling. -/
def Spreads {X : Type} [FastBox X] (x : ℕ → X) : Prop :=
  ∀ ⦃w : X⦄, w ≠ 0 → ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ),
    Tendsto φ atTop atTop ∧ (∀ n, 0 < c n) ∧
    Tendsto (fun n => c n • x (φ n)) atTop (𝓝 w)

def Irr (E : PFrame) (t : ℝ) : Prop :=
  Irrational (2 * (Hom.freq E.k₂ * t) / (2 * π))

/-- As soon as the limiting left state is off the meridian, directions on
the right spread. -/
def Aimed (d : EDwell E t) (z : Seed ES ℝ) : Prop :=
  Irr E t → (d.stable z.1).1 ≠ 0 →
    ∀ ⦃a : ℕ → Seed ES ℝ⦄, Tendsto a atTop (𝓝 z) →
      (∀ᶠ n in atTop, (a n).1.1 = 0) →
        Spreads (fun n => (d.right n (a n)).1)

def Flex (d : EDwell E t) : Prop :=
  ∀ᶠ z in 𝓝 0, Aimed d z

/-! ### Attachment to the Euler arm -/

/-- Geometric scales used both for radii and for spin. -/
def geo (t a : ℝ) (n : ℕ) := a * down t ^ n

/-- Parameters: ((inner spin, decaying modes), binding). -/
abbrev Pin := (ℝ × ES) × ℝ

/-- From an inner cut at small selected spin to seam; smooth convergence on
the inner cut, exact binding and exponentially small center at the seam. -/
structure Fits (S : Station) (d : EDwell E t) (R : ℝ)
    (A P : ℕ → Pin → W) (x : Pin) : Prop where
  conv : CConv ∞ atTop x A (fun p => d.stable p.1)
  trip : Trip S E (patch x)
    (fun b => geo t R b.1) (fun b => b.2.1.1 * geo t R b.1)
    (fun b => A b.1 b.2) (fun b => P b.1 b.2)
  pins : ∀ᶠ b in patch x,
    (echart E .future (A b.1 b.2)).1 = b.2.1.2 ∧
    (P b.1 b.2).2.1 = b.2.2 ∧ ContDiffAt ℝ ∞ (P b.1) b.2
  rate : ∃ q ∈ Set.Ioo 0 1, ∃ C, ∀ᶠ b in patch x,
    ‖(P b.1 b.2).1‖ ≤ C * q ^ b.1

/-- Aimed density of seam directions (at zero spin and zero binding) holds
for all sufficiently small limits of left prescriptions with left state
off the meridian. -/
def Attachment (S : Station) (d : EDwell E t) : Prop :=
  ∃ R > 0, ∃ A P, Fits S d R A P 0 ∧
    (Irr E t → ∀ᶠ s in 𝓝 0, (d.stable (0, s)).1 ≠ 0 →
      ∀ ⦃f : ℕ → ES⦄, Tendsto f atTop (𝓝 s) →
        Spreads (fun n => (P n ((0, f n), 0)).1))

/-! ### Connection -/

/-- Projection to decaying modes. -/
def decay (E : PFrame) : W →L[ℝ] ES :=
  (ContinuousLinearMap.fst ..).comp (echart E .future).toContinuousLinearMap

def grow (E : PFrame) : W →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ..).comp (echart E .future).toContinuousLinearMap

/-- Signed discrepancy from the Euler stable hypersurface. -/
def gap (d : EDwell E t) (w : W) : ℝ :=
  grow E w - grow E (d.stable (0, decay E w))

/-- A Lagrange ejection can be continued, through a fixed passage, to a small
odd zero of the Euler gap, off the meridian. -/
def Connection (d : LDwell L t) (e : EDwell E u) : Prop :=
  ∀ P : W → Prop, (∀ᶠ w in 𝓝 0, P w) →
    ∃ R > 0, ∃ R' > 0, ∃ a : ℝ, ∃ p : ℝ → Pair,
      ‖p a‖ < d.r ∧ CAt ∞ p a ∧
      ∃ K, Bridge L E .future R R' 0 (d.unstable (0, p a)) K ∧
        let w := fun x => K (0, d.unstable (0, p x))
        P (w a) ∧ (w a).1 ≠ 0 ∧ OddZero (fun x => gap e (w x)) a

/-! ### Jets from Lagrange -/

/-- Lagrange-ejection surface at zero spin, as a germ in seam coordinates. “Jet”
is in the sense of something jetting out of Lagrange, not a Taylor jet. -/
def Jet (S : Station) (d : LDwell L t) (x : Pair) (f : Pair → W) : Prop :=
  CAt ∞ f x ∧
  ∃ R > 0, ∃ p : Pair → Pair, CAt ∞ p x ∧ Function.Injective (fderiv ℝ p x) ∧
    ‖(S.h * R ^ 2, p x)‖ < d.r ∧
    Trip S L (𝓝 x) (fun _ => R) (fun _ => 0)
      (fun y => d.unstable (S.h * R ^ 2, p y)) f

/-- A jet with odd crossing. -/
def OddJet (S : Station) (d : LDwell L t) (w : Pair) : Prop :=
  ∃ x f, Jet S d x f ∧ (f x).1 = w ∧
    ∃ a : ℝ, ∃ p : ℝ → Pair, p a = x ∧ CAt ∞ p a ∧ OddZero (fun t => (f (p t)).2.1) a

def ConeJets (S : Station) (d : LDwell L t) : Prop :=
  ∃ w : ℕ → Pair, Tendsto w atTop (𝓝 0) ∧ Spreads w ∧ ∀ᶠ n in atTop, OddJet S d (w n)

def JoinJets (S : Station) (d : LDwell L t) (σ : ℕ → ℝ) : Prop :=
  ∀ ⦃x f y g⦄, Jet S d x f → Jet S d y g →
    ∃ X Y, Join S σ x (fun z => (f z).rev) y g X Y

/-! ### Shared lemmas -/

variable {j R : ℝ}

theorem geo_pos (t : ℝ) (hj : 0 < j) (n : ℕ) : 0 < geo t j n :=
  mul_pos hj (pow_pos (down_pos _) _)

theorem pow_decay {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (C : ℝ) :
    Tendsto (fun n => C * q ^ n) atTop (𝓝 0) :=
  mul_zero C ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C

theorem geo_tendsto (ht : 0 < t) (j : ℝ) : Tendsto (geo t j) atTop (𝓝 0) :=
  pow_decay ⟨down_pos _, down_lt ht⟩ j

theorem geo_exp (t j : ℝ) : geo t j = fun n : ℕ => j * exp (-t * n) := by
  funext n
  rw [mul_comm (-t), exp_nat_mul, exp_neg]
  rfl

theorem geo_large (ht : 0 < t) (hj : 0 < j) (hR : 0 < R) :
    Tendsto (fun n => R / geo t j n) atTop atTop := by
  have h := tendsto_nhdsWithin_iff (s := Set.Ioi 0) |>.mpr
    ⟨geo_tendsto ht j, .of_forall (geo_pos _ hj)⟩
  simp only [div_eq_mul_inv]
  exact h.inv_tendsto_nhdsGT_zero.const_mul_atTop hR

theorem geo_shift (hj : 0 < j) (R : ℝ) {k n : ℕ} (hn : k ≤ n) :
    geo t R (n - k) = geo t j n * (R / geo t j k) := by
  rw [← mul_div_assoc, eq_div_iff (geo_pos _ hj _).ne']
  rw [geo, geo, geo, mul_mul_mul_comm R, ← pow_add, Nat.sub_add_cancel hn]
  rw [mul_assoc, mul_comm R]

private theorem pow_dom {p q : ℝ} (hp : 0 < p) (hq : p < q) (hj : 0 < j) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * p ^ n ≤ j * q ^ n := by
  have h := hp.trans hq
  have h0 := pow_decay ⟨div_pos hp h, (div_lt_one h).mpr hq⟩ C
  filter_upwards [h0.eventually (gt_mem_nhds hj)] with n hn
  change C * _ < j at hn
  rw [div_pow, ← mul_div_assoc] at hn
  exact (div_le_iff₀ (pow_pos h n)).mp hn.le

theorem decay_wins (ht : 0 < t) {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hj : 0 < j) (C : ℝ) (k : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ n in atTop, (C * q ^ (n - k)) ^ b ≤ geo t j n := by
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (down_pos t) hq.2
  refine ⟨b, Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    rw [pow_zero] at hb
    exact (down_lt ht).not_gt hb
  have h := pow_dom (pow_pos hq.1 b) hb (geo_pos t hj k) (C ^ b)
  filter_upwards [eventually_ge_atTop k, (tendsto_sub_atTop_nat k).eventually h] with n hn h
  rw [mul_pow, pow_right_comm]
  apply h.trans
  rw [geo, mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
  exact le_rfl

theorem geo_wins (ht : 0 < t) (j : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ b : ℕ, ∀ᶠ n in atTop, geo t j n ^ b * B ^ n ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB) (down_lt ht)
  refine ⟨b, ?_⟩
  have h := pow_decay ⟨mul_pos (pow_pos (down_pos t) b) hB, (lt_div_iff₀ hB).mp hb⟩ (j ^ b)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n h
  rw [geo, mul_pow, pow_right_comm, mul_assoc, ← mul_pow]
  exact le_of_lt h

theorem Spiral.exists_irr (he : Spiral E) : ∃ t > 0, Irr E t := by
  have h := Hom.freq_pos he.k₂_lt
  refine ⟨_, div_pos (mul_pos (sqrt_pos_of_pos zero_lt_two) pi_pos) h, ?_⟩
  rw [Irr, mul_div_cancel₀ _ h.ne', mul_div_mul_left _ _ two_ne_zero,
    mul_div_cancel_right₀ _ pi_pos.ne']
  exact irrational_sqrt_two

namespace Spreads

variable {X Y : Type} [FastBox X] [FastBox Y] {x : ℕ → X} {y : ℕ → Y}

theorem transfer {A : ℕ → X →L[ℝ] Y} {B : X →L[ℝ] Y} (hx : Spreads x)
    (hy : ∀ᶠ n in atTop, y n = A n (x n))
    (hA : Tendsto A atTop (𝓝 B)) (hB : Function.Surjective B) : Spreads y := by
  intro v hv
  obtain ⟨w, rfl⟩ := hB v
  obtain ⟨φ, c, hφ, hc, hw⟩ := hx (show w ≠ 0 from fun h => hv (by rw [h, map_zero]))
  refine ⟨φ, c, hφ, hc, ?_⟩
  have : ContinuousEval (X →L[ℝ] Y) X Y := ⟨continuous_fst.clm_apply continuous_snd⟩
  refine ((hA.comp hφ).eval hw).congr' ?_
  filter_upwards [hφ.eventually hy] with n h
  rw [h, map_smul]
  rfl

theorem frequently (hx : Spreads x) {w : X} (hw : w ≠ 0) (P : X → Prop)
    (h : ∀ᶠ z in 𝓝 w, ∀ t : ℝ, 0 < t → P (t • z)) :
    ∃ᶠ n in atTop, x n ≠ 0 ∧ P (x n) := by
  obtain ⟨φ, c, hφ, hc, hw'⟩ := hx hw
  intro hn
  obtain ⟨n, hz, hφn, hn⟩ := ((hw'.eventually h).and
    ((hw'.eventually (eventually_ne_nhds hw)).and (hφ.eventually hn))).exists
  have hz := hz _ (inv_pos.mpr (hc n))
  rw [inv_smul_smul₀ (hc n).ne'] at hz
  exact hn ⟨fun h => hφn (by rw [h, smul_zero]), hz⟩

end Spreads

theorem modes_ext {x y} (h : decay E x = decay E y) (k : grow E x = grow E y) : x = y :=
  (echart E .future).injective (Prod.ext h k)

variable (d : EDwell E t)

theorem gap_zero {w} (hw : ‖decay E w‖ < d.r) (h : gap d w = 0) :
    d.stable (0, decay E w) = w :=
  modes_ext (d.code_stable (pair_lt d.zero_lt hw)) (sub_eq_zero.mp h).symm

theorem gap_analytic {w} (hw : ‖decay E w‖ < d.r) : AnalyticAt ℝ (gap d) w := by
  have a := d.analytic_stable (s := (0, decay E w)) (pair_lt d.zero_lt hw)
  have b : AnalyticAt ℝ (fun w => d.stable (0, decay E w)) w :=
    a.comp (f := fun w => (0, decay E w)) (analyticAt_const.prod ((decay E).analyticAt _))
  exact ((grow E).analyticAt _).sub (((grow E).analyticAt _).comp b)

theorem gap_tangent : HasFDerivAt (gap d) (grow E) 0 := by
  have h : HasFDerivAt (𝕜 := ℝ) (fun s => grow E (d.stable s)) 0 0 := by
    have a := (d.analytic_stable d.zero_lt).differentiableAt.hasFDerivAt
    refine ((grow E).hasFDerivAt.comp 0 a).congr_fderiv (ContinuousLinearMap.ext fun s => ?_)
    change (echart E .future (fderiv ℝ d.stable 0 s)).2 = 0
    rw [d.stable_tangent, (echart E .future).apply_symm_apply]
  have b : HasFDerivAt (𝕜 := ℝ) (fun w => grow E (d.stable (0, decay E w))) 0 0 := by
    have h0 : ((0 : ℝ), decay E 0) = 0 := Prod.ext rfl (decay E).map_zero
    rw [← h0] at h
    exact h.comp (f := fun w => (0, decay E w)) 0
      ((hasFDerivAt_const _ _).prodMk (decay E).hasFDerivAt)
  exact ((grow E).hasFDerivAt.sub b).congr_fderiv (sub_zero _)

variable {d}

theorem Fits.eventually {S : Station} {R A P x} (h : Fits S d R A P x) :
    ∀ᶠ y in 𝓝 x, Fits S d R A P y := by
  obtain ⟨q, hq, C, H⟩ := h.rate
  filter_upwards [h.conv.eventually, h.trip.near, near_patch h.pins, near_patch H]
    with y a b c e using ⟨a, b, c, q, hq, C, e⟩

/-- The physical passage obtained by attaching an outer leg to a dwell. -/
theorem Linger.launch {X Y : Type} [FastBox X] [FastBox Y] {c : W ≃L[ℝ] X × Y}
    (f : Linger E t c) {S : Station} {w δ K} (k : Outer S E R w δ K)
    {I : Type*} [TopologicalSpace I] {l : Filter I} {n : I → ℕ} {σ : I → ℝ}
    {z : I → Seed X Y}
    (hn : CTend n l atTop)
    (hz : ∀ᶠ i in l, ContinuousAt z i ∧ ‖z i‖ < f.r ∧
      (z i).2.1 = S.h * R ^ 2 ∧ (z i).1.1 * geo t R (n i) = σ i)
    (hk : CTend (fun i => (σ i, f.right (n i) (z i))) l (𝓝 (0, w))) :
    Trip S E l (fun i => geo t R (n i)) σ
      (fun i => f.left (n i) (z i))
      (fun i => K (σ i, f.right (n i) (z i))) := by
  have hR := k.on_cut.pos
  refine (k.trip.comp hk).prepend (k.mass ▸ f.good.central.pos) ?_ ?_
  · exact hz.mono fun _ ⟨_, a, b, c⟩ => f.left_on a hR b c
  · rw [← k.mass]
    apply f.passage hR
    filter_upwards [hz, hn.cont, hn.tends.eventually (eventually_gt_atTop 0)] with i hz hc hn
    exact ⟨hz.2.1, hz.1, hc, hn, hz.2.2⟩

/-! ### Orienting to past or future -/

section

open ContinuousLinearMap

variable (s : Side)

/-- Apply the sign of the side to the second coordinate. -/
def orientPair : Pair →L[ℝ] Pair :=
  match s with
  | .future => .id ..
  | .past => (fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ)

/-- Orient a cut or seam datum: identity for future, reversal for past. -/
def orient : W →L[ℝ] W :=
  prodMap (orientPair s) (orientPair s)

lemma orient_fst (w : W) : (orient s w).1 = orientPair s w.1 := rfl

lemma orient_binding (w : W) : (orient s w).2.1 = w.2.1 := by cases s <;> rfl

lemma orientPair_norm (p) : ‖orientPair s p‖ = ‖p‖ := by
  cases s
  · rfl
  · exact congrArg (max ‖p.1‖) (norm_neg _)

lemma orient_norm (w) : ‖orient s w‖ = ‖w‖ :=
  congrArg₂ max (orientPair_norm s w.1) (orientPair_norm s w.2)

lemma orientPair_twice (p) : orientPair s (orientPair s p) = p := by
  cases s
  · rfl
  · exact Prod.ext rfl (neg_neg _)

lemma orient_twice (w) : orient s (orient s w) = w :=
  Prod.ext (orientPair_twice s w.1) (orientPair_twice s w.2)

lemma orient_safe {S : Station} {w} (h : Safe S (s.time j, w)) :
    Safe S (j, orient s w) := by
  cases s
  · exact h
  · exact neg_neg j ▸ S.main.safe_rev h

/-- Spin scaled to a large inner cut, before orienting. -/
def innerSpin (ρ : ℝ) := s.time 1 / ρ

lemma innerSpin_tendsto : Tendsto (innerSpin s) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

lemma innerSpin_mul {ρ : ℝ} (hr : 0 < ρ) (a : ℝ) :
    innerSpin s ρ * (a * ρ) = s.time a := by
  rw [innerSpin, mul_comm a, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  cases s <;> simp

lemma Trip.orient_flows {S : Station}
    {I : Type*} [TopologicalSpace I] {l : Filter I} {r j : I → ℝ} {x y}
    (h : Trip S E l r (fun i => s.time (j i)) x y) (he : E.Good) (hm : S.m.Pos) :
    Outward S s l
      (fun i => E.slice s (r i) S.h (j i, orient s (x i)))
      (fun i => quay S s (j i, orient s (y i))) := by
  cases s
  · exact h.flows
  · have hh := h.reverse he hm
    simp only [Side.time_past, neg_neg] at hh
    exact hh

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
