module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftDock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Combining axis plans

Proof for `Dock`. The Trim argument on windows means the Axis contraction
estimates also work for the responses with the retained parts removed.
We also show how two designs can share a clock and operate on disjoint
sectors of its spectrum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

noncomputable section
section

open ZoomCalc Axis G.Lyre

section
variable [Zoom] {i : Type} [Finite i]

/-! ## Trimming -/

namespace Dock.Safe

lemma y_inj {w : Window} (h : w.Good) {z : K4} (hz : z ∈ w.S)
    {x y : MF} (e : w.Y x z = w.Y y z) : x (w.chart z) = y (w.chart z) := by
  have hj := isUnit_iff_ne_zero.mpr (h.jac_good z hz)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr hj
  have hv : IsUnit (w.jac z).transpose := (Matrix.isUnit_iff_isUnit_det _).mpr (by rwa [Matrix.det_transpose])
  unfold Window.Y Window.metric at e
  exact hv.mul_right_inj.mp (hu.mul_left_inj.mp
    (smul_right_injective KM h.scale
      (smul_right_injective KM (inv_ne_zero (h.e z hz)) e)))

variable [Axis.Theory]
variable {d : Dock i} (h : d.Safe) (r : Ret) {y : MP i}
include h

lemma planSafe : d.plan.Safe (d.buzz r) :=
  Axis.Theory.good_safe (h.buzz r).toGood

lemma mode (hy : d.plan.Basic y) {k} (hk : CartInt k) :
    Clock.mode ((d.buzz r).play y) k = d.buzz r k (Clock.mode y k) :=
  Axis.Theory.mode_play h.calibrated.bounded (h.planSafe r) hy hk

lemma basic (hy : d.plan.Basic y) :
    d.plan.Basic ((d.buzz r).play y) where
  toBand := Axis.Theory.band_play h.calibrated.bounded (h.planSafe r) hy
  face k hk x hx := by
    rw [h.mode r hy hk.int]
    apply (hy.face k hk x hx).mono
    intro z hz
    exact (h.local_eq r k hk z _ 0 hz).trans (congrFun ((h.buzz r).linear k hk.int).map_zero z)

lemma trimmedBasic (hy : d.plan.Basic y) : d.plan.Basic (d.trim r y) :=
  hy.sub (h.basic r hy)

lemma trim_mode (hy : d.plan.Basic y) {k} (hk : CartInt k) :
    Clock.mode (d.trim r y) k = Clock.mode y k - d.buzz r k (Clock.mode y k) := by
  rw [trim, Clock.mode_sub, Pi.sub_apply, h.mode r hy hk]

lemma trims (hy : d.plan.Basic y) : d.plan.Trim y (d.trim r y) := by
  intro k hk w hw z hz
  rw [h.trim_mode r hy hk.int]
  rcases h.resolution r k hk w hw z hz with a|b|c
  · exact .inl (by rw [w.lin_Y.map_sub, Pi.sub_apply, a, sub_zero])
  · exact .inr (.inl (b _))
  · exact .inr (.inr (by rw [w.lin_Y.map_sub, Pi.sub_apply, c, sub_self]))

lemma trim_idem [ClockTheory] (hy : d.plan.Basic y) :
    d.trim r (d.trim r y) = d.trim r y := by
  have ha := h.trimmedBasic r hy
  have hb := h.trimmedBasic r ha
  apply Clock.ext_mode hb.lifts hb.periodic ha.lifts ha.periodic
  intro k hk
  funext x
  by_cases hx : k ∈ d.plan.here x
  · obtain ⟨w, hw, z, hz, rfl⟩ := h.calibrated.cover k hx.1 x hx.2
    have hg := h.calibrated.good k hx.1 w hw
    apply y_inj hg hz
    rw [h.trim_mode r ha hk, h.trim_mode r hy hk]
    rcases h.resolution r k hx.1 w hw z hz with a|b|c
    · rw [w.lin_Y.map_sub, Pi.sub_apply, a, sub_zero]
    · rw [b, Window.rest_eq, b, Window.rest_eq, hg.project_project hz]
    · rw [w.lin_Y.map_sub, Pi.sub_apply, c, sub_self, w.lin_Y.map_sub, Pi.sub_apply, c, sub_self]
  · exact (hb.away hk hx).trans (ha.away hk hx).symm

lemma cost {U s c ε} (hs : d.plan.Stable U s c ε) (Λ) (hΛ : Λ ∈ d.plan.Λ) :
    (d.ops r).ContractsOn d.plan.zone Λ U (300 * c) ε (d.plan.wtOn U s c) := by
  have keep {p} {x : MP i} (hx : d.plan.Basic x) :
      d.plan.wtOn U s c p x → d.plan.wtOn U s c p (d.trim r x) :=
    h.calibrated.trim_wtOn hs hx (h.trimmedBasic _ hx) (h.trims _ hx)
  have e := h.calibrated.contractsOn hs Λ hΛ
  refine { e with
    linear := { e.linear with
      C_sub := fun _ _ => (h.linearC _).map_sub ..
      T_sub := fun _ _ => (h.linearT _).map_sub .. }
    T := fun hf hfee => keep (h.calibrated.T_response hf).1 (e.T hf hfee)
    contract := ?_ }
  intro g Y p hg hy hfee
  change d.plan.wtOn _ _ _ _ (d.trim _ _ - d.trim _ _)
  rw [← (h.linear_trim _).map_sub]
  exact keep ((h.calibrated.C_response hy.1.fineM_basic).1.sub
    (h.calibrated.T_response (e.sane hg hy)).1) (e.contract hg hy hfee)

end Dock.Safe

/-! ## Kernel calculus -/

lemma path_local {u : Kernel i} (hu : Nylon u)
    (he : ∀ k, CartInt k → ∀ (x : K4) (f g : MF), f x = g x → u k f x = u k g x) :
    Pathed u := by
  let path : Path i :=
    { move := fun _ x _ => x
      b := fun k x _ y => u k (fun _ => y) x
      lin := fun k hk x _ => ⟨
        fun a b => congrFun ((hu.linear k hk).map_add (fun _ => a) (fun _ => b)) x,
        fun c a => congrFun ((hu.linear k hk).map_smul c (fun _ => a)) x⟩
      lifts := LiftsOn.id.snd.fst
      field := (hu.joint (f := fun _ => Prod.fst (α := KM)) LiftsOn.id.snd.fst).comp
        (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.snd.pair LiftsOn.id.snd.fst)) (fun _ h => h) }
  refine ⟨Unit, inferInstance, fun _ => path, ?_⟩
  intro k hk f _
  rw [Fintype.sum_unique]
  funext x
  exact (he k hk x f (fun _ => f x) rfl).trans (unitZ_const (A := K) _).symm

namespace PathCalc

variable {u v : Kernel i}

lemma pathed_add (hu : Pathed u) (hv : Pathed v) : Pathed (u + v) := by
  obtain ⟨s, _, p, hp⟩ := hu
  obtain ⟨t, _, q, hq⟩ := hv
  refine ⟨s ⊕ t, inferInstance, Sum.elim p q, ?_⟩
  intro k hk f hf
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (hp hk hf) (hq hk hf)

variable {c : Clock i → KC} (hc : LiftsOn c (Clock.lattice i))

def scale (hc : LiftsOn c (Clock.lattice i)) (p : Path i) : Path i :=
  { p with
    b k x t y := c k • p.b k x t y
    lin k hk x t := (c k • (p.lin k hk x t).mk' _).isLinear
    field := (hc.comp LiftsOn.id.fst (fun _ h => h)).smul p.field }

lemma scale_op (p : Path i) (k f) (h : c k = 0 ∨ c k = 1) :
    (scale hc p).op k f = c k • p.op k f := by
  funext x
  change (∫ᶻ t in (0:K)..1, c k • p.b k x t (f (p.move k x t))) = c k • p.op k f x
  rcases h with h|h
  · simp only [h, zero_smul, integralZ_zero]
  · simp only [h, one_smul]
    rfl

include hc in
lemma pathed_scale (hr : ∀ k, c k = 0 ∨ c k = 1) (hu : Pathed u) : Pathed (fun k => c k • u k) := by
  obtain ⟨s, _, p, hp⟩ := hu
  refine ⟨s, inferInstance, fun j => scale hc (p j), ?_⟩
  intro k hk f hf
  simp only [scale_op _ _ _ _ (hr _), ← Finset.smul_sum]
  exact congrArg (c k • ·) (hp hk hf)

lemma nylon_add (hu : Nylon u) (hv : Nylon v) : Nylon (u + v) where
  toGood := hu.toGood.add hv.toGood
  joint hf := (hu.joint hf).add (hv.joint hf)

include hc in
lemma nylon_scale (hu : Nylon u) : Nylon (fun k => c k • u k) where
  linear k hk := (c k • (hu.linear k hk).mk' _).isLinear
  lifts hf := (hc.comp LiftsOn.id.fst (fun _ h => h)).smul (hu.lifts hf)
  joint hf := (hc.comp LiftsOn.id.fst (fun _ h => h)).smul (hu.joint hf)

def mask (p : Clock i → Bool) : Clock i → KC :=
  fun k => if p k then 1 else 0

variable {p : Clock i → Bool}

omit [Finite i] in
lemma mask_op :
    (fun k => if p k then u k else v k) =
      (fun k => mask p k • u k) + (fun k => mask (!p ·) k • v k) := by
  funext k
  cases h : p k <;> simp [mask, h]

omit [Finite i] in
lemma masked (k) : mask p k = 0 ∨ mask p k = 1 := by
  cases h : p k <;> simp [mask, h]

variable (hp : LiftsOn (mask p) (Clock.lattice i))
include hp

lemma flip : LiftsOn (mask (!p ·)) (Clock.lattice i) :=
  ((LiftsOn.const 1).sub hp).congr fun k _ => by cases h : p k <;> simp [mask, h]

lemma nylon (hu : Nylon u) (hv : Nylon v) :
    Nylon (fun k => if p k then u k else v k) :=
  mask_op.symm ▸ nylon_add (nylon_scale hp hu) (nylon_scale (flip hp) hv)

lemma path (hu : Pathed u) (hv : Pathed v) :
    Pathed (fun k => if p k then u k else v k) :=
  mask_op.symm ▸ pathed_add (pathed_scale hp masked hu) (pathed_scale (flip hp) masked hv)

end PathCalc

/-! ## Merging

Checks at modes can be transferred one shard at a time.
-/

namespace Dock.Pair

variable {g e : Dock i} {p : Clock i → Bool} (hp : Pair g e p)
include hp

lemma swap_aux : Pair e g (!p ·) ∧ merge g e p = merge e g (!p ·) := by
  refine ⟨⟨hp.lambda.symm, ?_, ?_, PathCalc.flip hp.lifted⟩, ?_⟩
  · intro k hk; simp only [hp.right k hk]; rfl
  · intro k hk; simp only [hp.left k hk]; rfl
  unfold merge
  have e (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [hp.lambda, e, ite_not, Set.union_comm, and_comm]

structure At (k : Clock i) (d b : Dock i) : Prop where
  lambda : d.plan.Λ = b.plan.Λ
  has : d.plan.Has k
  right : b.plan.Has k
  face : d.plan.face k = b.plan.face k
  windows : d.plan.windows k = b.plan.windows k
  C : d.horn.C k = b.horn.C k
  T : d.horn.T k = b.horn.T k
  buzz (r) : d.buzz r k = b.buzz r k
  extra {f} : d.plan.extra f → b.plan.extra f

omit hp in
lemma At.onFace {k} {d b : Dock i} (h : At k d b) {B : Type} [Zero B] :
    d.plan.OnFace (B := B) k = b.plan.OnFace k := by
  unfold Plan.OnFace
  rw [h.face]

lemma aligned {k} (hk : g.plan.Has k) : At k (merge g e p) g where
  lambda := rfl
  has := merge_has.mpr (.inl hk)
  right := hk
  face := ite_eq_left (hp.left k hk)
  windows := ite_eq_left (hp.left k hk)
  C := ite_eq_left (hp.left k hk)
  T := ite_eq_left (hp.left k hk)
  buzz _ := ite_eq_left (hp.left k hk)
  extra h := h.1

lemma aligned' {k} (hk : e.plan.Has k) : At k (merge g e p) e := by
  rw [hp.swap_aux.2]
  exact hp.swap_aux.1.aligned hk

lemma select {k} {P : Dock i → Prop} (hg : P g) (he : P e)
    (hk : (merge g e p).plan.Has k) : ∃ b, P b ∧ At k (merge g e p) b := by
  rcases merge_has.mp hk with h|h
  · exact ⟨_, hg, hp.aligned h⟩
  · exact ⟨_, he, hp.aligned' h⟩

lemma join_safe [Axis.Theory] (hg : g.Safe) (he : e.Safe) : (merge g e p).Safe where
  calibrated := {
    nonempty := hg.calibrated.nonempty
    bounded := hg.calibrated.bounded.union he.calibrated.bounded
    good k hk := by
      obtain ⟨b, h, a⟩ := hp.select hg he hk
      rw [a.windows]; exact h.calibrated.good k a.right
    cover k hk := by
      obtain ⟨b, h, a⟩ := hp.select hg he hk
      rw [a.windows, a.face]; exact h.calibrated.cover k a.right
    C_safe := Axis.Theory.good_safe (PathCalc.nylon hp.lifted hg.C he.C).toGood
    T_safe := Axis.Theory.good_safe (PathCalc.nylon hp.lifted hg.T he.T).toGood
    respects k hk := by
      obtain ⟨b, h, a⟩ := hp.select hg he hk
      rw [a.onFace, a.C, a.T]; exact h.calibrated.respects k a.right
    answers k hk := by
      obtain ⟨b, h, a⟩ := hp.select hg he hk
      rw [a.onFace, a.windows, a.C, a.T]; exact h.calibrated.answers k a.right
    extra_zero := ⟨hg.calibrated.extra_zero, he.calibrated.extra_zero⟩
    extra_sub h h' := ⟨hg.extra_sub h.extra.1 h'.extra.1, he.extra_sub h.extra.2 h'.extra.2⟩
  }
  dc := fun h => h.elim hg.dc he.dc
  extra_sub h h' := ⟨hg.extra_sub h.1 h'.1, he.extra_sub h.2 h'.2⟩
  extra_smul c _ h := ⟨hg.extra_smul c h.1, he.extra_smul c h.2⟩
  extra_void f h := ⟨hg.extra_void f fun k hk => h k (merge_has.mpr (.inl hk)),
    he.extra_void f fun k hk => h k (merge_has.mpr (.inr hk))⟩
  C := PathCalc.nylon hp.lifted hg.C he.C
  T := PathCalc.nylon hp.lifted hg.T he.T
  buzz r := PathCalc.nylon hp.lifted (hg.buzz r) (he.buzz r)
  paths_C := PathCalc.path hp.lifted hg.paths_C he.paths_C
  paths_T := PathCalc.path hp.lifted hg.paths_T he.paths_T
  paths_buzz r := PathCalc.path hp.lifted (hg.paths_buzz r) (he.paths_buzz r)
  full := by
    funext k
    simp only [merge, hg.full, he.full, ite_self]
  local_eq r k hk := by
    obtain ⟨b, h, a⟩ := hp.select hg he hk
    rw [a.buzz]; exact h.local_eq r k a.right
  resolution r k hk := by
    obtain ⟨b, h, a⟩ := hp.select hg he hk
    rw [a.windows, a.buzz]; exact h.resolution r k a.right

variable {U : Set K4} {c ε c' ε' : ℝ}

lemma here (x) :
    (merge g e p).plan.here x ⊆ g.plan.here x ∪ e.plan.here x := by
  rintro k ⟨hk, hx⟩
  rcases merge_has.mp hk with h|h
  · exact .inl ⟨h, (hp.aligned h).face ▸ hx⟩
  · exact .inr ⟨h, (hp.aligned' h).face ▸ hx⟩

lemma join_solid [ClockTheory] (hg : g.Solid U c ε) (he : e.Solid U c ε) :
    (merge g e p).Solid U c ε where
  cost := hg.cost
  gain := hg.gain
  entropy x hx :=
    (Clock.weight_union (hg.entropy x hx) (he.entropy x hx)).of_subset (hp.here x)
  checks k hk := by
    obtain ⟨b, h, a⟩ := hp.select (P := (·.Solid U c ε)) hg he hk
    rw [a.windows]
    exact h.checks k a.right
  tracks hy ho k hk := by
    obtain ⟨b, h, a⟩ := hp.select (P := (·.Solid U c ε)) hg he hk
    rw [a.windows]
    exact h.tracks hy (fun _ _ => a.extra (ho _ _)) k a.right

omit hp in
lemma weaken (hg : g.Solid U c ε) (hc : c ≤ c') (he : ε' ≤ ε) (he' : 0 < ε') :
    g.Solid U c' ε' where
  cost := hg.cost.trans hc
  gain := he'
  entropy x hx := (hg.entropy x hx).mono hc
  tracks := hg.tracks
  checks k hk w hw := by
    obtain ⟨b, fee, both⟩ := hg.checks k hk w hw
    have n := neg_le_neg hc
    exact ⟨⟨b.speed.trans hc, b.scale.mono n, b.scale_inv.mono n,
      b.e.mono n, b.e_inv.mono n, b.jac.mono n, b.jac_inv.mono n⟩, he.trans fee, both⟩

lemma background_left {x} (h : (merge g e p).plan.Background x) :
    g.plan.Background x where
  regular := h.regular
  symm := h.symm
  negative := h.negative
  fits k hk := by
    have a := hp.aligned hk
    rw [← a.windows]
    exact h.fits _ a.has

lemma join_background {x} :
    (merge g e p).plan.Background x ↔ g.plan.Background x ∧ e.plan.Background x := by
  constructor
  · intro h
    refine ⟨hp.background_left h, hp.swap_aux.1.background_left ?_⟩
    rwa [← hp.swap_aux.2]
  · rintro ⟨hg, he⟩
    refine ⟨hg.regular, hg.symm, hg.negative, fun k hk => ?_⟩
    obtain ⟨b, h, a⟩ := hp.select (P := (·.plan.Background x)) hg he hk
    rw [a.lambda, a.windows]
    exact h.fits _ a.right

/-! ## Subordination -/

lemma disjoint {k} (hk : e.plan.Has k) : k ∉ g.plan.range :=
  fun h => Bool.noConfusion ((hp.left k ⟨hk.int, h⟩).symm.trans (hp.right k hk))

lemma included {y} (hy : g.plan.Basic y) :
    (merge g e p).plan.Basic y where
  toBand := hy.toBand.mono Set.subset_union_left
  face k hk := by
    rcases merge_has.mp hk with h|h
    · rw [(hp.aligned h).onFace]
      exact hy.face k h
    · rw [hy.spectrum k h.int (hp.disjoint h)]
      exact Plan.OnFace.zero

lemma sliced {y} (hy : g.plan.Basic y) (hs : g.plan.Sliced y) :
    (merge g e p).plan.Sliced y := by
  intro k hk
  rcases merge_has.mp hk with h|h
  · rw [(hp.aligned h).windows]
    exact hs k h
  · rw [hy.spectrum k h.int (hp.disjoint h)]
    exact fun _ _ => Window.Sliced.zero

lemma fine [Axis.Theory] (he : e.Safe) {f} (hf : g.plan.Fine f) :
    (merge g e p).plan.Fine f where
  band := hf.band.mono Set.subset_union_left
  face k hk := by
    rcases merge_has.mp hk with h|h
    · rw [(hp.aligned h).onFace]
      exact hf.face k h
    · rw [hf.band.spectrum k h.int (hp.disjoint h)]
      exact Plan.OnFace.zero
  regular := hf.regular
  soft k hk := by
    rcases merge_has.mp hk with h|h
    · rw [(hp.aligned h).windows]
      exact hf.soft k h
    · rw [hf.band.spectrum k h.int (hp.disjoint h), (hp.aligned' h).windows]
      have hz : e.plan.Fine 0 := he.calibrated.fineM_zero 0 0
      simpa only [Clock.mode_zero, Pi.zero_apply] using hz.soft k h
  extra := ⟨hf.extra,
    he.extra_void f (fun k h => hf.band.spectrum k h.int (hp.disjoint h))⟩

lemma play {u v : Kernel i} (hu : Nylon u) (hv : Nylon v)
    {f} (hf : g.plan.Basic f) :
    Kernel.play (fun k => if p k then u k else v k) f = u.play f := by
  apply Kernel.play_congr
  intro k hk
  by_cases h : p k = true
  · rw [ite_eq_left h]
  rw [ite_eq_right h, hf.spectrum k hk (fun hc => h (hp.left _ ⟨hk, hc⟩)),
    (hv.linear k hk).map_zero, (hu.linear k hk).map_zero]

lemma sector [Axis.Theory] (hg : g.Safe) (he : e.Safe) :
    Sector g (merge g e p) where
  has hk := merge_has.mpr (.inl hk)
  basic := hp.included
  fine := hp.fine he
  sliced := hp.sliced
  C := hp.play hg.C he.C
  T := hp.play hg.T he.T
  buzz r := hp.play (hg.buzz r) (he.buzz r)

lemma sector' [Axis.Theory] (hg : g.Safe) (he : e.Safe) :
    Sector e (merge g e p) := by
  rw [hp.swap_aux.2]
  exact hp.swap_aux.1.sector he hg

end Dock.Pair
end

public theorem graftTheory [Axis.Theory] [ClockTheory] : GraftTheory where
  path_local := path_local
  basic_buzz := Dock.Safe.basic
  mode_buzz := Dock.Safe.mode
  trimmed := Dock.Safe.trims
  trim_trim := fun h r _ hy => h.trim_idem r hy
  contractsOn := by
    intro _ _ _ _ h U s c ε hs r
    exact h.cost r hs
  solid_weaken := Dock.Pair.weaken
  safe := fun h => h.join_safe
  solid := fun h => h.join_solid
  background := Dock.Pair.join_background
  sector_left := fun h => h.sector
  sector_right := fun h => h.sector'
  swap := Dock.Pair.swap_aux

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.graftTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
