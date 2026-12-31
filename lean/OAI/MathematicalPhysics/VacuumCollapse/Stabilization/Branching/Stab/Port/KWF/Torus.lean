module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Direct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# Linear waves and the zoom construction

Smoothly parametrized local adjoint solutions by using a forward
solver on the torus. Parameter regularity by secants (self-delay; V.I4).

* `Torus.small`, `solves`, `bounds`, `smooth`: periodic WP.
* `Frame`, `compactify`: cone uniqueness, compactification in tile.
* `adj`, `Source`: local adjoint tester including wave, parametric
  smoothness and uniqueness.
* `Terrain.study`, `Study.Fits.zsame`: zoom through zero and match to
  actual tester.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Filter _root_.Set MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Geometry Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Distr.FastFD

sb_fix_matrix
attribute [local instance] calculus_thm parameters_thm

open SmoothBranching.WJ SmoothBranching.PDE

local notation "X" => V 4

variable {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [Fintype I]

local notation "F" => I → ℝ

/-- Coefficients and a smooth argument `q` used to periodize them. -/
structure Torus (Y I : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I] where
  g : Y × X → Mat 4 4
  l : Y × X → LC I ℝ
  cg : ContDiff ℝ ∞ g
  cl : ContDiff ℝ ∞ l
  sl (p) : Sliced (g p)
  inv (p) : (g p)⁻¹ = (l p).a
  q : X → X
  cq : ContDiff ℝ ∞ q
  per : PerOn univ q

namespace Torus

variable (T : Torus Y I)

omit [FiniteDimensional ℝ Y] in
section

def wave : Wave (Y × X) (F) where
  dom := univ
  g p := T.g p.1
  «F» p := (T.l p.1.1).resid ((p.1.2, p.2), 0)
  open_dom := isOpen_univ
  smooth_g := (T.cg.comp contDiff_fst).contDiffOn
  smooth_F := (LC.resid_cd.comp
    ((T.cl.comp contDiff_fst.fst).prodMk ((contDiff_fst.snd.prodMk contDiff_snd).prodMk
      contDiff_const))).contDiffOn
  sliced _ _ := T.sl _

def param (y : Y) (x : X) := (y, T.q x)

def code (y : Y) (x : X) := T.l (T.param y x)

def run (y : Y) := lapp (T.code y)

lemma resid (y : Y) (u) : T.wave.resid (T.param y) u = -T.run y u := by
  funext x
  change wavePrincipal (T.g _)⁻¹ _ x - (T.l _).resid _ =
    - (T.l _).resid _
  simp only [LC.resid, T.inv, ← boxJetL_apply, map_zero, zero_add,
    sub_neg_eq_add, neg_neg]
  rfl

lemma cp : ContDiff ℝ ∞ (Function.uncurry T.param) :=
  contDiff_fst.prodMk (T.cq.comp contDiff_snd)

lemma cp_at (y : Y) : ContDiff ℝ ∞ (T.param y) :=
  contDiff_const.prodMk T.cq

lemma pp (y : Y) : PerOn univ (T.param y) :=
  T.per.comp _

end

variable {J : Set ℝ} {τ : ℝ} {y : Y} {x : V 4} {u v f : V 4 → I → ℝ}

/-- Homogeneous initial data. -/
structure Blank (J : Set ℝ) (τ : ℝ) (u : X → F) : Prop where
  cd : ∀ x ∈ slab J, ContDiffAt ℝ ∞ u x
  per : PerOn J u
  data (x : X) : x 0 = τ → j1 u x = 0

omit [FiniteDimensional ℝ Y] in
section

lemma Blank.mono (h : Blank J τ u) {J'} (hj : J' ⊆ J) : Blank J' τ u :=
  ⟨fun x hx => h.cd x (slab_mono hj hx), h.per.mono hj, h.data⟩

lemma Blank.c2 (h : Blank J τ u) (x : X) (hx : x ∈ slab J) : ContDiffAt ℝ 2 u x :=
  (h.cd _ hx).of_le (by decide)

lemma Blank.smul (h : Blank J τ u) (r : ℝ) : Blank J τ (r • u) :=
  ⟨fun x hx => contDiffAt_const.smul (h.cd x hx), h.per.comp (r • ·), fun x hx => by
    simpa only [j2, Prod.smul_fst, h.data x hx, smul_zero] using
      congrArg Prod.fst (Laser.j2_const_smul (f := u) (x := x) r)⟩

lemma Blank.zero : Blank J τ (0 : X → F) :=
  ⟨fun _ _ => contDiffAt_const, .const _, fun _ _ =>
    Prod.ext rfl (funext fun _ => pd_zero)⟩

lemma Blank.add (h : Blank J τ u) (g : Blank J τ v) (ht : τ ∈ J) : Blank J τ (u+v) :=
  ⟨fun x hx => (h.cd x hx).add (g.cd x hx), h.per.add g.per, fun x hx => by
    have hx' : x ∈ slab J := show x 0 ∈ J from hx.symm ▸ ht
    simpa only [j2, Prod.fst_add, h.data x hx, g.data x hx, zero_add] using
      congrArg Prod.fst (Laser.j2_add (h.c2 x hx') (g.c2 x hx'))⟩

lemma Blank.sub (h : Blank J τ u) (g : Blank J τ v) (ht : τ ∈ J) : Blank J τ (u-v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (g.smul (-1)) ht

lemma smul (r : ℝ) : T.run y (r • u) = r • T.run y u :=
  funext fun _ => Laser.wc_const_smul _ r

lemma zero : T.run y 0 = 0 := funext fun _ => Laser.wc_zero _

lemma per_run (h : PerOn J u) (hj : IsOpen J) : PerOn J (T.run y u) :=
  ((T.pp y).mono (subset_univ _)).comp₂
    ((h.prodMk (.pi fun i => h.pd hj i)).prodMk
      (.pi fun i => .pi fun j => (h.pd hj j).pd hj i))
    (fun p j => (T.l p).resid j)

lemma sm_run (h : Sm u x) : Sm (T.run y u) x :=
  Sm.lapp (.of_forall fun _ => (T.cl.comp (T.cp_at y)).contDiffAt) h

end

def geo (y : Y) (x : X) := T.g (T.param y x)

omit [FiniteDimensional ℝ Y] in
lemma diff_param (x : X) : ContDiffAt ℝ 1 (T.param y) x :=
  ((T.cp_at y).of_le (by decide)).contDiffAt

section

variable [FinitePropagation]

lemma dep {K : Set X} (hd : Depends (T.geo y) K {x | x 0 = τ})
    (hj : K ⊆ slab J) (hu : Blank J τ u) (hv : ∀ p ∈ slab J, ContDiffAt ℝ 2 v p)
    (hv0 : ∀ p : X, p 0 = τ → j1 v p = 0)
    (hr : EqOn (T.run y u) (T.run y v) K) :
    EqOn u v K := by
  intro x hx
  refine (T.wave.unique (p := T.param y) hd (fun x _ => T.diff_param _)
    (fun x hx => hu.c2 _ (hj hx)) (fun x hx => hv _ (hj hx))
    (fun _ _ => trivial) (fun _ _ => trivial) ?_ ?_ _ hx).1
  · rw [T.resid, T.resid]; exact fun _ h => congrArg Neg.neg (hr h)
  · intro w hw
    exact Prod.mk.inj ((hu.data w hw.2).trans (hv0 w hw.2).symm)

lemma uniq {J' : Set ℝ} (ho : J'.OrdConnected) (ht : τ ∈ J') (hj : J' ⊆ J)
    (hu : Blank J τ u) (hv : Blank J τ v)
    (hr : EqOn (T.run y u) (T.run y v) (slab J')) : EqOn u v (slab J') :=
  T.dep (.slab ho ht
    ((T.cg.comp (T.cp_at y)).continuous.continuousOn) (fun _ _ => T.sl _)
    (((T.pp y).comp T.g).mono (subset_univ _)))
    (slab_mono hj) hu hv.c2 hv.data hr

end

variable [WaveSmoothAPI]

/-- Wave solve for a force small in smooth topology. -/
lemma small {a b : ℝ} (ho : IsOpen J) (hj : Icc a b ⊆ J) (ht : τ ∈ Ioo a b)
    {z : Hy Y} (hz : Near (𝓝 y) z) {r : Hy (X → F)}
    (hr : TendsCOn ∞ uf @r 0 (slab J)) (hg : Ev (PerOn J r ∧ ContDiffOn ℝ ∞ r (slab J))) :
    ∃ w : Hy (X → F), TendsCOn ∞ uf @w 0 (slab (Ioo a b)) ∧
      Ev (Blank (Ioo a b) τ w ∧ EqOn (T.run z w) r (slab (Ioo a b))) := by
  refine Exists.elim (WaveSmoothAPI.solve (n := ∞) (l := uf)
    (p := fun _ => T.param z) (p₀ := T.param y) (v := fun _ => 0) (v₀ := 0)
    (d := fun _ => 0) (e := fun _ => 0) (r := fun _ => -r) (t := fun _ => 1)
    T.wave (by decide) le_rfl (.inl rfl) ho hj ht
    (fun _ _ => (tendsCAt_const hz).prodMk T.cq.contDiffAt.tendsCAt)
    (fun _ _ => tendsCAt_const tendsto_const_nhds) (fun _ _ => trivial)
    (.of_forall fun _ => ⟨one_ne_zero, le_rfl⟩) ?_ ?_ ?_ ?_) ?_
  · simp only [show slice (0 : X → F) τ = 0 from rfl, sub_zero, smul_zero]
    exact fun _ _ => tendsCAt_const tendsto_const_nhds
  · simp only [show slice (pd 0 (0 : X → F)) τ = 0 from funext fun _ => pd_zero, sub_zero, smul_zero]
    exact fun _ _ => tendsCAt_const tendsto_const_nhds
  · simp only [T.resid, T.zero, neg_zero, sub_zero, inv_one, one_smul]
    intro x hx
    simpa using! (hr x hx).neg
  · filter_upwards [hg] with i g
    exact ⟨(T.pp _).mono (subset_univ _), .const _, g.1.neg, fun _ _ => rfl, fun _ _ => rfl,
      (T.cp_at _).contDiffOn, g.2.neg, contDiff_const, contDiff_const⟩

  · rintro w ⟨hw, e⟩
    refine ⟨@w, by simpa using hw, e.mono ?_⟩
    rintro i ⟨wp, ws, -, w0, w1, wr⟩
    have wc := fun x hx => ws.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds (x := x) hx)
    rw [T.resid] at wr
    refine ⟨⟨wc, wp, fun x hx => ?_⟩, fun x hx => neg_injective (wr hx)⟩
    have P := eq_jet_of_slice
      ((wc x (show x 0 ∈ Ioo a b from hx.symm ▸ ht)).differentiableAt (by decide))
      (v := 0) (differentiableAt_const _) (by rw [hx, w0]; exact .rfl)
      (by rw [pd_zero, ← slice_sp (pd 0 (w i)) x, hx, w1]; rfl)
    exact Prod.ext P.1 (P.2.trans (funext fun _ => pd_zero))

abbrev band := Ioo (-2 : ℝ) 2

structure Solves (τ : ℝ) (y : Y) (u f : X → F) : Prop where
  blank : Blank band τ u
  eqn : EqOn (T.run y u) f (slab band)

lemma solves (ht : τ ∈ band) (y : Y)
    (hp : PerOn univ f) (hc : ContDiff ℝ ∞ f) :
    ∃ u, T.Solves τ y u f := by
  obtain ⟨ε, h⟩ := exists_near (𝓝[>] (0 : ℝ))
  have e : TendsCOn ∞ uf (fun _ => ε • f) 0 (slab univ) := fun x _ => by
    simpa using! (tendsCAt_const (h.mono nhdsWithin_le_nhds)).smul
      (hc.contDiffAt (x := x)).tendsCAt
  obtain ⟨_, -, g⟩ := T.small isOpen_univ (subset_univ _) ht (.const y) e (.of_forall
    ⟨hp.comp (ε • ·), (contDiff_const.smul hc).contDiffOn⟩)
  obtain ⟨_, ⟨b, r⟩, p⟩ := (g.and (h.ev self_mem_nhdsWithin)).exists
  refine ⟨_, b.smul ε⁻¹, ?_⟩
  rw [T.smul]
  intro x hx
  rw [Pi.smul_apply, r hx, Pi.smul_apply, inv_smul_smul₀ (show 0 < ε from p).ne']

open SmoothBranching.Distr.Secants

omit [WaveSmoothAPI] in
lemma bounded_iff {w : Hy (X → F)}
    (hd : ∀ p : Hy X, Near (𝓝 x) p → Ev (ContDiffAt ℝ ∞ w p)) :
    Jets .base x w ↔ ∀ ε : Hy ℝ, ε ≺ 1 → TendsCAt ∞ uf (fun _ => ε • w) 0 x := by
  constructor
  · intro j ε h
    refine .infty fun k => .of_nearJet fun p hp => ?_
    have b := j p hp k
    have e : ‖ε‖ ≺ 1 := near_zero_iff.mp (by simpa using (near_zero_iff.mpr h).norm)
    refine .of_jnorm hp (b.cd.mono fun g => contDiffAt_const.smul g) (near_zero_iff.mpr ?_)
    apply Bound.trans_strict (.of_ev_eq (b.cd.mono (jnorm_const_smul ε)))
    simpa only [one_mul] using e.mul_bound (Budget.bound_base.mp b.bound) (.of_forall one_ne_zero)
  · intro h p hp k
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have d := (hd p hp).mono (fun g => g.of_le hk)
    refine ⟨d, ?_⟩
    let N : Hy ℝ := jnorm k w p
    by_contra hh
    have big : 1 ≺ N := Budget.strict_base.mp hh
    have tiny : N⁻¹ ≺ 1 := fun e =>
      big (by simpa using e.inv_rev (.of_forall one_ne_zero))
    have a := (((h _ tiny).of_le hk).nearJet hp).jnorm_sub
    simp only [sub_zero] at a
    apply near_zero_iff.mp a
    refine .of_ev_eq ((d.and big.nz).mono fun ⟨cd, nz⟩ => ?_)
    rw [jnorm_const_smul _ cd, norm_inv, Real.norm_of_nonneg (jnorm_nonneg ..),
      inv_mul_cancel₀ nz]

variable [FinitePropagation]

lemma bounds (ht : τ ∈ band) {z : Hy Y} (hz : Near (𝓝 y) z) {w : Hy (X → F)}
    (hw : Ev (Blank band τ w))
    (hr : ∀ x ∈ slab band, Jets .base x (T.run z w)) (hx : x ∈ slab band) :
    Jets .base x w := by
  have hd : Ev (∀ x ∈ slab band, ContDiffAt ℝ ∞ (T.run z w) x) :=
    hw.mono fun g _ hp => (T.sm_run (((isOpen_slab isOpen_Ioo).eventually_mem hp).mono g.cd)).cd
  apply (bounded_iff (fun p hp => (hw.and
    (hp.ev ((isOpen_slab isOpen_Ioo).eventually_mem hx))).mono fun h => h.1.cd p h.2)).mpr
  intro ε he
  obtain ⟨a, ha, la⟩ := exists_between (lt_min ht.1 hx.1)
  obtain ⟨b, lb, hb⟩ := exists_between (max_lt ht.2 hx.2)
  have hj := Icc_subset_Ioo ha hb
  have ht' : τ ∈ Ioo a b := ⟨(lt_min_iff.mp la).1, (max_lt_iff.mp lb).1⟩
  have hx' : x ∈ slab (Ioo a b) := ⟨(lt_min_iff.mp la).2, (max_lt_iff.mp lb).2⟩
  have conv : TendsCOn ∞ uf (fun _ => ε • T.run z w) 0 (slab band) := fun q hq =>
    (bounded_iff (fun _ hp => (hd.and (hp.ev ((isOpen_slab isOpen_Ioo).eventually_mem hq))).mono
      fun h => h.1 _ h.2)).mp (hr _ hq) _ he
  obtain ⟨_, c, r⟩ := T.small isOpen_Ioo hj ht' hz conv ((hw.and hd).mono fun ⟨b0,d⟩ =>
    ⟨(T.per_run b0.per isOpen_Ioo).comp (ε • ·), fun p hp =>
      (contDiffAt_const.smul (d p hp)).contDiffWithinAt⟩)
  refine (c x hx').congr ?_ .rfl
  refine ((Eventually.prod_mk (hw.and r) ((isOpen_slab isOpen_Ioo).eventually_mem hx'))).mono ?_
  rintro ⟨i,p⟩ ⟨⟨b0,b1,eq⟩,hp⟩
  exact T.uniq (y := z) ordConnected_Ioo ht' Subset.rfl b1
    ((b0.smul ε).mono (Ioo_subset_Icc_self.trans hj)) (by rw [T.smul]; exact eq) hp

omit [FiniteDimensional ℝ Y] [WaveSmoothAPI] [FinitePropagation] [NormedSpace ℝ Y] in
lemma sep_j2 {w : Hy (Y → X → F)} {k : ℕ} (h : Sep .base y x k w) :
    Sep .base y x k (fun y => j2 (w y)) := by
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    refine .mk (fun z hz p hp => ?_) fun j hj s =>
      (ih _ hj (h.dif hj s)).congr (fun z hz p hp => ?_)
    · have a := h.jets hz p hp
      exact (a.prodMk (.pi fun i : Fin 4 => a.pd i)).prodMk
        (.pi fun i : Fin 4 => .pi fun j : Fin 4 => (a.pd j).pd i)
    · filter_upwards [(h.jets hz p hp 2).cd, (h.jets (s.near hz) p hp 2).cd] with _ a b
      rw [Step.dif, Laser.j2_const_smul, Laser.j2_sub b a]
      rfl

omit [WaveSmoothAPI] [FinitePropagation] in
private lemma prod_diff {D E H : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : D →L[ℝ] E →L[ℝ] H) (r : ℝ) (d₁ d₂ : D) (e₁ e₂ : E) :
    r • (L d₂ e₂ - L d₁ e₁) - L (r • (d₂ - d₁)) e₂ =
      L d₁ (r • (e₂ - e₁)) := by
  rw [map_smul, map_smul, map_sub, map_sub, smul_apply, sub_apply,
    ← smul_sub, sub_sub_sub_cancel_left]

/-- Upgrade fiberwise jet bounds to joint bounds, by induction on parameter
difference order. The solution difference is again jointly controlled at
lower order: its residual equals the residual difference minus a coefficient
difference times the shifted solution two-jet. -/
lemma sep (ht : τ ∈ band) {k : ℕ} {w : Hy (Y → X → F)}
    (hw : ∀ z : Hy Y, Near (𝓝 y) z → Ev (Blank band τ (w z)))
    (hr : ∀ x ∈ slab band, Sep .base y x k (fun z => T.run z (w z))) (hx : x ∈ slab band) :
    Sep .base y x k w := by
  induction k using Nat.strong_induction_on generalizing w x with
  | h k ih =>
    refine .mk (fun _ hz => T.bounds ht hz (hw _ hz)
      (fun p hp => (hr p hp).jets hz) hx) (fun j hj s => ih j hj ?_ ?_ hx)
    · intro z hz
      filter_upwards [hw z hz, hw _ (s.near hz)] with _ a b
      exact (b.sub a ht).smul _
    · intro q hq
      have a := ih j hj hw (fun _ h => (hr _ h).down hj.le) hq
      have b : Sep .base y q k T.code := of_joint (f := T.code)
        (fun _ hp => .of_near ((T.cl.comp T.cp).contDiffAt) hp) k
      refine (((hr q hq).dif hj s).sub
        ((b.dif hj s).bilinear lappL (sep_j2 (a.shift s)))).congr fun z hz p hp => ?_
      filter_upwards [hw z hz, hw _ (s.near hz),
        hp.ev ((isOpen_slab isOpen_Ioo).eventually_mem hq)] with _ c d e
      let r := s.h⁻¹
      let z' := z+s.v
      let L := lappL (I := I)
      change r • (L (T.code z' p) (j2 (w z') p) - L (T.code z p) (j2 (w z) p)) -
        L (r • (T.code z' p - T.code z p)) (j2 (w z') p) =
        L (T.code z p) (j2 (r • (w z' - w z)) p)
      rw [Laser.j2_const_smul, Laser.j2_sub (d.c2 p e) (c.c2 p e)]
      exact prod_diff L r _ _ _ _

lemma smooth (ht : τ ∈ band) {w : Y → X → F} (hf : ContDiff ℝ ∞ f)
    (hw : ∀ z, T.Solves τ z (w z) f) (hx : x ∈ slab band) :
    ContDiffAt ℝ ∞ (Function.uncurry w) (y,x) := by
  have r (k : ℕ) (q) (hq : q ∈ slab band) :
      Sep .base y q k (fun z => T.run z (w z)) :=
    (of_joint (f := fun _ => f) (fun _ hp => .of_near (hf.comp contDiff_snd).contDiffAt hp)
      k).congr fun _ _ _ hp =>
        (hp.ev ((isOpen_slab isOpen_Ioo).eventually_mem hq)).mono
          fun h => ((hw _).eqn h).symm
  have a := joint (fun k => T.sep ht (w := w)
    (fun _ _ => .of_forall (hw _).blank) (r k) hx) (y,x) (.const _)
  exact contDiffAt_infty.mpr fun k => (a k).cd.exists.choose_spec

/-! ### A patch in the tile -/

abbrev patch (τ : ℝ) : Set X := {x | ‖x‖ < -τ / 2}

abbrev room (τ : ℝ) : Set X := {x | ‖x‖ < 0.2 ∧ x 0 ∈ Ioo τ (-τ)}

structure Frame (τ : ℝ) (y : Y) : Prop where
  low : -0.01 < τ
  neg : τ < 0
  loc {x : X} : ‖x‖ < 0.2 → x 0 ∈ Icc τ (-τ) →
    ∃ K, x ∈ K ∧ Depends (T.geo y) K {x | x 0 = τ} ∧ K ⊆ slab band ∧
      ∀ p ∈ K, T.q p = p ∧ p 0 ≤ x 0 ∧ dist p x ≤ 0.03

section
omit [FinitePropagation] [WaveSmoothAPI]

lemma frame (idq : ∀ p, ‖p‖ < 0.4 → T.q p = p) (y0 : Y) :
    ∀ᶠ τ in 𝓝[<] (0 : ℝ), ∀ᶠ y in 𝓝 y0, T.Frame τ y := by
  obtain ⟨H, cp, hn⟩ := exists_compact_mem_nhds y0
  obtain ⟨C, pos, spd⟩ := exists_uniform_speed
    ((cp.prod (isCompact_closedBall (0 : X) 0.4)).image (T.cg.comp T.cp).continuous)
    (by rintro _ ⟨_, -, rfl⟩; exact T.sl _)
  have h : ∀ᶠ τ in 𝓝[<] (0 : ℝ), C * (-τ-τ) < 0.03 :=
    ((continuous_const.mul (continuous_id.neg.sub continuous_id)).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h, Ioo_mem_nhdsLT (by norm_num : (-0.01 : ℝ) < 0)] with τ h ⟨l,n⟩
  filter_upwards [hn] with y hy
  refine ⟨l,n,fun {x} hx ht => ?_⟩
  let K : Set X := slab (Icc τ (x 0)) ∩ {p | dist p x ≤ C * (x 0 - p 0)}
  have d {p} (hp : p ∈ K) : dist p x ≤ 0.03 :=
    hp.2.trans ((mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hp.1.1) pos.le).trans h.le)
  have r {p} (hp : p ∈ K) : ‖p‖ < 0.4 :=
    lt_of_le_of_lt (norm_le_insert' p x)
      (by rw [← dist_eq_norm]; exact (add_lt_add_of_lt_of_le hx (d hp)).trans (by norm_num))
  have cl : IsClosed K :=
    (isClosed_Icc.preimage (continuous_apply _)).inter (isClosed_le
      (continuous_id.dist continuous_const)
      (continuous_const.mul (continuous_const.sub (continuous_apply _))))
  refine ⟨K, ⟨⟨ht.1, le_rfl⟩, by simp⟩,
    .forward ((isCompact_closedBall x _).of_isClosed_subset cl (fun _ hp => d hp)) ?_,
    fun p hp => ⟨((by norm_num : (-2 : ℝ) < -0.01).trans l).trans_le hp.1.1,
      (hp.1.2.trans ht.2).trans_lt (by linarith only [l])⟩,
    fun p hp => ⟨idq _ (r hp), hp.1.2, d hp⟩⟩
  intro p hp
  rcases hp.1.1.eq_or_lt with e | e
  · exact .inr e.symm
  refine .inl (fun v vt hv => ?_)
  have speed := (spd.filter_mono (nhds_le_nhdsSet
    (mem_image_of_mem _ (show (y,p) ∈ H ×ˢ Metric.closedBall 0 0.4 from
      ⟨hy, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (r hp).le)⟩))))
      |>.self_of_nhds v hv.le
  rw [abs_of_pos vt] at speed
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr e) vt)] with s ⟨s0, s1⟩
  refine ⟨show p 0 - s * v 0 ∈ Icc τ (x 0) from
    ⟨(lt_sub_comm.mp ((lt_div_iff₀ vt).mp s1)).le,
      (sub_le_self _ (mul_pos s0 vt).le).trans hp.1.2⟩,
    (dist_triangle _ p x).trans ?_⟩
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul_of_nonneg s0.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left speed s0.le) hp.2).trans_eq
    (show _ = C * (x 0 - (p 0 - s * v 0)) from by ring)

lemma patch_open : IsOpen (patch τ) :=
  isOpen_lt continuous_norm continuous_const

lemma room_open : IsOpen (room τ) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_Ioo.preimage (continuous_apply 0))

/-- Torus solution; using the same tile extension by composition
as for the coefficients. -/
def out (τ : ℝ) (y : Y) (f : X → F) : X → F :=
  Classical.epsilon fun u => T.Solves τ y u (f ∘ T.q)

end

omit [FinitePropagation] in
lemma out_spec (ht : τ ∈ band) (y : Y) (hf : ContDiff ℝ ∞ f) :
    T.Solves τ y (T.out τ y f) (f ∘ T.q) :=
  Classical.epsilon_spec (T.solves ht y (T.per.comp f) (hf.comp T.cq))

namespace Frame

variable {T} (h : T.Frame τ y)
include h

omit [FinitePropagation] [WaveSmoothAPI] [FiniteDimensional ℝ Y] in
section

lemma in_band : Icc τ (-τ) ⊆ band :=
  Icc_subset_Ioo ((by norm_num : (-2:ℝ) < -0.01).trans h.low) (by linarith only [h.low])

lemma ordered : τ ≤ -τ := by linarith only [h.neg]

lemma top (ht : x ∈ patch τ) : ‖x‖ < 0.01 ∧ x 0 ∈ Ioo (τ/2) (-τ/2) := by
  change ‖x‖ < -τ / 2 at ht
  obtain ⟨a,b⟩ := abs_lt.mp ((norm_le_pi_norm x 0).trans_lt ht)
  rw [neg_div, neg_neg] at a
  exact ⟨ht.trans (by linarith only [h.low]), a,b⟩

lemma band_start : τ ∈ band := h.in_band ⟨le_rfl, h.ordered⟩

end

lemma compare (hx : ‖x‖ < 0.2) (ht : x 0 ∈ Icc τ (-τ)) (hf : ContDiff ℝ ∞ f)
    (hv : Blank band τ v ∨ Test v (patch τ))
    (hr : ∀ p, p 0 ≤ x 0 → dist p x ≤ 0.03 → f p = T.run y v p) :
    T.out τ y f x = v x := by
  have s := T.out_spec h.band_start y hf
  obtain ⟨K, xk, d, k, H⟩ := h.loc hx ht
  refine T.dep d k s.blank ?_ ?_ ?_ xk
  · exact hv.elim (fun b => b.c2) (fun g _ _ => (g.1.of_le (by decide)).contDiffAt)
  · refine hv.elim (fun b => b.data) ?_
    intro g p e
    have ne : p ∉ tsupport v :=
      fun hp => (not_lt_of_ge (show p 0 ≤ τ/2 by rw [e]; linarith only [h.neg]))
        (h.top (g.3 hp)).2.1
    exact (congrArg Prod.fst (j2_congr (notMem_tsupport_iff_eventuallyEq.mp ne))).trans
      ((Blank.zero (J := band)).data p e)
  · intro p hp
    rw [s.eqn (k hp), Function.comp_apply, (H p hp).1]
    exact hr p (H p hp).2.1 (H p hp).2.2

lemma mute (hx : ‖x‖ < 0.2) (ht : x 0 ∈ Icc τ (-τ)) (hf : ContDiff ℝ ∞ f)
    (hr : ∀ p : X, p 0 ≤ x 0 → dist p x ≤ 0.03 → f p = 0) :
    T.out τ y f x = 0 :=
  h.compare hx ht hf (.inl .zero) (by rw [T.zero]; exact hr)

omit [FiniteDimensional ℝ Y] [FinitePropagation] [WaveSmoothAPI] in
lemma patch_room : patch τ ⊆ room τ := by
  have := h.neg
  intro p hp
  obtain ⟨a,b,c⟩ := h.top hp
  exact ⟨a.trans (by norm_num), (by linarith), (by linarith)⟩

/-- The torus solution can be replaced by a test function agreeing on the
region of interest through time zero, still solving through time zero (with
margin). Indeed on the room's early and spatial collars the solution must
vanish by cone uniqueness. -/
lemma compactify (hf : Test f (patch τ)) :
    ∃ w, Test w (room τ) ∧
      (∀ x : X, ‖x‖ < 0.2 → x 0 ∈ Icc τ 0 → w x = T.out τ y f x) ∧
      (∀ x ∈ room τ, x 0 < -τ / 2 → T.run y w x = f x) := by
  let K : Set X := Metric.closedBall 0 0.1 ∩ slab (Icc (τ/2) (-τ/2))
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage (continuous_apply _))
  have a : -τ/2 < -τ := by linarith only [h.neg]
  have sub : K ⊆ room τ := fun p hp =>
    ⟨(mem_closedBall_zero_iff.mp hp.1).trans_lt (by norm_num),
      lt_of_lt_of_le (by linarith only [h.neg]) hp.2.1, hp.2.2.trans_lt a⟩
  obtain ⟨c,ct,ce⟩ := exists_cutoff cp (fun _ hp => room_open.mem_nhds (sub hp))
  let u := T.out τ y f
  let w (x) := c x • u x
  have eq (x : X) (hx : ‖x‖ < 0.2) (ht : x 0 ∈ Icc τ (-τ/2)) : w x = u x := by
    by_cases hxk : x ∈ K
    · simp [w, (ce _ hxk).eq_of_nhds]
    have e : u x = 0 := by
      apply h.mute hx ⟨ht.1, ht.2.trans a.le⟩ hf.cd
      intro p pt pd
      by_contra ne
      obtain ⟨n,t,_⟩ := h.top (hf.support (subset_tsupport _ ne))
      exact hxk ⟨mem_closedBall_zero_iff.mpr
        ((norm_le_insert' x p).trans (by
          rw [← dist_eq_norm, dist_comm]
          exact (add_le_add n.le pd).trans (by norm_num))), t.le.trans pt, ht.2⟩
    simp only [w, e, smul_zero]
  have s := T.out_spec h.band_start y hf.cd
  refine ⟨w, ct.smul_right (fun _ hp => (room_open.eventually_mem hp).mono
    fun _ g => s.blank.cd _ (h.in_band (Ioo_subset_Icc_self g.2))),
    fun _ hx ht => eq _ hx ⟨ht.1, ht.2.trans (by linarith only [h.neg])⟩,
    fun x hx ht => ?_⟩
  have e : w =ᶠ[𝓝 x] u := by
    filter_upwards [room_open.eventually_mem hx,
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)] with p hp pt
    exact eq p hp.1 ⟨hp.2.1.le, le_of_lt pt⟩
  obtain ⟨_, k, -, kb, d⟩ := h.loc hx.1 (Ioo_subset_Icc_self hx.2)
  unfold run lapp
  rw [j2_congr e]
  exact (s.eqn (kb k)).trans (congrArg f (d x k).1)

end Frame

/-! ### The local adjoint -/

variable (τ : ℝ) (P : Y → ℝ → V 4) (A : Y → ℝ → I → ℝ)

/-- Testing on the incoming arc. -/
def src (y : Y) (u : X → F) : ℝ :=
  ∫ t in Icc τ 0, u (P y t) ⬝ᵥ A y t

def act (y : Y) (f : X → F) : ℝ :=
  src τ P A y (T.out τ y f)

/-- Tester on `patch τ`. -/
def adj (y : Y) : Sq (X → F) :=
  reg (dotRealize (T.act τ P A y) (patch τ))

structure Source (y : Y) : Prop extends T.Frame τ y where
  path : ∀ t ∈ Icc τ 0, Sm (Function.uncurry P) (y,t)
  amp : ∀ t ∈ Icc τ 0, Sm (Function.uncurry A) (y,t)
  small : ∀ t ∈ Icc τ 0, ‖P y t‖ < 0.2
  time : ∀ t ∈ Icc τ 0, P y t 0 = t

namespace Source
open SmoothBranching.Ultra.Extensions

variable {T τ P A} (s : T.Source τ P A y) {t : ℝ}

include s
omit [WaveSmoothAPI] [FinitePropagation] [FiniteDimensional ℝ Y] in
section

lemma clock (ht : t ∈ Icc τ 0) : P y t 0 ∈ Icc τ 0 :=
  (s.time _ ht).symm ▸ ht

lemma in_time (ht : t ∈ Icc τ 0) : P y t 0 ∈ Icc τ (-τ) :=
  ⟨(s.clock ht).1, (s.clock ht).2.trans (neg_nonneg.mpr s.neg.le)⟩

lemma in_slab (ht : t ∈ Icc τ 0) : P y t ∈ slab band :=
  s.in_band (s.in_time ht)

end

lemma cd (hf : ContDiff ℝ ∞ f) (ht : t ∈ Icc τ 0) :
    ContDiffAt ℝ ∞ (fun p : Y × ℝ =>
      T.out τ p.1 f (P p.1 p.2) ⬝ᵥ A p.1 p.2) (y,t) :=
  ((T.smooth (w := fun z => T.out τ z f) (y := y) s.band_start (hf.comp T.cq)
    (fun z => T.out_spec s.band_start z hf) (s.in_slab ht)).comp
      (f := fun p : Y × ℝ => (p.1, Function.uncurry P p)) (y,t)
      (contDiffAt_fst.prodMk (s.path _ ht).cd)).dotProduct (s.amp _ ht).cd

lemma int (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (fun t => T.out τ y f (P y t) ⬝ᵥ A y t) (Icc τ 0) volume :=
  ContinuousOn.integrableOn_compact isCompact_Icc fun _ ht =>
    ((s.cd hf ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma act_eq (hf : ContDiff ℝ ∞ f) (b : Blank band τ u)
    (e : EqOn (T.run y u) (f ∘ T.q) (slab band)) : T.act τ P A y f = src τ P A y u := by
  have g := T.out_spec s.band_start y hf
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  rw [T.uniq ordConnected_Ioo s.band_start Subset.rfl g.blank b
    (g.eqn.trans e.symm) (s.in_slab ht)]

lemma bound {a : Hy (X → F)} (ha : BTest a univ) : ‖T.act τ P A y a‖ ≲ 1 := by
  obtain ⟨_, -, -, test⟩ := ha.support
  let w : Hy (X → F) := T.out τ y a
  have e : Ev (T.Solves τ y w (a ∘ T.q)) :=
    test.mono fun g => T.out_spec s.band_start y g.cd
  have jp (p : Hy X) : AllJetAt .base 1 a p := fun k =>
    ⟨test.mono (fun g => g.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      Budget.bound_base.mpr (ha.bound _ k)⟩
  have j (q) (hq : q ∈ slab band) : Jets .base q w := by
    refine T.bounds s.band_start (.const y) (e.mono Solves.blank) (fun x hx p hp => ?_) hq
    refine (AllJetAt.comp_left (.of_near T.cq.contDiffAt hp) (jp _)).congr ?_
    filter_upwards [e, hp.ev ((isOpen_slab isOpen_Ioo).eventually_mem hx)] with _ h g
    exact h.eqn.eventuallyEq_of_mem ((isOpen_slab isOpen_Ioo).mem_nhds g)
  refine Budget.bound_base.mp (bound_integral_set (μ := volume)
    (s := Icc τ 0) (g := fun t => w (P y t) ⬝ᵥ A y t)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne (.of_forall rfl) (fun t ht => ?_))
  obtain ⟨r, hr, hn⟩ := isCompact_Icc.exists_near ht
  have n := (Near.const y).prodMk hn
  simpa only [mul_one] using! ((AllJetAt.of_near (s.path r hr).cd n).comp_left
    (j _ (s.in_slab hr) _ (n.map (s.path r hr).cd.continuousAt)) |>.bilinear
    dotDual.toContinuousLinearMap (.of_near (s.amp r hr).cd n)).val

lemma continuous : ContinuousTest (T.act τ P A y) (patch τ) := by
  refine .of_halo patch_open ?_ ?_ (fun _ _ _ g => s.bound (g.btest univ_mem))
  · intro a b ha hb
    have p := T.out_spec s.band_start y ha.cd
    have q := T.out_spec s.band_start y hb.cd
    rw [s.act_eq (ha.add hb).cd (p.blank.add q.blank s.band_start)]
    · unfold act src
      simp only [Pi.add_apply, add_dotProduct]
      exact integral_add (s.int ha.cd) (s.int hb.cd)
    · intro x hx
      exact (Laser.wc_add _ (p.blank.c2 _ hx) (q.blank.c2 _ hx)).trans
        (congrArg₂ (·+·) (p.eqn hx) (q.eqn hx))
  · intro a ha r
    have p := T.out_spec s.band_start y ha.cd
    rw [s.act_eq (ha.const_smul r).cd (p.blank.smul r)]
    · unfold act src
      simp only [Pi.smul_apply, smul_dotProduct]
      exact integral_smul _ _
    · rw [T.smul]
      exact fun x hx => congrArg (r • ·) (p.eqn hx)

lemma weak (hx : x ∈ patch τ) : Distr.Weak (T.adj τ P A y) x :=
  let h := (s.continuous.dotRealizes patch_open).1 x hx
  h.reg_same.weak h

lemma rf (hx : x ∈ patch τ) {ξ} (h : Clean (T.adj τ P A y) x ξ) :
    RF (T.adj τ P A y) x ξ :=
  (((s.continuous.dotRealizes patch_open).1 x hx).reg_same.symm.clean h).reg_rf

lemma test (hf : Test f (patch τ)) :
    dotPair (T.adj τ P A y) f = T.act τ P A y f :=
  let h := s.continuous.dotRealizes patch_open
  (dotPair_congr (fun p hp => (h.1 p hp).reg_same) h.1 hf).trans (h.2 _ hf)

lemma future (hx : x ∈ patch τ) (ht : 0 < x 0) :
    T.adj τ P A y =ᵈ[x] 0 := by
  refine .of_dotPair_eq_zero (inter_mem (patch_open.mem_nhds hx)
    ((continuous_apply 0).continuousAt.preimage_mem_nhds (lt_mem_nhds ht))) (s.weak hx) ?_
  intro a ha
  rw [s.test (ha.mono inter_subset_left)]
  unfold act src
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t h
  rw [s.mute (s.small t h) (s.in_time h) ha.cd (fun _ hp _ => by
    by_contra ne
    exact not_lt_of_ge (hp.trans (s.clock h).2) (ha.support (subset_tsupport _ ne)).2),
    zero_dotProduct]

lemma equation (hf : Test f (patch τ)) :
    dotPair (T.adj τ P A y) (T.run y f) = src τ P A y f := by
  have g : Test (T.run y f) (patch τ) :=
    hf.lapp fun _ _ => .of_forall (fun _ => (T.cl.comp (T.cp_at y)).contDiffAt)
  rw [s.test g]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  rw [s.compare (s.small t ht) (s.in_time ht) g.cd (.inr hf) (fun _ _ _ => rfl)]

omit s in
lemma param (hs : ∀ᶠ z in 𝓝 y, T.Source τ P A z) (hx : x ∈ patch τ) :
    Param (fun z => T.adj τ P A z) y x := by
  refine .of_sm (patch_open.mem_nhds hx) (hs.mono fun _ h _ => h.weak)
    (hs.eventually_nhds.mono fun z hz a ha => ?_)
  have h := hz.self_of_nhds
  have c : ContDiffAt ℝ ∞ (fun z => T.act τ P A z _) z :=
    contDiffAt_setIntegral_compact isCompact_Icc
      (fun _ ht => h.cd ha.undual.cd ht) (by decide)
  refine c.congr_of_eventuallyEq (hz.mono fun q g => ?_)
  dsimp only
  rw [← g.test ha.undual, dotPair_undual]

/-- Identification with a locally given tester. -/
lemma identify (hx : x ∈ patch τ) {d : Sq (X → F)}
    (hd : ∀ x ∈ room τ, Distr.Weak d x)
    (hf : ∀ x ∈ room τ, 0 < x 0 → d =ᵈ[x] 0)
    (he : ∀ w, Test w (room τ) → dotPair d (T.run y w) = src τ P A y w) :
    T.adj τ P A y =ᵈ[x] d := by
  refine .of_dotPair (patch_open.mem_nhds hx) (s.weak hx) (hd _ (s.patch_room hx)) ?_
  intro a ha
  obtain ⟨w, hw, ew, rwP⟩ := s.compactify ha
  have g : Test (T.run y w) (room τ) :=
    hw.lapp fun _ _ => .of_forall (fun _ => (T.cl.comp (T.cp_at y)).contDiffAt)
  have r := ha.mono s.patch_room
  have c : ContinuousTest (dotPair d) (room τ) :=
    (continuousTest_pair hd).preclm room_open dotDual.toContinuousLinearMap
  have e : dotPair d (T.run y w) = dotPair d a := by
    rw [← sub_eq_zero, ← c.sub g r]
    refine dotPair_eq_zero ?_ (g.sub r).tsupp
    intro p hp
    have b := (g.sub r).support hp
    apply hf p b
    by_contra! n
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hp
    filter_upwards [room_open.eventually_mem b,
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds
        (n.trans_lt (half_pos (neg_pos.mpr s.neg))))] with q hq tq
    exact sub_eq_zero.mpr (rwP q hq tq)
  rw [← e, he w hw, s.test ha]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => by
    rw [ew _ (s.small t ht) (s.clock ht)]

end Source
end Torus

/-! ### Local zoom -/

lemma smChord {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {f : E → D} {x : E} (h : Sm f x) :
    Sm (chord f) (x,x) ∧
      ∀ᶠ p in 𝓝 (x,x), chord f p (p.1-p.2) = f p.1 - f p.2 := by
  obtain ⟨r,hr,b⟩ := Metric.eventually_nhds_iff.mp h
  have hp := Metric.ball_mem_nhds x hr
  have g : ∀ᶠ p in 𝓝 (x,x), ∀ z ∈ segment ℝ p.1 p.2, ContDiffAt ℝ ∞ f z :=
    (eventually_mem_set.mpr (prod_mem_nhds hp hp)).mono fun p m _ hz =>
      b ((convex_ball x r).segment_subset m.1 m.2 hz)
  exact ⟨g.mono fun _ m => contDiffAt_chord (by simpa using m) (by decide),
    g.mono fun _ m => chord_apply_sub fun z hz => (m z hz).of_le (by decide)⟩

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

abbrev Zoom := ℝ × Sky

/-- Coordinates for a receiver zoom. -/
def focal (y : Zoom) (x : X) := y.2.1 + y.1 • x

def reverse (y : Zoom) (x : X) := y.1⁻¹ • (x - y.2.1)

lemma frev {y : Zoom} (ne : y.1 ≠ 0) (x) : focal y (reverse y x) = x := by
  rw [focal, reverse, smul_inv_smul₀ ne, add_sub_cancel]

lemma revf {y : Zoom} (ne : y.1 ≠ 0) (x) : reverse y (focal y x) = x := by
  rw [focal, reverse, add_sub_cancel_left, inv_smul_smul₀ ne]

def clock (y : Zoom) (t : ℝ) := y.2.t + y.1 * t

/-- Scaled incoming line (straight at scale zero). -/
def arc (b : Scope e n) (y : Zoom) (t : ℝ) :=
  if y.1 = 0 then t • (y.2.rayGen b.g).1
  else reverse y (b.path y.2 (y.1 * t))

lemma arc_time (y : Zoom) (t : ℝ) : arc b y t 0 = t := by
  unfold arc
  split
  · rw [Sky.fst_rayGen, Pi.smul_apply, tang_time, smul_eq_mul, mul_one]
  · rename_i h
    change y.1⁻¹ * ((y.2.advance b.g _).t - y.2.t) = t
    rw [Sky.t_advance, add_sub_cancel_left, inv_mul_cancel_left₀ h]

def tone (b : Scope e n) (y : Zoom) (t : ℝ) := b.receiveCoef y.2 (clock y t)

lemma path_zero (z : Sky) : b.path z 0 = z.1 :=
  congrArg Prod.fst Sky.advance_zero

variable {y : Zoom} {z : Sky}

namespace Terrain

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma path_base (hz : z ∈ b.O) :
    Sm (Function.uncurry b.path) (z,0) ∧
    fderiv ℝ (Function.uncurry b.path) (z,0) (0,1) = (z.rayGen b.g).1 := by
  obtain ⟨_, g⟩ := p.trip hz
  have t := left_mem_Icc.mpr g.pos.le
  have s := p.pathSm g 0 t
  refine ⟨s, ?_⟩
  have d : HasDerivAt (fun r => (z, r)) (0,1) (0:ℝ) :=
    (hasDerivAt_const ..).prodMk (hasDerivAt_id _)
  have a := g.deriv t
  rw [Sky.advance_zero] at a
  exact (s.diff.hasFDerivAt.comp_hasDerivAt 0 d).deriv.symm.trans a

lemma arc_sm (hz : z ∈ b.O) (t : ℝ) : Sm (Function.uncurry (arc b)) ((0,z),t) := by
  let f := Function.uncurry b.path
  obtain ⟨c,m⟩ := smChord (p.path_base hz).1
  let A (q : Zoom × ℝ) := ((q.1.2,q.1.1*q.2),(q.1.2,(0:ℝ)))
  have ca : Sm A ((0,z),t) := .of_forall fun _ =>
    (contDiffAt_fst.snd.prodMk (contDiffAt_fst.fst.mul contDiffAt_snd)).prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_const)
  rw [← show A ((0,z),t) = ((z,0),(z,0)) from by simp [A]] at c m
  have d : Sm (fun q : Zoom × ℝ => ((0 : Sky),q.2)) ((0,z),t) :=
    .of_forall fun _ => contDiffAt_const.prodMk contDiffAt_snd
  have ev : ∀ᶠ q : Zoom × ℝ in 𝓝 ((0,z),t), q.1.2 ∈ b.O :=
    continuous_fst.snd.continuousAt.eventually (p.zone.isOpen.eventually_mem hz)
  refine ((c.comp ca).clm_apply d).congr ?_
  filter_upwards [ca.cd.continuousAt.eventually m, ev] with q h g
  change arc b _ _ = chord f (A q) _
  unfold arc
  split
  · rename_i e
    rw [show A q = ((q.1.2,0),(q.1.2,0)) from by simp [A,e], chord_diag,
      ← (p.path_base g).2, ← map_smul]
    exact congrArg _ (Prod.ext (smul_zero _) (mul_one _))
  · rename_i ne
    rw [show (A q).1 - (A q).2 = q.1.1 • ((0 : Sky),q.2) from
      Prod.ext (by simp [A]) (sub_zero _), map_smul] at h
    change _ = b.path _ _ - b.path _ 0 at h
    rw [path_zero] at h
    rw [reverse, ← h, inv_smul_smul₀ ne]

lemma tone_sm (hz : z ∈ b.O) (t : ℝ) : Sm (Function.uncurry (tone b)) ((0,z),t) := by
  let f (q : Zoom × ℝ) := (q.1.2, clock q.1 q.2)
  have c : Sm f ((0,z),t) := .of_forall fun _ =>
    contDiffAt_fst.snd.prodMk (((contDiff_apply ℝ ℝ 0).contDiffAt.comp _
      contDiffAt_fst.snd.fst).add (contDiffAt_fst.fst.mul contDiffAt_snd))
  have g := p.recvSm (p.incoming (p.geom.O_recv hz) le_rfl)
  rw [← show f ((0,z),t) = (z,z.t) from by simp [f,clock]] at g
  exact g.comp c

end Terrain

/-- Scaling of coefficients. -/
def shrink (d : ℝ) (l : LC I ℝ) : LC I ℝ :=
  (l.1, d • l.2.1, (d*d) • l.2.2)

/-- A torus and time cutoff used for zoom, valid near a receiver
through scale zero (`Terrain.study`). -/
structure Study where
  T : Torus Zoom SymIx
  τ : ℝ

namespace Study

def patch (s : Study) := Torus.patch s.τ

def W (s : Study) (b : Scope e n) (y : Zoom) : Sq (X → G) :=
  s.T.adj s.τ (arc b) (tone b) y

structure Fits (s : Study) (b : Scope e n) (y : Zoom) : Prop
    extends s.T.Source s.τ (arc b) (tone b) y where
  base : y.2 ∈ b.O
  fits : MapsTo (focal y) (Torus.room s.τ) (b.warm \ b.τ.setup.locus)
  code : ∀ x ∈ Torus.room s.τ, s.T.code y x = shrink y.1 (b.lc (focal y x))

end Study

lemma focal_cd : ContDiff ℝ ∞ (Function.uncurry focal) :=
  contDiff_fst.snd.fst.add (contDiff_fst.fst.smul contDiff_snd)

lemma Terrain.study [Tracks] [Cal.SiteCore] (p : Terrain b) (hz : z ∈ b.O) :
    ∃ s : Study, ∀ᶠ y in 𝓝 (0,z), s.Fits b y := by
  obtain ⟨q, qp, qc, -, qi⟩ := exists_contDiff_periodic_local_id_ball4 (0 : X)
    (r := 0.4) (R := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, -, rc, rm, ri⟩ := exists_contDiff_periodic_local_id4 (p.patchWarm hz)
  let w := r ∘ Function.uncurry focal
  have cw := rc.comp focal_cd
  let g := b.g ∘ w
  let l := b.lc ∘ w
  have cg (q) : ContDiffAt ℝ ∞ g q :=
    (rm _).1.2.2.1.cd.comp q cw.contDiffAt
  have cl : ContDiff ℝ ∞ l := contDiff_iff_contDiffAt.mpr fun q =>
    (p.testing.lc_sm (rm _).1).cd.comp q cw.contDiffAt
  have sl (q) : Sliced (g q) := p.sliced (rm _).1
  let T : Torus Zoom SymIx := {
    g q := (-(g q)⁻¹ 0 0) • g q
    l q := shrink q.1.1 (l q)
    cg := contDiff_iff_contDiffAt.mpr fun q =>
      (((cg q).matrix_inv (sl q).det_ne).matrix_elem 0 0).neg.smul (cg q)
    cl := cl.fst.prodMk ((contDiff_fst.fst.smul cl.snd.fst).prodMk
      ((contDiff_fst.fst.mul contDiff_fst.fst).smul cl.snd.snd))
    sl q := (sl q).smul (neg_pos.mpr (sl q).inv_neg)
    inv q := (mat_inv_real_smul ..).trans (p.principal (rm _).1).symm
    q := q
    per := qp
    cq := qc
  }
  have eq (x) (hx : ‖x‖ < 0.4) : T.q x = x :=
    qi (mem_closedBall_zero_iff.mpr hx.le)
  have m : ∀ᶠ y in 𝓝 (0,z), ∀ x ∈ Metric.closedBall 0 (0.2 : ℝ),
      r (focal y x) = focal y x := by
    refine (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun x _ => ?_
    have h : Tendsto (Function.uncurry focal) (𝓝 ((0,z),x)) (𝓝 z.1) := by
      simpa [Function.uncurry, focal] using focal_cd.continuous.tendsto ((0,z),x)
    exact h.eventually ri
  have a := p.arc_sm hz 0
  have small := a.cd.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖arc b (0,z) 0‖ < 0.2 by norm_num [arc]))
  obtain ⟨u,hu,v,hv,both⟩ := mem_nhds_prod_iff.mp
    (small.and ((a.eventually_nhds).and (p.tone_sm hz 0).eventually_nhds))
  have H : ∀ᶠ τ in 𝓝[<] (0:ℝ), Icc τ 0 ⊆ v := by
    obtain ⟨l,r,⟨a,d⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
    filter_upwards [Ioo_mem_nhdsLT a] with τ ht
    exact (Icc_subset_Ioo ht.1 d).trans h
  obtain ⟨τ,fr,tv⟩ := ((T.frame eq (0,z)).and H).exists
  refine ⟨⟨T,τ⟩, ?_⟩
  filter_upwards [fr, hu, m, continuous_snd.continuousAt
    (p.zone.isOpen.mem_nhds hz)] with y f uy i base
  refine ⟨⟨f, fun _ ht => (both ⟨uy,tv ht⟩).2.1, fun _ ht => (both ⟨uy,tv ht⟩).2.2,
    fun t ht => (@both (y,t) ⟨uy,tv ht⟩).1, fun _ _ => arc_time ..⟩,
    base, fun x hx => ?_, fun x hx => ?_⟩
  · exact (i x (mem_closedBall_zero_iff.mpr hx.1.le)) ▸ rm _
  · change shrink y.1 (b.lc (r (focal y (T.q x)))) = _
    rw [eq x (hx.1.trans (by norm_num)), i x (mem_closedBall_zero_iff.mpr hx.1.le)]

/-! ### Affine change of scale -/

lemma focal_fixed_cd (y : Zoom) : ContDiff ℝ ∞ (focal y) :=
  focal_cd.comp (contDiff_const.prodMk contDiff_id)

lemma rev_cd (y : Zoom) : ContDiff ℝ ∞ (reverse y) :=
  contDiff_const.fun_smul (contDiff_id.sub contDiff_const)

lemma focal_deriv (y : Zoom) (x : X) :
    HasFDerivAt (focal y) (y.1 • ContinuousLinearMap.id ℝ _) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul y.1).const_add _

lemma focal_transverse {u : Sq (X → G)} {x} (ne : y.1 ≠ 0)
    (h : Distr.Weak u (focal y x)) :
    Transverse u (focal y) x := by
  refine ⟨.of_forall (fun _ => (focal_fixed_cd y).contDiffAt), h, fun η n e => ?_⟩
  refine (n (ContinuousLinearMap.ext fun v => ?_)).elim
  rw [(focal_deriv y x).fderiv] at e
  have g : η (y.1 • y.1⁻¹ • v) = 0 := DFunLike.congr_fun e (y.1⁻¹ • v)
  rwa [smul_inv_smul₀ ne] at g

def lensPull (y : Zoom) (u : Sq (X → G)) : Sq (X → G) :=
  y.1 • (u ∘ focal y)

lemma pullWeak {u : Sq (X → G)} {x} (ne : y.1 ≠ 0)
    (h : Distr.Weak u (focal y x)) :
    Distr.Weak (lensPull y u) x :=
  weak_mul (focal_transverse ne h).pull_weak (.const _)

lemma pull_zero {u : Sq (X → G)} {x} (ne : y.1 ≠ 0)
    (h : u =ᵈ[focal y x] 0) :
    lensPull y u =ᵈ[x] 0 := by
  have s : (u ∘ focal y) =ᵈ[x] 0 :=
    (focal_transverse ne h.weak_zero).pull_same (focal_transverse ne .zero) h
  simpa only [Pi.zero_apply, smul_zero] using! same_mul s (.const y.1)

lemma focal_test {K S : Set X} (ne : y.1 ≠ 0) (m : MapsTo (focal y) K S)
    {f : X → G} (hf : Test f K) : Test (f ∘ reverse y) S := by
  refine (Test.of_compact (a := f ∘ reverse y)
    (hf.compact.image (focal_fixed_cd y).continuous) (fun x hx =>
      ⟨_, subset_tsupport _ hx, frev ne x⟩)
    (fun _ _ => (hf.cd.comp (rev_cd y)).contDiffAt)).mono
    ((m.mono_left hf.support).image_subset)

lemma focal_cv (dy : 0 < y.1) (f : X → ℝ) :
    y.1 ^ 4 * ∫ x, f (focal y x) = ∫ x, f x := by
  have e := Measure.integral_comp_smul_of_nonneg volume (fun x => f (y.2.1 + x)) y.1
    (hR := dy.le)
  rw [integral_add_left_eq_self,
    show Module.finrank ℝ X = 4 by simp] at e
  unfold focal
  rw [e, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ dy.ne')]

lemma focal_pair (dy : 0 < y.1) {u : Sq (X → G)} (h : ∀ x, Distr.Weak u x)
    {f g : X → G} (hf : Test f univ) (hg : Test g univ)
    {c : ℝ} (eq : ∀ x, f x = c • g (focal y x)) :
    y.1 ^ 3 * dotPair (lensPull y u) f = c * dotPair u g := by
  refine tendsto_nhds_unique
    (Tendsto.const_mul _ (conv_dotPair (fun _ _ => pullWeak dy.ne' (h _)) hf))
    ((Tendsto.const_mul _ (conv_dotPair (fun x _ => h x) hg)).congr (fun _ => ?_))
  change c * (∫ x, g x ⬝ᵥ u x) = y.1 ^ 3 * (∫ x, f x ⬝ᵥ y.1 • u (focal y x))
  rw [← focal_cv dy]
  simp only [eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, integral_const_mul]
  ring

lemma focal_pd {f : X → G} (hf : ContDiff ℝ ∞ f) (i) :
    pd i (f ∘ focal y) = y.1 • (pd i f ∘ focal y) := by
  funext x
  have d := focal_deriv y x
  rw [pd_comp (hf.differentiable (by decide) _) d.differentiableAt, pd, d.fderiv,
    smul_apply, map_smul]
  rfl

lemma focal_resid {f : X → G} (hf : ContDiff ℝ ∞ f) (x : X) (l : LC SymIx ℝ) :
    (shrink y.1 l).resid (j2 (f ∘ focal y) x) =
      (y.1 ^ 2) • l.resid (j2 f (focal y x)) := by
  have h : hess (f ∘ focal y) x = (y.1 * y.1) • hess f (focal y x) := by
    funext i j
    change pd i (pd j (f ∘ focal y)) x = (y.1 * y.1) • pd i (pd j f) (focal y x)
    rw [focal_pd hf, pd_const_smul,
      focal_pd (hf.pd j (by simp)), Pi.smul_apply, smul_smul]
    rfl
  simp only [LC.resid, LC.lower, j2, h, ← boxJetL_apply, map_smul, shrink, LC.a, LC.b,
    LC.c, j1, sq, smul_neg, smul_add, Pi.smul_apply, Matrix.smul_mulVec,
    Function.comp_apply, Finset.smul_sum, grad, focal_pd hf, Matrix.mulVec_smul, smul_smul]

namespace Study.Fits

variable {s : Study} (h : s.Fits b y)
include h

lemma run_eq (ne : y.1 ≠ 0) {w : X → G} (hw : Test w (Torus.room s.τ)) (x : X) :
    s.T.run y w x = y.1 ^ 2 • lapp b.lc (w ∘ reverse y) (focal y x) := by
  let l x := shrink y.1 (b.lc (focal y x))
  have e : s.T.run y w x = lapp l w x := by
    by_cases hx : x ∈ Torus.room s.τ
    · rw [Torus.run, lapp, h.code x hx]
      rfl
    · have z (m) : lapp m w x = 0 := not_ne_iff.mp (fun a => hx (hw.support (support_lapp a)))
      exact (z _).trans (z _).symm
  rw [e, lapp, lapp, ← focal_resid (hw.cd.comp (rev_cd y)),
    show (w ∘ reverse y) ∘ focal y = w from funext fun a => congrArg w (revf ne a)]

lemma incoming (d : 0 < y.1) {w : X → G} (hw : Test w (Torus.room s.τ)) :
    b.incoming y.2 (w ∘ reverse y) = y.1 * Torus.src s.τ (arc b) (tone b) y w := by
  let f (t : ℝ) := w (reverse y (y.2.atTime b.g t).1) ⬝ᵥ b.receiveCoef y.2 t
  have e : (fun t => w (arc b y t) ⬝ᵥ tone b y t) = (fun t => f (y.2.t + y.1 * t)) := by
    funext t
    rw [arc, ite_eq_right d.ne']
    rfl
  have l : y.2.t + y.1 * s.τ ≤ y.2.t :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos d.le h.neg.le)
  rw [Torus.src, e, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h.neg.le, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero,
    intervalIntegral.integral_of_le l]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Ioc_subset_Iic_self (fun t ht => ?_)
  have z : w (reverse y (y.2.atTime b.g t).1) = 0 := by
    by_contra ne
    have a := (hw.support (subset_tsupport _ ne)).2.1
    change _ < y.1⁻¹ * ((y.2.atTime b.g t).t - y.2.t) at a
    rw [Sky.t_atTime, lt_inv_mul_iff₀ d, lt_sub_iff_add_lt'] at a
    exact ht.2 ⟨a,ht.1⟩
  rw [Function.comp_apply, z, zero_dotProduct]

/-- Matching to the actual rescaled tester. -/
lemma zsame [WaveSmoothAPI] [FinitePropagation] [Tracks] [Cal.SiteCore]
    (p : Terrain b) (d : 0 < y.1) {x} (hx : x ∈ s.patch) :
    s.W b y =ᵈ[x] lensPull y (b.testerR y.2) := by
  have hz := p.geom.O_recv h.base
  have ht := p.testing.R hz
  refine h.identify hx (fun _ _ => pullWeak d.ne' (ht.weak _))
    (fun _ _ t => pull_zero d.ne'
      (p.testing.R_future hz (lt_add_of_pos_right _ (mul_pos d t)))) ?_
  intro w hw
  have hu := focal_test d.ne' h.fits hw
  have tf : Test (s.T.run y w) (Torus.room s.τ) :=
    hw.lapp fun _ _ => .of_forall fun _ => (s.T.cl.comp (s.T.cp_at y)).contDiffAt
  have tg := hu.lapp fun _ h => p.testing.lc_sm h.1
  apply mul_left_cancel₀ (pow_ne_zero 3 d.ne')
  rw [focal_pair d ht.weak (tf.mono (subset_univ _)) (tg.mono (subset_univ _))
    (h.run_eq d.ne' hw), p.testing.R_pulse hz hu, h.incoming d hw, ← mul_assoc, ← pow_succ]

end Study.Fits

lemma dil_Icc {t d m : ℝ} (hd : 0 < d) (ht : t ∈ Icc 0 m) : d*t ∈ Icc 0 (d*m) :=
  ⟨mul_nonneg hd.le ht.1, mul_le_mul_of_nonneg_left ht.2 hd.le⟩

lemma dil_shoots {d m : ℝ} {u : Sq (X → G)} {r : ℝ → X}
    (hd : 0 < d) (h : Shoots (Icc 0 (d*m)) u r) :
    Shoots (Icc 0 m) u (fun t => r (d*t)) where
  compact := isCompact_Icc
  sm _ ht := (h.sm _ (dil_Icc hd ht)).comp (f := (d * ·))
    (.of_forall fun _ => contDiffAt_const.mul contDiffAt_id)
  weak _ ht := h.weak _ (dil_Icc hd ht)
  rf t ht _ ne co := by
    apply h.rf _ (dil_Icc hd ht) _ ne
    rcases co with g|g
    · have a : HasDerivAt (d * ·) d t :=
        by simpa using (hasDerivAt_id' t).const_mul d
      have b := ((h.sm _ (dil_Icc hd ht)).diff.hasDerivAt.scomp t a).deriv
      rw [Function.comp_def] at b
      rw [b, map_smul, smul_eq_mul] at g
      exact .inl ((mul_eq_zero.mp g).resolve_left hd.ne')
    · right
      have le := ht.1.trans ht.2
      rw [frontier_Icc le] at g
      rw [frontier_Icc (mul_nonneg hd.le le)]
      simp only [mem_insert_iff, mem_singleton_iff] at g ⊢
      rcases g with rfl|rfl <;> simp

/-- Line formula for positive zoom scale. Useful with extra weights. -/
lemma Study.Fits.rescale [WaveSmoothAPI] [FinitePropagation] [Tracks] [Cal.SiteCore]
    {s : Study} (h : s.Fits b y) (p : Terrain b) {m t : ℝ} {r : ℝ → X} {w : ℝ → G →L[ℝ] ℝ}
    (hf : Free b.shell b.O z y.2) (hg : Trip b z t)
    (d : 0 < y.1) (hp : 0 ≤ m) (hd : y.1 * m ≤ t) (late : y.2.t < z.t + y.1 * m)
    (hr : ∀ a, focal y (r a) = b.path z (y.1 * a))
    (hm : MapsTo r (Icc 0 m) s.patch)
    (hs : Shoots (Icc 0 m) (s.W b y) r)
    (hw : ∀ a ∈ Icc 0 t, Sm w a) :
    Distr.line (Icc 0 t) (b.testerR y.2) (b.path z) w =
      Distr.line (Icc 0 m) (s.W b y) r (fun a => w (y.1 * a)) := by
  have md : y.1 * m ∈ Icc 0 t := ⟨mul_nonneg d.le hp,hd⟩
  have hz := p.geom.O_recv hf.dst
  have zero : ∀ a ∈ Icc (y.1 * m) t, b.testerR y.2 =ᵈ[b.path z a] 0 :=
    fun _ ha => p.testing.R_future hz
      ((late.trans_le (add_le_add_right ha.1 _)).trans_eq Sky.t_advance.symm)
  have clear := clear_same_zero (zero _ (left_mem_Icc.mpr hd)) (p.testing.R hz).rf_of_clean
  have sh := p.shoots hf hg
  have pull : Shoots (Icc 0 m) (lensPull y (b.testerR y.2)) r := by
    refine shoots_mul (pull_shoots ?_ (focal_fixed_cd y) hs.sm)
      (fun _ _ => .const _)
    rw [show focal y ∘ r = _ from funext hr]
    exact dil_shoots d (split_shoots sh md clear).1
  have c : ∀ a ∈ Icc 0 m, Sm (fun u => w (y.1*u)) a :=
    fun _ ha => (hw _ (Icc_subset_Icc_right hd (dil_Icc d ha))).comp (f := (y.1 * ·))
      (.of_forall fun _ => contDiffAt_const.mul contDiffAt_id)
  rw [cut_line sh hw md clear zero, hs.line_same pull c (fun _ ha => h.zsame p d (hm ha))]
  refine congrArg (@sqlim ℝ _ _) (funext fun i => ?_)
  let f (a : ℝ) := w a (b.testerR y.2 (b.path z a))
  simp only [lensPull, Pi.smul_apply, Function.comp_apply, hr, map_smul]
  change (∫ a in Icc 0 _, f a) = ∫ a in Icc 0 _, y.1 • f (y.1*a)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    integral_smul, ← intervalIntegral.integral_of_le hp,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero, intervalIntegral.integral_of_le md.1]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
