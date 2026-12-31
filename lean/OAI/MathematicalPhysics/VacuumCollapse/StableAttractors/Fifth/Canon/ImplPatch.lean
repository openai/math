module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.PatchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilReckon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Passing base and variation through the reduction

Shared implementation of `Canon.Patch` (short public API) and
`Canon.Impl.Operator` (heading into the comparison after superposition).

1. Preliminary jet operations. On the print patch, `reprice` promotes
   smallness of fields to all jets by interpolation. Use `Nil.LiftAPI`
   to price sheets. Separately `Sound` handles metric denominators.
2. Commutation with taking first variations along plots (`Base.Arc.fields`):
   see `Nil.ArcAPI` for `velocity`.
3. The change of chart. With the scale (`s`) also linked to jets:
   `Repositions` describes a change when we `trim`, `Scaled` will
   allow us to use physical identities.
4. Gauge cancellation after trimming; residual costs before.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false
open scoped Price Sat.Tactic VDom

open ER DualNumber
open scoped Accelerate Reckon.DualCache
open Ep (K)

variable [Epoch]
variable {x : ℋ (X 4)} {a d : ℝ} {b δ : ℋ Base} {c : ℋ GFix}

theorem World.near (hx : World x) (hd : 0.8 * Ep.l ≤ d)
    {y : ℋ (X 4)} (h : K.Fine d (y - x)) : World y := by
  unfold World at hx ⊢
  vdom [hx, h.bd, hd]

omit [Epoch] in
/-- Interpolation (via Plot) on regions, here the world or local balls. -/
theorem reprice {H : Scale} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {m : ℝ} {U : (ℋ (X 4)) → Prop}
    (hx : ∀ {y : ℋ (X 4)}, H.Fine d (y - x) → U @y)
    (hf : ∀ y : ℋ (X 4), U @y → H.Sym d a f y)
    (h : ∀ y : ℋ (X 4), U @y → H.Bd m (f y)) : H.Sym d m f x :=
  Scale.sym_of_plot (fun y hy => hf y (hx hy)) (fun y hy => h y (hx hy))
    (fun _ _ hy hv => Scale.plot_shift
      (fun z hz => hf z (hx (by simpa only [sub_add_sub_cancel] using hz.add hy))) hv)

omit [Epoch] in
open Scale in
/-- If a jet-represented field is negligible on the region, interior
jets vanish without any slope assumption. Reprice at a bigger scale H,
where K-moderateness is already price zero (also per derivative). Need only
that values on a ball remain negligible for H; choose H thus. -/
theorem vanish {f : ℋ (X 4 → ℂ)} {U : (ℋ (X 4)) → Prop}
    (hx : ∀ {y : ℋ (X 4)}, K.Fine d (y - x) → U @y)
    (j : ∀ y : ℋ (X 4), U @y → ∃ z, K.HasJet y f z)
    (h : ∀ y : ℋ (X 4), U @y → K.Negl (f y)) : K.HasJet x f 0 := by
  let N (y : ℋ (X 4)) := Ev (‖y-x‖ ≤ K.val ^ (-d-1))
  have sub (y : ℋ (X 4)) (hy : N y) : U @y := by
    have : K.Bd (-d-1) (y-x) := by unfold N at hy; vdom [hy]
    exact hx (this.fine (by price))
  obtain ⟨H, big, n⟩ := K.exists_bigger (fun H => ∀ y : ℋ (X 4), N @y → H.Negl (f y))
    (by unfold N; sati)
    (fun _ ht y hy => (h y (sub y hy)).change_scale ht)
  have s : H.Sym 0 (-1) f x := by
    refine reprice ?_ (a := 0) ?_ (fun y hy => n y hy _)
    · intro y hy
      obtain ⟨_, e, he⟩ := hy.exists_bd
      exact Negl.of_boost big he (by price) (-d-2) _ (by price)
    · intro y hy
      obtain ⟨_, jy⟩ := j y (sub y hy)
      exact .kmk jy.uc (fun w => by simpa using (jy.modt w).boost big)
  exact (HasJet.zero_iff s.uc).mpr fun w => Negl.of_boost big (s.kword w) (by price)

section
omit [Epoch]
variable {ι : Type}

lemma rj_add {f g : ℋ (X 4 → ι → ℝ)} {z w : ι → Germ}
    (hf : K.RJ x f z) (hg : K.RJ x g w) : K.RJ x (f+g) (z+w) :=
  fun i => Scale.RealJet.add (hf i) (hg i)

lemma rj_unique {f : ℋ (X 4 → ι → ℝ)} {z w : ι → Germ}
    (hf : K.RJ x f z) (hg : K.RJ x f w) : z = w :=
  funext fun i => (hf i).unique (hg i)

end

lemma World.real_zero {f : ℋ (X 4 → ℝ)} (hx : World x)
    (j : ∀ y : ℋ (X 4), World y → ∃ z, K.RealJet y f z)
    (h : ∀ y : ℋ (X 4), World y → K.Negl (f y)) : K.RealJet x f 0 :=
  vanish (hx.near le_rfl) j fun y hy => by simpa [Scale.Negl, Scale.Bd] using h y hy

lemma World.rj_transfer {ι : Type} [Fintype ι] {f g : ℋ (X 4 → ι → ℝ)}
    {a m : ℝ} {z : ι → Germ} (hx : World x)
    (hf : ∀ y : ℋ (X 4), World y → K.Sym Ep.z a f y)
    (hg : ∀ y : ℋ (X 4), World y → K.Sym Ep.z m g y)
    (hne : ∀ y : ℋ (X 4), World y → K.Negl (f y - g y))
    (hj : K.RJ x g z) : K.RJ x f z := by
  have h : K.RJ x (f-g) 0 := fun i => hx.real_zero
    (fun y hy => ⟨_, Scale.RealJet.sub
      (Scale.RJ.of_sym (hf y hy) i) (Scale.RJ.of_sym (hg y hy) i)⟩)
    (fun y hy p => (hne y hy p).coord i)
  simpa only [zero_add, sub_add_cancel] using rj_add h hj

namespace Base

/-- The projection from the product of fields onto the state, forgetting s. -/
def toSheet : Bundle →L[ℝ] Sheet ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Sheet.mk z.1.1 z.1.2 z.2.2.1 z.2.2.2
      map_add' := fun _ _ => funext fun i => by cases i <;> rfl
      map_smul' := fun _ _ => funext fun i => by cases i <;> rfl }

namespace Sized

lemma bundle (h : Sized b a) (hx : World x) : K.Sym Ep.z a b.pack x :=
  ((h.g x hx).prodMk (h.a x hx)).prodMk
    ((h.s x hx).prodMk ((h.lam x hx).prodMk (h.f x hx)))

lemma of_bundle (h : ∀ x : ℋ (X 4), World x → K.Sym Ep.z a b.pack x) : Sized b a where
  g x hx := (h x hx).fst.fst
  a x hx := (h x hx).fst.snd
  s x hx := (h x hx).snd.fst
  lam x hx := (h x hx).snd.snd.fst
  f x hx := (h x hx).snd.snd.snd

lemma state (h : Sized b a) (hx : World x) :
    K.Sym Ep.z a (b.frozen.sheet b.g) x :=
  (h.bundle hx).clm toSheet

lemma state_jet (h : Sized b a) (hx : World x) :
    K.RJ x (b.frozen.sheet b.g) (germ b x) :=
  .of_sym (h.state hx)

lemma cost (h : Sized b a) (hx : World x) (hd : Ep.z ≤ d) :
    (K.jetWorth d).vec a (germ b x) :=
  (h.state_jet hx).sym_iff.mp ((h.state hx).kcost hd)

lemma budget' (h : Sized b a) (hx : World x) (hd : Ep.z ≤ d) :
    Sheet.Budget (K.jetWorth d) d a (germ b x) := by
  have hz : 0 ≤ Ep.z := (Epoch.tiny_pos _).le
  have H := h.cost hx hd
  exact ⟨fun i => H _, fun i => (H _).mono (by price), (H _).mono (by price),
    fun i => (H _).mono (by price)⟩

end Sized

namespace Ok

lemma lift' (h : Ok b) (hx : World x) :
    Frozen.Lift K x b.frozen b.g (germ b x) :=
  .of_sheet (h.state_jet hx) (h.metric x hx).not_negl (h.temporal x hx).not_negl

lemma funded' (h : Ok b) (hx : World x) (hd : Ep.z ≤ d) :
    Sheet.Funded (K.jetWorth d) d (germ b x) :=
  (h.lift' hx).funded (h.budget' hx hd) (h.metric x hx) (h.temporal x hx)

lemma inv_sym (h : Ok b) (hx : World x) :
    K.Sym Ep.z 0 (fun y => invTen (b.g y)) x :=
  (h.lift' hx).invTen.sym_iff.mpr (h.funded' hx le_rfl).u

lemma normalizer_sym (h : Ok b) (hx : World x) :
    K.Sym Ep.z 0 (fun y => normalizer (b.g y)) x :=
  ((h.lift' hx).r_jet.jBd_iff.mp (h.funded' hx le_rfl).r).clm Complex.reCLM

end Ok
end Base

/-! ### Pointwise dependence on the metric -/

/-- Uniform two-sided room in the denominators. -/
structure Sound (g : ℋ (Ten ℝ)) : Prop where
  bd : K.Bd 0 g
  det : K.Lo 0 (Mat.det (unpack g))
  time : K.Lo 0 (Mat.inv (unpack g) 0 0)

lemma Base.Ok.sound (h : Base.Ok b) (hx : World x) : Sound (b.g x) :=
  ⟨(h.g x hx).kval, h.metric x hx, h.temporal x hx⟩

namespace Sound

omit [Epoch]
variable {p q : ℋ (Ten ℝ)}

lemma unpack_bd (h : K.Bd a p) : K.Bd a (unpack p) :=
  .pi fun _ => .pi fun _ => h.coord _

lemma inv_bd (h : Sound p) : K.Bd 0 (Mat.inv (unpack p)) :=
  (unpack_bd h.bd).mat_inv₀ h.det

lemma inv_close (hp : Sound p)
    (hq : K.Bd 0 (unpack q)) (det : K.Lo 0 (Mat.det (unpack q)))
    (h : K.Bd a (unpack q - unpack p)) :
    K.Bd a (Mat.inv (unpack q) - Mat.inv (unpack p)) := by
  simpa using (hq.mat_inv₀ det).mat_inv_sub hp.inv_bd det.ne_zero hp.det.ne_zero h

lemma near (hp : Sound p) (ha : a < 0) (h : K.Bd a (q - p)) : Sound q := by
  have bq : K.Bd 0 q := by vdom [h, hp.bd, ha]
  have mq := unpack_bd bq
  have dm : K.Bd a (unpack q - unpack p) := unpack_bd (p := q - p) h
  have det : K.Lo 0 (Mat.det (unpack q)) := by
    vdom [hp.det, mq.det_sub (unpack_bd hp.bd) dm, ha]
  have tim : K.Bd a (Mat.inv (unpack q) 0 0 - Mat.inv (unpack p) 0 0) :=
    ((hp.inv_close mq det dm).coord 0).coord 0
  exact ⟨bq, det, by vdom [tim, hp.time, ha]⟩

private lemma div_delta {u v s t : ℋ ℝ} (hu : K.Bd a (u - v))
    (hs : K.Bd a (s - t)) (hv : K.Bd 0 v)
    (ls : K.Lo 0 s) (lt : K.Lo 0 t) :
    K.Bd a (-u / s - -v / t) := by
  apply Scale.Bd.congr (x := ((s-t) * v / t - (u-v)) / s)
  · have h : K.Bd a ((s-t) * v / t) := by simpa using (hs.mul hv).div lt
    simpa using (h.sub hu).div ls
  · evt [ls.ne_zero, lt.ne_zero]
    field_simp
    ring

lemma wp_close (hp : Sound p) (hq : Sound q) (h : K.Bd a (p-q)) :
    K.Bd a (wp p - wp q) := by
  have di (i j : Fin 4) :
      K.Bd a (Mat.inv (unpack p) i j - Mat.inv (unpack q) i j) :=
    ((hq.inv_close (unpack_bd hp.bd) hp.det (unpack_bd (p := p - q) h)).coord i).coord j
  have dd (i j : Fin 4) := div_delta (di i j) (di 0 0)
    ((hq.inv_bd.coord i).coord j) hp.time hq.time
  exact Scale.Bd.prodMk (.pi fun i => .pi fun j => dd _ _) (.pi fun i => dd _ _)

def both (g : Ten ℝ) := (invTen g, normalizer g)

lemma both_sym (hp : Sound p) :
    K.Sym 0.05 0 both p := by
  have sid : K.g.Sym ⊤ (fun g => g) p (fun _ => 1) 1 :=
    Gauge.Drift.id.sym (by vdom [hp.bd])
  have s : K.g.Sym ⊤ (fun g => Mat.inv (unpack g)) p (fun _ => 1) 1 :=
    Gauge.Sym.mat_inv (.pi fun _ => .pi fun _ => sid.apply _) hp.det.ne_zero (by vdom [hp.inv_bd])
  have si : K.g.Sym ⊤ invTen p (fun _ => 1) 1 := by
    refine .pi fun k => ?_
    induction k using Sym2.inductionOn with
    | hf i j =>
      change K.g.Sym ⊤ (fun g => unpack (invTen g) i j) p _ _
      simp only [invTen_unpack]
      exact (s.apply i).apply j
  have sn : K.g.Sym ⊤ normalizer p (fun _ => 1) 1 := by
    unfold normalizer
    simp only [invTen_unpack]
    simpa using ((s.apply 0).apply 0).inv (by vdom [hp.time]) hp.time.ne_zero
  unfold both Scale.Sym
  simp only [Real.rpow_zero]
  exact (si.prodMk sn).cost (fun _ => by vdom [])

lemma both_plot {g : ℋ (ℝ → Ten ℝ)}
    (hp : Sound p) (h : K.Plot .arc g)
    (close : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (-0.1) (g t - p)) :
    K.Plot .arc (fun t => both (g t)) := by
  have hq (q : ℋ (Ten ℝ)) (hq : K.Fine 0.05 (q-p)) :=
    (hp.near (by norm_num) hq.bd).both_sym
  exact Scale.plot_eval (fun _ _ => hq)
    (fun y hy => .const ⟨_, (hq y hy).kval⟩)
    (h.sub (.const ⟨_, hp.bd⟩)) (fun t ht => by unfold Scale.Fine; vdom [close t ht])

end Sound

omit [Epoch] in
lemma negl_map_sub {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u v : ℋ F}
    (h : K.Negl (u-v)) (L : F →L[ℝ] G) : K.Negl (L u - L v) := by
  simp only [← map_sub]
  exact fun m => Scale.bd_iff_dom.mpr ((h m).dom.clm L)

/-! ### Passing a plotted arc through all jet operations -/

namespace Base

/-- Path with specified nominal and first-order data, modulo negligible errors.
`gain` rescales the first coefficient. `reset` accommodates graded
calculations; here we relate at grade zero so its contribution is zero. -/
structure Arc (a : ℝ) (b δ : ℋ Base) (f : ℋ (ℝ → Base)) (gain reset : ℋ ℝ) : Prop where
  gain_mod : K.Modt gain
  reset_mod : K.Modt reset
  ok : Ok b
  sized : Sized δ a
  reg (t : ℋ ℝ) (ht : K.Bd 0 t) : Ok (f t)
  close (t : ℋ ℝ) (ht : K.Bd 0 t) (x : ℋ (X 4)) (hx : World x) :
    K.Bd (-0.1) ((f t).g x - b.g x)
  plot (x : ℋ (X 4)) (hx : World x) : K.Plot .arc (fun t => (f t).pack x)
  base (x : ℋ (X 4)) (hx : World x) : K.Negl ((f 0).pack x - b.pack x)
  var (x : ℋ (X 4)) (hx : World x) :
    K.Negl (gain • K.pcoeff .arc (fun t => (f t).pack x) 1 - δ.pack x)

namespace Arc

variable {f : ℋ (ℝ → Base)} {gain reset : ℋ ℝ}
variable (A : Arc a b δ f gain reset) (hx : World x)
include A hx

lemma good : Sheet.Good (path f x) :=
  Sheet.good_pi.mpr fun t => ((A.reg _ t.property).lift' hx).good

lemma coeff_plot : K.Plot .arc (fun t => Sound.both ((f t).g x)) :=
  (A.ok.sound hx).both_plot (A.plot x hx).fst.fst (fun t ht => A.close t ht x hx)

/-- The rate link at grade zero relates all the independent fields.
Lift pointwise Plot to all jets, and lift negligible-error data to exact jets. -/
lemma increment :
    (K.velocity gain reset).Increment 0 (path f x) (paired b δ x) := by
  refine RateLink.vec.increment ?_
  let T : ℋ (ℝ → X 4 → Sheet ℝ) := fun t y => toSheet ((f t).pack y)
  have reg (t : ℋ ℝ) ht y hy : K.Sym Ep.z 0 (T t) y := (A.reg t ht).state hy
  apply (Scale.velocity_rj (f := T) A.gain_mod A.reset_mod
    (fun t => (A.reg _ t.property).state_jet hx)).mpr
  simp only [zero_mul, zero_smul, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · exact Scale.plot_local_pds
      (fun t ht y hy => reg t ht y (hx.near le_rfl hy))
      (fun y hy => (A.plot y (hx.near le_rfl hy)).map toSheet)
  · refine hx.rj_transfer (reg 0 .zero) (fun _ => A.ok.state) ?_ (A.ok.state_jet hx)
    exact fun y hy => negl_map_sub (A.base y hy) toSheet
  · obtain ⟨m, hm⟩ := A.gain_mod
    refine hx.rj_transfer (a := m+0) ?_ (fun _ => A.sized.state) ?_ (A.sized.state_jet hx)
    · intro y hy
      exact (Gauge.Sym.kconst hm).ksmul
        (Scale.sym_pcoeff (m := .arc) (fun t ht => reg t ht y hy) _)
    · intro y hy
      simp only [Pi.smul_apply, Scale.pcoeff_apply, T, Scale.pcoeff_map,
        ← toSheet.map_smul]
      exact negl_map_sub (A.var y hy) toSheet

/-- Velocity also through derived fields. After `increment`, algebra determines
the targets uniquely: we only need to put inverse coefficients in the domain.
Again plot all jets; use `Sound.both_plot` (metric depends sufficiently weakly
on arc parameter). -/
lemma fields :
    (K.velocity gain reset).Fields (path f x) (paired b δ x) := by
  have domain (F : ℋ (ℝ → X 4 → ℝ)) {z w : K.ArcJet}
      (sym : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ y : ℋ (X 4), World y → K.Sym Ep.z 0 (F t) y)
      (plot : ∀ y : ℋ (X 4), World y → K.Plot .arc (fun t => F t y))
      (e : ∀ t, z t = w t) (jet : ∀ t, K.RealJet x (F t.val) (w t)) :
      ∃ v, (K.velocity gain reset).rel 0 z v := by
    rw [funext e]
    apply Scale.velocity_domain.mpr
    refine (Scale.plot_rj (f := fun t y (_ : Unit) => F t y)
      (z := fun _ => w) (fun t _ => jet t)).mpr ?_ ()
    exact Scale.plot_local_pds
      (fun t ht y hy => Gauge.Sym.pi fun _ => sym t ht y (hx.near le_rfl hy))
      (fun y hy => Scale.Plot.pi fun _ => plot y (hx.near le_rfl hy))
  have ev := (A.good hx).pi_link K.diff4
  refine And.left (Scale.velocity_unique.fill (A.good hx) (A.increment hx) ?_ ?_)
  · exact fun i => domain (fun t y => invTen ((f t).g y) i)
      (fun t ht _ hy => ((A.reg t ht).inv_sym hy).apply i)
      (fun _ hy => (A.coeff_plot hy).fst.map (.proj i))
      (fun t => (ev t).u i) (fun t => ((A.reg _ t.property).lift' hx).invTen i)
  · exact domain (fun t y => normalizer ((f t).g y))
      (fun t ht _ hy => (A.reg t ht).normalizer_sym hy)
      (fun _ hy => (A.coeff_plot hy).snd)
      (fun t => (ev t).r) (fun t => ((A.reg _ t.property).lift' hx).r_jet)

end Arc
end Base

/-! ### Scale gradient -/

open Scale

-- Turn a negligible residual (known throughout World) with repr
-- into exact zero in the jet algebra. Pass y without η-expansion (`@y`) so z
-- can be inferred from the jet witness.

theorem scale_vanish (hx : World x)
    {f : ℋ (X 4 → ℝ)} {z : (ℋ (X 4)) → Germ}
    (h : ∀ y : ℋ (X 4), World y → K.RealJet y f (z @y))
    (hs : ∀ y : ℋ (X 4), World y → K.Negl (f y)) :
    z @x = 0 :=
  (h x hx).unique (hx.real_zero (fun y hy => ⟨_, h y hy⟩) hs)

omit [Epoch] in
lemma slope (d : ℝ) : (K.jetWorth d).Slope d K.diff4 := K.jetSlope d

namespace Base.Sized

variable (h : Base.Sized b a) (hx : World x)
include h hx

lemma rep_s : K.RealJet x b.s (Js x b.s) :=
  .of_sym (h.s x hx)

lemma pay_s : (K.jetWorth Ep.z).pay a (Js x b.s) :=
  (h.rep_s hx).sym_iff.mp (h.s x hx)

lemma rep_z (i) : K.RealJet x (fun y => Raw.z (b.a y) i) ((Base.germ b x).z i) :=
  h.state_jet hx (.a (.z i))

end Base.Sized

namespace Clean
open scoped Reckon

open Base
variable (h : Clean b δ c) (hx : World x)
include h hx

-- Apply first to scale compatibility, then its variation.

lemma scale (i : Fin 4) :
    K.diff4 i (Js x b.s) = 2 * Js x b.s * (germ b x).z i := by
  rw [← sub_eq_zero]
  exact (scale_vanish hx
    (fun y hy => ((h.regular.rep_s hy).pd i).sub
      ((RealJet.two.mul (h.regular.rep_s hy)).mul (h.regular.rep_z hy i)))
    (fun y hy m => (h.scales y hy m).coord i) :)

lemma scale_var (i : Fin 4) :
    K.diff4 i (Js x δ.s) = 2 * Js x b.s * (germ δ x).z i +
      2 * Js x δ.s * (germ b x).z i := by
  rw [← sub_eq_zero, ← sub_sub]
  exact (scale_vanish hx
    (fun y hy => (((h.sized.rep_s hy).pd i).sub
      ((RealJet.two.mul (h.regular.rep_s hy)).mul (h.sized.rep_z hy i))).sub
      ((RealJet.two.mul (h.sized.rep_s hy)).mul (h.regular.rep_z hy i)))
    (fun y hy m => (h.scales_var y hy m).coord i) :)

lemma s_unit : IsUnit (Js x b.s) ∧
    (K.jetWorth Ep.z).pay 0 (Ring.inverse (Js x b.s)) :=
  (h.regular.rep_s hx).unit_inv (h.regular.pay_s hx) (h.regular.units x hx)

/-- Differentiate boost = constant + δs / s. -/
lemma boost_ok :
    K.Sym Ep.z 0.001 (c.boost b δ) x ∧
    ∀ i, half * K.diff4 i (Js x (c.boost b δ)) = (germ δ x).z i := by
  let z : Germ := Jet.const (K.asc (Complex.ofReal c.d))
  have bd : K.Bd 0.001 (Complex.ofReal c.d) := by
    simpa only [Bd, Complex.norm_real] using h.chart.d
  let t := Js x δ.s * Ring.inverse (Js x b.s)
  have rep : K.RealJet x (c.boost b δ) (z+t) := by
    have hj : K.RealJet x (fun _ => c.d) z := HasJet.const ⟨_, bd⟩
    unfold GFix.boost
    simp only [div_eq_mul_inv]
    exact hj.add ((h.sized.rep_s hx).mul ((h.regular.rep_s hx).inv (h.s_unit hx).1))
  constructor
  · apply rep.sym_iff.mpr
    exact Worth.pay.add (JBd.const bd.asc)
      (((h.sized.pay_s hx).mul (h.s_unit hx).2).mono (by simp))
  intro i
  have hmul : t * Js x b.s = Js x δ.s := by
    unfold t
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.s_unit hx).1, mul_one]
  rw [Js, rep.eq, K.diff4.add, show K.diff4 i z = 0 from Jet.diff_const .., zero_add]
  apply (h.s_unit hx).1.mul_left_inj.mp
  have e := K.diff4.mul i t (Js x b.s)
  rw [hmul, h.scale_var hx, h.scale hx, ← hmul] at e
  have ht : (half : Germ) * 2 = 1 := by
    rw [half, ← map_ofNat (algebraMap ℚ Germ) 2, ← map_mul]
    norm_num
  linear_combination -half * e + Js x b.s * (germ δ x).z i * ht

/-! ### Repositioning, prices of trimmed fields, and scaling through first order -/

lemma metric_rep :
    K.RJ x (c.metric b δ) ((germ δ x).g +
      (germ b x).act K.diff4 (Jr x c.v) (Js x (c.boost b δ)) (germ b x).g) := by
  have jv := (h.regular.lift' hx).J (Scale.RJ.of_sym (h.chart.v x hx))
  have jb := RealJet.of_sym (h.boost_ok hx).1
  exact rj_add (fun i => h.sized.state_jet hx (.g i))
    (rj_add jv (fun i => jb.mul (h.regular.state_jet hx (.g i))))

omit [Epoch] h hx in
lemma trim_zero (b δ : ℋ Base) (c : ℋ GFix) (x : ℋ (X 4)) :
    Js x (c.trim b δ).s = 0 ∧ (germ (c.trim b δ) x).z = 0 ∧
    (germ (c.trim b δ) x).lam = 0 ∧ (germ (c.trim b δ) x).f = 0 :=
  ⟨HasJet.zero.eq, funext fun _ => HasJet.zero.eq, HasJet.zero.eq, funext fun _ => HasJet.zero.eq⟩

lemma repositions' :
    Sheet.Repositions K.diff4 (paired b δ x)
      (paired b (c.trim b δ) x) (Jr x c.v) (Js x (c.boost b δ)) := by
  -- Explicit rfl avoids expensive defeq by fixing the common form first.
  refine ⟨Eq.refl (germ b x), funext fun i => (h.metric_rep hx i).eq, fun i => ?_⟩
  change (germ _ _).z i = (germ δ x).z i - _
  rw [(trim_zero b δ c x).2.1, Pi.zero_apply, (h.boost_ok hx).2, sub_self]

lemma trim_aux (hd : Ep.z ≤ d) (hm : K.Sym d a (c.metric b δ) x) :
    K.Sym d (a+d) (c.trim b δ).a x := by
  have j := Scale.RJ.of_sym hm
  have jm : (K.jetWorth d).vec a _ := j.sym_iff.mp hm
  have hc : K.Sym d (a+d) (b.frozen.linC b.g (c.metric b δ)) x := by
    apply ((h.regular.lift' hx).linC j).sym_iff.mpr
    change (K.jetWorth d).vec _ _
    reckon only [slope d, h.regular.funded' hx hd, jm]
  apply Gauge.Sym.pi
  intro k
  cases k with
  | b i => exact hc.neg.apply i
  | _ => exact Gauge.Sym.zero

lemma trim_budget' (hd : Ep.z ≤ d) (hm : K.Sym d a (c.metric b δ) x) :
    Sheet.Budget (K.jetWorth d) d a (germ (c.trim b δ) x) := by
  have ha := h.trim_aux hx hd hm
  constructor
  · exact (Scale.RJ.of_sym hm).sym_iff.mp hm
  · exact (Scale.RJ.of_sym ha).sym_iff.mp ha
  · rw [(trim_zero b δ c x).2.2.1]; exact (K.jetWorth d).zero'
  · rw [(trim_zero b δ c x).2.2.2]; exact .zero

variable [ladder : Ladder]
include ladder

lemma metric_sym : K.Sym Ep.z 0.0011 (c.metric b δ) x := by
  apply (h.metric_rep hx).sym_iff.mpr
  have hv : (K.jetWorth Ep.z).vec 0.001 (Jr x c.v) :=
    (Scale.RJ.of_sym (h.chart.v x hx)).sym_iff.mp (h.chart.v x hx)
  have hb := (h.boost_ok hx).1
  change (K.jetWorth Ep.z).vec _ _
  have p : (K.jetWorth Ep.z).pay 0.001 (Js x (c.boost b δ)) := (RealJet.of_sym hb).sym_iff.mp hb
  reckon only [slope Ep.z, hv, p,
    h.regular.funded' hx le_rfl, (h.sized.budget' hx le_rfl).metric]

omit hx in
lemma trim_size : Base.Sized (c.trim b δ) 0.002 where
  g _ hx := (h.metric_sym hx).kmono (by price)
  a _ hx := (h.trim_aux hx le_rfl (h.metric_sym hx)).kmono (by price)
  s _ _ := Gauge.Sym.zero
  lam _ _ := Gauge.Sym.zero
  f _ _ := Gauge.Sym.zero

omit [Epoch] ladder h hx in
private theorem dual_inv {R : Type} [CommRing R] [Algebra ℚ R] {W : Worth R} {k : ℝ}
    {z : R[ε]} (p : (W.dual k).pay 0 z) (b : IsUnit z.fst ∧ W.pay 0 (Ring.inverse z.fst)) :
    z * Ring.inverse z = 1 ∧ (W.dual k).pay 0 (Ring.inverse z) := by
  let t := Ring.inverse z.fst
  let y : R[ε] := ⟨t, -(t * (z.snd * t))⟩
  have hm : z * y = 1 := by
    rw [← y.inl_fst_add_inr_snd_eq]
    exact z.mul_right_eq_one t (Ring.mul_inverse_cancel _ b.1)
  rw [show Ring.inverse z = y from Ring.inverse_unit (Units.mkOfMulEqOne _ _ hm)]
  refine ⟨hm, b.2, ?_⟩
  change W.pay _ (-(t * (z.snd * t)))
  unfold t
  reckon only [p.2, b.2]

lemma scaled' {e : ℋ Base} (he : @e = @δ ∨ @e = (fun [Cur] => c.trim b δ)) :
    (paired b e x).Scaled dualDiff (duoScale b e x) (Ring.inverse (duoScale b e x)) ∧
    (dCost Ep.z).pay 0 (duoScale b e x) ∧
    (dCost Ep.z).pay 0 (Ring.inverse (duoScale b e x)) := by
  have p : (dCost Ep.z).pay 0 (duoScale b e x) := by
    refine ⟨h.regular.pay_s hx, ?_⟩
    rcases he with rfl | rfl
    · exact (h.sized.pay_s hx).mono (by price)
    · exact (h.trim_size.pay_s hx).mono (by price)
  obtain ⟨hm, hi⟩ := dual_inv p (h.s_unit hx)
  refine ⟨⟨hm, fun i => ?_⟩, p, hi⟩
  rw [mul_right_comm]
  refine TrivSqZeroExt.ext (h.scale hx i) ?_
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul]
  change K.diff4 i (Js x e.s) = 2 * Js x b.s * (germ e x).z i +
    (2 * Js x e.s + 0 * Js x b.s) * (germ b x).z i
  rw [zero_mul, add_zero]
  rcases he with rfl | rfl
  · exact h.scale_var hx i
  · rw [(trim_zero b δ c x).2.1, (trim_zero b δ c x).1]
    simp

/-! ### The canonical gauge variation -/

omit [Epoch] ladder h hx in
private lemma linC_aux (j : Inp ℝ) (u : Ten ℝ) (v : Four ℝ) :
    j.linC u (Inp.mk 0 0 0 (Data.mk (Raw.aux 0 0 0 v) 0 0 0)) = v := by
  rw [Inp.linC_a]
  funext i
  simp [Raw.C, Raw.lorenz, Raw.physD, unpack, Raw.z, Raw.gSource, Raw.gSourceUpper,
    Raw.tr, Raw.mv, Raw.b, Raw.conn, Raw.T, Raw.aux]

omit [Epoch] ladder h hx in
private lemma trim_C (b δ : Base) (c : GFix) :
    b.frozen.varC b.g (c.trim b δ).frozen (c.trim b δ).g = 0 := by
  funext y
  let u := invTen (b.g y)
  let j := b.frozen.input b.g y
  let v := b.frozen.linC b.g (c.metric b δ) y
  let k := (0 : Frozen).input (c.metric b δ) y
  -- Inserting -v in the last auxiliary channel adds exactly -v to linC.
  let a := Raw.aux 0 0 0 (-v)
  have e : j.linC u (k + Inp.mk 0 0 0 (Data.mk a 0 0 0)) = 0 := by
    rw [(j.linC_linear u).map_add, linC_aux]
    exact add_neg_cancel v
  -- `linC` only reads g, p and a of the varied input.
  change j.linC u (Inp.mk k.g k.p 0 (Data.mk a 0 0 0)) = 0
  change j.linC u (Inp.mk (k.g + 0) (k.p + 0) 0 (Data.mk (0 + a) 0 0 0)) = 0 at e
  simpa only [add_zero, zero_add] using e

lemma canonical' :
    let s := paired b (c.trim b δ) x
    s.lam.snd = 0 ∧ sndV s.f = 0 ∧ sndV (s.C dualDiff) = 0 := by
  intro s
  have hz := (trim_zero b δ c x).2.2
  refine ⟨hz.1, hz.2, ?_⟩
  have l := h.regular.lift' hx
  have good : s.Good := Sheet.good_dual.mpr l.good
  have j := l.varC (h.trim_size.state_jet hx)
  simp only [trim_C] at j
  rw [good.dual_C]
  -- Rewrite rather than rely on unfolding fst/snd (expensive defeq).
  have snd (u v : Four Germ) : sndV (pairVar u v) = v := rfl
  rw [snd]
  exact rj_unique j (fun _ => HasJet.zero)

/-! ### Actual residuals

Same principle as `scale_vanish` but with finite tolerances: the nominal and varied
residuals on World are small (different tolerances for the two, as built into dCost).
Given representation by a dual pair and coarse price for the pair, just interpolate
once per channel (`improve`).
-/

lemma funded (hd : Ep.z ≤ d) :
    Sheet.Funded ((K.jetWorth d).dual variationGap) d (paired b δ x) :=
  Sheet.funded_dual.mpr ⟨h.regular.funded' hx hd, (h.sized.budget' hx hd).mono (by price)⟩

omit h in
private lemma improve {f g : ℋ (X 4 → ℝ)}
    (z : (ℋ (X 4)) → DGerm)
    (jet : ∀ y : ℋ (X 4), World y → K.RealJet y f (z y).fst ∧ K.RealJet y g (z y).snd)
    (rough : ∀ y : ℋ (X 4), World y → ((K.jetWorth Ep.l).dual variationGap).pay 1 (z y))
    (nom : ∀ y : ℋ (X 4), World y → K.Bd (-1.98 * Ep.b) (f y))
    (var : ∀ y : ℋ (X 4), World y → K.Bd (-0.08 * Ep.b) (g y)) :
    (dCost Ep.l).pay (-1.975 * Ep.b) (z x) :=
  ⟨(jet x hx).1.sym_iff.mp ((reprice (hx.near (by price))
      (fun y hy => (jet y hy).1.sym_iff.mpr (rough y hy).1) nom).kmono (by price)),
    (jet x hx).2.sym_iff.mp ((reprice (hx.near (by price))
      (fun y hy => (jet y hy).2.sym_iff.mpr (rough y hy).2) var).kmono (by price))⟩

lemma actual' :
    let s := paired b δ x
    let W := dCost Ep.l
    let r := -1.975 * Ep.b
    W.pay r s.lam ∧ W.vec r s.f ∧ W.vec r (s.C dualDiff) ∧ W.vec r (s.F dualDiff) := by
  -- Route defeq via explicit pair projection.
  have pair {ι : Type} {y : ℋ (X 4)} {f g : ℋ (X 4 → ℝ)} {a b : ι → Germ} {i : ι}
      (hf : K.RealJet y f (a i)) (hg : K.RealJet y g (b i)) :
      K.RealJet y f (pairVar a b i).fst ∧ K.RealJet y g (pairVar a b i).snd := ⟨hf, hg⟩
  have fund (y : ℋ (X 4)) (hy : World y) := h.funded hy (d := Ep.l) (by price)
  have s : ((K.jetWorth Ep.l).dual variationGap).Slope Ep.l dualDiff :=
    (slope _).dual _
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact improve hx (f := b.lam) (g := δ.lam) (fun y => (paired b δ y).lam)
      (fun _ hy => ⟨h.regular.state_jet hy .lam, h.sized.state_jet hy .lam⟩)
      (fun y hy => by reckon only [fund y hy])
      (fun y hy => (h.nominal y hy).snd.snd.fst) (fun y hy => (h.variation y hy).snd.snd.fst)
  · exact improve hx (f := fun y => b.f y i) (g := fun y => δ.f y i)
      (fun y => (paired b δ y).f i)
      (fun _ hy => ⟨h.regular.state_jet hy (.f i), h.sized.state_jet hy (.f i)⟩)
      (fun y hy => by reckon only [fund y hy])
      (fun y hy => (h.nominal y hy).snd.snd.snd.coord i)
      (fun y hy => (h.variation y hy).snd.snd.snd.coord i)
  · refine improve hx (f := fun y => b.frozen.C b.g y i)
      (g := fun y => b.frozen.varC b.g δ.frozen δ.g y i)
      (fun y => (paired b δ y).C dualDiff i) ?_
      (fun y hy => by reckon only [fund y hy, s])
      (fun y hy => (h.nominal y hy).fst.coord i)
      (fun y hy => (h.variation y hy).fst.coord i)
    intro y hy
    rw [(fund y hy).toGood.dual_C]
    have l := h.regular.lift' hy
    exact pair (l.C i) (l.varC (h.sized.state_jet hy) i)
  · refine improve hx (f := fun y => b.frozen.F b.g y i)
      (g := fun y => b.frozen.varF b.g δ.frozen δ.g y i)
      (fun y => (paired b δ y).F dualDiff i) ?_
      (fun y hy => by reckon only [fund y hy, s])
      (fun y hy => (h.nominal y hy).snd.fst.coord i)
      (fun y hy => (h.variation y hy).snd.fst.coord i)
    intro y hy
    rw [(fund y hy).toGood.dual_F]
    have l := h.regular.lift' hy
    exact pair (l.F i) (l.varF (h.sized.state_jet hy) i)

end Clean

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
