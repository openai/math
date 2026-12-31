module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineReach

/-!
# Endpoint test (Ch)

A `Dial` varies any or all of the four arguments of a kernel and pairs
the result with a scalar oscillatory weight. We set up support control,
integration and selection; then prove the stationary test simultaneously
for all such dials on single steps. We use it for the two ends of
a chain (with the opposite endpoint fixed) and for testing one step with
fixed time offset.

We then run dials at the ends of a chain. We join the live dials to
a through-trip and obtain controlling cells for both ends. The main
conclusions `Loaded.route` and `Loaded.duet` use `Recording`: reprobe
this cell against the external test, with choice of stationary fee,
and you will find an active stationary point.

Integrals called `read` use the linear extension. We justify interchanges
at the integrand level, using `Contained` functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Param Filter Bichar MeasureTheory SpK Micro
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
attribute [local instance] prod_haar

/-! ## Support control -/

variable [Scale]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : Hy E} {y : Hy F}

def SmallSet (P : Hy E → Prop) : Prop :=
  ∃ z : Hy E, ∀ x : Hy E, P x → Modest (x-z)

variable {P Q : Hy E → Prop}

theorem SmallSet.subset (h : SmallSet P) (g : ∀ x : Hy E, Q x → P x) : SmallSet Q :=
  let ⟨z,t⟩ := h
  ⟨z,fun x hx => t x (g x hx)⟩

theorem SmallSet.prod {Q : Hy F → Prop} (h : SmallSet P) (g : SmallSet Q) :
    SmallSet (fun x : Hy (E × F) => P x.1 ∧ Q x.2) :=
  let ⟨z,t⟩ := h
  let ⟨w,u⟩ := g
  ⟨(z,w),fun x hx => (t x.1 hx.1).pair (u x.2 hx.2)⟩

theorem SmallSet.origin (h : ∀ x : Hy E, P x → Modest x) : SmallSet P :=
  ⟨0,fun x hx => (h x hx).sub (.const 0)⟩

abbrev Active (f : Hy (E → F)) (x : Hy E) := Ev (f x ≠ 0)

structure Contained (f : Hy (E → F)) : Prop where
  small : SmallSet (Active f)
  ct : Ev (Continuous f)

variable {f : Hy (E → F)}

omit [Scale] in
theorem ct_on_active (h : ∀ x : Hy E, Nearby (Active f) x → Ev (ContinuousAt f x)) :
    Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt]
  refine ev_forall.mpr fun x => ?_
  by_cases g : Ev (x ∈ tsupport f)
  · exact h x (.of_closure g)
  · exact (ev_not.mpr g).mono fun g =>
      continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp g).symm

theorem Modest.fst {x : Hy (E × F)} (h : Modest x) : Modest x.1 :=
  h.le (.of_forall (le_max_left ..))

theorem Modest.snd {x : Hy (E × F)} (h : Modest x) : Modest x.2 :=
  h.le (.of_forall (le_max_right ..))

theorem Contained.swap {G : Type} [NormedAddCommGroup G] {u : Hy (E × F → G)} (h : Contained u) :
    Contained (fun z : F × E => u (z.2,z.1)) := by
  obtain ⟨z,hz⟩ := h.small
  exact ⟨⟨z.swap,fun w hw => (hz w.swap hw).snd.pair (hz w.swap hw).fst⟩,
    h.ct.mono fun g => g.comp (continuous_snd.prodMk continuous_fst)⟩

theorem Contained.slice {G : Type} [NormedAddCommGroup G] {u : Hy (E × F → G)} (h : Contained u)
    (x : Hy E) : Contained (fun y => u (x,y)) := by
  obtain ⟨z,hz⟩ := h.small
  exact ⟨⟨z.2,fun y hy => (hz (x,y) hy).snd⟩,
    h.ct.mono fun g => g.comp (continuous_const.prodMk continuous_id)⟩

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f : Hy (E → G)}

omit [NormedSpace ℝ G] in
theorem Contained.integrable (h : Contained f) : Ev (Integrable f) := by
  obtain ⟨z,hz⟩ := h.small
  obtain ⟨s,hc,hs,_⟩ := compact_cover_moderate (X := Function.support f) z hz
  exact filter_all _ => (¡h.ct).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact ¡hc ¡hs)

theorem live_small (h : SmallSet (Active f)) (hv : Live (∫ x, f x)) :
    ∃ x : Hy E, Live (f x) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨s,hc,hs,hs'⟩ := compact_cover_moderate (X := Function.support f) z hz
  have t : Live (∫ x in s, f x) := hv.congr (filter_all _ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx =>
      by_contra fun g => hx ((¡hs) g))).symm)
  obtain ⟨x,_,hx⟩ := t.integral (hc.mono fun h => h.measure_lt_top) hs'
  exact ⟨x,hx⟩

variable [NormedSpace ℂ G] [FiniteDimensional ℂ G]

theorem Contained.live (h : Contained f) (hv : Live (intV f)) :
    ∃ x : Hy E, Live (f x) :=
  live_small h.small (hv.congr (h.integrable.mono intV_eq))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {u : Hy (E × F → G)}

namespace Contained
variable (h : Contained u)
include h

theorem outer : Contained (fun x => intV (fun y => u (x,y))) := by
  obtain ⟨z,hz⟩ := h.small
  constructor
  · refine ⟨z.1, fun x hx => ?_⟩
    obtain ⟨y,hy⟩ := ev_exists.mp (hx.mono fun hx =>
      Function.ne_iff.mp (ne_zero_of_map hx))
    exact (hz (x,y) hy).fst
  obtain ⟨s,hc,hs,_⟩ := compact_cover_moderate (X := Function.support u) z hz
  exact filter_all _ => continuous_intV ((¡hc).image continuous_snd)
    (fun x y hy => by_contra fun g => hy ⟨(x,y), (¡hs) g,rfl⟩) ¡h.ct

theorem at_left (hv : Live (intV u)) :
    ∃ x : Hy E, Live (intV (fun y => u (x,y))) :=
  h.outer.live (hv.congr (h.integrable.mono intV_prod))

theorem at_right (hv : Live (intV u)) :
    ∃ y : Hy F, Live (intV (fun x => u (x,y))) :=
  h.swap.outer.live (hv.congr (h.integrable.mono intV_prod_symm))

end Contained
end

section
open scoped DecArith
/-! ## Endpoint integrals -/

structure Dial (E : Type) where
  s : E → ℝ
  t : E → ℝ
  x : E → V 3
  y : E → V 3
  ink : E → Note ℂ

abbrev Feed := ℝ → ℝ → SpK

variable {E : Type}

namespace Dial
variable (D : Dial E)

def args (z : E) : Args := (D.s z,D.t z,D.x z,D.y z)

def weight (z : E) : ℂ := (D.ink z).val

def line (K : Feed) (z : E) : Mtx := D.weight z • raw K (D.args z)

def read [MeasureSpace E] (K : Feed) : Mtx := intV (D.line K)

end Dial

section
variable [NormedAddCommGroup E]

abbrev Lit (D : Hy (Dial E)) (z : Hy E) : Prop := Active D.weight z
abbrev Inside (x : Hy (V 3)) : Prop := Ev (‖x‖ ≤ 1)

structure Printed (D : Hy (Dial E)) (z : Hy E) : Prop where
  lit : Lit D z
  left : Inside (D.x z)
  right : Inside (D.y z)

structure Clear (D : Hy (Dial E)) : Prop where
  ct : Ev (Continuous D.weight)
  spot (z : Hy E) : Nearby (Lit D) z → Ev (ContinuousAt D.args z)
  small : SmallSet (Printed D)
  modest (z : Hy E) : Printed D z → Modest (D.weight z)

structure Reads (D : Hy (Dial E)) (K : Hy Feed) : Prop extends Clear D where
  ctK (z : Hy E) : Nearby (Lit D) z → Ev (ContinuousAt (raw K) (D.args z))
  modestK (z : Hy E) : Lit D z → Modest (raw K (D.args z))
  printed (z : Hy E) : Active (D.line K) z → Printed D z

variable {D : Hy (Dial E)} {K : Hy Feed} {z : Hy E}

omit [Scale] [NormedAddCommGroup E] in
theorem active_line (h : Active (D.line K) z) :
    Lit D z ∧ Ev (raw K (D.args z) ≠ 0) := by
  simp only [Active,Dial.line,ne_eq,smul_eq_zero,not_or,ev_and] at h
  exact h

theorem Reads.contained (h : Reads D K) : Contained (D.line K) := by
  refine ⟨h.small.subset h.printed,ct_on_active fun z hz => ?_⟩
  have g := hz.mono fun _ h => (active_line h).1
  exact filter_all _ => (¡h.ct).continuousAt.smul ((¡(h.ctK z g)).comp ¡(h.spot z g))

end

omit [Scale] in
theorem inside_disk {x : Hy (V 3)} (h : Ev (x ∈ disk)) : Inside x :=
  h.mono fun h => (mem_disk.mp h).trans (by darith)

section
variable [NormedAddCommGroup E] [NormedSpace ℂ E] {x : Hy E} {c : Hy ℂ}

theorem Live.vector (h : Live (c • x)) (g : Modest c) : Live x := by
  simp only [Live,norm_smul] at h
  exact h.trans (.mul_left g .rfl)

theorem Live.scalar (h : Live (c • x)) (g : Modest x) : Live c := by
  simp only [Live,norm_smul] at h
  exact h.trans (.mul_right .rfl g)

end

theorem Reads.live [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {D : Hy (Dial E)} {K : Hy Feed} (h : Reads D K) (hv : Live (D.read K)) :
    ∃ z : Hy E, Printed D z ∧ Live (D.weight z) ∧ Live (raw K (D.args z)) := by
  obtain ⟨z,hz⟩ := h.contained.live hv
  have gp := h.printed z hz.nz
  exact ⟨z,gp,hz.scalar (h.modestK z gp.lit), hz.vector (h.modest z gp)⟩

section
variable [Scene] [NormedAddCommGroup E]

structure Solo (D : Hy (Dial E)) : Prop extends Clear D where
  slot (z : Hy E) : Lit D z → Slot (D.s z) (D.t z)

variable {D : Hy (Dial E)} {z : Hy E}

theorem Solo.slot_near (h : Solo D) (g : Nearby (Lit D) z) : Slot (D.s z) (D.t z) :=
  (g.image (h.spot z g) (R := fun w => Slot w.1 w.2.1) h.slot).closed
    (.of_forall ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd.fst).inter
        ((isClosed_le continuous_snd.fst continuous_const).inter
          (isClosed_le (continuous_snd.fst.sub continuous_fst) continuous_const)))))
    fun _ y => y

theorem Solo.reads (h : Solo D) {p : Hy ℝ} {m : Hy Band} (hm : Mask p m) (imp : Hy Bool) :
    Reads D (film.kernel m imp) where
  toClear := h.toClear
  ctK z g := (regular (.const 0) hm (h.slot_near g)).mono fun w =>
    (w.kernel imp _ _).continuousAt
  modestK z g :=
    (show Ready p ⟨D.s z,D.t z,imp,m⟩ from ⟨h.slot z g,hm⟩).tap_modest _ _
  printed z g := by
    have ⟨hl,hk⟩ := active_line g
    have ⟨hx,hy⟩ := ev_and.mp (filter_all _ =>
      ((¡(regular (.const 0) hm (h.slot z hl))).nice imp).support ¡hk)
    exact ⟨hl,inside_disk hx,inside_disk hy⟩

end

/-! ## Single-step stationary test -/

namespace Dial

def shoot (D : Dial E) (z : E × V 3) : Args := (D.s z.1,D.t z.1,D.x z.1,z.2)

def image (D : Dial E) (F : Sym) (c : Camera) (z : E × V 3) : Note Mtx :=
  (D.ink z.1).combine (· • ·) (c.clip F (D.shoot z) (D.y z.1))

end Dial

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TracksDial (e p : Hy ℝ) (D : Hy (Dial E)) (z : Hy E) : Prop where
  fee : Ev (0.501*e ≤ p)
  s : Tracks 0 0 D.s z
  t : Tracks 0 0 D.t z
  x : Tracks 0 0 D.x z
  y : Tracks (p-0.5*e) 0 D.y z

/-- The fee on an external amplitude and phase. Tested after adding a dummy
(normalized frequency) coordinate. -/
def PaidInk (p d : Hy ℝ) (ink : Hy (E → Note ℂ)) (z : Hy E) : Prop :=
  ∀ u : Hy (V 3), Paid p d (fun v : E × V 3 => ink v.1) (z,u)

structure FeeDial (e p d : Hy ℝ) (D : Hy (Dial E)) : Prop where
  std : Std YY d
  tracks (z : Hy E) : Nearby (Lit D) z → TracksDial e p D z
  paid (z : Hy E) : Nearby (Lit D) z → Inside (D.x z) → Inside (D.y z) →
    PaidInk p d D.ink z

variable {D : Hy (Dial E)} {e p d : Hy ℝ}

theorem TracksDial.sweep [Sound] {z : Hy (E × V 3)} (h : TracksDial e p D z.1) :
    Sweep e p D.shoot (fun z => D.y z.1) z :=
  ⟨h.fee,
    .prodMk (h.s.comp (.fst .id)) (.prodMk (h.t.comp (.fst .id))
      (.prodMk (h.x.comp (.fst .id)) (.snd .id))),
    h.y.comp (.fst .id)⟩

def echoD (D : Dial E) (g : Met) (F : Sym) (z : E) (q : Phase) (v : E) : ℝ :=
  fderiv ℝ (fun w => (D.ink w).ph) z v +
    action g F (D.s z) (D.t z) q
      (fderiv ℝ D.s z v) (fderiv ℝ D.t z v) (fderiv ℝ D.x z v) (fderiv ℝ D.y z v)

variable [Scene]

structure Echo (e p : Hy ℝ) (D : Hy (Dial E)) (z : Hy E) (q : Hy Phase) : Prop where
  lit : Lit D z
  probe : Probe e (D.s z) (D.t z) q
  χ : Ev (film.χ (D.y z) ≠ 0)
  x : Ev (q.1 = D.x z)
  gap : Gap (e-p) (entry film (D.s z) (D.t z) q).1 (D.y z)
  quiet (v : E) : Quote (-p) (echoD D air film z q v)

namespace Solo

variable {c : Hy Camera} {z : Hy (E × V 3)}

section
variable (h : Solo D) (t : Tuned e c)
include h t

omit [NormedSpace ℝ E] in
theorem exposed (g : Chimes (D.image film c) z) :
    Lit D z.1 ∧ Exposed e c (D.shoot z) (D.y z.1) := by
  simp only [Chimes,Dial.image,Note.combine,ne_eq,smul_eq_zero,not_or,ev_and] at g
  have v : Lit D z.1 := g.1.mono fun v => (Note.nz_iff _).mpr v
  exact ⟨v,t.exposed (h.slot _ v) g.2⟩

theorem screen (f : FeeDial e p d D) : Screen p d (D.image film c) := by
  refine ⟨f.std,?_,fun z g => ?_⟩
  · have hu : SmallSet (fun u : Hy (V 3) => Modest u) := .origin fun _ => id
    exact (h.small.prod hu).subset fun z g =>
      let ⟨l,a⟩ := h.exposed t g
      ⟨⟨l,a.probe.space,a.space⟩,Modest.of_lim a.test.test.norm.1⟩
  · have l : Nearby (Lit D) z.1 :=
      g.image (f := Prod.fst) (.of_forall (by intro; exact continuousAt_fst)) fun _ v => (h.exposed t v).1
    have s := (f.tracks z.1 l).sweep (z:=z)
    have a := s.aimed g fun _ v => (h.exposed t v).2.toAim
    exact ((f.paid z.1 l a.probe.space a.space z.2).combine
      ((ContinuousLinearMap.lsmul ℝ ℂ)) (s.paid t a)).cost (.of_forall (add_zero _))

end

omit [Scale] [Scene] in
private theorem dFormula (D : Dial E) (c : Camera) (g : Met) (F : Sym) (z : E × V 3)
    (v : E) (u : V 3)
    (hi : DifferentiableAt ℝ (fun w : E × V 3 => (D.ink w.1).ph) z)
    (hs : DifferentiableAt ℝ D.s z.1) (ht : DifferentiableAt ℝ D.t z.1)
    (hx : DifferentiableAt ℝ D.x z.1) (hy : DifferentiableAt ℝ D.y z.1)
    (hc : DifferentiableAt ℝ (fun w => (c.clip F (D.shoot w) (D.y w.1)).ph) z)
    (he : fderiv ℝ (fun w => (c.clip F (D.shoot w) (D.y w.1)).ph) z (v,u) =
      flux g F c (D.shoot z) (D.y z.1) (fderiv ℝ D.shoot z (v,u))
        (fderiv ℝ (fun w : E × V 3 => D.y w.1) z (v,u))) :
    fderiv ℝ (fun w => (D.image F c w).ph) z (v,u) =
      echoD D g F z.1 (c.point (D.shoot z)) v +
        u ⬝ᵥ recoil F c (D.shoot z) (D.y z.1) := by
  have i : DifferentiableAt ℝ (fun a => (D.ink a).ph) z.1 :=
    hi.comp (f:=fun a => (a,z.2)) (g:=fun w => (D.ink w.1).ph) z.1
      (differentiableAt_id.prodMk (differentiableAt_const z.2))
  have a := (hasFDerivAt_id (𝕜 := ℝ) z).fst
  have i' := i.hasFDerivAt.comp _ a
  have b : fderiv ℝ D.shoot z (v,u) =
      (fderiv ℝ D.s z.1 v,fderiv ℝ D.t z.1 v,fderiv ℝ D.x z.1 v,u) :=
    DFunLike.congr_fun ((hs.hasFDerivAt.comp _ a).prodMk
      ((ht.hasFDerivAt.comp _ a).prodMk
        ((hx.hasFDerivAt.comp _ a).prodMk (hasFDerivAt_id (𝕜 := ℝ) z).snd))).fderiv _
  have d : fderiv ℝ (fun w : E × V 3 => D.y w.1) z (v,u) = fderiv ℝ D.y z.1 v :=
    DFunLike.congr_fun (hy.hasFDerivAt.comp _ a).fderiv _
  rw [b,d] at he
  exact (DFunLike.congr_fun (i'.add hc.hasFDerivAt).fderiv _).trans
    ((congrArg (fderiv ℝ (fun w => (D.ink w).ph) z.1 v + ·) he).trans
      (add_assoc ..).symm)

theorem echo (h : Solo D) (t : Tuned e c) (f : FeeDial e p d D)
    (g : Chimes (D.image film c) z) (b : Hush p (D.image film c) z) :
    Echo e p D z.1 (c.point (D.shoot z)) := by
  have ⟨l,a⟩ := h.exposed t g
  have s := f.tracks z.1 (.self l)
  have i := f.paid z.1 (.self l) a.probe.space a.space z.2
  have r (v : E) (u : V 3) := (hush_apply b (v,u)).congr
    (filter_all _ => dFormula D c air film z v u ¡i.diff
      ¡s.s.diff ¡s.t.diff ¡s.x.diff ¡s.y.diff ¡(s.sweep.paid t a.toAim).diff
      ¡(s.sweep.flux_eq a.toAim (v,u)))
  refine ⟨l,a.probe,a.aperture,.of_forall rfl,?_,?_⟩
  · have j : Quote (-p) (recoil film c (D.shoot z) (D.y z.1)) :=
      Quote.dot_all fun u => by simpa [echoD,action] using r 0 u
    exact (t.recoil_gap j).shift (.of_forall (by intro; darith))
  · intro v
    simpa using r v 0

omit [NormedSpace ℝ E] in
theorem frame (h : Solo D) (t : Tuned e c) (x : Hy E) :
    Ev ((∫ u, (D.image film c (x,u)).val) =
      c.jac • D.line (film.kernel c.m c.imp) x) := by
  have formula : Ev ((∫ u, (D.image film c (x,u)).val) =
      D.weight x • (∫ u, (c.clip film (D.shoot (x,u)) (D.y x)).val)) :=
    .of_forall (by
      intro
      rw [← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [Dial.image,Note.val,Note.combine,cis_add,Dial.weight,smul_eq_mul]
      rw [mul_smul,mul_smul,smul_comm _ (D.ink x).amp])
  by_cases g : Lit D x
  · filter_upwards [formula,t.rate.nz,(t.ready (h.slot x g)).regular (.const 0)]
      with _ a hk hr
    exact a.trans ((congrArg _ (c.integrates hk hr (D.x x) (D.y x)).2).trans
      (smul_comm _ _ _))
  filter_upwards [formula,ev_not.mpr g] with _ a g
  rw [a,Dial.line,not_ne_iff.mp g,zero_smul,zero_smul,smul_zero]

theorem test [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (h : Solo D) (t : Tuned e c) (f : FeeDial e p d D)
    (hv : Live (D.read (film.kernel c.m c.imp))) :
    ∃ (z : Hy E) (q : Hy Phase), Passes (c.take (D.s z) (D.t z)) q ∧ Echo e p D z q := by
  have s := h.screen t f
  have l : Live (∫ x, ∫ u, (D.image film c (x,u)).val) := by
    refine (t.jac_live.smul hv).congr ?_
    have he : Ev (∀ x, (∫ u, (D.image film c (x,u)).val) =
        c.jac • D.line (film.kernel c.m c.imp) x) := ev_forall.mpr (h.frame t)
    filter_upwards [he,(h.reads t.mask c.imp).contained.integrable]
      with _ a i
    rw [Dial.read, intV_eq i, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (a x).symm)
  obtain ⟨z,hz,b⟩ := s.stationary (l.prod s.integrable)
  exact ⟨_,_, (h.exposed t hz).2.passes, h.echo t f hz b⟩

end Solo
end

/-! ## Independent endpoint tests -/

section
structure Wing (E : Type) where
  time : E → ℝ
  pos : E → V 3
  ink : E → Note ℂ

variable {E F : Type}

namespace Wing

def weight (a : Wing E) (u : E) : ℂ := (a.ink u).val

def receive (a : Wing E) (s : ℝ) (y : V 3) : Dial E :=
  ⟨fun _ => s, a.time, a.pos, fun _ => y, a.ink⟩

def send (b : Wing F) (t : ℝ) (x : V 3) : Dial F :=
  ⟨b.time, fun _ => t, fun _ => x, b.pos, b.ink⟩

def joint (a : Wing E) (b : Wing F) : Dial (E × F) :=
  ⟨fun z => b.time z.2, fun z => a.time z.1, fun z => a.pos z.1, fun z => b.pos z.2,
    fun z => (a.ink z.1).combine (· * ·) (b.ink z.2)⟩

omit [Scale]

theorem joint_weight (a : Wing E) (b : Wing F) (z : E × F) :
    (a.joint b).weight z = a.weight z.1 * b.weight z.2 := by
  simp only [joint,Dial.weight,weight,Note.combine,Note.val,cis_add,smul_eq_mul]
  exact mul_mul_mul_comm ..

theorem joint_line (a : Wing E) (b : Wing F) (K : Feed) (z : E × F) :
    (a.joint b).line K z = (a.weight z.1 * b.weight z.2) •
      K (b.time z.2) (a.time z.1) (a.pos z.1) (b.pos z.2) := by
  rw [Dial.line,joint_weight]
  rfl

def bare (t : ℝ) : Wing (V 3) := ⟨fun _ => t,id,fun _ => ⟨0,1⟩⟩

theorem bare_weight (t : ℝ) (x : V 3) : (bare t).weight x = 1 := by
  simp [bare, weight, Note.val]

end Wing

abbrev OpenInk (a : Hy (Wing E)) (u : Hy E) := Active a.weight u

variable {a : Hy (Wing E)} {b : Hy (Wing F)} {z : Hy (E × F)}

omit [Scale] in
theorem lit_joint :
    Lit (a.joint b) z ↔ OpenInk a z.1 ∧ OpenInk b z.2 := by
  simp only [Lit, OpenInk, Active, Wing.joint_weight, mul_ne_zero_iff, ev_and]

abbrev InkOn (a : Hy (Wing E)) (u : Hy E) := OpenInk a u ∧ Inside (a.pos u)

omit [Scale] in
theorem Printed.joint (h : Printed (a.joint b) z) : InkOn a z.1 ∧ InkOn b z.2 :=
  let ⟨x,y⟩ := lit_joint.mp h.lit
  ⟨⟨x,h.left⟩, y,h.right⟩

theorem Modest.complex_mul {x y : Hy ℂ} (hx : Modest x) (hy : Modest y) : Modest (x*y) := by
  simp only [Modest,norm_mul]
  exact (hx.out.mul hy.out).trans (.of_ev_eq (.of_forall (one_mul _)))

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

structure ClearInk (a : Hy (Wing E)) : Prop where
  ct : Ev (Continuous a.weight)
  spot (u : Hy E) : Nearby (OpenInk a) u → Ev (ContinuousAt a.time u ∧ ContinuousAt a.pos u)
  small : SmallSet (InkOn a)
  modest (u : Hy E) : InkOn a u → Modest (a.weight u)

namespace ClearInk

variable (h : ClearInk a)
include h

theorem receive (s : Hy ℝ) (y : Hy (V 3)) : Clear (a.receive s y) :=
  ⟨h.ct,fun _ g => (h.spot _ g).mono fun t =>
    continuousAt_const.prodMk (t.1.prodMk (t.2.prodMk continuousAt_const)),
   h.small.subset fun _ g => ⟨g.lit,g.left⟩,fun _ g => h.modest _ ⟨g.lit,g.left⟩⟩

theorem send (t : Hy ℝ) (x : Hy (V 3)) : Clear (a.send t x) :=
  ⟨h.ct,fun _ g => (h.spot _ g).mono fun t =>
    t.1.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk t.2)),
   h.small.subset fun _ g => ⟨g.lit,g.right⟩,fun _ g => h.modest _ ⟨g.lit,g.right⟩⟩

theorem joint (g : ClearInk b) : Clear (a.joint b) where
  ct := filter_all _ => (((¡h.ct).comp continuous_fst).mul ((¡g.ct).comp continuous_snd)).congr
    (fun z => (Wing.joint_weight a b z).symm)
  spot z t := by
    have l : Nearby (OpenInk a) z.1 :=
      t.image (f:=Prod.fst) (.of_forall (by intro; exact continuousAt_fst)) fun _ p =>
        (lit_joint.mp p).1
    have r : Nearby (OpenInk b) z.2 :=
      t.image (f:=Prod.snd) (.of_forall (by intro; exact continuousAt_snd)) fun _ p =>
        (lit_joint.mp p).2
    filter_upwards [h.spot _ l, g.spot _ r] with _ hl hr
    exact (hr.1.comp continuousAt_snd).prodMk ((hl.1.comp continuousAt_fst).prodMk
      ((hl.2.comp continuousAt_fst).prodMk (hr.2.comp continuousAt_snd)))
  small := (h.small.prod g.small).subset fun _ => Printed.joint
  modest z p :=
    ((h.modest _ p.joint.1).complex_mul (g.modest _ p.joint.2)).congr
      (.of_forall (Wing.joint_weight a b z).symm)

omit h in
theorem bare (t : Hy ℝ) : ClearInk (.bare t) where
  ct := .of_forall (continuous_const.congr fun _ => (Wing.bare_weight ..).symm)
  spot _ _ := .of_forall ⟨continuousAt_const,continuousAt_id⟩
  small := .origin fun _ p => .unit p.2
  modest _ _ := (Modest.const 1).congr (.of_forall (Wing.bare_weight ..).symm)

end ClearInk

variable {K : Hy Feed}

structure Threaded (a : Hy (Wing E)) (b : Hy (Wing F)) (K : Hy Feed) (u : Hy E) (v : Hy F) :
    Prop where
  left : Live (a.weight u)
  right : Live (b.weight v)
  live : Live (K (b.time v) (a.time u) (a.pos u) (b.pos v))

namespace Reads

variable (h : Reads (a.joint b) K) (hx : ClearInk a) (hy : ClearInk b)
include h hx hy

theorem threaded {u : Hy E} {v : Hy F} (hv : Live ((a.joint b).line K (u,v))) :
    Threaded a b K u v := by
  have p := h.printed _ hv.nz
  have j := (hv.scalar (h.modestK _ p.lit)).congr (.of_forall (Wing.joint_weight a b (u,v)))
  exact ⟨j.scalar (hy.modest _ p.joint.2), j.vector (hx.modest _ p.joint.1),
    hv.vector (h.modest _ p)⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

theorem receive (hv : Live ((a.joint b).read K)) :
    ∃ (u : Hy E) (v : Hy F), Threaded a b K u v ∧
      Live ((a.receive (b.time v) (b.pos v)).read K) := by
  obtain ⟨v,hl⟩ := h.contained.at_right hv
  obtain ⟨u,j⟩ := (h.contained.swap.slice v).live hl
  refine ⟨u,v,h.threaded hx hy j,Live.vector (hl.congr ?_) (hy.modest _ (h.printed _ j.nz).joint.2)⟩
  exact filter_all _ => by
    rw [Dial.read, ← intV_smul]
    refine congrArg _ (funext fun x => ?_)
    rw [Wing.joint_line,mul_smul,smul_comm]
    rfl

theorem send (hv : Live ((a.joint b).read K)) :
    ∃ (u : Hy E) (v : Hy F), Threaded a b K u v ∧
      Live ((b.send (a.time u) (a.pos u)).read K) := by
  obtain ⟨u,hl⟩ := h.contained.at_left hv
  obtain ⟨v,j⟩ := (h.contained.slice u).live hl
  refine ⟨u,v,h.threaded hx hy j,Live.vector (hl.congr ?_) (hx.modest _ (h.printed _ j.nz).joint.1)⟩
  exact filter_all _ => by
    rw [Dial.read, ← intV_smul]
    refine congrArg _ (funext fun y => ?_)
    rw [Wing.joint_line,mul_smul]
    rfl

end Reads

/-! ## Peeling off a boundary step -/

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem peel_wing (T : Mtx →L[ℝ] Mtx →L[ℝ] Mtx) {f : Hy (E → Mtx)}
    {g : Hy (E → V 3 → Mtx)} {b : Hy (V 3 → Mtx)} (h : Live (intV f))
    (hg : Contained (Function.uncurry g))
    (hc : Ev (Continuous b)) (hm : ∀ w : Hy (V 3), Modest (b w))
    (comm : ∀ B : Mtx, ∀ m : E → Mtx, T B (intV m) = intV (fun z => T B (m z)))
    (eqn : ∀ z : Hy E, Ev (f z = intV (fun w => T (b w) (g z w)))) :
    ∃ w : Hy (V 3), Live (intV (fun z => g z w)) := by
  let m : Hy (E × V 3 → Mtx) := fun z => T (b z.2) (g z.1 z.2)
  have t : Contained m :=
    ⟨hg.small.subset (fun _ hz => hz.mono ne_zero_of_map),
     filter_all _ => (T.continuous.comp ((¡hc).comp continuous_snd)).clm_apply ¡hg.ct⟩
  have hf : Ev (∀ z, f z = intV (fun w => m (z,w))) := ev_forall.mpr eqn
  have l : Live (intV m) := h.congr (filter_all _ =>
    (congrArg _ (funext ¡hf)).trans (intV_prod ¡t.integrable).symm)
  obtain ⟨w,hv⟩ := t.at_right l
  exact ⟨w, Live.right T (hm w) (hv.congr (.of_forall (comm (b w) (fun z => g z w)).symm))⟩

namespace ClearInk

variable [Scene] (h : ClearInk a)
    {s t τ : Hy ℝ} {x y : Hy (V 3)} {L : Hy SpK} {m : Hy Band} {imp : Hy Bool}
    (hm : Mask 0.49 m)
include h hm

theorem peel_receive (hv : Live ((a.receive s y).read K)) (g : Holds L)
    (hs : ∀ z : Hy E, OpenInk a z → Slot τ (a.time z))
    (he : ∀ z : Hy E, OpenInk a z →
      Ev (K s (a.time z) = (film.kernel m imp τ (a.time z)).comp L)) :
    ∃ w : Hy (V 3), Live ((a.receive τ w).read (film.kernel m imp)) := by
  have p : Solo (a.joint (.bare τ)) :=
    ⟨h.joint (.bare τ),fun z v => hs z.1 (lit_joint.mp v).1⟩
  refine peel_wing mix.flip (g := fun z w => (a.receive τ w).line (film.kernel m imp) z)
    hv ?_ (g.nice.mono fun g => g.ct continuous_id continuous_const)
    (fun w => g.modest w y) (fun _ _ => intV_mul ..) ?_
  · convert (p.reads hm imp).contained using 1
    funext _ z
    rw [Wing.joint_line,Wing.bare_weight,mul_one]
    rfl
  · intro z
    change Ev (a.weight z • K s (a.time z) (a.pos z) y = intV (fun w =>
      (a.weight z • film.kernel m imp τ (a.time z) (a.pos z) w) * L w y))
    filter_upwards [ev_imp.mpr (he z)] with _ he
    simp only [smul_mul_assoc,intV_smul]
    by_cases e : a.weight z = 0
    · simp [e]
    rw [he e]
    rfl

theorem peel_send (hv : Live ((a.send t x).read K)) (g : Holds L)
    (hs : ∀ z : Hy E, OpenInk a z → Slot (a.time z) τ)
    (he : ∀ z : Hy E, OpenInk a z →
      Ev (K (a.time z) t = L.comp (film.kernel m imp (a.time z) τ))) :
    ∃ w : Hy (V 3), Live ((a.send τ w).read (film.kernel m imp)) := by
  have p : Solo ((Wing.bare τ).joint a) :=
    ⟨(bare τ).joint h,fun z v => hs z.2 (lit_joint.mp v).2⟩
  refine peel_wing mix (g := fun z w => (a.send τ w).line (film.kernel m imp) z)
    hv ?_ (g.nice.mono fun g => g.ct continuous_const continuous_id)
    (fun w => g.modest x w) (fun _ _ => mul_intV ..) ?_
  · convert (p.reads hm imp).contained.swap using 1
    funext _ z
    rw [Wing.joint_line,Wing.bare_weight,one_mul]
    rfl
  · intro z
    change Ev (a.weight z • K (a.time z) t x (a.pos z) = intV (fun w =>
      L x w * (a.weight z • film.kernel m imp (a.time z) τ w (a.pos z))))
    filter_upwards [ev_imp.mpr (he z)] with _ he
    simp only [mul_smul_comm, intV_smul]
    by_cases e : a.weight z = 0
    · simp [e]
    rw [he e]
    rfl

end ClearInk
end

/-! ## Chain tests -/

namespace Reel

omit [Scale]
variable (R : Reel)

def ends (s t : ℝ) : Reel := {R with G := R.G.ends s t}

@[simp] theorem ends_orig : R.ends R.G.start R.G.stop = R := by
  simp [ends]

def feed (F : Sym) (s t : ℝ) := (R.ends s t).chain F

def headFeed (F : Sym) := F.kernel (R.M R.G.lo) (R.G.pulse R.imp R.G.lo)
def tailFeed (F : Sym) := F.kernel (R.M (R.G.hi-1)) (R.G.pulse R.imp (R.G.hi-1))

def next (t : ℝ) : ℝ := (R.G.ends 0 t).time (R.G.lo+1)
def prev (s : ℝ) : ℝ := (R.G.ends s 0).time (R.G.hi-1)

variable (s t : ℝ)

theorem head_eq :
    (R.ends s t).take R.G.lo =
      ⟨s,R.next t,R.G.pulse R.imp R.G.lo,R.M R.G.lo⟩ := by
  simp [take, ends, next, Grid.ends_time]

theorem tail_eq (h : R.G.lo < R.G.hi) :
    (R.ends s t).take (R.G.hi-1) =
      ⟨R.prev s,t,R.G.pulse R.imp (R.G.hi-1),R.M (R.G.hi-1)⟩ := by
  have h1 : R.G.hi-1 ≠ R.G.hi := by omega
  have h2 : R.G.hi-1+1 = R.G.hi := by omega
  simp [take, ends, prev, h2, Grid.ends_time, h.ne', h1]

theorem init_eq (t' : ℝ) (F : Sym) :
    (R.ends s t).strip F R.G.lo (R.G.hi-1) =
      (R.ends s t').strip F R.G.lo (R.G.hi-1) :=
  stack_congr _ _ _ _ fun i hi => by
    have ⟨_,h⟩ := Finset.mem_Ico.mp hi
    simp [tap,take,ends,Grid.ends_time, show i ≠ R.G.hi by omega,
      show i + 1 ≠ R.G.hi by omega]

theorem rest_eq (s' : ℝ) (F : Sym) :
    (R.ends s t).strip F (R.G.lo+1) R.G.hi =
      (R.ends s' t).strip F (R.G.lo+1) R.G.hi :=
  stack_congr _ _ _ _ fun i hi => by
    have ⟨h,_⟩ := Finset.mem_Ico.mp hi
    simp [tap,take,ends,Grid.ends_time, show i ≠ R.G.lo by omega,
      show i + 1 ≠ R.G.lo by omega]

end Reel

variable [Scene] {R : Hy Reel} {s t : Hy ℝ}

namespace Runs
variable (h : Runs (R.ends s t))
include h

theorem headReady :
    Ready 0.49 ⟨s,R.next t,R.G.pulse R.imp R.G.lo,R.M R.G.lo⟩ := by
  simp only [← Reel.head_eq]
  exact h.ready h.lo

theorem tailReady :
    Ready 0.49 ⟨R.prev s,t,R.G.pulse R.imp (R.G.hi-1),R.M (R.G.hi-1)⟩ :=
  ⟨filter_all _ => by
      exact Eq.mp (congrArg (fun a : Take => room.Slot a.s a.t) (R.tail_eq s t ¡h.lt))
        ¡(h.ready h.last).slot,
    (h.ready h.last).mask⟩

omit h in
theorem only_head (ho : One R) :
    Ev (R.feed film s t = R.headFeed film s (R.next t)) :=
  (One.chain (R := R.ends s t) ho).mono fun he =>
    he.trans (congrArg (·.tap film) (R.head_eq s t))

omit h in
theorem only_tail (ho : One R) :
    Ev (R.feed film s t = R.tailFeed film (R.prev s) t) :=
  filter_all _ => (¡(One.chain_last (R := R.ends s t) ho)).trans
    (congrArg (·.tap film) (R.tail_eq s t (Nat.lt_of_succ_le (¡ho).le)))

theorem many_head (hm : Many R) (s' : Hy ℝ) :
    Ev (R.feed film s t =
      ((R.ends s' t).strip film (R.G.lo+1) R.G.hi).comp (R.headFeed film s (R.next t))) :=
  (h.first hm).mono fun he => he.trans
    (congr (congrArg SpK.comp (R.rest_eq s t s' film))
      (congrArg (·.tap film) (R.head_eq s t)))

theorem many_tail (hm : Many R) (t' : Hy ℝ) :
    Ev (R.feed film s t = (R.tailFeed film (R.prev s) t).comp
      ((R.ends s t').strip film R.G.lo (R.G.hi-1))) :=
  filter_all _ => (¡(h.final hm)).trans
    (congr (congrArg SpK.comp (congrArg (·.tap film) (R.tail_eq s t ¡h.lt)))
      (R.init_eq s t t' film))

end Runs

variable {E : Type} [NormedAddCommGroup E]

structure Loads (D : Hy (Dial E)) (R : Hy Reel) : Prop extends Clear D where
  runs (z : Hy E) : Lit D z → Runs (R.ends (D.s z) (D.t z))

namespace Loads

variable {D : Hy (Dial E)} (h : Loads D R)
include h

theorem reads : Reads D (R.feed film) where
  toClear := h.toClear
  modestK z g := (h.runs z g).holds.modest _ _
  printed z g :=
    let ⟨l,k⟩ := active_line g
    let ⟨x,y⟩ := ev_and.mp (filter_all _ => (¡(h.runs z l).holds.nice).support ¡k)
    ⟨l,inside_disk x,inside_disk y⟩
  ctK z g := by
    obtain ⟨p,_,l⟩ := g Set.univ (.of_forall Filter.univ_mem)
    have w := well (G:=R.G) (.const 0) (h.runs p l).allows
    have f : Ev ((R.G.ends (D.s z) (D.t z)).Fits room) :=
      (g.image (R := fun q => Ev ((R.G.ends q.1 q.2.1).Fits room)) (h.spot z g)
        (fun y v => (h.runs y v).good.fits)).closed (.of_forall
          ((R.G.closed_fits room).preimage (continuous_fst.prodMk continuous_snd.fst)))
          fun _ x => x
    exact filter_all _ => ((¡w).chain R.imp ¡f (D.x z) (D.y z)).continuousAt.comp
      (f := fun v : Args => ((v.1,v.2.1),v.2.2)) (x:=D.args z)
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).continuousAt

end Loads

variable [MeasureSpace E]

structure Loaded (D : Hy (Dial E)) (R : Hy Reel) : Prop extends Loads D R where
  live : Live (D.read (R.feed film))

def Took (D : Hy (Dial E)) (m : Hy Band) (imp : Hy Bool) : Prop :=
  Solo D ∧ Live (D.read (film.kernel m imp))

namespace Loaded

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {a : Hy (Wing E)} {x y : Hy (V 3)}

theorem send (h : Loaded (a.send t x) R) (hc : ClearInk a) :
    ∃ w : Hy (V 3), Took (a.send (R.next t) w) (R.M R.G.lo) (R.G.pulse R.imp R.G.lo) := by
  obtain ⟨z,l,_⟩ := h.reads.live h.live
  have g := h.runs z l.lit
  have sl (u : Hy E) (v : OpenInk a u) : Slot (a.time u) (R.next t) :=
    (h.runs u v).headReady.slot
  have so (w : Hy (V 3)) : Solo (a.send (R.next t) w) := ⟨hc.send ..,sl⟩
  rcases g.cases with ho|hm
  · have e : Ev (∀ s, R.feed film s t = R.headFeed film s (R.next t)) :=
      ev_forall.mpr fun _ => Runs.only_head ho
    exact ⟨x,so x,h.live.congr (filter_all _ => intV_congr fun u =>
      congrArg (fun k : SpK => a.weight u • k x (a.pos u)) ((¡e) (a.time u)))⟩
  · obtain ⟨w,d⟩ := hc.peel_send g.headReady.mask h.live (g.strip hm.tail) sl
      (fun u v => (h.runs u v).many_head hm (a.time z))
    exact ⟨w,so w,d⟩

theorem receive (h : Loaded (a.receive s y) R) (hc : ClearInk a) :
    ∃ w : Hy (V 3),
      Took (a.receive (R.prev s) w) (R.M (R.G.hi-1)) (R.G.pulse R.imp (R.G.hi-1)) := by
  obtain ⟨z,l,_⟩ := h.reads.live h.live
  have g := h.runs z l.lit
  have sl (u : Hy E) (v : OpenInk a u) : Slot (R.prev s) (a.time u) :=
    (h.runs u v).tailReady.slot
  have so (w : Hy (V 3)) : Solo (a.receive (R.prev s) w) := ⟨hc.receive ..,sl⟩
  rcases g.cases with ho|hm
  · have e : Ev (∀ t, R.feed film s t = R.tailFeed film (R.prev s) t) :=
      ev_forall.mpr fun _ => Runs.only_tail ho
    exact ⟨y,so y,h.live.congr (filter_all _ => intV_congr fun u =>
      congrArg (fun k : SpK => a.weight u • k (a.pos u) y) ((¡e) (a.time u)))⟩
  · obtain ⟨w,d⟩ := hc.peel_receive g.tailReady.mask h.live (g.strip hm.init) sl
      (fun u v => (h.runs u v).many_tail hm (a.time z))
    exact ⟨w,so w,d⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {b : Hy (Wing F)}
    (h : Loaded (a.joint b) R) (hx : ClearInk a) (hy : ClearInk b)
include h hx hy

theorem pick_receive :
    ∃ (u : Hy E) (v : Hy F), Threaded a b (R.feed film) u v ∧
      Loaded (a.receive (b.time v) (b.pos v)) R := by
  obtain ⟨u,v,p,l⟩ := h.reads.receive hx hy h.live
  exact ⟨u,v,p,⟨hx.receive .., fun z hz =>
    h.runs (z,v) (lit_joint.mpr ⟨hz,p.right.nz⟩)⟩,l⟩

theorem pick_send :
    ∃ (u : Hy E) (v : Hy F), Threaded a b (R.feed film) u v ∧
      Loaded (b.send (a.time u) (a.pos u)) R := by
  obtain ⟨u,v,p,l⟩ := h.reads.send hx hy h.live
  exact ⟨u,v,p,⟨hy.send .., fun z hz =>
    h.runs (u,z) (lit_joint.mpr ⟨p.left.nz,hz⟩)⟩,l⟩

end Loaded

/-! ## Pinning an endpoint -/

omit [Scale] [Scene] [NormedAddCommGroup E] in
theorem Dial.read_sum (D : Dial E) {ι : Type} (s : Finset ι) (K : ι → Feed) :
    D.read (∑ i ∈ s, K i) = ∑ i ∈ s, D.read (K i) := by
  unfold Dial.read
  rw [← map_sum]
  refine congrArg _ (funext fun _ => ?_)
  simp only [Dial.line, raw, Finset.sum_apply, Finset.smul_sum]

theorem Loaded.pin {D : Hy (Dial E)} (h : Loaded D R)
    {i : Hy ℕ} (hi : Member R i) : ∃ n : Hy Label, Loaded D (R.pin i 0.49 n) := by
  have f : Ev (R.feed film = ∑ n ∈ catalog 0.49, (R.pin i 0.49 n).feed film) := by
    simp only [funext_iff, Finset.sum_apply]
    refine ev_forall.mpr fun s => ev_forall.mpr fun t => ?_
    simp only [← Finset.sum_apply, ← funext_iff]
    simp only [Finset.sum_apply]
    exact pin_partition (R := R.ends s t) trace_pos hi
  obtain ⟨n,_,l⟩ := Live.sum (catalog_small 0.49) (h.live.congr
    (filter_all _ => (congrArg _ ¡f).trans (Dial.read_sum ..)))
  exact ⟨n,⟨h.toClear,fun z g =>
    (h.runs z g).pin _ trace_pos (.of_forall le_rfl) _⟩,l⟩

def Smudge (m : Hy Band) : Prop := ∃ p : Hy Phase, Stained 0.49 p m

omit [Scale] [Scene] in
theorem smudge_pin (R : Hy Reel) (i : Hy ℕ) (n : Hy Label) :
    Smudge ((R.pin i 0.49 n).M i) := by
  refine ⟨mark n,?_⟩
  simp only [Reel.pin, Reel.trim, Pi.mul_apply, markAt, Masks.put_eq]
  exact Stained.pin ..

omit [Scale] [Scene] in
theorem Smudge.pin {i : Hy ℕ} (h : Smudge (R.M i)) (j : Hy ℕ) (n : Hy Label) :
    Smudge ((R.pin j 0.49 n).M i) :=
  let ⟨p,g⟩ := h
  ⟨p,g.mul_right _⟩

variable [NormedSpace ℝ E]

/-- A stationary test can be made with this dial and will witness a gate
in the cell of the reference gate `q`. Times need not coincide. -/
def Recording (e : Hy ℝ) (D : Hy (Dial E)) (q : Hy Phase) : Prop :=
  ∀ {p d : Hy ℝ}, FeeDial e p d D →
    ∃ (z : Hy E) (q' : Hy Phase), Echo e p D z q' ∧ Tie e (0.49*e) q q'

variable {x y : Hy (V 3)} {e : Hy ℝ} {q : Hy Phase} {w : Hy Thread}

namespace Trip
variable (h : Trip (R.ends s t) x y w) (g : Runs (R.ends s t))
include h g

theorem head :
    Passes ⟨s,R.next t,R.G.pulse R.imp R.G.lo,R.M R.G.lo⟩ (w R.G.lo) := by
  simp only [← Reel.head_eq]
  exact h.path.pass g.lo

theorem tail :
    Passes ⟨R.prev s,t,R.G.pulse R.imp (R.G.hi-1),R.M (R.G.hi-1)⟩ (w (R.G.hi-1)) :=
  filter_all _ => Eq.mp (congrArg (fun a => Take.gate a film (w (R.G.hi-1)))
    (R.tail_eq s t ¡g.lt)) ¡(h.path.pass g.last)

omit h g in
theorem start :
    Ev (((R.ends s t).walk film w).first (R.ends s t).G =
      entry film s (R.next t) (w R.G.lo)) :=
  .of_forall (congrArg (fun a : Take => entry film a.s a.t (w R.G.lo)) (R.head_eq s t))

theorem finish :
    Ev (((R.ends s t).walk film w).last air (R.ends s t).G =
      exit film (R.prev s) t (w (R.G.hi-1))) :=
  filter_all _ => (¡(h.path.last g)).trans (congrArg (fun a : Take =>
    exit film a.s a.t (w (R.G.hi-1))) (R.tail_eq s t ¡g.lt))

end Trip

variable [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {a : Hy (Wing E)}

theorem Took.recording {T : Hy Take} {D : Hy (Dial E)} (h : Took D T.m T.imp)
    (g : Ready 0.49 T) (hg : Passes T q) (hp : Pitch e q.2) (hs : Smudge T.m) :
    Recording e D q := by
  obtain ⟨m,v⟩ := hs
  intro p d f
  obtain ⟨z,q',hg',l⟩ := h.1.test
    (v.tune trace_pos hp (v.passes hg) g.fine.mask T.imp) f h.2
  exact ⟨z,q',l,(v.passes hg).tie trace_pos hp (v (hg'.mono (·.mask)))⟩

namespace Loaded

variable {D : Hy (Dial E)}

theorem ends_member (h : Loaded D R) :
    Member R R.G.lo ∧ Member R (R.G.hi-1) :=
  let ⟨z,l,_⟩ := h.reads.live h.live
  let g := h.runs z l.lit
  ⟨g.lo,g.last⟩

theorem record_send {s' t' : Hy ℝ} {x' y' : Hy (V 3)} (h : Loaded (a.send t x) R)
    (hc : ClearInk a)
    (m : Trip (R.ends s' t') x' y' w) (g : Runs (R.ends s' t')) (hs : Smudge (R.M R.G.lo)) :
    ∃ (e : Hy ℝ) (z : Hy (V 3)),
      Probe e s' (R.next t') (w R.G.lo) ∧
      Recording e (a.send (R.next t) z) (w R.G.lo) := by
  obtain ⟨z,l⟩ := h.send hc
  obtain ⟨e,k⟩ := g.headReady.probe (m.head g)
  exact ⟨e,z,k,l.recording
    (T:=⟨s',R.next t',R.G.pulse R.imp R.G.lo,R.M R.G.lo⟩) g.headReady (m.head g) k.pitch hs⟩

/-- Send test with point receiver. -/
theorem route (h : Loaded (a.send t x) R) (hc : ClearInk a) :
    ∃ (u : Hy E) (w : Hy Thread) (e : Hy ℝ) (z : Hy (V 3)),
      Live (a.weight u) ∧
      Trip (R.ends (a.time u) t) x (a.pos u) w ∧
      Probe e (a.time u) (R.next t) (w R.G.lo) ∧
      Recording e (a.send (R.next t) z) (w R.G.lo) := by
  obtain ⟨n,k⟩ := h.pin h.ends_member.1
  obtain ⟨u,l,o,v⟩ := k.reads.live k.live
  have g := k.runs u l.lit
  obtain ⟨w,m⟩ := g.trip v
  obtain ⟨e,z,b,r⟩ := k.record_send hc m g (smudge_pin ..)
  exact ⟨u,w,e,z,o,Trip.unpin (i:=R.G.lo) (a:=0.49) (n:=n) m,b,r⟩

theorem record_receive (h : Loaded (a.receive s y) R) (hc : ClearInk a)
    (m : Trip (R.ends s t) x y w) (g : Runs (R.ends s t)) (hs : Smudge (R.M (R.G.hi-1))) :
    ∃ (e : Hy ℝ) (z : Hy (V 3)),
      Probe e (R.prev s) t (w (R.G.hi-1)) ∧
      Recording e (a.receive (R.prev s) z) (w (R.G.hi-1)) := by
  obtain ⟨z,l⟩ := h.receive hc
  obtain ⟨e,k⟩ := g.tailReady.probe (m.tail g)
  exact ⟨e,z,k,l.recording (T:=⟨R.prev s,t,R.G.pulse R.imp (R.G.hi-1),R.M (R.G.hi-1)⟩)
    g.tailReady (m.tail g) k.pitch hs⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {b : Hy (Wing F)}

/-- Through trace with independent recordings at the two ends.
The receiving test is against the same opposite step time as in the trip;
the sending test is not required to have that property. -/
theorem duet (h : Loaded (a.joint b) R) (hx : ClearInk a) (hy : ClearInk b) :
    ∃ (u : Hy E) (v : Hy F) (w : Hy Thread),
      Live (a.weight u) ∧ Live (b.weight v) ∧
      Trip (R.ends (b.time v) (a.time u)) (a.pos u) (b.pos v) w ∧
      (∃ (e : Hy ℝ) (z : Hy (V 3)),
        Probe e (R.prev (b.time v)) (a.time u) (w (R.G.hi-1)) ∧
        Recording e (a.receive (R.prev (b.time v)) z) (w (R.G.hi-1))) ∧
      (∃ (e t : Hy ℝ) (z : Hy (V 3)),
        Probe e (b.time v) (R.next (a.time u)) (w R.G.lo) ∧
        Recording e (b.send t z) (w R.G.lo)) := by
  obtain ⟨n,k⟩ := h.pin h.ends_member.1
  let S : Hy Reel := R.pin R.G.lo 0.49 n
  obtain ⟨p,l⟩ := k.pin (i:=R.G.hi-1) h.ends_member.2
  obtain ⟨u,v,j,jx⟩ := l.pick_receive hx hy
  obtain ⟨u',_,_,jy⟩ := l.pick_send hx hy
  have g := jx.runs u j.left.nz
  obtain ⟨w,m⟩ := g.trip j.live
  have m' := Trip.unpin (R := S.ends (b.time v) (a.time u)) (i:=R.G.hi-1) (a:=0.49) (n:=p) m
  refine ⟨u,v,w,j.left,j.right, Trip.unpin (i:=R.G.lo) (a:=0.49) (n:=n) m',
    jx.record_receive hx m g (smudge_pin S _ p), ?_⟩
  obtain ⟨e,z,j⟩ := jy.record_send hy m g
    (Smudge.pin (R:=S) (smudge_pin R _ n) _ p)
  exact ⟨e,R.next (a.time u'),z,j⟩

end Loaded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
