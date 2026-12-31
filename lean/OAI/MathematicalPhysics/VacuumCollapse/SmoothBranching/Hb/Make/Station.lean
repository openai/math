module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Observation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make.Kit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Setting a bridge

Preparation for metrics (`SkillAPI`). Fix the geometry for a return in an
affine cut: including a branch for reading the rotation of a screen frame.
Combine with the recipe for the bridge chart. We get a setting which
continues from protected metric data, is local, and has suitable format for
computability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
open scoped Snappy

open Bichar hiding Phase

open SmoothBranching.Extensions

open Seam Spin

/-! ## Reading a turn on a patch -/

def test (q : ℚ) (z : ℂ) := (cis (-q) * z).re

def angle (q : ℚ) (z : ℂ) :=
  q + Real.arctan ((cis (-q) * z).im / test q z)

lemma cont_test (q) : Continuous (test q) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

lemma cd_angle {q z} (h : 0 < test q z) {n : ℕ∞ω} : ContDiffAt ℝ n (angle q) z := by
  have hc : ContDiffAt ℝ n (fun z : ℂ => cis (-q) * z) z :=
    contDiffAt_const.mul contDiffAt_id
  have hd := (Complex.imCLM.contDiff.contDiffAt.comp z hc).div
    (Complex.reCLM.contDiff.contDiffAt.comp z hc) h.ne'
  exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z hd : _)

lemma cis_angle {q z} (h : 0 < test q z) (hu : ‖z‖ = 1) : cis (angle q z) = z := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (cis (-q) * z).re from h)))
  have hz : ‖cis (-q) * z‖ = 1 := by rw [norm_mul, norm_cis, hu, one_mul]
  rw [angle, test, ← Complex.tan_arg, Real.arctan_tan hl hr, cis_add, cis_arg hz,
    ← mul_assoc, ← cis_add, add_neg_cancel, cis_zero, one_mul]

lemma exists_test {z} (hu : ‖z‖ = 1) : ∃ q, 0 < test q z := by
  have hc : Continuous (fun t => (cis (-t) * z).re) :=
    Complex.continuous_re.comp (((contDiff_cis (m := 1)).continuous.comp
      continuous_id.neg).mul continuous_const)
  have hz : 0 < (cis (-z.arg) * z).re := by
    nth_rw 2 [← cis_arg hu]
    rw [← cis_add, neg_add_cancel, cis_zero, Complex.one_re]
    exact zero_lt_one
  exact Rat.denseRange_cast.mem_nhds ((hc.tendsto z.arg) (lt_mem_nhds hz))

/-! ## Getting a return datum -/

structure Post where
  face : Face
  p : ℝ
  pos : 0 < p
  keep : Set (V 4)
  compact : IsCompact keep

namespace Post

variable (d : Post)

abbrev cut := Seam.cut d.face
abbrev enter := pilot d.face
def leave (g : Met) (x : Phase) := pRay g 0 (d.enter x) d.p

def field (g : Met) (t : ℝ) (y : Bichar.Phase) := std d.face.1 (g (tx t y.1)) y.2

def twist (g : Met) (x : Phase) :=
  Spin.ratio (g (tx d.p (d.leave g x).1))
    (d.field g d.p (d.leave g x))
    (moved g 0 (d.enter x) d.p (d.field g 0 (d.enter x)))

def data (q : ℚ) (g : Met) : Datum :=
  fun x => (hop d.cut d.p g x, angle q (d.twist g x))

def Clean (g : Met) : Prop :=
  ∀ z ∈ d.keep, Regular g z ∧ ContDiffAt ℝ 60 g z

def Edge (g : Met) (x : Phase) : Prop :=
  Through g (interior d.keep) 0 (d.enter x) d.p ∧ d.cut.Valid (d.leave g x)

def Safe (q : ℚ) (g : Met) (x : Phase) : Prop :=
  d.Edge g x ∧ 0 < test q (d.twist g x)

lemma leave' (g x) : d.leave g x = normed (ray g 0 (d.cut.ofChart x) d.p) :=
  pRay_normed ..

lemma hop (g x) : hop d.cut d.p g x = d.cut.chart (d.leave g x) := by
  rw [leave', Cut.seam_chart_normed]; rfl

variable {d} {q : ℚ} {g g' : Met} {x : Phase}

lemma Clean.germ (h : d.Clean g) (he : ∀ z ∈ d.keep, g =ᶠ[𝓝 z] g') : d.Clean g' :=
  fun z hz => ⟨(h z hz).1.congr (he z hz).symm, (h z hz).2.congr_of_eventuallyEq (he z hz).symm⟩

lemma Safe.germ (h : d.Safe q g x) (he : ∀ z ∈ d.keep, g =ᶠ[𝓝 z] g') :
    d.Safe q g' x ∧ d.data q g x = d.data q g' x := by
  obtain ⟨hu, hv⟩ := h.1
  have he : ∀ z ∈ interior d.keep, g' =ᶠ[𝓝 z] g := fun z hz => (he z (interior_subset hz)).symm
  obtain ⟨hu',hr⟩ := hu.congr he
  have hl : d.leave g' x = d.leave g x := congrArg normed hr
  have hend : tx d.p (d.leave g x).1 ∈ interior d.keep := hu.finish
  have ht : d.twist g' x = d.twist g x := by
    simp only [twist, field, hl, (he _ hu.start).self_of_nhds, (he _ hend).self_of_nhds,
      moved_congr hu he]
  refine ⟨⟨⟨hu', hl.symm ▸ hv⟩, ht.symm ▸ h.2⟩, ?_⟩
  simp only [data, hop, hl, ht]

lemma Edge.through (h : d.Edge g x) :
    Through g (interior d.keep) 0 (d.cut.ofChart x) d.p :=
  through_normed.mp h.1

lemma Edge.valid (h : d.Edge g x) : d.cut.Valid (ray g 0 (d.cut.ofChart x) d.p) :=
  Cut.seam_valid_normed.mp ((d.leave' g x) ▸ h.2)

lemma Edge.contact (h : d.Edge g x) : ContactAt (Hb.hop d.cut d.p g) x :=
  Cut.contact_hop (there _ _) h.through.lives h.valid

lemma Edge.smooth (h : d.Edge g x) (hc : d.Clean g)
    {y} (hy : d.cut.Valid y) (hx : d.cut.chart y = x) :
    ContDiffAt ℝ 2 (fun z => ray g 0 z d.p) y := by
  have hu := h.through
  rw [← hx, hy.ofChart, through_rescale (inv_pos.mpr hy.pos)] at hu
  exact cd_phase (hu.lives.cd (by decide) (by decide)
    (fun t ht => (hc _ (interior_subset (hu.mem t ht))).2.of_le (by decide)))

lemma Edge.frame (h : d.Edge g x) [CurvatureAPI] :
    ‖d.twist g x‖ = 1 ∧ moved g 0 (d.enter x) d.p (d.field g 0 (d.enter x)) =
      rot (d.field g d.p (d.leave g x)) (d.twist g x) := by
  have hl := h.1.lives
  have h₀ := std_pos hl.start.1.sliced (Seam.axis_ne (pilot_valid d.face x))
  have h₁ := std_pos hl.finish.1.sliced (Seam.axis_ne h.2)
  have hm := (moved_pos hl h₀).rescale (inv_pos.mpr hl.rad_pos)
  exact ⟨h₁.norm_ratio hm, (h₁.rot_ratio hm).symm⟩

/-! ## Plot regularity -/

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {G : ι → E → Met} {G₀ : E → Met} {e : E}

lemma clean_near (hg : ∀ z ∈ d.keep, PlotAt 60 l G G₀ (e,z)) :
    ∀ᶠ y in l ×ˢ 𝓝 e, d.Clean (G y.1 y.2) := by
  apply d.compact.eventually_all
  intro z hz
  have t := freeze (hg _ hz).tends
  have t' : Tendsto (fun y => (y.1.1, y.1.2, y.2)) ((l ×ˢ 𝓝 e) ×ˢ 𝓝 z)
      (l ×ˢ 𝓝 (e,z)) := by
    rw [nhds_prod_eq]; exact tendsto_prodAssoc
  exact (t'.eventually (hg _ hz).eventually_regular).and
    (t.eventually_contDiffAt le_rfl (by decide))

lemma Safe.variation [CompleteSpace E] (h : d.Safe q (G₀ e) x)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hf : n ≠ ω)
    (hg : ∀ z ∈ d.keep, PlotAt (n+1) l G G₀ (e,z)) :
    TendsCAt n l (fun i z => d.data q (G i z.1) z.2) (fun z => d.data q (G₀ z.1) z.2) (e,x) ∧
      TendsCAt n l (fun i z => d.twist (G i z.1) z.2) (fun z => d.twist (G₀ z.1) z.2) (e,x) ∧
      ∀ᶠ y in l ×ˢ 𝓝 (e,x), d.Safe q (G y.1 y.2.1) y.2.2 := by
  obtain ⟨⟨hu, hv⟩, hp⟩ := h
  have hl := hu.lives
  have tp : Along (G₀ e) 0 (d.enter x) d.p (fun z => PlotAt (n+1) l G G₀ (e,z)) :=
    fun t ht => hg _ (interior_subset (hu.mem t ht))
  have t₀ : TendsCAt n l (fun _ y => d.enter y.2) (fun y => d.enter y.2) (e,x) :=
    tendsCAt_snd.post (cd_pilot _ _)
  have tin := tendsCAt_fst.prodMk
    ((tendsCAt_fixed (c := (0 : ℝ))).prodMk (t₀.prodMk (tendsCAt_fixed (c := d.p))))
  have t₁ : TendsCAt n l (fun i y => d.leave (G i y.1) y.2)
      (fun y => d.leave (G₀ y.1) y.2) (e,x) :=
    ((tin.andThen (hl.tends_param hn hf tp).1).post (cd_normed hl.finish.2) : _)
  have z₀ := ((tendsCAt_fixed (c := (0 : ℝ))).prodMk t₀.fst).post (txCLE 3).contDiff.contDiffAt
  have z₁ := ((tendsCAt_fixed (c := d.p)).prodMk t₁.fst).post (txCLE 3).contDiff.contDiffAt
  have g₀ := (tendsCAt_fst.prodMk z₀).andThen (tp.start.tends.of_le le_self_add)
  have g₁ := (tendsCAt_fst.prodMk z₁).andThen (tp.finish.tends.of_le le_self_add)
  have f₀ := (g₀.prodMk t₀.snd).post (contDiffAt_std hl.start.1.sliced
    (axis_ne (pilot_valid d.face x)))
  have f₁ := (g₁.prodMk t₁.snd).post (contDiffAt_std hl.finish.1.sliced (axis_ne hv))
  have fm := (tin.prodMk f₀).andThen (tends_moved_param hl hn hf tp _)
  have tt := (g₁.prodMk (f₁.prodMk fm)).post contDiff_ratio.contDiffAt
  refine ⟨?_, tt, ?_⟩
  · simp only [data, hop]
    exact ((t₁.post (sheet hv).chart).prodMk (tt.post (cd_angle hp)) : _)
  · have hu' := hu.eventually_param isOpen_interior
      (fun _ ht => (tp _ ht).of_le (add_le_add_left hn 1))
    exact (((tendsto_fst.prodMk tin.tendsto).eventually hu').and
      (t₁.tendsto.eventually hv.eventually)).and
        (((cont_test q).tendsto _).comp tt.tendsto |>.eventually (lt_mem_nhds hp))

lemma Safe.open (h : d.Safe q g x) (hc : d.Clean g) :
    ContDiffAt ℝ 25 (d.data q g) x ∧ ∀ᶠ y in 𝓝 x, d.Safe q g y := by
  obtain ⟨hd, -, he⟩ := h.variation (l := pure ()) (e := (0:ℝ)) (G₀ := fun _ => g)
    (show 1 ≤ (25 : ℕ∞ω) by decide) (by decide)
    (fun z hz => plotAt_const (((hc z hz).2.of_le (by decide)).comp (0,z) contDiffAt_snd)
      (by decide) (((continuous_snd.tendsto _).eventually (hc z hz).1.eventually).mono
        fun _ hy => hy.sliced))
  exact ⟨(freeze hd).contDiffAt,
    (tendsto_const_pure.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually he⟩

lemma build [CurvatureAPI] {p e blocks U}
    (h : AtBridge p g e blocks)
    (hr : Through g {z | ContDiffAt ℝ 60 g z} 0 e p)
    (hu : Through g (interior U) 0 e p) :
    ∃ d : Post, d.p = p ∧ d.keep ⊆ U ∧ d.Clean g ∧ d.cut.Valid e ∧
      ∃ q, d.Safe q g (d.cut.chart e) := by
  let K := event g 0 e '' uIcc 0 p
  have hk : IsCompact K :=
    isCompact_uIcc.image_of_continuousOn (fun t ht =>
      (h.lives.sub ht).base_deriv.continuousAt.continuousWithinAt)
  let V := {z | z ∈ U ∧ Regular g z ∧ ContDiffAt ℝ 60 g z}
  have hs : K ⊆ interior V := by
    rintro _ ⟨t, ht, rfl⟩
    have hz : ContDiffAt ℝ 60 g (event g 0 e t) := hr.mem t ht
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem (mem_interior_iff_mem_nhds.mp (hu.mem _ ht))
        ((h.lives.sub ht).finish.1.eventually.and (hz.eventually (by decide))))
  obtain ⟨W,hW,hi,hv⟩ := exists_compact_between hk isOpen_interior hs
  obtain ⟨i,b,hb⟩ := Cut.exists_valid_front (b := 0) h.lives.start.2
  let d : Post := ⟨(i,b),p,h.pos,W,hW⟩
  change (Seam.cut d.face).Valid e at hb
  have he : d.enter (d.cut.chart e) = e := (pilot_chart hb).trans (normed_eq h.unit)
  have hl : d.Edge g (d.cut.chart e) := by
    rw [Edge, leave, he, pRay, show d.p = p from rfl, h.fixed, normed_eq h.unit]
    exact ⟨⟨h.lives, fun _ ht => hi ⟨_,ht,rfl⟩⟩, hb⟩
  obtain ⟨q,hq⟩ := exists_test hl.frame.1
  have hv : W ⊆ V := hv.trans interior_subset
  exact ⟨d, rfl, fun _ hz => (hv hz).1, fun _ hz => (hv hz).2, hb, q, hl, hq⟩

end Post

/-! ## Preparing the kit -/

structure Station where
  d : Post
  q : ℚ
  r : Recipe

namespace Station

variable (s : Station)

abbrev data := s.d.data s.q

open scoped Classical in
/-- Outside the input we forget this angle, for locality. -/
def turn (g : Met) (x : Phase) :=
  if x ∈ s.r.kit.input then (s.data g x).2 else 0

lemma turn_eq {x} (hx : x ∈ s.r.kit.input) (g) :
    s.turn g x = (s.data g x).2 := by
  rw [turn, ite_eq_left hx]

structure Pass (g : Met) : Prop where
  clean : s.d.Clean g
  safe : ∀ x ∈ s.r.kit.input, s.d.Safe s.q g x
  kit : s.r.Admits (s.data g)

def setting : Setting where
  win := s.r.win
  face := s.d.face
  chart g := s.r.kit.chart (s.data g)
  turn := s.turn
  keep := s.d.keep
  pass := s.Pass

abbrev cell (g : Met) := s.setting.cell g

lemma eq_datum (g) : EqOn ((s.cell g).datum s.d.p g) (s.data g) s.r.kit.input :=
  fun _ hx => Prod.ext rfl (s.turn_eq hx g)

variable {s} {g g' : Met}
namespace Pass

variable (h : s.Pass g)
include h

lemma protects {x} (hx : x ∈ s.r.win.domain) : s.d.Edge g x :=
  (h.safe x (s.r.works.domain hx)).1

lemma valid : (s.cell g).Valid s.d.p g := by
  obtain ⟨ha, he⟩ := s.r.local_kit (s.eq_datum g)
  have hv := s.r.works.valid (ha.mpr h.kit) (fun x hx => (h.safe x hx).1.contact)
  rw [he] at hv
  exact ⟨s.d.pos, hv, h.kit.tests.clock_laws.asymptote,
    fun _ hx => ⟨(h.protects hx).through.lives, (h.protects hx).valid.pos⟩,
    fun _ hy => (h.protects hy.2.1).smooth h.clean (Cell.inside_iff.mp hy).1 rfl⟩

lemma input {u} (hu : ‖u‖ ≤ s.r.outer) : (s.cell g).chart.ray u ∈ s.r.kit.input :=
  s.r.works.domain (h.valid.chart.ray hu).1

lemma localized (he : ∀ z ∈ s.d.keep, g =ᶠ[𝓝 z] g') :
    s.Pass g' ∧ s.cell g = s.cell g' := by
  have hg x hx := (h.safe x hx).germ he
  obtain ⟨ha, hc⟩ := s.r.local_kit (fun x hx => (hg x hx).2)
  refine ⟨⟨h.clean.germ he, (fun x hx => (hg x hx).1), ha.mp h.kit⟩, ?_⟩
  have ht : s.turn g = s.turn g' := by
    funext x
    unfold turn
    split
    · next hx => exact congrArg Prod.snd (hg x hx).2
    · rfl
  simp only [cell, Setting.cell, setting, ht, hc]

lemma spins [CurvatureAPI] : (s.cell g).Spins s.d.p g := by
  intro u hu
  let x := (s.cell g).chart.ray u
  have hx : x ∈ s.r.kit.input := h.input (h.valid.outer hu)
  have hs := h.safe x hx
  let y := s.d.field g s.d.p ((s.cell g).dir ((s.cell g).chart.step u))
  have he : s.d.field g s.d.p (s.d.leave g x) = y :=
    congrArg _ (h.valid.seam hu)
  have ht : cis (s.turn g x) = s.d.twist g x := by
    rw [s.turn_eq hx]
    exact cis_angle hs.2 hs.1.frame.1
  let a := (s.cell g).chart.gauge u
  let b := (s.cell g).chart.gauge ((s.cell g).chart.step u)
  change moved g 0 (s.d.enter x) s.d.p (rot (s.d.field g 0 (s.d.enter x)) (cis a)) =
    rot (rot y (cis b)) (cis (a + s.turn g x - b))
  rw [moved_rot, hs.1.frame.2, he, ← ht, rot_rot, rot_rot, ← cis_add, ← cis_add,
      add_sub_cancel, add_comm]

end Pass

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {G : ι → E → Met} {G₀ : E → Met} {e : E}

/-- Sufficient order for the stencil part. -/
lemma Pass.persists (h : s.Pass (G₀ e)) (hg : ∀ z ∈ s.d.keep, PlotAt 60 l G G₀ (e,z)) :
    ∀ᶠ y in l ×ˢ 𝓝 e, s.Pass (G y.1 y.2) := by
  have t x hx := (h.safe x hx).variation (show 1 ≤ (24 : ℕ∞ω) by decide) (by decide)
    (fun z hz => (hg z hz).of_le (by decide))
  have hs : ∀ᶠ y in l ×ˢ 𝓝 e, ∀ x ∈ s.r.kit.input, s.d.Safe s.q (G y.1 y.2) x := by
    apply s.r.works.input.eventually_all
    intro x hx
    have ht := (t x hx).2.2
    rw [nhds_prod_eq] at ht
    exact tendsto_prodAssoc.eventually ht
  have ha := h.kit.persists (F := fun y : ι × E => s.data (G y.1 y.2))
    (fun x hx => freeze (t x hx).1)
  filter_upwards [Post.clean_near hg, hs, ha] with y hc hs ha
  exact ⟨hc,hs,ha⟩

end

lemma works (s : Station) {n} (hn : n ≤ s.r.n) : s.setting.Works n s.d.p := by
  refine ⟨s.d.compact, Pass.valid, fun h _ hx => (Pass.protects h hx).through,
    Pass.localized, ?_⟩
  intro ι E _ _ _ m l G G₀ e hm h hg
  change s.Pass _ at h
  have t z hz := (hg z hz).of_le (show 60 ≤ (m:ℕ∞ω) + 60 from le_add_self)
  have t₀ := h.persists (l := pure ()) (fun z hz => (t z hz).family.plot (by decide))
  refine ⟨mem_pure.mp t₀.curry, h.persists t, .mk
    (.of_forall fun _ => ⟨rfl,rfl⟩) (.of_forall fun _ => ⟨rfl,rfl⟩) ?_⟩
  have ht x hx := ((h.safe x hx).variation
    (show 1 ≤ (m:ℕ∞ω) + 50 from (show (1 : ℕ∞ω) ≤ 50 by decide).trans le_add_self)
    (by simp) (fun z hz => (hg z hz).of_le (by norm_cast; omega))).1
  exact s.r.works.regular (hm.trans hn) h.kit ht

@[instance_reducible]
def skillOf [DialRecipe] (stamp : Scope → Prop) : Skill where
  ready b p := ∃ s : Station,
    2 ≤ s.r.n ∧ stamp s.r.b.p.s ∧ DialRecipe.ready s.r.q ∧ p = s.d.p ∧ b = s.setting

theorem prepare [CurvatureAPI] [DialRecipe] [DialAPI] {stamp} (hr : Rich stamp) :
    @SkillAPI (skillOf stamp) := by
  let := skillOf stamp
  constructor
  intro n p g e blocks tests U V h hb hreg hu hv
  obtain ⟨d, rfl, hkeep, hc, he, q, hs⟩ := Post.build h hreg hu
  have hx : d.enter (d.cut.chart e) = e := (pilot_chart he).trans (normed_eq h.unit)
  have hv : ∀ᶠ x in 𝓝 (d.cut.chart e), d.enter x ∈ V :=
    (cd_pilot (n := 1) d.face _).continuousAt
      (by rw [show pilot d.face = d.enter from rfl, hx]; exact hv)
  obtain ⟨hd, hn⟩ := hs.open hc
  obtain ⟨hf,hcd,hb'⟩ := h.at_sheet (sheet he)
  have hb : Bridge tests (ret (d.data q g)) (d.cut.chart e) :=
    ⟨hcd, hf, _, hb, hb'⟩
  obtain ⟨r,hn',hr,hq,hi,ht,ha,h₀,hz⟩ := Recipe.build (max n 2) hr (hn.and hv) hd hb
  let s : Station := ⟨d,q,r⟩
  have hp : s.Pass g := ⟨hc, fun _ h => (hi h).1, ha⟩
  have h₁ : n ≤ r.n := hn'.symm ▸ le_max_left ..
  have h₂ : 2 ≤ r.n := hn'.symm ▸ le_max_right ..
  refine ⟨s.setting, s.works h₁, fun h => Pass.spins h, ⟨s,h₂,hr,hq,rfl,rfl⟩, ht, hkeep,
    fun _ h _ hu => (hi (Pass.input h hu)).2, hp,
    (congrArg d.enter h₀).trans hx, hz⟩

end Station

/-! ## Dense choices

For complexity, the arbitrary real parameters that appear explicitly
in the zoom should be avoided. Use rational entries.
-/

namespace Ink

open scoped _root_.Matrix
open ContinuousLinearEquiv (prodCongr sumPiEquivProdPi)

abbrev Slots := Fin 3 ⊕ Fin 2

def side : Side ≃L[ℝ] V 2 :=
  PiLp.continuousLinearEquiv _ _ _

def page : Phase ≃L[ℝ] (Slots → ℝ) :=
  (prodCongr (txCLE 2) (.refl ..)).trans (sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm

def desk : BP ≃L[ℝ] (Slots → ℝ) :=
  (prodCongr (prodCongr (.refl ..) side) side).trans page

def Dyed (x : ℝ) := ∃ q : ℚ, ↑q = x

variable {ι E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [DecidableEq ι] [Fintype ι]

def Dye (a : E ≃L[ℝ] (ι → ℝ)) (b : F ≃L[ℝ] (ι → ℝ)) (f : E →L[ℝ] F) : Prop :=
  ∀ i j, Dyed (b (f (a.symm (Pi.single j 1))) i)

lemma expand (a : E ≃L[ℝ] (ι → ℝ)) (f : E →L[ℝ] F) (x : E) :
    ∑ j, a x j • f (a.symm (Pi.single j 1)) = f x := by
  simp only [← map_smul, ← map_sum]
  congr 1
  apply a.injective
  ext i
  simp [Pi.single_apply]

lemma inverse {a : E ≃L[ℝ] (ι → ℝ)} {b : F ≃L[ℝ] (ι → ℝ)}
    {f : E ≃L[ℝ] F} (h : Dye a b (f : E →L[ℝ] F)) :
    Dye b a (f.symm : F →L[ℝ] E) := by
  choose q hq using h
  let L := Matrix.toLin' (Matrix.of q)
  let I (x : ι → ℚ) (i) := (x i : ℝ)
  have he (x) : I (L x) = b (f (a.symm (I x))) := by
    have hu := expand a (f : E →L[ℝ] F) (a.symm (I x))
    simp only [ContinuousLinearEquiv.coe_coe, a.apply_symm_apply] at hu
    rw [← hu]
    ext i
    change (↑(∑ j, q i j * x j) : ℝ) = _
    simp only [Rat.cast_sum, Rat.cast_mul, hq, ContinuousLinearEquiv.coe_coe,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, I, mul_comm]
  have hl : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective]
    intro x y heq
    have he' := congrArg I heq
    rw [he, he] at he'
    have he' := a.symm.injective (f.injective (b.injective he'))
    exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun he' i)
  intro i j
  obtain ⟨x,hx⟩ := hl (Pi.single j 1)
  have hs : I (L x) = Pi.single j 1 := by
    ext k
    by_cases hk : k = j <;> simp [I, hx, hk]
  rw [← hs, he, b.symm_apply_apply, ContinuousLinearEquiv.coe_coe, f.symm_apply_apply,
    a.apply_symm_apply]
  exact ⟨x i,rfl⟩

lemma dyed_approx (x : ℝ) : ∃ s : ℕ → ℝ, (∀ i, Dyed (s i)) ∧ Tendsto s atTop (𝓝 x) :=
  mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)

omit [DecidableEq ι] in
lemma vec_approx (a : E ≃L[ℝ] (ι → ℝ)) (x : E) :
    ∃ s : ℕ → E, (∀ n i, Dyed (a (s n) i)) ∧ Tendsto s atTop (𝓝 x) := by
  choose u hu tu using fun i => dyed_approx (a x i)
  have ht := (a.symm.continuous.tendsto (a x)).comp
    (show Tendsto (fun n i => u i n) atTop _ from tendsto_pi_nhds.mpr tu)
  rw [a.symm_apply_apply] at ht
  exact ⟨_, fun n i => by rw [Function.comp_apply, a.apply_symm_apply]; exact hu i n, ht⟩

lemma dye_approx (a : E ≃L[ℝ] (ι → ℝ)) (b : F ≃L[ℝ] (ι → ℝ)) (f : E →L[ℝ] F) :
    ∃ s : ℕ → (E →L[ℝ] F), (∀ n, Dye a b (s n)) ∧ Tendsto s atTop (𝓝 f) := by
  let L j := ContinuousLinearMap.smulRightL ℝ E F
    ((ContinuousLinearMap.proj j).comp a.toContinuousLinearMap)
  let y j := f (a.symm (Pi.single j 1))
  have h : ∑ j, L j (y j) = f := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [sum_apply]
    exact expand a f x
  choose u hu tu using fun j => vec_approx b (y j)
  refine ⟨fun n => ∑ j, L j (u j n), fun n i k => ?_, ?_⟩
  · rw [sum_apply]
    change Dyed (b (∑ j, a (a.symm (Pi.single k 1)) j • u j n) i)
    simpa [Pi.single_apply] using hu k n i
  · rw [← h]
    exact tendsto_finsetSum _ fun j _ => ((L j).continuous.tendsto _).comp (tu j)

structure Stamp (s : Scope) : Prop where
  x (i) : Dyed (page s.x i)
  e : Dye desk page (s.e : BP →L[ℝ] Phase)
  size : Dyed s.size
  β : Dyed s.β
  H : Dye side side s.H

lemma rich : Rich Stamp := by
  intro s
  obtain ⟨x,hx,tx⟩ := vec_approx page s.x
  obtain ⟨f,hf,tf⟩ := dye_approx desk page s.e.toContinuousLinearMap
  obtain ⟨sz,hs,ts⟩ := dyed_approx s.size
  obtain ⟨b,hb,tb⟩ := dyed_approx s.β
  obtain ⟨A,hA,tA⟩ := dye_approx side side s.H
  have hi : s.e.toContinuousLinearMap.IsInvertible := ⟨_, rfl⟩
  have : Nonempty (BP ≃L[ℝ] Phase) := ⟨s.e⟩
  let e n := Classical.epsilon fun e : BP ≃L[ℝ] Phase => e.toContinuousLinearMap = f n
  have he : ∀ᶠ n in atTop, (e n).toContinuousLinearMap = f n :=
    (tf.eventually (ContinuousLinearEquiv.isOpen.eventually_mem hi)).mono
      fun _ hn => Classical.epsilon_spec hn
  have te := tf.congr' (he.mono fun _ hn => hn.symm)
  have ti := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp te
  simp only [Function.comp_def, ContinuousLinearMap.inverse_equiv] at ti
  refine ⟨fun n => ⟨x n, e n, sz n, b n, A n⟩, ⟨tx, te, ti, ts, tb, tA⟩, ?_⟩
  filter_upwards [he] with n he
  have hd : Dye desk page (e n).toContinuousLinearMap := he.symm ▸ hf n
  exact ⟨hx n, hd, hs n, hb n, hA n⟩

end Ink

@[instance_reducible]
def skill [DialRecipe] : Skill :=
  Station.skillOf Ink.Stamp

theorem skillProvider [CurvatureAPI] [DialRecipe] [DialAPI] : @SkillAPI skill :=
  Station.prepare Ink.rich

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Make.skill SmoothBranching.Hb.Make.skillProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make
