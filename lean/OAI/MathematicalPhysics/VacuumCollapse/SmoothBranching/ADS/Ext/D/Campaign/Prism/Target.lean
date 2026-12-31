module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Invite

/-!
# Targets on the desired cone

Geometry of individual demands, including sharpness of angular fees.
We package data fixed throughout aiming in a `Desk`.
Also set up tone programs, their Hamiltonians, modulation properties,
and symmetries.

A program has one chord for each stamp, including inactive (then the
chord is zero). For active stamps we keep legality, including support.
Accuracy is used separately, at the round that activates the stamp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

-- Internal lemmas, fixed collection of optical toolbox assumptions.

set_option linter.unusedSectionVars false

open ZoomCalc
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]
open Tuning Plate

abbrev V := Unit → K
abbrev here (v : K) : V := fun _ => v
abbrev Site := Tone.Base Unit
abbrev Screen := Lucid.Screen Unit

structure Desk extends Stage where
  ok : toStage.Ready
  scale : Tuning.Scale
  good : scale.Good (service y) 0
  hard {v v' t z} : group.Jump v v' t z → IntK (scale.hard * t)
  mask {v v' t z} : group.Jump v v' t z → IntK (scale.mask * t)
  badge : Badge (Stamp y)
  apertures (i) : badge.aperture i = aperture y i
  issued : Tone.Issued (service y) 0 badge

namespace Desk

variable (d : Desk)

abbrev page : Page := ⟨service d.y, 0⟩
abbrev s := shelf d.y
abbrev background : Tone.Backdrop Unit := ⟨fun z => d.g (z.1 ()) z.2, fun z => d.ψ z.2⟩
abbrev scene := d.background.scene d.scale

/-- Bare quadratic form. -/
def Q (v : K) : FullFn K := fun z => quadForm (d.g v z.1) z.2

abbrev test (v : K) : Pt K → Full K := shell (d.target v)
abbrev bare (v : K) : Pt K → Full K := shell (Prize.N (d.g v))
abbrev start_read (v : K) := Prize.read (d.g v) (d.P v)

lemma healthy (v x) : Healthy (d.g v x) := d.ok.film.healthy ..

lemma backdrop : Tone.InBounds d.page.y 0 d.background := by
  have hw : w d.y ≤ d.s 20 := by prismprice d.y []
  refine ⟨fun _ => d.healthy .., ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun z =>
    (d.ok.jacobian z.2).mono (neg_le_neg hw)⟩
  · exact d.ok.film.body.lifts.comp (f := fun z : Site => (z.1 (), z.2))
       ((LiftsOn.id.fst.apply ()).pair (.snd .id)) (fun _ _ => trivial)
  · intro z γ ga gm
    apply d.ok.film.body.hol (z.1 (), z.2) ((ga.fst.apply ()).pair ga.snd)
    intro t ht
    rw [disc_prod]
    exact ⟨disc_anti hw ((gm ht).fst.apply ()), disc_anti hw (gm ht).snd⟩
  · exact d.ok.map.lifts.comp (.snd .id) (fun _ _ => trivial)
  intro z
  exact (d.ok.map.hol z.2).comp (.snd .id) (fun _ hz => disc_anti hw hz.snd)

variable [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory]

lemma suit : Suit d.page d.scene where
  fixed _ _ := rfl
  scale _ := d.good
  healthy _ _ := d.healthy ..
  nom := d.backdrop.g
  map := d.backdrop.map
  fee z v hp := by
    have hh : HolAt d.ψ z.2 := ⟨_, d.ok.map.hol z.2⟩
    change Price _ (difZ (fun z : Site => d.ψ z.2) z v)
    rw [((HasDifZ.id (x := z) (v := v)).snd.comp hh).difZ, jac_eq hh]
    change Price (-d.s 20) (jac d.ψ z.2 *ᵥ v.2)
    prismprice d.y [d.ok.jacobian z.2, hp.snd]

lemma Q_price (v) {z} (hz : z ∈ fullBand) : Price 0 (d.Q v z) := by
  unfold Q quadForm
  zprice [(d.healthy v z.1).inv_price, show ExactPrice 0 z.2 from hz]

lemma Q_hol (z : Screen) : Hol (fun u => d.Q (u.1 ()) u.2) (disc (w d.y) z) := by
  intro γ ga gm
  have hg := d.ok.film.body.hol (z.1 (), z.2.1) ((ga.fst.apply ()).pair ga.snd.fst)
    (fun _ ht => by rw [disc_prod]; exact ⟨(gm ht).fst.apply (), (gm ht).snd.fst⟩)
  have hg' := hg.matrix_invZ (p := 0) (fun t _ => by
    change Price 0 (d.g ((γ t).1 ()) (γ t).2.1).det
    simpa only [mul_zero] using (d.healthy ((γ t).1 ()) (γ t).2.1).price.detZ) (d.healthy _ _).det_low
  exact ga.snd.snd.dotZ (hg'.mulVecZ ga.snd.snd)

lemma cone : WideZ (cone d.page d.scene) :=
  wide_cone d.ok.film.width_pos.le (fun z _ => d.Q_hol z) (fun _ => d.Q_price _)

lemma test_fee (v) {z} (hz : z ∈ band) :
    Price (pay d.y) (d.target v z - Prize.N (d.g v) z) :=
  ((d.ok.residual v z hz).mono (by prismprice d.y [])).sub_trans ((d.ok.film.frame v).price_read hz)

lemma test_t (v) {z} (hz : z ∈ band) :
    High 0 (-d.target v z + Prize.N (d.g v) z) :=
  by rw [neg_add_eq_sub]; exact ((d.test_fee v hz).high (by prismprice d.y [])).sub_symm

lemma test_residual (v) {z} (hz : z ∈ band) :
    Price (start d.y) (d.P v (d.test v z)) := by
  apply ((d.ok.film.frame v).price_iff hz (d.test_t v hz)).mp
  rw [neg_add_eq_sub]
  exact (d.ok.residual v z hz).sub_symm

lemma test_mem (v) {z} (hz : z ∈ band) : d.test v z ∈ fullBand :=
  Prize.hang_band hz <| by zprice [d.test_t v hz, (d.ok.film.frame v).exact_N hz]

lemma bare_mem (v) {z} (hz : z ∈ band) : d.bare v z ∈ fullBand :=
  Prize.hang_band hz ((d.ok.film.frame v).exact_N hz).price.neg

lemma test_Q (v) {z} (hz : z ∈ band) : Price (pay d.y) (d.Q v (d.test v z)) := by
  have hp : Price (pay d.y) (d.P v (d.test v z) - d.Q v (d.test v z)) :=
    d.ok.film.price _ _ (d.test_mem v hz)
  prismprice d.y [d.test_residual v hz, hp]

lemma test_diff (v) {z} (hz : z ∈ band) :
    Price (pay d.y) (d.test v z - d.bare v z) := by
  apply Price.pair
  · change Price _ (z.1 - z.1)
    rw [sub_self]; exact .zero
  change Price _ (ktx _ z.2 - ktx _ z.2)
  rw [← ktx_sub, sub_self, neg_sub_neg]
  exact (d.test_fee v hz).sub_symm.ktx .zero

lemma sphere_exact {p : KV 3} (hp : p ∈ Tone.sphere) : ExactPrice 0 p := by
  change p ⬝ᵥ p = 1 at hp
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨_, h⟩ := exists_exact hn
  rwa [← (Pad.exact_rad h).uniq (show ExactPrice 0 _ by zprice [Pad.sq_rad p, hp])]

lemma sphere_band {z} (hz : z ∈ sphere) : z ∈ band := sphere_exact hz

lemma root_disc {p p' : KV 3} (hp : ExactPrice 0 p)
    {a : ℝ} (ha : 0 ≤ a) (hp' : p' ∈ disc a p)
    {g g' : Rotate.RM} (hg : Healthy g) (hg' : Healthy g')
    (hd : g' ∈ disc a g) :
    OpticK.root g' p' ∈ disc a (OpticK.root g p) := by
  have hf : Hol (OpticK.root g') (disc 0 p) :=
    fun _ ga gm => Arc.opticRoot (.const _) ga (fun _ _ => hg')
      (fun _ ht => Pad.exact_disc hp (gm ht))
  have e := hf.high_sub_disc (fun _ hu => (hg'.root_exact (Pad.exact_disc hp hu)).price)
    (disc_anti ha hp') mem_disc_self hp'
  rw [zero_add, sub_zero] at e
  obtain ⟨_, hc, hp'⟩ := hd
  exact e.sub_trans ((hg.root_lip hg' hp hp').high hc)

/-- Test curve along the target shell. -/
abbrev path (zp : Site × KV 3) : Screen :=
  (zp.1.1, d.test (zp.1.1 ()) (zp.1.2, zp.2))

abbrev square := (Set.univ : Set Site) ×ˢ Tone.sphere

lemma path_lifts : LiftsOn d.path square :=
  ⟨fun u => (u.1.1, u.1.2,
    tx (-d.ok.joint.lifts.model (u.1.1 (), u.1.2, u.2)) u.2),
    fun _ hz _ hu => hu.fst.fst.pair <| hu.fst.snd.pair <|
      (d.ok.joint.lifts.models (sphere_exact hz.2)
        ((hu.fst.fst.apply ()).pair (hu.fst.snd.pair hu.snd))).neg.ktx hu.snd⟩

abbrev box (a : ℝ) (z : Site × KV 3) :=
  disc (d.s 150000) z.1 ×ˢ (disc a z.2 ∩ Tone.sphere)

lemma path_hol {a} (ha : a ∈ Tone.shelf d.page.y 0) {z} (hz : z.2 ∈ Tone.sphere) :
    Hol d.path (d.box a z) := by
  have wa : w d.y ≤ a := le_trans (by change _ ≤ d.s _; prismprice d.y []) ha.1
  have ws : w d.y ≤ d.s 150000 := by prismprice d.y []
  intro γ ga gm
  refine ga.fst.fst.pair (ga.fst.snd.pair (Arc.ktx (Arc.neg ?_) ga.snd))
  apply d.ok.joint.hol (z.1.1 (), z.1.2, z.2) (sphere_exact hz)
    ((ga.fst.fst.apply ()).pair (ga.fst.snd.pair ga.snd))
  intro t ht
  rw [disc_prod, disc_prod]
  exact ⟨disc_anti ws ((gm ht).1.fst.apply ()), disc_anti ws (gm ht).1.snd,
         disc_anti wa (gm ht).2.1⟩

lemma path_p {a} (ha : a ∈ Tone.shelf d.page.y 0) {z} (hz : z.2 ∈ Tone.sphere)
    {u} (hu : u ∈ d.box a z) :
    (d.path u).2.2 ∈ disc a (d.path z).2.2 := by
  have hlo : d.s 10000 ≤ a := ha.1
  have hhi : a ≤ 2 * d.s 10000 := ha.2
  have hw : w d.y ≤ d.s 150000 := by prismprice d.y []
  have du : (u.1.1 (), u.1.2) ∈ disc (d.s 150000) (z.1.1 (), z.1.2) := by
    rw [disc_prod]; exact ⟨hu.1.fst.apply (), hu.1.snd⟩
  have dg := ((d.ok.film.body.hol _).high_sub_disc (fun _ _ => (d.healthy _ _).price)
    (disc_anti hw du) mem_disc_self du).mono (q := a) (by prismprice d.y [hhi])
  have dn := root_disc (sphere_exact hz) (by prismprice d.y [hlo]) hu.2.1
    (d.healthy _ _) (d.healthy _ _) dg
  have ap : a < pay d.y := by prismprice d.y [hhi]
  change High a (ktx (-d.target _ _) _ - ktx (-d.target _ _) _)
  rw [← ktx_sub, neg_sub_neg]
  apply High.ktx _ hu.2.1
  change High a (Prize.N (d.g (u.1.1 ())) (u.1.2, u.2) -
    Prize.N (d.g (z.1.1 ())) (z.1.2, z.2)) at dn
  exact ((((d.test_fee (u.1.1 ()) (z := (u.1.2, u.2)) (sphere_exact hu.2.2)).high ap).sub_trans dn).sub_trans
    ((d.test_fee (z.1.1 ()) (z := (z.1.2, z.2)) (sphere_exact hz)).high ap).sub_symm).sub_symm

lemma path_key {a} (ha : a ∈ Tone.shelf d.page.y 0) {z} (hz : z.2 ∈ Tone.sphere)
    {f} (hf : KeyLight d.page d.scene a f) :
    Hol (fun u => f (d.path u)) (d.box a z) := by
  have hw : d.s 130000 ≤ d.s 150000 := by prismprice d.y []
  intro γ ga gm
  have g0 := gm zero_mem_delta
  have high (t) (ht : t ∈ delta) : (γ t).1 ∈ disc (d.s 130000) (γ 0).1 :=
    disc_anti hw ((gm ht).1.sub_trans g0.1.sub_symm)
  apply hf.along _ (d.path_hol ha hz ga gm) (fun t ht => (high t ht).fst)
    (fun t ht => (high t ht).snd)
  · exact fun t ht => (d.path_p ha hz (gm ht)).sub_trans (d.path_p ha hz g0).sub_symm
  · exact fun t ht => d.test_mem _ (sphere_exact (gm ht).2.2)
  · exact fun t ht => (d.test_Q _ (sphere_exact (gm ht).2.2)).mono
      (by change d.s _ ≤ _; prismprice d.y [])

lemma test_jump {v v' t ζ} (hj : d.group.Jump v v' t ζ) {x P} (hp : P ∈ Tone.sphere) :
    d.test v' (X t ζ x, r ζ *ᵥ P) = (X t ζ x, M ζ *ᵥ (d.test v (x, P)).2) := by
  have e := d.ok.deck_target hj (x, P) (sphere_exact hp).ne_zero
  rw [rigid_eq] at e
  refine Prod.ext rfl ?_
  change ktx (-d.target _ _) _ = M ζ *ᵥ ktx (-d.target _ _) _
  rw [e, block]

/-! ## Requests -/

abbrev I := Stamp d.y
abbrev Goal := Site × KV 3 → K
abbrev air (l : ℕ) := d.area (time d.y l)
abbrev stencil (i : d.I) (η : K4 → K) :=
  d.Bump (time d.y i) (time d.y (i+1 : ℕ)) η

structure Wanted (i : d.I) (g : Goal) : Prop where
  price (z P) : P ∈ Tone.sphere → Price (reach d.y i) (g (z, P))
  hol (z P) : P ∈ Tone.sphere → Hol g (d.box (angle d.y i) (z, P))
  lifts : LiftsOn g square
  off (z P) : P ∈ Tone.sphere → z.2 ∉ d.air i → g (z, P) = 0
  deck {v v' : V} {t ζ} : d.group.Jump (v ()) (v' ()) t ζ →
    ∀ x P, P ∈ Tone.sphere →
      g ((v', X t ζ x), r ζ *ᵥ P) = g ((v, x), P)

def ask (i : d.I) (g : Goal) (η : K4 → K) : Tone.Demand Unit where
  toBackdrop := d.background
  d := reach d.y i
  w := d.s 150000
  a := angle d.y i
  η z := η z.2
  u _ := Pi.single 0 1
  noise _ := 0
  goal := g

lemma angle_mem {l} (hl : l ≤ d.y.steps) :
    angle d.y l ∈ Tone.shelf d.page.y 0 :=
  ⟨(schedule d.y hl).1, by change _ ≤ 2*d.s _; prismprice d.y [schedule d.y hl]⟩

lemma area_mono {l k} (hl : l ≤ k) (hk : k ≤ d.y.steps) : d.air l ⊆ d.air k :=
  d.ok.area_mono (time_mem d.y (hl.trans hk)) (time_mem d.y hk)
    ((time_mono d.y).monotone hl)

lemma stable_off {l} (hl : l ≤ d.y.steps) {x} (hx : x ∉ d.air l) :
    disc (w d.y) x ⊆ (d.air l)ᶜ :=
  fun _ hy h => hx (d.ok.area_disc (time_mem d.y hl) h hy.sub_symm)

lemma stencil_exists (i : d.I) : ∃ η, d.stencil i η :=
  d.ok.bump (time_mem d.y i.isLt.le).1 (time_mono d.y (Nat.lt_succ_self _)) (time_mem d.y i.isLt).2

section
variable {i : d.I} {g : Goal} {η : K4 → K}

lemma halo (he : d.stencil i η) {z} (hz : z ∈ (d.ask i g η).halo) : z.2 ∈ d.area 1 := by
  obtain ⟨u, hu, hn⟩ := hz
  have hm : u.2 ∈ d.air (i+1 : ℕ) := by_contra (fun h => hn (he.off h))

  rw [← time_final d.y]
  exact d.area_mono i.isLt le_rfl <|
    d.ok.area_disc (time_mem d.y i.isLt) hm
      (disc_anti (by change _ ≤ d.s _; prismprice d.y []) hu.snd.sub_symm)

lemma eligible (hg : d.Wanted i g) (he : d.stencil i η) :
    Tone.Eligible d.page.y 0 (d.badge.aperture i) (d.ask i g η) := by
  have hw : w d.y ≤ d.s 20 := by prismprice d.y []
  refine {
    backdrop := d.backdrop
    angle := d.angle_mem i.isLt.le
    aperture := d.issued.good.aperture i
    gap := ?_
    width := ⟨le_rfl, by change d.s _ ≤ 2*d.s _; prismprice d.y []⟩
    launch := ?_
    launch_price z := (he.price _).mono (neg_le_neg hw)
    jac_reg _ hz := d.ok.det (d.halo he hz)
    jac_inv _ hz := (d.ok.jacobian_inv (d.halo he hz)).mono (neg_le_neg hw)
    u_lifts := .const _
    u_hol _ _ := .const _
    u_price _ _ := ?_
    u_drift _ _ _ _ := by simp only [ask, sub_self]; exact .zero
    noise_lifts := .const _
    noise_hol _ _ := .const _
    noise_price _ _ := .zero
    goal_lifts := hg.lifts
    goal_hol := hg.hol
    goal_price := hg.price
    needs z P hp hn := he.one (by_contra (fun h => hn (hg.off _ _ hp h))) }
  · rw [d.apertures]
    exact ⟨by change angle d.y _ + stride d.y / 8 ≤ _; prismprice d.y [], le_rfl⟩
  · exact ⟨he.uniform.lifts.comp (.snd .id) (fun _ _ => trivial), fun z =>
      (he.uniform.hol _).comp (.snd .id) (fun _ hz => disc_anti (by change _ ≤ d.s _; prismprice d.y []) hz.snd)⟩

  · change Price (-d.s 20) (Pi.single 0 (1 : K) : K4)
    intro j
    rw [Pi.single_apply]
    split <;> prismprice d.y []

lemma rotated (hg : d.Wanted i g) (he : d.stencil i η)
    {v v' : V} {t ζ} (hj : d.group.Jump (v ()) (v' ()) t ζ) (x) :
    (d.ask i g η).Rotated (v, x) (v', X t ζ x) (M ζ) (r ζ) where
  ortho := ortho ζ
  ortho_sp := ortho_sp ζ
  block := block ζ
  g := d.ok.deck_g hj x
  jac := by
    change jac d.ψ (X t ζ x) = jac d.ψ x * _
    rw [← d.ok.deck_jac hj x, Matrix.mul_assoc, mul_eq_one_comm.mp (ortho ζ), mul_one]
  launch := he.deck hj x
  u := (m_time ζ).symm
  noise := rfl
  goal := hg.deck hj x

lemma speed (z : Site) {P} (hp : P ∈ Tone.sphere) :
    ExactPrice 0 ((d.ask i g η).speed z (d.background.ray z P)) := by
  change ExactPrice 0 (ktx _ P ⬝ᵥ ((d.g _ _)⁻¹ *ᵥ Pi.single 0 1))
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (d.healthy _ _).symm.inv.eq, dotProduct_single, mul_one]
  exact (d.healthy _ _).root_transverse_exact (sphere_exact hp)

end

/-! ## Programs -/

structure Entry where
  goal : Goal
  η : K4 → K
  chord : Tone.Chord Unit

abbrev request (i : d.I) (e : Entry) := d.ask i e.goal e.η

structure Logged (i : d.I) (e : Entry) : Prop where
  wanted : d.Wanted i e.goal
  stencil : d.stencil i e.η
  shaped : Tone.Shaped d.page.y 0 d.badge i d.scale (d.request i e) e.chord

abbrev Accurate (i : d.I) (e : Entry) :=
  Tone.Accurate d.page.y 0 d.badge i d.scale (d.request i e) e.chord

abbrev Program := d.I → Entry

def blank : Tone.Chord Unit := ⟨0,0⟩

/-- Admissible program at a given round. -/
structure Heard (l : ℕ) (p : d.Program) : Prop where
  le : l ≤ d.y.steps
  log (i) : d.Logged i (p i)
  inactive (i : d.I) : l ≤ i → (p i).chord = blank

lemma wanted_zero (i) : d.Wanted i 0 :=
  ⟨fun _ _ _ => .zero, fun _ _ _ => .const _, .const _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma empty : ∃ p, d.Heard 0 p := by
  choose η he using d.stencil_exists
  refine ⟨fun i => ⟨0, η i, blank⟩, Nat.zero_le _, fun i => ⟨d.wanted_zero i, he i, ?_⟩, fun _ _ => rfl⟩
  refine {
    symm := fun _ _ => Matrix.isSymm_zero
    trace := by simp [blank]
    reality := by simp [blank]
    lifts := fun _ => .const _
    hol := fun _ _ _ => .const _
    price := fun _ _ => .zero
    support := fun _ _ _ _ => rfl
    periodic := fun _ _ _ _ _ => rfl
    mean := by simp [blank]
    morph := fun _ _ _ _ _ => .zero
    rotated := by simp [blank]
    symm_neutral := fun _ => Matrix.isSymm_zero
    width_neutral := ⟨.const _, fun _ => .const _⟩
    price_neutral := fun _ => .zero
    support_neutral := fun _ _ => rfl
    rotated_neutral := by simp [blank] }

lemma extend {i : d.I} {p g} (h : d.Heard i p) (hg : d.Wanted i g) :
    ∃ q, d.Heard (i+1 : ℕ) q ∧ (q i).goal = g ∧ d.Accurate i (q i) ∧ ∀ j ≠ i, p j = q j := by
  obtain ⟨η, he⟩ := d.stencil_exists i
  obtain ⟨c, hs, ha⟩ := d.issued.invite i d.scale (d.ask i g η) d.good (d.eligible hg he)
  refine ⟨Function.update p i ⟨g, η, c⟩, ⟨i.isLt, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; by_cases hj : j = i
    · rw [hj, Function.update_self]; exact ⟨hg, he, hs⟩
    rw [Function.update_of_ne hj]; exact h.log j
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i from Fin.ne_of_gt hj)]
    exact h.inactive j (Nat.le_of_lt hj)
  · rw [Function.update_self]
  · rw [Function.update_self]; exact ha
  · exact fun _ hj => (Function.update_of_ne hj ..).symm

abbrev phase (z : Site) := (d.scene z.1).shift z.2

lemma shift_lifts : Lifts d.phase := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases with
  | zero =>
    have h : LiftsOn (fun z : Site => z) Set.univ := .id
    exact (LiftsOn.const d.scale.mask).mul (h.snd.apply 0)
  | succ i =>
    simp only [phase, Scene.shift, roll_succ]
    exact ((LiftsOn.const d.scale.hard).smul d.backdrop.map.lifts).apply i

abbrev Θ := Clock Key

abbrev W (p : d.Program) (i : d.I) (b : Bool) (θ : Θ) (z : Site) : KM :=
  (p i).chord.phys d.background d.scale b θ z

abbrev N (p : d.Program) (i : d.I) (z : Site) : KM := cx ((p i).chord.neutral z)

lemma phase_jump {v v' : V} {t ζ} (hj : d.group.Jump (v ()) (v' ()) t ζ) (x) :
    CartInt (d.phase (v', X t ζ x) - d.phase (v, x)) := by
  change CartInt (roll (d.scale.mask * X t ζ x 0) (d.scale.hard • d.ψ _) -
    roll (d.scale.mask * x 0) (d.scale.hard • d.ψ x))
  rw [← roll_sub, time_pos, d.ok.deck_map hj, ← mul_sub, ← smul_sub,
    add_sub_cancel_left, add_sub_cancel_left, cartInt_pi]
  intro i
  cases i using Fin.cases with
  | zero => exact fun _ => d.mask hj
  | succ i =>
    rw [roll_succ, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split
    · exact fun _ => d.hard hj
    rw [mul_zero]; exact fun _ => IntK.zero

namespace Heard

variable {d} {p : d.Program} {l} (h : d.Heard l p)

include h

section
variable {v v' : V} {t ζ} (hj : d.group.Jump (v ()) (v' ()) t ζ)

include hj

lemma jumpW (x i b θ) :
    d.W p i b θ (v', X t ζ x) = cx (M ζ) * d.W p i b θ (v, x) * (cx (M ζ))ᵀ := by
  let h₁ := h.log i
  have e := h₁.shaped.rotated _ _ _ _ (d.rotated h₁.wanted h₁.stencil hj x)
  change (p i).chord.wave b (θ + d.phase (v', X t ζ x), _) = _
  rw [show θ + _ = θ + d.phase (v,x) + (d.phase (v', X t ζ x) - d.phase (v,x)) by abel]
  exact (h₁.shaped.periodic b _ _ _ (d.phase_jump hj x)).trans (e _ _)

lemma jumpN (x i) :
    d.N p i (v', X t ζ x) = cx (M ζ) * d.N p i (v, x) * (cx (M ζ))ᵀ := by
  let h₁ := h.log i
  unfold N
  rw [h₁.shaped.rotated_neutral _ _ _ _ (d.rotated h₁.wanted h₁.stencil hj x)]
  ext a b : 1
  simp [cx, Matrix.mul_apply, KC.ofK_sum]

end

lemma priceW (i : d.I) (b θ z) :
    Price (reach d.y i / 2 - d.s 135000) (d.W p i b θ z) :=
  (h.log i).shaped.price _ _

lemma priceN (i : d.I) (z) :
    Price (reach d.y i - d.s 135000) (d.N p i z) := by
  have hp := (h.log i).shaped.price_neutral z
  exact fun a b => (hp a b).ofK

lemma quiet (i : d.I) {z : Site} (hz : z.2 ∉ d.air l) :
    (∀ b θ, (p i).chord.wave b (θ, z) = 0) ∧ d.N p i z = 0 := by
  have e : cx 0 = 0 := by ext i j : 1; simp [cx]
  rcases lt_or_ge (i:ℕ) l with hi|hi
  · have he := (h.log i).stencil.off (fun hh => hz (d.area_mono hi h.le hh))
    exact ⟨fun b θ => (h.log i).shaped.support b θ z he,
      (congrArg cx ((h.log i).shaped.support_neutral z he)).trans e⟩
  unfold N; rw [h.inactive i hi]
  exact ⟨fun _ _ => rfl, e⟩

lemma offW (i b θ) {z : Site} (hz : z.2 ∉ d.air l) : d.W p i b θ z = 0 :=
  (h.quiet i hz).1 b _

end Heard

/-! ## A single tone film -/

end Desk

abbrev layout : Tune.Layout Unit := ⟨fun _ => .tone, fun _ => 0, fun _ _ _ => rfl⟩
abbrev tune := layout.tune
abbrev seat : tune.Seat .tone := layout.seat ()
abbrev axis := seat.hum

omit [Zoom] [Request] [Design] [Forecast] in
lemma sole (p : tune.Packet) : p = seat.packet :=
  (layout.packet_surj p).elim fun _ h => h.symm

omit [Zoom] [Request] [Design] [Forecast] in
lemma sole_axis (a : tune.Note) : a = axis :=
  seat.hum_unique (sole _)

scoped instance : Subsingleton tune.Note :=
  ⟨fun _ _ => (sole_axis _).trans (sole_axis _).symm⟩

namespace Desk

variable (d : Desk)

variable [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory]

abbrev keys (l : ℕ) : Set d.I := {i | (i:ℕ) < l}

abbrev film (l : ℕ) : Film tune (Tag d.y) Unit Unit d.I :=
  ⟨seat, d.page, d.scene, d.badge, fun _ => d.air l, d.keys l, fun n => -balance n⟩

lemma licensed {l} (hl : l ≤ d.y.steps) : (d.film l).Licensed (run d.y) where
  slow x := (sole x).le
  suit := d.suit
  badge := d.issued.good
  add _ := by simp [add_comm, balance_add]
  air _ _ hx := ⟨_, d.stable_off hl hx⟩

lemma wave_charge (l) (i : d.I) (b) :
    (d.film l).charge (voice i b) = mark i (Tone.polarity b) := by
  ext j
  by_cases hj : j = i <;> cases b <;>
    simp [voice, mark_eq_single, balance, MI.basis_apply, Tone.polarity, hj]

abbrev ground := slow (σ := Tag d.y) (β := Unit) (ρ := Unit) d.page
abbrev hum (l : ℕ) := (d.film l).hum d.ground

lemma hum_const {l} {n : Grade d.y} (hn : balance n = 0)
    {f : Site → KC} (hf : UniformZ (d.s 150000) f) :
    d.hum l n (fun _ z => f z.2) where
  good _ := LiftsOn.id.snd.post hf.lifts
  reconstruct := rfl
  ground _ _ := hf
  play _ z := {
    per := fun _ _ _ => rfl
    hol := fun _ => .const (f z)
    song := by
      have e : (d.film l).charge n = 0 := by simp [hn]
      rw [e]
      exact .const (f z) }

lemma hum_one {l} {n : Grade d.y} (hn : balance n = 0) : d.hum l n 1 :=
  d.hum_const hn (f := 1) ⟨.const _, fun _ => .const _⟩

namespace Heard
variable {d} {l} {p} (h : d.Heard l p)
include h

lemma humN (i : d.I) (j k) : d.hum l (pair i) (fun _ z => d.N p i z.2 j k) := by
  have f := (h.log i).shaped.width_neutral
  apply d.hum_const (balance_pair _) (f := fun z => d.N p i z j k)
  exact ⟨(f.lifts.entry j k).ofK, fun z _ h m => ((f.hol z h m).entry j k).ofK⟩

lemma humW (i : d.I) (b j k) :
    d.hum l (voice i b) (fun _ z => d.W p i b (z.1 axis) z.2 j k) := by
  have hs := (h.log i).shaped
  refine Film.modulate_mem (u := fun θ _ z => (p i).chord.wave b (θ, z) j k) ?_ ?_ ?_
  · exact Film.good_modulate d.shift_lifts (fun _ => (hs.lifts b).entry j k)
  · intro θ _
    refine ⟨(LiftsOn.const θ |>.pair .id).post ((hs.lifts b).entry j k), fun z =>
      ((hs.hol b θ z).entryZ j k).comp (.pair (.const θ) .id)
        (fun _ ht => ⟨mem_disc_self, ht⟩)⟩
  intro _ z
  refine {
    per := fun _ _ h => congrArg (fun x => x j k) (hs.periodic b z _ _ h)
    hol := fun θ => ((hs.hol b θ z).entryZ j k).comp (.pair .id (.const z))
      (fun _ ht => ⟨ht, mem_disc_self⟩)
    song := ?_ }

  rw [d.wave_charge]
  refine ⟨?_, fun hz X => by simp only [(h.quiet i (z := z) hz).1]⟩
  intro t
  rcases lt_or_ge (i:ℕ) l with hi|hi
  · rcases hs.morph b t z j k with h|⟨m, hp, he⟩
    · exact .inl h
    refine .inr ⟨m, ?_, he⟩
    rcases hp with hp|⟨_, he, hp⟩
    · exact .inl hp
    rcases he with rfl
    exact .inr ⟨_, hi, hp⟩
  rw [h.inactive i hi]
  exact .zero

end Heard

/-! ## The graded Hamiltonian -/

open Avg

abbrev Qc (v : V) : OH := fun z => d.Q (v ()) z
abbrev Pc (v : V) : OH := fun z => d.P (v ()) z

def H (p : d.Program) (v : V) : Series (Tag d.y) (OP Key) :=
  score (inert (d.Qc v)) (inert (d.Pc v - d.Qc v))
    (fun i b u => quad (d.W p i b u.1 (v, u.2.1)) u.2.2)
    (fun i => inert (fun z => quad (d.N p i (v, z.1)) z.2))

section
variable (p : d.Program) (v : V)

lemma H0 : d.H p v 0 = inert (d.Qc v) := score_zero ..
lemma HP : d.H p v (initial d.y) = inert (d.Pc v - d.Qc v) := score_initial ..
lemma HW (i b) :
    d.H p v (voice i b) = fun u => quad (d.W p i b u.1 (v, u.2.1)) u.2.2 :=
  score_voice ..
lemma HN (i) :
    d.H p v (pair i) = inert (fun z => quad (d.N p i (v, z.1)) z.2) :=
  score_pair ..
lemma Hr {n} (hr : Rest n) : d.H p v n = 0 := score_rest (h := hr) ..

lemma oscH {n} (h : ∀ i b, n ≠ voice i b) :
    Clock.osc (d.H p v n) = 0 := by
  induction n using casesGrade with
  | zero => rw [H0, Clock.osc_inert]
  | init => rw [HP, Clock.osc_inert]
  | pair => rw [HN, Clock.osc_inert]
  | voice => exact (h _ _ rfl).elim
  | other n hr => rw [Hr _ _ _ hr, Clock.osc_zero]

lemma agree_H (q : d.Program) (i) (ha : ∀ j ≠ i, p j = q j)
    {n} (hn : n ∈ apart i) :
    d.H p v n = d.H q v n := by
  induction n using casesGrade with
  | zero => rw [H0, H0]
  | init => rw [HP, HP]
  | pair j =>
    have ne : j ≠ i := by rintro rfl; simpa [pair_at] using hn true
    rw [HN, HN]; unfold N; rw [ha j ne]
  | voice j b =>
    have ne : j ≠ i := by rintro rfl; simpa [voice, MI.basis_apply] using hn b
    rw [HW, HW]; unfold W; rw [ha j ne]
  | other n hr => rw [d.Hr _ _ hr, d.Hr _ _ hr]

end

namespace Heard
variable {d} {l} {p} (h : d.Heard l p)
include h

lemma tariff_H (v n θ) {z} (hz : z ∈ fullBand) (hne : n ≠ 0) :
    Price (tariff n) (d.H p v n (θ, z)) := by
  have hp := (show ExactPrice 0 z.2 from hz).price
  induction n using casesGrade with
  | zero => exact (hne rfl).elim
  | init =>
    rw [HP, tariff_initial]
    change Price _ ((_ : K) - (_ : KC))
    rw [← KC.ofK_sub]
    exact (d.ok.film.price _ _ hz).ofK.mono (by prismprice d.y [])
  | pair =>
    rw [HN, tariff_pair]
    exact (quad_price (h.priceN _ _) hp).mono (by prismprice d.y [])
  | voice =>
    rw [HW, tariff_voice]
    exact (quad_price (h.priceW _ _ _ _) hp).mono (by prismprice d.y [])
  | other n hr => rw [d.Hr _ _ hr]; exact .zero

lemma freeW (v i b) (hi : l ≤ (i : d.I)) :
    d.H p v (voice i b) = 0 := by
  rw [HW]; unfold W; rw [h.inactive i hi]
  exact funext fun _ => quad_zero _

lemma freeN (v i) (hi : l ≤ (i : d.I)) :
    d.H p v (pair i) = 0 := by
  rw [HN]; unfold N; rw [h.inactive i hi]
  have e : cx 0 = 0 := by ext j k : 1; simp [cx]
  funext u; change quad (cx 0) _ = 0
  rw [e, quad_zero]

lemma flat_here (v n θ z) (hz : l = 0 ∨ z.1 ∉ d.air l) :
    Clock.osc (d.H p v n) (θ, z) = 0 := by
  by_cases hv : ∀ i b, n ≠ voice i b
  · rw [d.oscH _ _ hv]; rfl
  push Not at hv
  obtain ⟨i,b,rfl⟩ := hv
  rcases hz with hz|hz
  · rw [h.freeW _ _ _ (by simp [hz]), Clock.osc_zero]; rfl
  have hw (θ) : d.H p v (voice i b) (θ,z) = 0 := by
    rw [HW]; exact (congrArg (quad · z.2) (h.offW i b θ (z := (v,z.1)) hz)).trans (quad_zero _)
  exact sub_eq_zero.mpr ((hw θ).trans (by
    change 0 = Clock.mean _ z
    rw [Clock.mean_congr (g := 0) (y := z) hw, Clock.mean_zero]; rfl))

end Heard

def addition (p : d.Program) (θ : Θ) (z : Site) :=
  ∑ i, (d.N p i z + ∑ b, d.W p i b θ z)

def L (p : d.Program) (v : K) (x : K4) := rx (d.addition p 0 (here v, x))

lemma eval_H (p : d.Program) (v θ z) :
    Series.eval d.y.depth (d.H p v) (θ,z) =
      d.Pc v z + quad (d.addition p θ (v,z.1)) z.2 := by
  simp only [H, score_eval, Pi.add_apply, Finset.sum_apply, addition, quad_sum, quad_add]
  rw [show inert (d.Qc v) (θ,z) + inert (d.Pc v - d.Qc v) (θ,z) = _ from
    add_sub_cancel _ (d.Pc v z)]
  rfl

lemma eval_physical (p : d.Program) (v z) :
    (Series.eval d.y.depth (d.H p (here v)) (0,z)).re =
      d.P v z + symbol (d.L p v) z := by
  rw [d.eval_H, KC.add_re, quad_rx, Pc, KC.ofK_re]; rfl

namespace Heard
variable {d} {l} {p} (h : d.Heard l p)
include h

lemma off_add (θ z) (hz : l = 0 ∨ z.2 ∉ d.air l) : d.addition p θ z = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hz with hz|hz
  · unfold N W
    rw [h.inactive i (by simp [hz])]
    have e : cx 0 = 0 := by ext j k : 1; simp [cx]
    change cx 0 + ∑ _ : Bool, (0 : KM) = 0
    rw [e]; simp only [Finset.sum_const_zero, add_zero]
  simp only [(h.quiet i hz).2, h.offW _ _ _ hz, Finset.sum_const_zero, add_zero]

open Filter in
lemma off_turn (v) {z} (hz : l = 0 ∨ z.1 ∉ d.air l)
    (D : Device Key) (hd : D.M = 0) :
    Series.eval d.y.depth (D.turn (d.H p v)) z = d.Pc v z := by
  have e := d.eval_H p v 0 z
  rw [h.off_add _ _ hz, quad_zero, add_zero] at e
  rw [← e]
  simp only [Series.eval, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => turn_flat D hd _ (by
    intro n θ
    filter_upwards [disc_mem_nhdsZ (w d.y)] with z' hz'
    exact h.flat_here _ _ _ _ (hz.imp_right (fun hx => d.stable_off h.le hx hz'.fst))) _ _

lemma off_L {x} (hx : x ∉ d.area 1) (v) : d.L p v x = 0 := by
  rw [← time_final d.y] at hx
  rw [L, h.off_add _ _ (.inr (fun hh => hx (d.area_mono h.le le_rfl hh)))]
  ext; simp [rx]

lemma price_L (v x) : Price (fee d.y) (d.L p v x) := by
  have hp (z) : Price (fee d.y) (d.addition p 0 z) :=
    Price.sum fun _ _ => ((h.priceN _ _).mono (by prismprice d.y [])).add
      (.sum fun _ _ => (h.priceW _ _ _ _).mono (by prismprice d.y []))
  exact fun j k => (hp _ j k).re

lemma symm_L (v x) : (d.L p v x).IsSymm := by
  have hs (z) : (d.addition p 0 z).IsSymm := by
    rw [Matrix.IsSymm, addition, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : (d.N p i z).IsSymm := by
      ext j k : 1
      exact congrArg (fun t : K => (t : KC)) ((h.log i).shaped.symm_neutral z |>.apply j k)
    rw [Matrix.transpose_add, hn.eq, Matrix.transpose_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => ((h.log i).shaped.symm ..).eq
  ext j k
  exact congrArg KC.re ((hs (here v, x)).apply ..)

lemma deck_L : Deck d.group (d.L p) := by
  intro v v' t ζ hj x
  have hj' : d.group.Jump (here v ()) (here v' ()) t ζ := hj
  have ea : d.addition p 0 (here v', X t ζ x) =
      (A t ζ).mat (d.addition p 0 (here v, x)) := by
    simp only [addition, h.jumpW hj', h.jumpN hj']
    change _ = cx (M ζ) * _ * _
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
    rfl
  rw [L, ea, rx_iso]
  rfl

end Heard

/-! ## Input symmetry -/

open Rotate

abbrev motion (t ζ : K) (b : Bool) : Map := ⟨A t ζ, b⟩

lemma coverage (b) :
    Coverage (swap d.y b) (run d.y) (run d.y) (run d.y) :=
  ⟨run_down, le_rfl, fun _ => (swap_run b _).mpr⟩

lemma port : Wide 0 fullBand := fun _ hz _ hu => Pad.exact_disc hz hu.snd

lemma domain (φ : Map) {c : K} (hc : High 0 (c-1)) :
    PhaseDomain φ fullBand c fullBand fullBand := by
  have hp : ExactPrice 0 c := by zprice [hc]
  exact ⟨hp.ne_zero, fun z hz => ⟨_, port z hz⟩, le_rfl, fun z hz => by
    change ExactPrice 0 (c • _)
    zprice [hp, exact_rot φ.iso.orth hz]⟩

section
variable {v v' : V} {t ζ} (hj : d.group.Jump (v ()) (v' ()) t ζ) (b : Bool)
    {c : K} (hc : High 0 (c-1))

include hj

lemma matchQ (c : K) : PhaseMatch (motion t ζ b) fullBand c 2 (d.Qc v) (d.Qc v') := by
  intro z hz
  have e : quadForm (d.g (v' ()) (X t ζ z.1)) (c • (M ζ *ᵥ z.2)) =
      c^2 * quadForm (d.g (v ()) z.1) z.2 := by
    conv => lhs; rw [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    rw [d.ok.deck_g hj]
    exact congrArg _ (q_rot z.2 (A t ζ) _)
  rw [Qc, Qc, Q, Q, Map.scalar_ofK, KC.smul_def, ← KC.ofK_mul]
  exact congrArg (fun t : K => (t : KC)) e

include hc in
lemma matchP : PhaseMatch (motion t ζ b) fullBand c 2 (d.Pc v) (d.Pc v') := by
  intro z hz
  rw [Pc, Pc, Map.scalar_ofK, KC.smul_def, ← KC.ofK_mul]
  congr 1
  change d.P (v' ()) (X t ζ z.1, c • (M ζ *ᵥ z.2)) = _
  rw [d.ok.dilate _ _ _ _ hc (exact_rot (ortho ζ) hz), d.ok.deck_P hj _ _ hz]

namespace Heard
variable {d} {l} {p} (h : d.Heard l p)

include h

lemma matchW (x i σ θ) :
    d.W p i (σ ^^ b) θ (v', X t ζ x) = (motion t ζ b).mat (d.W p i σ θ (v, x)) := by
  have e : d.W p i (σ ^^ b) θ (v,x) = (d.W p i σ θ (v,x)).map (motion t ζ b).scalar := by
    ext j k : 1
    rw [Matrix.map_apply, Map.scalar_apply]
    cases b
    · simp
    · rw [show (σ ^^ true) = !σ by cases σ <;> rfl]
      exact (h.log i).shaped.reality ..
  rw [h.jumpW hj, Map.mat_apply, e]
  rfl

lemma matchN (x i) :
    d.N p i (v', X t ζ x) = (motion t ζ b).mat (d.N p i (v,x)) := by
  have e : (d.N p i (v,x)).map (motion t ζ b).scalar = d.N p i (v,x) :=
    Matrix.ext fun _ _ => Map.scalar_ofK ..
  rw [h.jumpN hj, Map.mat_apply, e]
  rfl

include hc in
lemma matchH :
    InSync (swap d.y b) (run d.y) (WaveMatch (motion t ζ b) fullBand c (Mirror false) 2)
      (d.H p v) (d.H p v') := by
  intro n _ θ θ' he z hz
  rcases mirror_false.mp he with rfl
  induction n using casesGrade with
  | zero =>
    rw [perm_zero, d.H0, d.H0]
    exact d.matchQ hj b c hz
  | init =>
    rw [swap_initial, d.HP, d.HP]
    change d.Pc v' _ - d.Qc v' _ = _ • (motion t ζ b).scalar (d.Pc v _ - d.Qc v _)
    rw [d.matchP hj b hc hz, d.matchQ hj b c hz, map_sub, smul_sub]
  | pair i =>
    rw [swap_pair, d.HN, d.HN, KC.smul_def, KC.ofK_pow]
    change quad (d.N p i (v', X t ζ z.1)) _ = _
    rw [h.matchN hj b]
    exact quad_map ..
  | voice i σ =>
    rw [swap_voice, d.HW, d.HW, KC.smul_def, KC.ofK_pow]
    change quad (d.W p i (σ ^^ b) _ (v', X t ζ z.1)) _ = _
    rw [h.matchW hj b]
    exact quad_map ..
  | other n hr =>
    rw [d.Hr _ _ hr, d.Hr _ _ (hr.swap b), Pi.zero_apply, Pi.zero_apply, map_zero, smul_zero]

end Heard
end
end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism
