module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Window.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.MarkerPatch

/-!
# A window for the new records

Place an interior distinction patch near a regular generator; choose the
tapered window by the index argument; insert the perturbed fields through
the wall in the triangle. In the resulting spacetime prove the causality
properties, then finish the arm construction.

* `Rig`: all settings (including interior marker patch), before the sweep
  `Pane` is chosen. `Host` adds one pane and label.
* `Host.W`: provisional wall on `F`, taking in the entire usable part
  above a seam (`late`).
* A trapped temporal region (`field`). The portion from seam up
  (`upper`) communicates causally with the triangle.
* `crosses`: compact control of reachability to the new wall, as required
  by the BC barrier.
* `trim` then `finalSet`: keep pre and marker patch; keep the new wall
  with only low-curvature additions; impose connectedness.
* `arm`: resulting extension, realizes the record on the tapered window.

Last, `Rig.window` and `ready` assemble the Window API. In smooth mode each family has
the physical separation property by the interior marker construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Window

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Set Filter Topology Bichar Wall
open scoped ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {X : Universe} {r : Runaway X} {p p' : V 4} {q : cyl} {x y : X.M}

section
variable {Z : Mode} {k : ℕ∞ω}

lemma smooth_wall (hm : Z.smooth) : Z.wall = ∞ :=
  ite_eq_left hm

lemma finite_wall (hm : ¬ Z.smooth) : Z.wall ≤ Order Z := by
  rw [Mode.wall, Mode.level, ite_eq_right hm]
  unfold Order
  exact_mod_cast (show Z.w ≤ Z.order by unfold Mode.order; omega)

lemma wall_high : Z.wall ≤ ∞ := by
  by_cases hm : Z.smooth
  · exact (smooth_wall hm).le
  · exact (finite_wall hm).trans ((self_le_add_right _ _).trans order1_le)

lemma le_wall (hk : k ≤ 100) : k ≤ Z.wall := by
  refine hk.trans ?_
  unfold Mode.wall Mode.level
  split
  · decide
  · exact_mod_cast (show 100 ≤ Z.w by unfold Mode.w; omega)

lemma wall_low : 2 ≤ Z.wall := le_wall (by decide)

lemma common_grade {M : Mfd 4} {W : Wall M} {U} (h : W.Good Z.wall U) : W.Good 100 U :=
  h.of_le (by decide) (le_wall le_rfl)
end

namespace View

variable (v : View r)

abbrev Z := v.L.mode
abbrev B := v.L.B
abbrev band := Record.band v.B.R

lemma safe : v.B.Safe := v.focus.safe
lemma sized : v.B.Sized := v.safe.toSized

lemma kb (hp : p ∈ v.B.K) : p ∈ v.band := v.sized.K_band hp
lemma ib (hp : p ∈ v.L.inside) : p ∈ v.band := v.kb (Lens.inside_K hp)

lemma germ (hp : p ∈ v.band) : ∀ᶠ p' in 𝓝 p, p' ∈ v.band := open_band.mem_nhds hp

def loc : X.M → V 4 := Function.invFunOn v.f v.band

lemma loc_f (hp : p ∈ v.band) : v.loc (v.f p) = p := v.inj.leftInvOn_invFunOn hp

lemma cd_f (hp : p ∈ v.band) : CdAt (flat 4) X.M 1 v.f p :=
  (v.cd hp).of_le (le_order1 (by decide))

lemma through (hp : p ∈ v.band) {P : X.M → Prop}
    (h : ∀ᶠ p' in 𝓝 p, P (v.f p')) : ∀ᶠ y in 𝓝 (v.f p), P y := by
  rw [← (v.cd_f hp).map_nhds_eq le_rfl (v.det hp)]
  exact h

lemma germ_left (hp : p ∈ v.band) : v.loc ∘ v.f =ᶠ[𝓝 p] id :=
  (v.germ hp).mono fun _ => v.loc_f

lemma cd_loc (hp : p ∈ v.band) : CdAt X.M (flat 4) 1 v.loc (v.f p) :=
  (v.cd_f hp).cdAt_left_inverse le_rfl (v.det hp) (v.germ_left hp)

lemma jl (hp : p ∈ v.band) :
    jac X.M (flat 4) v.loc (v.f p) * jac (flat 4) X.M v.f p = 1 :=
  jac_left_inv (v.cd_f hp) (v.cd_loc hp) (v.germ_left hp)

lemma det_loc (hp : p ∈ v.band) : (jac X.M (flat 4) v.loc (v.f p)).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (v.jl hp)

end View

namespace Dye
variable {M N : Mfd 4} {Y : Wall M} {W : Wall N} {f : M → N} {x : M} {a : ℝ}

lemma flip (h : Dye Y W f x a) {g : N → M}
    (e : g (f x) = x) (i : jac N M g (f x) * jac M N f x = 1) : Dye W Y g (f x) a⁻¹ := by
  refine ⟨h.conformal.1, ?_, ?_⟩
  · rw [e]
    exact h.conformal.2.1
  · rw [e, ← Cone.pull_scale, ← h.conformal.2.2, ← Cone.pull_mul,
      mul_eq_one_comm.mp i, Cone.pull_one]

end Dye

namespace View
variable (v : View r)

lemma flip {Y : Wall (flat 4)} {W : Wall X.M} {a : ℝ} (hp : p ∈ v.band) :
    Dye Y W v.f p a ↔ Dye W Y v.loc (v.f p) a⁻¹ := by
  refine ⟨fun h => h.flip (v.loc_f hp) (v.jl hp), fun h => ?_⟩
  have t := h.flip (g := v.f) (by rw [v.loc_f hp])
    (by rw [v.loc_f hp, mul_eq_one_comm]; exact v.jl hp)
  rwa [v.loc_f hp, inv_inv] at t

def clock (x : X.M) : ℝ := v.loc x 0

lemma clock_f (hp : p ∈ v.band) : v.clock (v.f p) = p 0 :=
  congrArg (fun q : V 4 => q 0) (v.loc_f hp)

lemma temporal {Y : Wall (flat 4)} {W : Wall X.M} {a : ℝ}
    (hp : p ∈ v.band) (d : Dye Y W v.f p a) (t : Y.h.TemporalAt (fun q => q 0) p) :
    W.h.TemporalAt v.clock (v.f p) := by
  refine ⟨cdT.comp _ (v.cd_loc hp), fun w hw hn => ?_⟩
  change 0 < (jac X.M line ((fun q : V 4 => q 0) ∘ v.loc) _ *ᵥ w) _
  rw [jac_comp _ cdT (v.cd_loc hp), v.loc_f hp, ← Matrix.mulVec_mulVec]
  have e := (((v.flip hp).mp d).causal (v.det_loc hp)).mp hw
  rw [v.loc_f hp] at e
  refine t.pos _ e (fun he => hn (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (v.det_loc hp))) ?_))
  rw [he, Matrix.mulVec_zero]

lemma ready0 : v.B.Ready v.B.g₀ := v.safe.ready v.safe.agrees.toFits.three

lemma temporal0 (hp : p ∈ v.B.K) : X.h.TemporalAt v.clock (v.f p) :=
  v.temporal (v.kb hp) (v.pull (v.kb hp)) (v.ready0.time_K _ hp)

/-! ## Near the cut and near the seam -/

abbrev μ := v.L.seam

def buffer := v.B.T / 12

lemma μpos : 0 < v.μ := div_pos v.safe.T_pos (by norm_num)

lemma buffer_pos : 0 < v.buffer := div_pos v.safe.T_pos (by norm_num)

lemma late_face (z : depth p = 0) (h : -v.buffer ≤ v.B.gap p) : v.μ < p 0 := by
  change v.B.T / 6 < p 0
  change -(v.B.T / 12) ≤ p 0 + v.B.A (sp p) at h
  linarith [(v.safe.cut _ z).1, v.safe.T_pos]

lemma face_inside (z : depth p = 0) (h : v.B.gap p ∈ Icc (-v.buffer) 0) :
    p ∈ v.L.inside := by
  refine ⟨z.ge, v.μpos.trans (v.late_face z h.1), ?_⟩
  change v.B.beta p < v.B.T
  rw [Box.beta, z, mul_zero, add_zero]
  linarith [(v.safe.cut _ z).2, v.safe.T_pos, show p 0 + v.B.A (sp p) ≤ 0 from h.2]

abbrev seat := v.L.station

lemma mark_seat (h : v.seat q ∈ v.band) : X.mark (v.f (v.seat q)) = q :=
  (v.mark h (v.focus.depth_zero q)).trans (v.focus.mark_station q)

lemma seat_gap (q) : v.B.gap (v.seat q) = Record.gap r.d q := v.gap q

lemma cut_seat (h : Record.gap r.d q = 0) :
    v.seat q ∈ v.L.inside ∧ v.seat q ∈ v.B.H ∧ v.μ < v.seat q 0 := by
  have hg := (v.seat_gap q).trans h
  have ha := (neg_nonpos.mpr v.buffer_pos.le).trans hg.ge
  have hi := v.face_inside (v.focus.depth_zero q) ⟨ha, hg.le⟩
  exact ⟨hi, ⟨Lens.inside_K hi, hg⟩, v.late_face (v.focus.depth_zero q) ha⟩

lemma endpoint (h : p ∈ v.B.H) (z : depth p = 0) :
    v.f p = r.H.e (1, v.B.tag p) := by
  obtain ⟨_, _, e, c⟩ := v.ruling h
  rwa [c.mp z] at e

lemma regular_tag (h : Record.gap r.d q = 0) (ne : q.2 ≠ r.scar) :
    v.B.tag (v.seat q) ≠ r.H.star := by
  have hg := (v.cut_seat h).2.1
  intro e
  have ee := v.mark_seat (v.kb hg.1)
  rw [v.endpoint hg (v.focus.depth_zero q), e] at ee
  exact ne (congrArg Prod.snd ee.symm)

lemma before_end (h : p ∈ v.B.H) (t : p 0 ≤ v.μ) : depth p ≠ 0 :=
  fun z => not_lt_of_ge t (v.late_face z ((neg_nonpos.mpr v.buffer_pos.le).trans h.2.ge))

/-! ## Choosing the interior marker -/

lemma perch [Box.Optics] (h : Record.gap r.d q = 0) (ne : q.2 ≠ r.scar) :
    ∃ p ∈ v.L.inside, p ∈ v.L.clear ∧ p 0 < v.μ ∧ depth p ≠ 0 ∧ v.f p ∈ r.H.good := by
  obtain ⟨-, hg, ha⟩ := v.cut_seat h
  obtain ⟨b, _, hb, _, γ, c, m, l, r'⟩ := v.safe.born _ hg
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
    ((continuous_apply (0 : Fin 4)).comp_continuousOn c.continuousOn)
    (show v.μ / 2 ∈ Icc (γ 0 0) (γ 1 0) by
      rw [l, r', hb]; constructor <;> linarith [v.μpos])
  change γ t 0 = v.μ / 2 at e
  have ca := (c.mono (Icc_subset_Icc ht.1 le_rfl)).causal ht.2
    (fun _ hy => (m (Icc_subset_Icc ht.1 le_rfl hy)).1)
  rw [r'] at ca
  have lk := Box.Optics.link v.safe (v.safe.agrees.link ca)
  have hp := m ht
  have nt := ((lk.2.2 hg.2.le).resolve_left (not_lt_of_ge hp.2.ge)).2.2.trans_ne
    (v.regular_tag h ne)
  have times : γ t 0 ∈ Ioo 0 v.μ := by constructor <;> linarith [v.μpos]
  have z := v.before_end hp times.2.le
  refine ⟨_, ⟨hp.1.2.1, times.1, v.safe.beta_lt hp.1 hp.2.le⟩,
    v.regular hp nt, times.2, z, ?_⟩
  obtain ⟨_, le, im, zz⟩ := v.ruling hp
  exact ⟨_, ⟨le.lt_of_ne (z ∘ zz.mpr), nt⟩, im.symm⟩

lemma image_rel {S : Set (V 4)} (o : RelOpen S half) (b : S ⊆ v.band) :
    X.W.Open (v.f '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, hp, rfl⟩
    exact (v.pull (b hp)).nonneg_iff.mp (o.subset hp)
  · rintro _ ⟨_, hp, rfl⟩
    refine mem_nhdsWithin_iff_eventually.mpr (v.through (b hp) ?_)
    filter_upwards [v.germ (b hp), mem_nhdsWithin_iff_eventually.mp (o.mem _ hp)] with p hb hh h
    exact ⟨_, hh ((v.pull hb).nonneg_iff.mpr h), rfl⟩

abbrev StampPatch := Future.MarkerPatch (-3) X.g X.phys v.clock

def tucked (d : v.StampPatch) : Prop :=
  closure d.O ⊆ interior r.S ∩ v.f '' {p ∈ v.L.inside | p 0 < v.μ}

lemma mark_exists [Box.Optics] [Future.MarkerPatchAPI] (i : Input v.Z r) : ∃ d, v.tucked d := by
  let θ : Sky := sph.pole (!sph.side r.scar)
  have ne : θ ≠ r.scar := by
    intro he
    have hside := (sph.side_pole _).symm.trans (congrArg sph.side he)
    cases hs : sph.side r.scar <;> rw [hs] at hside <;> contradiction
  obtain ⟨p, hp, hc, ht, z, ok⟩ := v.perch (q := r.cutMap θ) (sub_self _) ne
  have g := i.spec.smaller.wall
  have y := (g.dichotomy ((v.smooth hc).2.2 hp.1)).resolve_right
    (fun hf => z ((v.pull (v.ib hp)).zero_iff.mpr hf.2))
  have a := v.image_rel (v.L.open_inside.inter_open
    (isOpen_lt (continuous_apply 0) (continuous_const (y := v.μ)))) (fun _ h => v.ib h.1)
  have m := isOpen_interior.mem_nhds y
  have n := a.mem (v.f p) ⟨_, ⟨hp, ht⟩, rfl⟩
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset m (interior_subset.trans g.isOpen.subset))] at n
  obtain ⟨U, u, c, s⟩ := exists_mem_nhds_isClosed_subset (inter_mem m n)
  have t : X.g.TemporalAt v.clock (v.f p) :=
    let h := v.temporal0 (Lens.inside_K hp)
    ⟨h.cdAt, fun _ hw => h.pos _ ((congrFun (congrFun X.W.g_causal _) _).mp hw)⟩
  obtain ⟨d, -, h⟩ := Future.MarkerPatchAPI.get isOpen_interior
    (interior_mono i.spec.smaller.subset) g.einstein i.spec.panels y ok t u
  exact ⟨d, (closure_minimal h c).trans s⟩

/-! ## Compact envelope and target window -/

def gate (R : Set (V 4 × V 4)) : Set (cyl × X.M) :=
  (fun z => (v.L.mark z.2, v.f z.1)) '' {z ∈ R | z.1 0 = v.μ ∧ depth z.2 = 0}

lemma gate_mem {R : Set (V 4 × V 4)} : (q, x) ∈ v.gate R ↔
    ∃ p, (p, v.seat q) ∈ R ∧ p 0 = v.μ ∧ v.f p = x := by
  constructor
  · rintro ⟨⟨p, p'⟩, ⟨m, t, z⟩, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨p, ?_, t, rfl⟩
    show (p, v.L.station (v.L.mark p')) ∈ R
    rwa [v.focus.station_mark p' z]
  · rintro ⟨p, m, t, rfl⟩
    exact ⟨_, ⟨m, t, v.focus.depth_zero q⟩, Prod.ext (v.focus.mark_station q) rfl⟩

lemma compact_gate {R : Set (V 4 × V 4)} (c : IsClosed R) (s : R ⊆ v.B.links) :
    IsCompact (v.gate R) := by
  have k := v.sized.compact_links.of_isClosed_subset c s
  apply (k.inter_right ((isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const).inter
    (isClosed_eq (continuous_depth.comp continuous_snd) continuous_const))).image_of_continuousOn
  intro z hz
  obtain ⟨a, b⟩ := v.B.links_sub (s hz.1)
  exact (((v.focus.mark_cd.cdAt (v.germ (v.kb b))).continuousAt.comp continuous_snd.continuousAt).prodMk
    ((v.cd (v.kb a)).continuousAt.comp continuous_fst.continuousAt)).continuousWithinAt

abbrev envelope := v.gate v.B.links

lemma fence [Box.Optics] : Fence r v.envelope := by
  refine ⟨v.compact_gate v.B.closed_links subset_rfl, fun {q y} m h n => ?_⟩
  obtain ⟨p, l, t, rfl⟩ := v.gate_mem.mp m
  have a := Box.Optics.link v.safe l
  have b := (v.cut_seat h).2.1
  obtain ⟨g, -, t'⟩ := (a.2.2 b.2.le).resolve_left fun u => n ((v.pre a.1).mpr u)
  have hp : p ∈ v.B.H := ⟨a.1, g⟩
  obtain ⟨_, le, e, z⟩ := v.ruling hp
  refine ⟨_, _, le.lt_of_ne (v.before_end hp t.le ∘ z.mpr), ?_, e.symm⟩
  rw [t', ← v.endpoint b (v.focus.depth_zero q)]
  exact v.mark_seat (v.kb b.1)

/-- An open window ensuring the entire backwards link stays
vented and never far past the horizon. -/
def porch (E : Set (V 4)) (η : ℝ) : Set cyl :=
  v.L.targets (E ∩ {p ∈ v.band | v.B.gap p < η}) ∩ {q | v.μ < v.seat q 0}

variable {E : Set (V 4)} {η : ℝ}

lemma open_porch (g : v.L.Vent E) : IsOpen (v.porch E η) := by
  have o : IsOpen {p ∈ v.band | v.B.gap p < η} :=
    isOpen_iff_mem_nhds.mpr fun _ hp => inter_mem (v.germ hp.1)
      ((v.safe.cd_gap hp.1).continuousAt.eventually (gt_mem_nhds hp.2))
  exact (v.focus.open_targets (g.isOpen.inter o)).inter <|
    isOpen_lt continuous_const ((continuous_apply 0).comp v.focus.station_cd.continuous)

lemma porch_cut [Box.Optics] (g : v.L.Vent E)
    (pos : 0 < η) (h : Record.gap r.d q = 0)
    (ne : v.Z.smooth → q.2 ≠ r.scar) : q ∈ v.porch E η := by
  obtain ⟨j, b, t⟩ := v.cut_seat h
  refine ⟨⟨j, fun p l => ?_⟩, t⟩
  have a := Box.Optics.link v.safe l
  rcases a.2.2 b.2.le with u | ⟨u, -, tg⟩
  · exact ⟨g.mem p a.1 u.le (fun _ => v.focus.pre p a.1 u), v.kb a.1, u.trans pos⟩
  · refine ⟨g.mem p a.1 u.le (fun m => ?_), v.kb a.1, u.trans_lt pos⟩
    exact v.regular ⟨a.1, u⟩ (tg.trans_ne (v.regular_tag h (ne m)))

end View

/-- All settings, before choosing the pane. -/
structure Rig (r : Runaway X) extends View r where
  i : Input toView.Z r
  setup : Setup toView.Z r
  E : Set (V 4)
  vent : L.Vent E
  η : ℝ
  b : Sky → ℝ
  barrier : Barrier toView.Z r b toView.envelope toView.buffer
  post : postDom r b ⊆ toView.porch E η
  d : toView.StampPatch
  tuck : toView.tucked d

lemma View.rig_exists [Box.Optics] [Future.MarkerPatchAPI]
    [IndexAPI] (v : View r) (i : Input v.Z r) (s : Setup v.Z r) {E} (g : v.L.Vent E)
    {η} (pos : 0 < η) : ∃ m : Rig r, m.L = v.L ∧ m.E = E ∧ m.η = η := by
  obtain ⟨b, bar, post⟩ := IndexAPI.choose s v.fence v.buffer_pos _ (v.open_porch g)
    fun θ hd => v.porch_cut g pos (sub_self _) hd
  obtain ⟨d, tuck⟩ := v.mark_exists i
  exact ⟨⟨v, i, s, E, g, η, b, bar, post, d, tuck⟩, rfl, rfl, rfl⟩

namespace Rig
variable (m : Rig r)

def N := m.porch m.E m.η ∩ spanDom r m.b

lemma post_sub : postDom r m.b ⊆ m.N := fun _ h => ⟨m.post h, Or.inr h⟩

lemma open_N : IsOpen m.N := (m.open_porch m.vent).inter m.barrier.isOpen

lemma strip_sub : strip r.d m.b ⊆ m.N := fun _ h => m.post_sub ⟨h.1.le, h.2⟩

lemma available : m.N ⊆ m.L.targets m.E :=
  fun _ h => ⟨h.1.1.1, fun p l => (h.1.1.2 p l).1⟩

include m

lemma goodS : X.W.Good ∞ r.S := m.i.spec.smaller.wall

lemma goodU : X.W.Good m.Z.wall X.U :=
  m.setup.mg.toGood.of_le wall_low wall_high

lemma US : X.U ⊆ r.S := m.i.spec.smaller.subset

lemma om_tuck (h : x ∈ closure m.d.O) : 0 < X.Ω x :=
  m.goodS.pos (m.tuck h).1

lemma early (hp : p ∈ m.band) (h : m.f p ∈ m.d.O) : p 0 < m.μ := by
  obtain ⟨_, ⟨j, t⟩, e⟩ := (m.tuck (subset_closure h)).2
  rwa [← m.inj (m.ib j) hp e]

end Rig

structure Host (r : Runaway X) extends Rig r where
  Y : Pane
  perfect : L.Perfect E Y
  label : ℝ

/-! ## Working domain -/

namespace Host
variable (m : Host r)

abbrev pane := m.L.wall m.Y
abbrev use := m.L.usable m.E m.Y.g

lemma ready : m.B.Ready m.Y.g :=
  m.safe.ready m.perfect.agrees.toFits.three

def late := {p ∈ m.use | m.μ < p 0}
def annex := m.f '' m.late

/-- Pre, marker interior, and the usable late chart. -/
def F := X.U ∪ (m.d.O ∪ m.annex)

lemma lt_inside : m.late ⊆ m.L.inside := fun _ h => h.1.1

lemma lt_K : m.late ⊆ m.B.K := fun _ h => Lens.inside_K (m.lt_inside h)

lemma lt_band : m.late ⊆ m.band := m.lt_K.trans (fun _ => m.kb)

lemma lt_clear (hm : m.Z.smooth) : m.late ⊆ m.L.clear :=
  fun _ h => m.vent.subset hm (Lens.usable_sub h.1)

/-- Through regularity at usable late points at the final arm order. -/
lemma placement (hp : p ∈ m.late) :
    ∀ᶠ q in 𝓝 p, CdAt (flat 4) X.M (m.Z.wall + 1) m.f q ∧
      CdAt (flat 4) line m.Z.wall m.a q := by
  by_cases hm : m.Z.smooth
  · rw [smooth_wall hm]
    exact (m.focus.isOpen.eventually_mem (m.lt_clear hm hp)).mono fun _ h =>
      ⟨(m.smooth h).1, (m.smooth h).2.1⟩
  · exact (m.germ (m.lt_band hp)).mono fun _ h =>
      ⟨(m.cd h).of_le (add_le_add (finite_wall hm) le_rfl), (m.cd_a h).of_le (finite_wall hm)⟩

lemma seat_late (h : q ∈ m.N) : m.seat q ∈ m.late :=
  ⟨Lens.common_usable m.perfect.agrees (m.available h), h.1.2⟩

lemma from_pre [Box.Optics] (hp : p ∈ m.L.inside) (h : m.f p ∈ X.U)
    (t : m.μ < p 0) : p ∈ m.late :=
  ⟨Lens.common_usable m.perfect.agrees (m.focus.pre_common m.vent hp
    ((m.pre (Lens.inside_K hp)).mp h)), t⟩

lemma UF : X.U ⊆ m.F := subset_union_left

lemma OF : m.d.O ⊆ m.F := subset_union_left.trans subset_union_right

lemma annexF : m.annex ⊆ m.F := subset_union_right.trans subset_union_right

lemma lateF (hp : p ∈ m.late) : m.f p ∈ m.F := m.annexF ⟨_, hp, rfl⟩

lemma markerS : m.d.O ⊆ r.S :=
  fun _ h => interior_subset (m.tuck (subset_closure h)).1

lemma FD : m.F ⊆ r.D := union_subset m.i.spec.full.subset
  (union_subset (m.markerS.trans m.i.spec.subset)
    (image_subset_iff.mpr fun _ hp => m.maps (m.lt_band hp) (m.lt_inside hp).1))

lemma nhalf : m.F ⊆ {x | 0 ≤ X.Ω x} := m.FD.trans m.i.good.isOpen.subset

lemma relU : RelOpen X.U m.F := m.goodU.isOpen.mono m.UF m.nhalf

lemma late_use : RelOpen m.late m.use :=
  (RelOpen.refl _).inter_open (isOpen_lt continuous_const (continuous_apply 0))

lemma good_late : m.pane.Good m.Z.wall m.late := m.perfect.good.mono m.late_use

section
variable [Geometry.TubeAPI]

lemma open_late : RelOpen m.late half :=
  m.late_use.trans (Lens.open_usable m.ready m.vent.isOpen)

lemma open_annex : X.W.Open m.annex :=
  m.image_rel m.open_late m.lt_band

lemma rel_annex : RelOpen m.annex m.F :=
  m.open_annex.mono m.annexF m.nhalf

lemma openF : X.W.Open m.F := by
  refine ⟨m.nhalf, ?_⟩
  rintro _ (h|h|h)
  · exact mem_of_superset (m.goodU.isOpen.mem _ h) m.UF
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (m.d.isOpen.mem_nhds h) m.OF)
  · exact mem_of_superset (m.open_annex.mem _ h) m.annexF

lemma relF : RelOpen m.F r.D := m.openF.mono m.FD m.i.good.isOpen.subset

lemma rel_world : RelOpen m.F (world m.Z r) := by
  unfold world
  split
  · rename_i hm
    have hs : m.F ⊆ r.S := union_subset m.US (union_subset m.markerS
      (image_subset_iff.mpr fun _ hp => (m.smooth (m.lt_clear hm hp)).2.2 (m.lt_inside hp).1))
    exact m.openF.mono hs m.goodS.isOpen.subset
  · exact m.relF

end

/-! ## Insert fields

Use a closed reserve through the wall, containing `late` in its interior.
-/

def reserve := {p ∈ closedBand (m.B.R / 2) | m.μ ≤ p 0 ∧ m.B.beta p ≤ m.B.T}

def film := m.f '' m.reserve

lemma compact_reserve : IsCompact m.reserve :=
  (compact_closedBand _).inter_right
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le m.B.continuous_beta continuous_const))

lemma reserve_band : m.reserve ⊆ m.band :=
  let l := half_lt_self m.safe.R_pos
  fun _ h => ⟨h.1.1.trans_lt l, h.1.2.trans_lt l⟩

lemma closed_film : IsClosed m.film :=
  (m.compact_reserve.image_of_continuousOn fun _ h =>
    (m.cd (m.reserve_band h)).continuousAt.continuousWithinAt).isClosed

lemma film_not_marker : m.film ⊆ m.d.Oᶜ := by
  rintro _ ⟨_, h, rfl⟩ o
  exact (m.early (m.reserve_band h) o).not_ge h.2.1

lemma small (hp : p ∈ m.B.K) : p ∈ Record.band (m.B.R / 2) := by
  constructor
  · rw [abs_of_nonneg hp.1]
    exact (m.safe.K_time hp).trans_lt (by
      have s : 4 * m.B.T < m.B.R := m.sized.T_small
      linarith [m.sized.R_pos])
  · rw [abs_of_nonneg hp.2.1]
    exact (m.safe.K_depth hp).trans_lt (by
      have s : 4 * m.B.Z < m.B.R := m.sized.Z_small
      linarith [m.sized.R_pos])

lemma reserve_mem (hp : p ∈ m.B.K) (t : m.μ ≤ p 0) : p ∈ m.reserve :=
  ⟨band_sub (m.small hp), t, hp.2.2⟩

lemma reserve_germ (hp : p ∈ m.late) : ∀ᶠ q in 𝓝 p, q ∈ m.reserve := by
  filter_upwards [open_band.mem_nhds (m.small (m.lt_K hp)),
    (continuous_apply (0 : Fin 4)).continuousAt.eventually (lt_mem_nhds hp.2),
    m.B.continuous_beta.continuousAt.eventually (gt_mem_nhds (m.lt_inside hp).2.2)]
    with q a b c
  exact ⟨band_sub a, b.le, c.le⟩

lemma reserve_inside (hp : p ∈ m.reserve) (h : m.f p ∈ X.U) : p ∈ m.L.inside := by
  have t := m.μpos.trans_le hp.2.1
  have k : p ∈ m.B.K := ⟨t.le, (m.pull (m.reserve_band hp)).nonneg_iff.mpr
    (m.goodU.nonneg h), hp.2.2⟩
  exact ⟨k.2.1, t, m.safe.beta_lt k ((m.pre k).mp h).le⟩

abbrev pig := m.d.h m.label

def gain (x : X.M) := (m.a (m.loc x))⁻¹

open Classical in
def pair (x : X.M) : ℝ × Cone 4 :=
  if x ∈ m.film then
    (m.gain x * m.pane.Ω (m.loc x),
      ((m.pane.h.cone (m.loc x)).pull (jac X.M (flat 4) m.loc x)).scale (m.gain x ^ 2))
  else
    (X.Ω x, if x ∈ m.d.O then (m.pig.cone x).scale (X.Ω x ^ 2) else X.h.cone x)

/-- provisional wall -/
def W : Wall X.M where
  h := ⟨fun x => (m.pair x).2⟩
  Ω x := (m.pair x).1
  mark := X.mark

lemma gain_f (hp : p ∈ m.band) : m.gain (m.f p) = (m.a p)⁻¹ := by
  rw [gain, m.loc_f hp]

lemma dye (hp : p ∈ m.reserve) : Dye m.W m.pane m.loc (m.f p) (m.gain (m.f p)) := by
  have b := m.reserve_band hp
  have pos : 0 < m.gain (m.f p) := by rw [m.gain_f b]; exact inv_pos.mpr (m.pull b).pos
  have f : m.f p ∈ m.film := ⟨_, hp, rfl⟩
  refine ⟨pos, ?_, ?_⟩
  · change (m.pair _).1 = _
    rw [pair, ite_eq_left f]
  · change (m.pair _).2 = _
    rw [pair, ite_eq_left f]

lemma thrust (hp : p ∈ m.reserve) : Dye m.pane m.W m.f p (m.a p) := by
  rw [m.flip (m.reserve_band hp), ← m.gain_f (m.reserve_band hp)]
  exact m.dye hp

def Old (x : X.M) : Prop := m.pair x = (X.Ω x, X.h.cone x)

lemma old_out (nf : x ∉ m.film) (no : x ∉ m.d.O) : m.Old x := by
  rw [Old, pair, ite_eq_right nf, ite_eq_right no]

lemma pig_O (ho : x ∈ m.d.O) :
    m.W.Ω x = X.Ω x ∧ m.W.h.cone x = (m.pig.cone x).scale (X.Ω x ^ 2) := by
  change (m.pair x).1 = _ ∧ (m.pair x).2 = _
  rw [pair, ite_eq_right (fun f => m.film_not_marker f ho), ite_eq_left ho]
  exact ⟨rfl, rfl⟩

lemma pos_O (ho : x ∈ m.d.O) : 0 < m.W.Ω x :=
  (m.om_tuck (subset_closure ho)).trans_eq (m.pig_O ho).1.symm

lemma old_film (b : p ∈ m.band) (f : m.f p ∈ m.film)
    (z : m.Y.z p = depth p) (g : m.Y.g p = m.B.g₀ p) : m.Old (m.f p) := by
  have a := (m.flip b).mp (m.pull b)
  rw [Old, pair, ite_eq_left f, m.gain_f b]
  apply Prod.ext
  · change _ * _ = _
    rw [← show X.W.Ω = X.Ω from rfl, a.om, m.loc_f b]
    exact congrArg _ z
  · have c : m.pane.h.cone p = m.L.mother.h.cone p := congrArg Cone.ofSlice g
    change Cone.scale _ _ = X.W.h.cone _
    rw [a.cone, m.loc_f b, c]

lemma old_pre (hx : x ∈ X.U) : m.Old x := by
  by_cases f : x ∈ m.film
  · obtain ⟨p, hp, rfl⟩ := f
    have k := Lens.inside_K (m.reserve_inside hp hx)
    have neg := (m.pre k).mp hx
    exact m.old_film (m.reserve_band hp) ⟨_, hp, rfl⟩ (m.perfect.pre _ k neg)
      (m.perfect.agrees.eq _ k neg.le)
  by_cases o : x ∈ m.d.O
  · have pos := m.om_tuck (subset_closure o)
    exact Prod.ext (m.pig_O o).1 ((m.pig_O o).2.trans (by
      have e : m.pig.cone x = X.W.g.cone x := m.d.agree _ (m.goodU.interior_iff.mpr ⟨hx, pos⟩)
      rw [e, Wall.g_cone pos, Cone.scale_scale,
        mul_inv_cancel₀ (pow_ne_zero _ pos.ne'), Cone.scale_one]))
  exact m.old_out f o

lemma eq_cone : EqOn m.W.h.cone X.h.cone X.U :=
  fun _ h => congrArg Prod.snd (m.old_pre h)

lemma eq_scale : EqOn m.W.Ω X.Ω X.U :=
  fun _ h => congrArg Prod.fst (m.old_pre h)

lemma old_germ [Box.Optics] (hx : x ∈ X.U) (na : x ∉ m.annex) :
    ∀ᶠ y in 𝓝 x, m.Old y := by
  rcases m.goodU.dichotomy hx with i | w
  · exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp i)).mono fun _ => m.old_pre
  have no : ∀ᶠ y in 𝓝 x, y ∉ m.d.O :=
    not_frequently.mp ∘ mt mem_closure_iff_frequently.mpr <| fun h => (m.om_tuck h).ne' w.2
  by_cases h : x ∈ m.film
  · obtain ⟨p, hp, rfl⟩ := h
    have b := m.reserve_band hp
    have t : p 0 = m.μ := hp.2.1.eq_or_lt.elim Eq.symm fun l =>
      (na ⟨p, m.from_pre (m.reserve_inside hp hx) hx l, rfl⟩).elim
    have z : depth p = 0 := (m.pull b).zero_iff.mpr w.2
    obtain ⟨a, c⟩ := m.perfect.seam p z t
    apply m.through b
    filter_upwards [m.germ b, c, a, (m.cd b).continuousAt.eventually no] with q qb zq gq oq
    by_cases f : m.f q ∈ m.film
    · exact m.old_film qb f zq gq
    exact m.old_out f oq
  filter_upwards [m.closed_film.isOpen_compl.mem_nhds h, no] with y f o using m.old_out f o

/-! ## Regularity and face -/

lemma gauge {S : Set X.M} (s : S ⊆ X.U)
    (hr : RegNear m.W.h m.Z.wall S) (hc : CdNear X.M line m.Z.wall m.W.Ω S) :
    X.W.GaugeChange m.W m.Z.wall S := by
  refine ⟨hr, hc, fun x h => ⟨1, one_pos, ?_, ?_⟩, fun _ _ => rfl⟩
  · rw [one_mul]; exact m.eq_scale (s h)
  · rw [one_pow, Cone.scale_one]; exact m.eq_cone (s h)

def museum := X.U ∩ interior {x | m.Old x}

lemma good_museum [CurvatureAPI] : m.W.Good m.Z.wall m.museum := by
  have g : X.W.Good m.Z.wall m.museum :=
    m.goodU.mono ((RelOpen.refl X.U).inter_open isOpen_interior)
  have e {x} (h : x ∈ m.museum) : ∀ᶠ y in 𝓝 x, m.Old y :=
    mem_interior_iff_mem_nhds.mp h.2
  exact (m.gauge inter_subset_left
    (RegNear.congr g.regularNear fun _ h => (e h).mono fun _ => congrArg Prod.snd)
    (g.cdNear.congr fun _ h => (e h).mono fun _ => congrArg Prod.fst)).good g

lemma physical_O : EqOn m.W.g.cone m.pig.cone m.d.O := by
  intro x h
  have e := m.pig_O h
  rw [Wall.g_cone (m.pos_O h), e.2, ← e.1, Cone.scale_scale,
    inv_mul_cancel₀ (pow_ne_zero _ (m.pos_O h).ne'), Cone.scale_one]

lemma local_O : m.W.Local ∞ m.d.O := by
  have c := m.goodS.cdNear.mono m.markerS
  have ein : m.pig.Einstein (-3) ∞ m.d.O :=
    (m.d.einstein _).mono m.d.isOpen subset_union_right
  have nf {x} (h : x ∈ m.W.face m.d.O) := (m.pos_O h.1).ne' h.2
  refine {
    low := by decide
    high := le_rfl
    isOpen := ⟨fun _ h => (m.pos_O h).le,
      fun _ h => mem_nhdsWithin_of_mem_nhds (m.d.isOpen.mem_nhds h)⟩
    regularNear := ⟨_, subset_rfl, ?_⟩
    cdNear := c.congr fun _ h => by
      filter_upwards [m.d.isOpen.mem_nhds h] with y hy using (m.pig_O hy).1
    transverse := fun _ h => (nf h).elim
    param_exists := fun _ h => (nf h).elim
    einstein := by rw [m.d.isOpen.interior_eq]; exact ein.congr m.physical_O
  }
  have c2 : CdOn X.M line ∞ (fun x => X.Ω x ^ 2) m.d.O :=
    fun _ h => ((c.cdAt h).pow _).cdWithinAt
  exact (rescale_regular ein.toRegular c2 (fun _ h =>
    pow_pos (m.om_tuck (subset_closure h)) _)).congr fun _ h => (m.pig_O h).2

lemma thrust_late (hp : p ∈ m.late) : Dye m.pane m.W m.f p (m.a p) :=
  m.thrust (m.reserve_mem (m.lt_K hp) hp.2.le)

lemma mark_late : EqOn (m.W.mark ∘ m.f) m.pane.mark (m.pane.face m.late) :=
  fun _ h => m.mark (m.lt_band h.1) ((m.perfect.face _ h.1.1).mp h.2)

lemma left_annex : LeftInvOn m.f m.loc m.annex := by
  rintro _ ⟨_, hp, rfl⟩
  rw [m.loc_f (m.lt_band hp)]

lemma rel_chart : RelOpen m.annex (m.loc ⁻¹' m.late) := by
  constructor
  · rintro _ ⟨_, hp, rfl⟩
    rwa [mem_preimage, m.loc_f (m.lt_band hp)]
  · rintro _ ⟨_, hp, rfl⟩
    refine mem_nhdsWithin_iff_eventually.mpr (m.through (m.lt_band hp) ?_)
    filter_upwards [m.germ (m.lt_band hp)] with y hy h
    rw [mem_preimage, m.loc_f hy] at h
    exact ⟨_, h, rfl⟩

lemma ink (hx : x ∈ m.annex) :
    ∀ᶠ y in 𝓝 x, CdAt X.M (flat 4) (m.Z.wall + 1) m.loc y ∧ CdAt X.M line m.Z.wall m.gain y ∧
      Dye m.W m.pane m.loc y (m.gain y) := by
  obtain ⟨_, hp, rfl⟩ := hx
  apply m.through (m.lt_band hp)
  filter_upwards [m.placement hp, m.reserve_germ hp] with q h r'
  have b := m.reserve_band r'
  have c := h.1.cdAt_left_inverse (self_le_add_left _ _) (m.det b) (m.germ_left b)
  refine ⟨c, ?_, m.dye r'⟩
  show CdAt X.M line m.Z.wall ((fun p => (m.a p)⁻¹) ∘ m.loc) _
  refine CdAt.comp _ ?_ (c.of_le (self_le_add_right _ _))
  rw [m.loc_f b]
  exact h.2.inv (m.pull b).pos.ne'

lemma good_annex [CurvatureAPI] : m.W.Good m.Z.wall m.annex := by
  refine (reprint (a := m.gain) m.good_late m.goodS.reg₂ m.rel_chart
    (cdNear_iff.mpr fun _ h => (m.ink h).mono fun _ h => h.1)
    ?_ m.left_annex.injOn
    (cdNear_iff.mpr fun _ h => (m.ink h).mono fun _ h => h.2.1)
    (fun _ h => (m.ink h).mono fun _ h => h.2.2) ?_).1
  · rintro _ ⟨_, hp, rfl⟩
    exact m.det_loc (m.lt_band hp)
  · rintro _ ⟨⟨_, hp, rfl⟩, z⟩
    rw [Function.comp_apply, m.loc_f (m.lt_band hp)]
    exact (m.mark_late ⟨hp, (m.thrust_late hp).zero_iff.mpr z⟩).symm

variable [CurvatureAPI] [Box.Optics]

lemma provisional : m.W.Local m.Z.wall m.F := by
  refine Local.of_cover wall_low wall_high m.goodS.reg₂ ?_
  intro x h
  by_cases a : x ∈ m.annex
  · exact ⟨_, a, m.annexF, m.good_annex.toLocal⟩
  rcases h with u | o | e
  · exact ⟨m.museum, ⟨u, mem_interior_iff_mem_nhds.mpr (m.old_germ u a)⟩,
      inter_subset_left.trans m.UF, m.good_museum.toLocal⟩
  · exact ⟨_, o, m.OF, m.local_O.of_le wall_low wall_high⟩
  · exact (a e).elim

lemma embed_late : m.pane.Emb m.W m.Z.wall m.late m.F m.f := by
  refine ⟨Imm.of_conformal m.good_late.toBasic m.provisional.toBasic (fun _ => m.lateF)
    ?_ (fun _ h => ⟨_, (m.thrust_late h).conformal⟩) m.mark_late, m.inj.mono m.lt_band⟩
  exact cdNear_iff.mpr fun _ h => (m.placement h).mono fun _ => And.left

lemma embed_pre : X.W.Emb m.W m.Z.wall X.U m.F id :=
  let h := m.provisional.mono m.relU
  ((m.gauge subset_rfl h.regularNear h.cdNear).emb m.goodU.toBasic).restrict subset_rfl m.UF

variable [Geometry.TubeAPI]

lemma eq_face : m.W.face m.F = X.W.face m.F := by
  rw [m.provisional.face_eq, (m.i.good.mono m.relF).face_eq]

lemma good : m.W.Good m.Z.wall m.F :=
  ⟨m.provisional, m.eq_face ▸ (m.i.good.mono m.relF).injOn⟩

end Host
end

/-!
## Crossing control

First, a trapped temporal region and a future barrier for each positive
threshold in it. The threshold at the seam is the one used to compare
pasts against those computed in the perturbed triangle.
-/

section
namespace Host

open Set Filter Topology Bichar Wall
open scoped ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {X : Universe} {r : Runaway X} {p p' : V 4} {q : cyl} {x y : X.M} (m : Host r)

section
variable {M : Mfd 4} {g : Lor M} {U S T : Set M} {x y : M} {p : ℝ → M}

lemma divide (c : g.CausalOn p (Icc 0 1)) (h : MapsTo p (Icc 0 1) U) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : g.Causal U (p 0) (p t) ∧ g.Causal U (p t) (p 1) :=
  ⟨(c.mono (Icc_subset_Icc le_rfl ht.2)).causal ht.1
    (fun _ ha => h (Icc_subset_Icc le_rfl ht.2 ha)),
   (c.mono (Icc_subset_Icc ht.1 le_rfl)).causal ht.2
    (fun _ ha => h (Icc_subset_Icc ht.1 le_rfl ha))⟩

lemma via (h : g.Causal U x y) (s : ∀ z, g.Causal U x z → g.Causal U z y → z ∈ S) :
    g.Causal S x y := by
  obtain ⟨p, c, m, rfl, rfl⟩ := h
  exact ⟨p, c, fun _ ht => s _ (divide c m ht).1 (divide c m ht).2, rfl, rfl⟩

lemma divide_open (h : g.Causal U x y) (o : RelOpen S U) (o' : RelOpen T U)
    (d : Disjoint S T) (l : x ∈ S) (r : y ∈ T) :
    ∃ z, g.Causal U x z ∧ g.Causal U z y ∧ z ∉ S ∧ z ∉ T := by
  obtain ⟨A, ho, rfl⟩ := o.exists_open
  obtain ⟨B, ht, rfl⟩ := o'.exists_open
  obtain ⟨p, c, m, rfl, rfl⟩ := h
  have bad : ¬ p '' Icc 0 1 ⊆ A ∪ B := by
    intro h
    obtain ⟨_, ⟨_, a, rfl⟩, b, e⟩ := (isPreconnected_Icc.image p c.continuousOn) A B ho ht h
      ⟨_, ⟨_, left_mem_Icc.mpr zero_le_one, rfl⟩, l.2⟩
      ⟨_, ⟨_, right_mem_Icc.mpr zero_le_one, rfl⟩, r.2⟩
    exact disjoint_left.mp d ⟨m a, b⟩ ⟨m a, e⟩
  obtain ⟨_, ⟨_, a, rfl⟩, n⟩ := not_subset.mp bad
  exact ⟨_, (divide c m a).1, (divide c m a).2, fun u => n (Or.inl u.2), fun v => n (Or.inr v.2)⟩

lemma halo (o : RelOpen S U) (hx : x ∈ S) : ∃ V ∈ 𝓝 x, U ∩ V ⊆ S := by
  obtain ⟨_, a, rfl⟩ := o.exists_open
  exact ⟨_, a.mem_nhds hx.2, subset_rfl⟩
end

def field := m.F ∩ m.f '' m.L.inside

lemma open_field : RelOpen m.field m.F := by
  obtain ⟨_, a, e⟩ := (m.image_rel m.L.open_inside (fun _ => m.ib)).exists_open
  rw [field, e, ← inter_assoc, inter_eq_self_of_subset_left m.nhalf]
  exact (RelOpen.refl _).inter_open a

lemma field_late (hp : p ∈ m.late) : m.f p ∈ m.field :=
  ⟨m.lateF hp, _, m.lt_inside hp, rfl⟩

lemma field_cover : m.F ⊆ X.U ∪ m.field := by
  rintro _ (h|h|⟨_, h, rfl⟩)
  · exact Or.inl h
  · obtain ⟨_, i, rfl⟩ := (m.tuck (subset_closure h)).2
    exact Or.inr ⟨m.OF h, _, i.1, rfl⟩
  · exact Or.inr (m.field_late h)

lemma field_at (hp : p ∈ m.band) (h : m.f p ∈ m.field) : p ∈ m.L.inside := by
  obtain ⟨_, hi, e⟩ := h.2
  rwa [← m.inj (m.ib hi) hp e]

lemma field_pos (hx : x ∈ m.field) : 0 < m.clock x := by
  obtain ⟨_, h, rfl⟩ := hx.2
  rw [m.clock_f (m.ib h)]
  exact h.2.1

lemma causal_U (h : x ∈ X.U) : m.W.h.causal x = X.h.causal x :=
  congrArg Cone.causal (m.eq_cone h)

lemma causal_O (h : x ∈ m.d.O) : m.W.h.causal x = m.pig.causal x :=
  (congrFun m.W.g_causal.symm x).trans (congrArg Cone.causal (m.physical_O h))

lemma field_clock : m.W.h.TemporalOn m.clock m.field := by
  intro x hx
  rcases hx.1 with h|h|⟨_, h, rfl⟩
  · obtain ⟨_, i, rfl⟩ := hx.2
    have t := m.temporal0 (Lens.inside_K i)
    exact ⟨t.cdAt, fun w hw => t.pos w (m.causal_U h ▸ hw)⟩
  · have t := m.d.temporal m.label x h
    exact ⟨t.cdAt, fun w hw => t.pos w (m.causal_O h ▸ hw)⟩
  · exact m.temporal (m.lt_band h) (m.thrust_late h) (m.ready.time_K _ (m.lt_K h))

def zone (a : ℝ) := {x ∈ m.field | a ≤ m.clock x}

variable {a : ℝ}

/-- All positive subthresholds have closed future side. -/
lemma open_below (ha : 0 < a) : RelOpen (m.F \ m.zone a) m.F := by
  let K := {p ∈ m.B.K | a ≤ p 0}
  have z : m.zone a = m.F ∩ m.f '' K := by
    apply Subset.antisymm
    · rintro _ ⟨⟨f, _, i, rfl⟩, t⟩
      rw [m.clock_f (m.ib i)] at t
      exact ⟨f, _, ⟨Lens.inside_K i, t⟩, rfl⟩
    · rintro _ ⟨f, _, ⟨k, t⟩, rfl⟩
      refine ⟨?_, by rwa [m.clock_f (m.kb k)]⟩
      rcases m.field_cover f with h|h
      · exact ⟨f, _, ⟨k.2.1, ha.trans_le t, m.safe.beta_lt k ((m.pre k).mp h).le⟩, rfl⟩
      · exact h
  have c : IsCompact K := m.sized.compact_K.inter_right
    (isClosed_le continuous_const (continuous_apply 0))
  have d := (c.image_of_continuousOn (f := m.f) fun _ h =>
    (m.cd (m.kb h.1)).continuousAt.continuousWithinAt).isClosed
  rw [z, show m.F \ (m.F ∩ m.f '' K) = m.F ∩ (m.f '' K)ᶜ by ext; simp]
  exact (RelOpen.refl _).inter_open d.isOpen_compl

lemma future_zone (ha : 0 < a) (c : m.W.h.Causal m.F x y) : x ∈ m.zone a → y ∈ m.zone a := by
  refine c.of_local (fun x y => x ∈ m.zone a → y ∈ m.zone a)
    (fun h h' => h' ∘ h) (fun z hz => ?_)
  by_cases l : z ∈ m.zone a
  · obtain ⟨_, n, s⟩ := halo m.open_field l.1
    exact ⟨_, n, fun _ _ d h =>
      ⟨s d.right_mem, h.2.trans ((d.mono s).temporal_le m.field_clock)⟩⟩
  · obtain ⟨_, n, s⟩ := halo (m.open_below ha) ⟨hz, l⟩
    exact ⟨_, n, fun _ _ d h => ((s d.left_mem).2 h).elim⟩

lemma future (c : m.W.h.Causal m.F x y) (h : x ∈ m.field) : y ∈ m.field :=
  (m.future_zone (m.field_pos h) c ⟨h, le_rfl⟩).1

/-! ### The seam

In the zone at or above seam, all causal paths map into K.
-/

abbrev upper := m.zone m.μ
abbrev lg := Lor.ofSlice m.Y.g

lemma zone_loc (hx : x ∈ m.upper) :
    m.loc x ∈ m.reserve ∧ m.loc x ∈ m.B.K ∧ m.f (m.loc x) = x := by
  obtain ⟨⟨-, _, i, rfl⟩, h⟩ := hx
  rw [m.clock_f (m.ib i)] at h
  rw [m.loc_f (m.ib i)]
  exact ⟨m.reserve_mem (Lens.inside_K i) h, Lens.inside_K i, rfl⟩

lemma send [Lor.PathCalc] (c : m.W.h.Causal m.F x y) (h : x ∈ m.upper) :
    m.lg.Causal m.B.K (m.loc x) (m.loc y) := by
  have d : m.W.h.Causal m.upper x y := via c fun _ a _ => m.future_zone m.μpos a h
  refine d.map (fun _ hx => (m.zone_loc hx).2.1) (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨_, i, rfl⟩ := hz.1.2
    exact m.cd_loc (m.ib i)
  · obtain ⟨r', k, e⟩ := m.zone_loc hz
    rw [← e]
    exact fun _ => ((m.dye r').causal (m.det_loc (m.kb k))).mp

lemma upper_annex : m.annex ⊆ m.upper := by
  rintro _ ⟨_, h, rfl⟩
  refine ⟨m.field_late h, ?_⟩
  rw [m.clock_f (m.lt_band h)]
  exact h.2.le

lemma seam_point [Box.Optics] (h : x ∈ m.upper) (na : x ∉ m.annex) :
    x ∈ X.U ∧ m.clock x = m.μ := by
  obtain ⟨⟨f, _, i, rfl⟩, t⟩ := h
  rw [m.clock_f (m.ib i)] at t ⊢
  rcases f with u|o|a
  · exact ⟨u, t.eq_or_lt.elim Eq.symm fun l => (na ⟨_, m.from_pre i u l, rfl⟩).elim⟩
  · exact ((m.early (m.ib i) o).not_ge t).elim
  · exact (na a).elim

/-- Conversely any path in the triangle ending late and starting at
or above seam in the provisional domain maps to a causal path there. -/
lemma receive [Lor.PathTheory] (c : m.lg.Causal m.B.K p p')
    (h : m.f p ∈ m.F) (t : m.μ ≤ p 0) (l : p' ∈ m.late) :
    m.W.h.Causal m.F (m.f p) (m.f p') := by
  have d : m.lg.Causal (m.reserve ∩ m.f ⁻¹' m.F) p p' := by
    apply via c
    intro b a z
    by_cases n : p = b
    · subst b
      exact ⟨m.reserve_mem c.left_mem t, h⟩
    have u : m.μ < b 0 := t.trans_lt (a.temporal_lt m.ready.good_K m.ready.time_K n)
    exact ⟨m.reserve_mem a.right_mem u.le, m.lateF
      ⟨Lens.usable_past m.ready l.1 z (m.μpos.trans u), u⟩⟩
  exact d.map (fun _ h => h.2) (fun _ h => m.cd_f (m.reserve_band h.1))
    fun _ h _ => ((m.thrust h.1).causal (m.det (m.reserve_band h.1))).mp

lemma cross [Box.Optics] [Geometry.TubeAPI]
    (c : m.W.h.Causal m.F x y) (hx : x ∉ m.annex) (hy : y ∈ m.annex) :
    ∃ z ∈ m.upper, z ∈ X.U ∧ m.clock z = m.μ ∧
      m.W.h.Causal m.F x z ∧ m.W.h.Causal m.F z y := by
  by_cases h : x ∈ m.upper
  · exact ⟨x, h, (m.seam_point h hx).1, (m.seam_point h hx).2, .refl c.left_mem, c⟩
  obtain ⟨z, l, r', n, a⟩ := divide_open c (m.open_below m.μpos) m.rel_annex
    (disjoint_left.mpr fun _ u b => u.2 (m.upper_annex b)) ⟨c.left_mem, h⟩ hy
  have u : z ∈ m.upper := by_contra fun e => n ⟨l.right_mem, e⟩
  exact ⟨z, u, (m.seam_point u a).1, (m.seam_point u a).2, l, r'⟩

/-! ### Pre is past and strong causality persists -/

lemma past_upper [Lor.PathCalc] [Box.Optics] (c : m.W.h.Causal m.F x y)
    (hx : x ∈ m.upper) (hy : y ∈ X.U) : x ∈ X.U := by
  obtain ⟨k, ex⟩ := (m.zone_loc hx).2
  obtain ⟨k', ey⟩ := (m.zone_loc (m.future_zone m.μpos c hx)).2
  have l := Box.Optics.link m.safe (m.perfect.agrees.link (m.send c hx))
  have n := (m.pre k').mp (ey.symm ▸ hy)
  rw [← ex]
  exact (m.pre k).mpr ((l.2.2 n.le).resolve_right fun h => n.ne h.2.1)

lemma past_O (c : m.W.h.Causal m.d.O x y) (hy : y ∈ X.U) : x ∈ X.U := by
  have d : m.pig.Causal m.d.O x y :=
    c.change fun _ h => by rw [m.causal_O h]; exact fun _ => id
  exact interior_subset (m.d.past m.label (d.mono subset_union_right)
    (m.goodU.interior_iff.mpr ⟨hy, m.om_tuck (subset_closure c.right_mem)⟩))

lemma pre_causal (h : X.h.Causal X.U x y) : m.W.h.Causal m.F x y :=
  (h.change (h := m.W.h) (fun _ h => by rw [m.causal_U h]; exact fun _ => id)).mono m.UF

section
variable [Box.Optics] [Lor.PathCalc] [Geometry.TubeAPI]

lemma past : m.W.h.PastSet m.F X.U := by
  intro x y c
  refine c.of_local (fun x y => y ∈ X.U → x ∈ X.U) (fun h h' => h ∘ h') ?_
  rintro z (h|h|h)
  · obtain ⟨_, a, s⟩ := halo m.relU h
    exact ⟨_, a, fun _ _ d _ => s d.left_mem⟩
  · exact ⟨_, m.d.isOpen.mem_nhds h, fun _ _ d => m.past_O (d.mono inter_subset_right)⟩
  · obtain ⟨_, a, s⟩ := halo m.rel_annex h
    exact ⟨_, a, fun _ _ d =>
      m.past_upper (d.mono inter_subset_left) (m.upper_annex (s d.left_mem))⟩

lemma pre_leg (c : m.W.h.Causal m.F x y) (h : y ∈ X.U) : X.h.Causal X.U x y :=
  (via c (fun _ _ d => m.past d h)).change fun _ h =>
    by rw [m.causal_U h]; exact fun _ => id

lemma strong [Lor.LimitAPI] [CurvatureAPI] : m.W.h.StronglyCausal m.F := by
  intro x hx V n
  rcases m.field_cover hx with h|h
  · obtain ⟨_, a, s⟩ := halo m.relU h
    obtain ⟨_, b, t⟩ := m.i.spec.smaller.strong.mono m.US h V n
    refine ⟨_, inter_mem a b, ?_⟩
    intro _ i _ j _ c d
    have l := m.pre_leg d (s ⟨d.right_mem, j.1⟩)
    exact t i.2 j.2 (m.pre_leg c l.left_mem) l
  · obtain ⟨_, a, s⟩ := halo m.open_field h
    have sc := m.field_clock.stronglyCausal (m.good.goodOn.mono inter_subset_left)
    obtain ⟨_, b, t⟩ := sc h V n
    refine ⟨_, inter_mem a b, ?_⟩
    intro _ i _ j _ c d
    have u := s ⟨c.left_mem, i.1⟩
    exact t i.2 j.2 (via c fun _ l _ => m.future l u)
      (via d fun _ l _ => m.future l (m.future c u))

end

/-! ### BC crossing property -/

lemma early_wall [Box.Optics] [IndexAPI] (hx : x ∈ m.W.face m.F) (h : x ∉ m.annex) :
    x ∈ X.face ∧ Record.gap r.d (X.mark x) ≤ -m.buffer := by
  have u : x ∈ X.U := hx.1.resolve_right (fun e => (m.pos_O (e.resolve_right h)).ne' hx.2)
  have w : x ∈ X.face := ⟨u, (m.eq_scale u).symm.trans hx.2⟩
  refine ⟨w, le_of_not_gt (fun l => ?_)⟩
  have a := m.seat_gap (X.mark x)
  have n := a.trans_lt ((IndexAPI.pre m.setup).1 _ ⟨x, w, rfl⟩)
  have b := l.le.trans a.ge
  have z := m.focus.depth_zero (X.mark x)
  have i := m.face_inside z ⟨b, n.le⟩
  have t := m.late_face z b
  have u' := (m.pre (Lens.inside_K i)).mpr n
  exact h ⟨_, m.from_pre i u' t, m.goodU.injOn
    ⟨u', (m.pull (m.ib i)).zero_iff.mp z⟩ w (m.mark_seat (m.ib i))⟩

def link := {p : V 4 × V 4 | m.lg.Causal m.B.K p.1 p.2}

lemma link_sub : m.link ⊆ m.B.links := fun _ => m.perfect.agrees.link

lemma closed_link [Geometry.TubeAPI] : IsClosed m.link := m.ready.closed_past

lemma place (h : q ∈ m.N) :
    m.f (m.seat q) ∈ m.W.face m.F ∧ m.W.mark (m.f (m.seat q)) = q := by
  have l := m.seat_late h
  exact ⟨⟨m.lateF l, (m.thrust_late l).zero_iff.mp
    ((m.perfect.face _ l.1).mpr (m.focus.depth_zero q))⟩, m.mark_seat (m.lt_band l)⟩

lemma new : postDom r m.b ⊆ m.W.dom m.F :=
  fun _ h => ⟨_, m.place (m.post_sub h)⟩

section
variable [CurvatureAPI] [Box.Optics] [Geometry.TubeAPI]

lemma hits_iff (h : q ∈ m.N) :
    hits m.W m.F x q ↔ m.W.h.Causal m.F x (m.f (m.seat q)) := by
  obtain ⟨a, b⟩ := m.place h
  constructor
  · rintro ⟨_, w, e, c⟩
    rwa [m.good.injOn w a (e.trans b.symm)] at c
  · exact fun c => ⟨_, a, b, c⟩

variable [Lor.PathTheory]

lemma hits_annex (h : q ∈ m.N) (x' : x ∈ m.annex) :
    hits m.W m.F x q ↔ (m.loc x, m.seat q) ∈ m.link := by
  have l := m.seat_late h
  rw [m.hits_iff h]
  constructor
  · intro c
    have d := m.send c (m.upper_annex x')
    rw [m.loc_f (m.lt_band l)] at d
    exact d
  · obtain ⟨_, hp, rfl⟩ := x'
    rw [m.loc_f (m.lt_band hp)]
    exact fun d => m.receive d (m.lateF hp) hp.2.le l

lemma hits_compl (h : q ∈ m.N) (x' : x ∉ m.annex) :
    hits m.W m.F x q ↔ ∃ y, (q, y) ∈ m.gate m.link ∧ X.h.Causal X.U x y := by
  have l := m.seat_late h
  rw [m.hits_iff h]
  constructor
  · intro c
    obtain ⟨y, a, u, t, d, e⟩ := m.cross c x' ⟨_, l, rfl⟩
    have s := m.send e a
    rw [m.loc_f (m.lt_band l)] at s
    exact ⟨_, m.gate_mem.mpr ⟨m.loc y, s, t, (m.zone_loc a).2.2⟩, m.pre_leg d u⟩
  · rintro ⟨y, a, c⟩
    obtain ⟨_, d, t, rfl⟩ := m.gate_mem.mp a
    exact (m.pre_causal c).trans (m.receive d (m.UF c.right_mem) t.ge l)

lemma crosses [IndexAPI] : Crosses r m.b m.envelope m.buffer m.W m.F := by
  refine ⟨common_grade m.good, m.UF, m.eq_cone, m.eq_scale, rfl, m.past, m.new, fun x hx => ?_⟩
  by_cases h : x ∈ m.annex
  · exact Or.inl ⟨_, m.closed_link.preimage (continuous_const.prodMk
      m.focus.station_cd.continuous), fun _ a => m.hits_annex (m.post_sub a) h⟩
  · obtain ⟨w, t⟩ := m.early_wall hx h
    exact Or.inr ⟨w, t, _, m.compact_gate m.closed_link m.link_sub,
      image_mono (fun _ h => ⟨m.link_sub h.1, h.2⟩), fun _ a => m.hits_compl (m.post_sub a) h⟩

end

/-!
## Trim the arm

Enforce the tapered wall and, on additions other than the interior marker,
a sharp interior curvature bound. Finally take the connected component.
-/

abbrev span := spanDom r m.b

def calm := {x | |m.W.g.kretsch x - 24| < m.d.ε}

def trim := X.U ∪ (m.d.O ∪ ((interior m.F ∩ m.calm) ∪ (m.W.face m.F ∩ m.W.mark ⁻¹' m.span)))

lemma trimU : X.U ⊆ m.trim := subset_union_left

lemma trimO : m.d.O ⊆ m.trim := subset_union_left.trans subset_union_right

lemma trim_in (hx : x ∈ interior m.F) (h : x ∈ m.calm) : x ∈ m.trim :=
  Or.inr (Or.inr (Or.inl ⟨hx, h⟩))

lemma trim_wall (hx : x ∈ m.W.face m.F) (h : m.W.mark x ∈ m.span) : x ∈ m.W.face m.trim :=
  ⟨Or.inr (Or.inr (Or.inr ⟨hx, h⟩)), hx.2⟩

lemma trimF : m.trim ⊆ m.F := by
  rintro _ (h|h|h|h)
  · exact m.UF h
  · exact m.OF h
  · exact interior_subset h.1
  · exact h.1.1

lemma faceU (h : x ∈ X.U) : x ∈ m.W.face X.U ↔ x ∈ X.face := by
  change (x ∈ X.U ∧ m.W.Ω x = 0) ↔ _
  rw [m.eq_scale h]
  exact Iff.rfl

lemma base_dom {S : Set X.M} (h : X.U ⊆ S) : X.dom ⊆ m.W.dom S := by
  rintro _ ⟨_, w, rfl⟩
  exact ⟨_, face_mono h ((m.faceU w.1).mpr w), rfl⟩

def finalSet := connectedComponentIn m.trim m.d.p
def arm : Arm X.M := ⟨m.W, m.finalSet⟩

lemma final_trim : m.finalSet ⊆ m.trim := connectedComponentIn_subset _ _
lemma finalF : m.finalSet ⊆ m.F := m.final_trim.trans m.trimF

lemma attach {S : Set X.M} (c : IsPreconnected S) (s : S ⊆ m.trim)
    (hx : x ∈ S) (h : x ∈ m.finalSet) : S ⊆ m.finalSet := by
  rw [finalSet, connectedComponentIn_eq h]
  exact c.subset_connectedComponentIn hx s

lemma finalO : m.d.O ⊆ m.finalSet :=
  m.d.connected.2.subset_connectedComponentIn m.d.mem.1 m.trimO

lemma finalU [CausalAPI] : X.U ⊆ m.finalSet := by
  obtain ⟨_, o, u⟩ := m.d.meet
  have h := m.setup.mg
  have s := h.slice
  have w : X.W.Whole X.U X.σ :=
    ⟨h.toLocal, ⟨⟨isCompact_disk, ⟨_, h.toLocal, s.maps.image_subset⟩,
      s.cdNear, s.spacelike, s.injOn⟩, fun θ => (s.boundary θ).2⟩, h.cauchy⟩
  exact m.attach w.connected.2 m.trimU (interior_subset o) (m.finalO u)

lemma connected : IsConnected m.finalSet :=
  ⟨⟨_, m.finalO m.d.mem.1⟩, isPreconnected_connectedComponentIn⟩

/-! Local marker and curvature bound -/

lemma patch_inside [CausalAPI] : X.phys ∪ m.d.O ⊆ interior m.finalSet :=
  union_subset (interior_mono m.finalU) (interior_maximal m.finalO m.d.isOpen)

lemma patch_mat : EqOn m.W.g.mat m.pig.mat (X.phys ∪ m.d.O) := by
  suffices EqOn m.W.g.cone m.pig.cone (X.phys ∪ m.d.O) from fun _ h => congrArg _ (this h)
  rintro x (h|h)
  · refine Eq.trans ?_ (m.d.agree m.label h).symm
    have u := interior_subset h
    have pos := m.goodU.pos h
    change _ = X.W.g.cone _
    rw [Wall.g_cone (pos.trans_eq (m.eq_scale u).symm), Wall.g_cone pos, m.eq_cone u,
      m.eq_scale u]
  · exact m.physical_O h

variable [CurvatureAPI] [Box.Optics] [Geometry.TubeAPI]

lemma patch_rest (hx : x ∈ interior m.finalSet \ (X.phys ∪ m.d.O)) :
    |m.W.g.kretsch x - 8 * (-3) ^ 2 / 3| ≤ m.d.ε := by
  have i := interior_mono m.finalF hx.1
  rcases m.final_trim (interior_subset hx.1) with u|o|h|h
  · exact (hx.2 (Or.inl (subset_of_eq m.relU.interior_eq.symm ⟨u, i⟩))).elim
  · exact (hx.2 (Or.inr o)).elim
  · rw [show 8 * (-3:ℝ) ^ 2 / 3 = 24 by norm_num]
    exact h.2.le
  · exact ((m.good.pos i).ne' h.1.2).elim

lemma dom_trim : m.W.dom m.trim = m.span := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨h|h|h|h, z⟩, rfl⟩
    · exact Or.inl ⟨_, (m.faceU h).mp ⟨h, z⟩, rfl⟩
    · exact ((m.pos_O h).ne' z).elim
    · exact ((m.good.pos h.1).ne' z).elim
    · exact h.2
  · rintro _ (u|p)
    · exact m.base_dom m.trimU u
    · obtain ⟨_, w, rfl⟩ := m.new p
      exact ⟨_, m.trim_wall w (Or.inr p), rfl⟩

variable [ConformalAPI] [KAPI]

lemma rel_trim : RelOpen m.trim m.F := by
  let B := {t : ℝ | |t - 24| < m.d.ε}
  have b : IsOpen B := isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  refine ⟨m.trimF, ?_⟩
  rintro x (h|h|h|h)
  · exact mem_of_superset (m.relU.mem x h) m.trimU
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (m.d.isOpen.mem_nhds h) m.trimO)
  · apply mem_nhdsWithin_of_mem_nhds
    have c := KAPI.kretsch_continuousAt (m.good.phys.of_le (le_wall (by decide))) h.1
    filter_upwards [isOpen_interior.mem_nhds h.1, c.eventually (b.mem_nhds h.2)]
      with y i j using m.trim_in i j
  · have pos : 24 ∈ B := by simpa [B] using m.d.pos
    have k := m.good.tendsto_kretsch h.1
    have i : m.calm ∈ 𝓝[interior m.F] x := k (b.mem_nhds pos)
    have j : m.W.mark ⁻¹' m.span ∈ 𝓝[m.W.face m.F] x :=
      m.good.cd_mark.continuousOn x h.1 (m.barrier.isOpen.mem_nhds h.2)
    apply mem_nhdsWithin_iff_eventually.mpr
    filter_upwards [mem_nhdsWithin_iff_eventually.mp i, mem_nhdsWithin_iff_eventually.mp j]
      with y a c f
    rcases m.good.dichotomy f with u|w
    · exact m.trim_in u (a u)
    · exact (m.trim_wall w (c w)).1

lemma good_trim : m.W.Good m.Z.wall m.trim := m.good.mono m.rel_trim

lemma rel_final : RelOpen m.finalSet m.F :=
  (m.good_trim.component _).trans m.rel_trim

lemma good_final : m.W.Good m.Z.wall m.finalSet := m.good.mono m.rel_final

lemma face_final : m.W.face m.finalSet = X.W.face m.finalSet := by
  rw [m.good_final.face_eq, (m.i.good.mono (m.rel_final.trans m.relF)).face_eq]

lemma connected_interior : IsConnected (interior m.finalSet) :=
  ⟨⟨_, interior_maximal m.finalO m.d.isOpen m.d.mem.1⟩,
    m.good_final.interior_preconnected m.connected.2⟩

variable [CausalAPI]

lemma dom_final : m.W.dom m.finalSet = m.span := by
  refine Subset.antisymm ((dom_mono m.final_trim).trans (subset_of_eq m.dom_trim)) ?_
  rintro q (h|h)
  · exact m.base_dom m.finalU h
  obtain ⟨y, wy, ey⟩ := (subset_of_eq m.dom_trim.symm) (Or.inr h)
  obtain ⟨x, w, e⟩ := m.setup.full (0, q.2) ⟨le_rfl, Real.pi_pos.le⟩
  have wx := (m.faceU w.1).mpr w
  have le : leWall (m.W.mark x) (m.W.mark y) := by
    change leWall (X.W.mark x) _
    rw [e, ey]
    have t := (m.i.spec.deadline_positive q.2).le.trans (sub_nonneg.mp h.1)
    simpa [leWall, q.2.2] using t
  obtain ⟨p, c, u, l, t⟩ := m.barrier.allows (common_grade m.good_trim) m.dom_trim
    x (face_mono m.trimU wx) y wy le
  refine ⟨y, ⟨?_, wy.2⟩, ey⟩
  exact m.attach (isPreconnected_Icc.image p c.continuousOn) u.image_subset
    ⟨_, left_mem_Icc.mpr zero_le_one, l⟩ (m.finalU w.1)
    ⟨_, right_mem_Icc.mpr zero_le_one, t⟩

lemma end_mem (θ : Sky) (ne : m.Z.smooth → θ ≠ r.H.star) : r.H.e (1, θ) ∈ m.finalSet := by
  have cut θ : r.H.e (1, θ) ∈ r.cut := by
    rw [← m.i.spec.cylinder_end.end_eq]
    exact ⟨θ, rfl⟩
  obtain ⟨w, a, e⟩ := cut θ
  have n (hm : m.Z.smooth) : a ≠ r.scar := by
    obtain ⟨w', b, e'⟩ := cut r.H.star
    intro eq
    have ab : a = b := eq.trans (congrArg Prod.snd e'.symm)
    have ee := m.i.good.injOn w w' (e.symm.trans ((congrArg r.cutMap ab).trans e'))
    have inj : InjOn r.H.e Cylinder.domain :=
      injOn_iff_injective.mpr m.i.spec.cylinder.embedding.injective
    exact ne hm (congrArg Prod.snd (inj (le_refl (1:ℝ)) (le_refl (1:ℝ)) ee))
  have d : r.cutMap a ∈ postDom r m.b :=
    ⟨(sub_self _).ge, (sub_self _).trans_lt (m.barrier.taper.positive a n)⟩
  obtain ⟨x, h, k⟩ := (subset_of_eq m.dom_final.symm) (Or.inr d)
  rw [m.face_final] at h
  have t := m.finalF.trans m.FD
  exact m.i.good.injOn (face_mono t h) w (k.trans e) ▸ h.1

lemma stress [FGAPI] :
    EqOn m.arm.τ (X.W.stress X.U) X.dom ∧ EqOn m.arm.τ (m.L.report m.Y) m.N := by
  have e := m.good_final.emb_id.restrict subset_rfl m.finalF
  have same : EqOn m.arm.τ (m.W.stress m.F) m.span :=
    fun _ h => e.stress_eq m.good_final m.good (le_wall (by decide)) (m.dom_final.symm ▸ h)
  constructor
  · exact fun _ h => (same (Or.inl h)).trans
      (m.embed_pre.stress_eq m.goodU m.good (le_wall (by decide)) h).symm
  · have p : m.pane.IsParam m.Z.wall m.late m.N m.seat :=
      m.good_late.isParam_of_continuousOn m.open_N m.focus.station_cd.continuous.continuousOn
        (fun _ h => ⟨m.seat_late h, (m.perfect.face _ (m.seat_late h).1).mpr
          (m.focus.depth_zero _)⟩)
        (fun _ _ => m.focus.mark_station _)
    exact fun _ h => (same h.2).trans ((m.good_late.stressIn_eq p h).trans
      (m.embed_late.stress_eq m.good_late m.good (le_wall (by decide)) (p.subset_dom h))).symm

variable [Lor.PathTheory] [IndexAPI]

lemma causality : m.W.Causality m.finalSet := by
  intro x hx y hy
  refine ⟨fun c => m.barrier.delay m.crosses x (face_mono m.finalF hx) y
    (face_mono m.finalF hy) ?_ (c.mono m.finalF),
    m.barrier.allows (common_grade m.good_final) m.dom_final _ hx _ hy⟩
  exact subset_of_eq m.dom_final ⟨_, hy, rfl⟩

lemma extension [Lor.LimitAPI] [AverageAPI] : Extension m.Z r m.b m.arm where
  good := m.good_final
  rel_open := m.rel_final.trans m.rel_world
  connected := m.connected
  physical_connected := m.connected_interior
  subset := m.finalU
  eq_cone := m.eq_cone
  eq_scale := m.eq_scale
  eq_mark := rfl
  eq_face := m.face_final
  dom := m.dom_final
  end_mem := m.end_mem
  past := m.past.mono m.finalF
  strong := m.strong.mono m.finalF
  causality := m.causality
  average := by
    have h := AverageAPI.average (common_grade m.good_final) m.causality
    rw [m.dom_final] at h
    exact h

end Host
end

section

open Set Wall

variable [Lor.PathTheory] [Lor.LimitAPI] [Box.Optics]
  [CurvatureAPI] [ConformalAPI] [KAPI] [Geometry.TubeAPI]
  [CausalAPI] [FGAPI] [Future.MarkerPatchAPI] [IndexAPI] [AverageAPI]

lemma Rig.window {X : Universe} {r : Runaway X} (m : Rig r) :
    Window r m.L m.E m.η m.b m.N where
  taper := m.barrier.taper
  isOpen := m.open_N
  available := m.available
  span := Subset.antisymm (union_subset_union subset_rfl m.post_sub)
    (union_subset subset_union_left inter_subset_right)
  strip_subset := m.strip_sub
  gap_eq := m.seat_gap
  low := fun _ h x e => by
    simpa only [Box.gap_tx, zero_add] using ((m.strip_sub h).1.1.2 _ e).2.2
  realize {ι} label Y perfect := by
    let h (j : ι) : Host r := ⟨m, Y j, perfect j, label j⟩
    refine ⟨fun j => (h j).arm, fun j => (h j).extension, fun j => (h j).stress, ?_⟩
    intro hm
    refine m.d.separated (D := fun j => interior (h j).finalSet) (h := fun j => (h j).W.g)
      (by norm_num) label.injective (fun j => (h j).connected_interior)
      (fun j => by
        have e := (h j).good_final.einstein
        rw [smooth_wall (Z := (h j).Z) hm] at e
        exact e) (fun j => ?_) (fun j => (h j).patch_inside)
      (fun j => (h j).patch_mat) (fun j _ => (h j).patch_rest)
    have eq : (h j).W.g.SameCones (h j).W.h := ⟨rfl, (h j).W.g_causal⟩
    rw [eq.stronglyCausal]
    exact (h j).extension.strong.mono interior_subset

theorem ready [HemAPI] : WindowAPI where
  choose {M X r} s := by
    obtain ⟨k, high, spec⟩ := s.collapse
    let i : Input M r := ⟨k, high, spec⟩
    obtain ⟨v, rfl⟩ := view_exists i
    refine ⟨v.L, rfl, v.focus, fun E g η pos => ?_⟩
    obtain ⟨m, e, rfl, rfl⟩ := v.rig_exists i s g pos
    exact ⟨m.b, m.N, e ▸ m.window⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Window.ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Window
