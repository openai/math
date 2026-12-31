module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.LocalUnq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.TrueSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.API
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Roof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Strokes

/-!
# Smooth Cauchy evolutions (II.B future)

Glue the two-chart
solution as a roof. Choose a corrected atlas so the physical
metric is smooth wherever smoothable.

* `upper`: physical union has the one-sided properties of Sweep.
* Marked surface: correct induced data. By local Cauchy theory
  (Mark), true smoothness at that surface.
* True smoothness throughout the upper physical region by the
  first-failure argument and vacuum regularity propagation.
* Thus make an open development by adding a thin Cauchy
  neighborhood (still smooth), as in Sweep.
* Final assembly includes conformal completion and frame.
  The actual manifold addition here (over and above the roof
  core) does not touch the ideal boundary conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.Glue _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise

/-!
## Null face through the radiation cut (II.B future)

The key seam check follows Glue/Strokes. Use eikonal uniqueness
from the gate slice to identify the two face defining functions as
germs. The compactness check for reaching the slice uses only the
regular middle; straight generators are built into the far coordinates.
-/

section Face

variable {r : ℝ} {d : Data} {c : Canopy} (s : Charts r d c) {p : V 4}

include s

lemma face_sub (hp : p ∈ middleFace c) : p ∈ c.mid.W :=
  ⟨hp.1, hp.2.le.trans s.margin.le⟩

lemma solution (hp : p ∈ middleFace c) : Eikonal.Solution c.m c.side p := by
  have hv := s.ok.vac p (face_sub s hp)
  exact ⟨⟨hv.self_of_nhds.cd.of_le (by decide), hv.mono fun _ h => h.sliced⟩,
    (s.optical hp).1, (s.optical hp).2⟩

lemma cylinder : farFace c = {q | q ∈ c.far.D ∧ Far.t q = 0} := by
  ext q
  constructor
  · intro h
    have eq : Far.t q = 0 := by rw [Far.t, h.2, Real.log_one, neg_zero]
    exact ⟨⟨rad_pos_iff.mp (h.2.trans_gt zero_lt_one), h.1, eq.trans_lt s.margin⟩, eq⟩
  · rintro ⟨h, eq⟩
    exact ⟨h.2.1, by rw [← Far.exp_neg_t h.1, eq, neg_zero, Real.exp_zero]⟩

lemma gate_iff (hp : p ∈ c.mid.exit) :
    c.side p = 0 ↔ Far.t (c.bridge p) = 0 := by
  obtain ⟨_, pos, gate⟩ := s.gate
  rcases gate p hp with e | ⟨l, r⟩
  · rw [e]
  exact iff_of_false (l.trans (neg_neg_of_pos pos)).ne (r.trans (neg_neg_of_pos pos)).ne

lemma section_eq : c.bridge '' {p | p ∈ middleFace c ∧ p 0 = 1} =
    {q | q ∈ farFace c ∧ q 0 = c.G} := by
  rw [cylinder s]
  ext q
  constructor
  · rintro ⟨p, ⟨h, eq⟩, rfl⟩
    have hp : p ∈ c.mid.exit := ⟨eq, (face_sub s h).2⟩
    exact ⟨⟨(s.ok.regions p hp).mp ⟨h.1, h.2.trans_lt s.margin⟩,
      (gate_iff s hp).mp h.2⟩, (s.ok.maps hp).2.1⟩
  · rintro ⟨⟨h, e⟩, eq⟩
    obtain ⟨p, hp, rfl⟩ := s.ok.seam.symm.subset ⟨h.1, eq, h.2.2.le⟩
    exact ⟨p, ⟨⟨(c.mid_exit hp).1, (gate_iff s hp).mpr e⟩, hp.1⟩, rfl⟩

variable [Far.FrameAPI]

lemma dn (hp : p ∈ c.far.W) :
    ∀ᶠ z in 𝓝 p, Far.DN (c.farTab.h.mat z) z :=
  s.ok.ready.dn s.ok.len_pos p hp

lemma back {Y : Tab} {R : Roof Y} (pl : R.Placed 220 c)
    (hp : p ∈ middleFace c) (eq : p 0 = 1) :
    Eikonal.Solution c.m (Far.t ∘ c.bridge) p := by
  have hm := face_sub s hp
  have he : p ∈ c.mid.exit := ⟨eq, hm.2⟩
  have hf := s.ok.far_entry (s.ok.maps he)
  have hs := pl.far.source hf
  let j := R.mid.trans R.far.symm
  have copy := pl.mid.toCopy.trans pl.far.toCopy.symm
  have jp : p ∈ j.source :=
    ⟨pl.mid.source hm, show R.mid p ∈ R.far.target from
      (pl.match_eq he).symm ▸ R.far.map_source hs⟩

  have agree : c.bridge =ᶠ[𝓝 p] j := by
    have t := (c.bridge.continuousAt (s.ok.source he)).eventually
      (R.far.open_source.mem_nhds hs)
    filter_upwards [pl.match_germ p he, t] with z e hz
    change _ = R.far.symm (R.mid z)
    rw [e, Function.comp_apply, R.far.left_inv hz]
  rw [agree.eq_of_nhds] at hf
  have h : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 (Far.t ∘ c.bridge) z ∧
      Bichar.Optical c.m (Far.t ∘ c.bridge) z := by
    filter_upwards [j.open_source.mem_nhds jp, (j.continuousAt jp).eventually (dn s hf),
      s.ok.vac p hm, agree.eventuallyEq_nhds] with z hz dn v e
    have h := Stroke.optic_pull copy hz (by decide) (Stroke.far_optic dn).1
    exact (Lor.opticAt_iff_optical v.sliced).mp
      (h.congr rfl (e.fun_comp Far.t))
  exact ⟨(solution s hp).regular, h.self_of_nhds.1, h.mono fun _ h => h.2⟩

variable [Eikonal.API]

lemma match_gate {Y : Tab} {R : Roof Y} (pl : R.Placed 220 c)
    (hp : p ∈ middleFace c) (eq : p 0 = 1) :
    c.side =ᶠ[𝓝 p] Far.t ∘ c.bridge := by
  obtain ⟨z, rfl⟩ : ∃ z, tx 1 z = p := ⟨sp p, by rw [← eq, tx_sp]⟩
  apply Eikonal.API.unique (solution s hp) (back s pl hp eq)
  obtain ⟨δ, pos, gate⟩ := s.gate
  have cont : ContinuousAt (c.side ∘ tx 1) z :=
    (solution s hp).cd.continuousAt.comp (continuous_const.tx continuous_id).continuousAt
  exact (cont.eventually (Icc_mem_nhds
    ((neg_neg_of_pos pos).trans_eq hp.2.symm) (hp.2.trans_lt s.margin))).mono fun y h =>
      (gate (tx 1 y) ⟨rfl, h.2⟩).resolve_right (fun l => l.1.not_ge h.1)

lemma reaches {Y : Tab} {R : Roof Y} (pl : R.Placed 220 c) :
    Reaches c := by
  refine ⟨?_, section_eq s, match_gate s pl, cylinder s, ?_⟩
  · intro p hp a ha
    refine (Eikonal.API.reach s.compact hp (fun _ => solution s) ?_ (a := a)).imp
      fun _ h => ⟨h.1, fun t ht => (h.2 t ht).1⟩
    intro y hy _ _ _ f _ _
    exact .of_forall fun _ ht h e =>
      ⟨h.symm ▸ (ordConnected_Icc.uIcc_subset ha hy.1 ht), e.trans hy.2⟩
  · intro p hp
    exact Stroke.far_optic
      (dn s (c.far_DW ((cylinder s).subset hp).1)).self_of_nhds

end Face

/-!
## From a pair of swept tiles to a Cauchy development

The upper physical region has no past rays, i.e. every past causal
curve has an endpoint there. By itself it only gives a one-sided
Cauchy solution (it includes the initial surface as boundary). To
obtain an ordinary open development, add a suitably thin Cauchy
neighborhood of that surface. Any inextendible causal line must
visit that neighborhood (since there are no past rays on the upper
side), so meets the surface; and can never cross it back due to
the upper boundary barrier and closed buffer.
-/

section Sweep

/-- Causal properties of the upper half (the region of interest `P`,
its initial surface `S`, and a closed buffer `W`). -/
structure Upper {M : Mfd 4} (g : Lor M) (W P S : Set M) : Prop where
  closed : IsClosed W
  core : P ⊆ W
  start : S ⊆ P
  rel : ∀ x ∈ P, P ∈ 𝓝[W] x
  open_diff : IsOpen (P \ S)
  next : ∀ x ∈ P, W ∈ g.after x
  block : ∀ x ∈ S, ∀ᶠ y in g.before x, y ∈ W → y = x
  sweep : ∀ p, ¬ g.reverse.Ray P p

variable {M : Mfd 4} {g : Lor M} [Lor.PathTheory] [Lor.LimitAPI]

lemma no_ray {T : Tile M} (o : T.Ok g) (f : T.Full g) (s : T.Sweep g)
    {p} (hp : g.reverse.Ray T.P p) : False := by
  have m := hp.mapsTo.mono_right o.PW
  refine s.reverse p ⟨hp.causalOn, m, ?_⟩ hp.zero_mem
  intro x hx lim
  have c := hp.causalOn.causal_upper ordConnected_Ici m self_mem_Ici (by rwa [upperEnd_Ici]) hx
  exact hp.future x (o.past_P f c.of_reverse hp.zero_mem) lim

lemma upper_pair (good : g.GoodOn univ)
    {A B : Tile M}
    (a : A.Ok g) (af : A.Full g) (ar : A.Sweep g) (ac : IsClosed A.W)
    (b : B.Ok g) (bf : B.Full g) (br : B.Sweep g) (bc : IsClosed B.W)
    (seam : A.exit = B.entry)
    (edge : B.entry = A.W ∩ B.W)
    (last : B.exit = ∅)
    (closed : IsClosed A.entry)
    (sep : ∀ x ∈ A.entry, x ∉ B.W)
    (label : ∀ x ∈ B.entry, x ∈ A.P ↔ x ∈ B.P) :
    Upper g (A.W ∪ B.W) (A.P ∪ B.P) (A.P ∩ A.entry) := by
  rw [edge] at label
  let P := A.P ∪ B.P
  have left x (h : x ∈ P) (w : x ∈ A.W) : x ∈ A.P :=
    h.elim id fun hp => (label x ⟨w, b.PW hp⟩).mpr hp
  have right x (h : x ∈ P) (w : x ∈ B.W) : x ∈ B.P :=
    h.elim (fun hp => (label x ⟨a.PW hp, w⟩).mp hp) id
  have rel x (h : x ∈ P) : P ∈ 𝓝[A.W ∪ B.W] x := by
    rw [nhdsWithin_union, mem_sup]
    constructor
    · by_cases w : x ∈ A.W
      · exact mem_of_superset (a.open_P x (left x h w)) subset_union_left
      rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [ac.closure_eq])]
      trivial
    · by_cases w : x ∈ B.W
      · exact mem_of_superset (b.open_P x (right x h w)) subset_union_right
      rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [bc.closure_eq])]
      trivial
  have next x (h : x ∈ P) : A.W ∪ B.W ∈ g.after x := by
    by_cases w : x ∈ B.W
    · exact mem_of_superset (b.next x ⟨right x h w, by simp [last]⟩) subset_union_right
    have ha := h.resolve_right (fun h => w (b.PW h))
    exact mem_of_superset
      (a.next x ⟨ha, by rw [seam, edge]; exact fun e => w e.2⟩) subset_union_left
  refine ⟨ac.union bc, union_subset_union a.PW b.PW, fun _ h => .inl h.1,
    rel, ?_, next, ?_, ?_⟩
  · have eq : P \ (A.P ∩ A.entry) = P \ A.entry :=
      Set.ext fun x => ⟨fun hx => ⟨hx.1, fun e =>
        hx.2 ⟨left x hx.1 (a.entry_W e), e⟩⟩,
        fun hx => ⟨hx.1, fun h => hx.2 h.2⟩⟩
    rw [eq]
    refine Lor.isOpen_of_germs good (ac.union bc) (fun x h =>
      inter_mem (rel x h.1) (mem_nhdsWithin_of_mem_nhds
        (closed.isOpen_compl.mem_nhds h.2))) (fun x h => ?_) (fun x h => next x h.1)
    by_cases w : x ∈ A.W
    · exact mem_of_superset (a.prev x ⟨left x h.1 w, h.2⟩) subset_union_left
    exact mem_of_superset
      (b.prev x ⟨h.1.resolve_left (fun h => w (a.PW h)), by rw [edge]; exact fun e => w e.1⟩)
      subset_union_right
  · intro x h
    filter_upwards [a.blocks_entry x h.2,
      Lor.before_le (bc.isOpen_compl.mem_nhds (sep x h.2))]
      with y block w hy using block (hy.resolve_right w)
  · intro p hp
    have future : g.reverse.PastSet P B.W := Lor.pastSet_of_closed bc fun x h => by
      rw [Lor.reverse_before]
      exact b.next x ⟨right x h.1 h.2, by simp [last]⟩
    by_cases h : ∀ t, 0 ≤ t → p t ∈ B.W
    · exact no_ray b bf br (hp.mono subset_union_right
        fun t ht => right _ (hp.mapsTo ht) (h t ht))
    push Not at h
    obtain ⟨t, ht, w⟩ := h
    have q := hp.shift ht
    refine no_ray a af ar (q.mono subset_union_left fun s hs => ?_)
    have out := mt (future (hp.causal ht (le_add_of_nonneg_left hs))) w
    exact (q.mapsTo hs).resolve_right (fun h => out (b.PW h))

variable {S W P : Set M}

lemma Upper.cauchy (h : Upper g W P S)
    {C} (hc : g.Cauchy C S) (ho : IsOpen C) (fit : C ∩ W ⊆ P) :
    g.Cauchy (P ∪ C) S := by
  have past : g.reverse.PastSet (P ∪ C) W :=
    Lor.pastSet_of_closed h.closed fun x hx => by
      rw [Lor.reverse_before]
      exact h.next x (hx.1.elim id fun c => fit ⟨c, hx.2⟩)
  have sep {a b x} (ha : a ∈ S) (hb : b ∈ S)
      (l : g.Causal (P ∪ C) a x) (r : g.Causal (P ∪ C) x b) : x = b := by
    have xt := r.restrict fun _ c _ => past (l.trans c).reverse (h.core (h.start ha))
    have solo : g.PastSet W {b} := by
      apply Lor.pastSet_of_germs
      · intro y hy
        rw [show y = b from hy.2]
        exact h.block b hb
      · intro y hy
        filter_upwards [Lor.after_le (isClosed_singleton.isOpen_compl.mem_nhds hy.2)]
          with z hz _ using hz
    exact solo xt rfl
  refine ⟨hc.subset.trans subset_union_right,
    fun _ ha _ hb _ l r => (sep ha hb (.refl l.left_mem) (l.trans r)).trans (sep ha hb l r).symm,
    fun p hp => ?_⟩
  by_cases enters : ∃ t, p t ∈ C
  · exact enters.elim fun _ e => hc.meets_larger ho subset_union_right hp e
  exact (h.sweep _ (hp.mono subset_union_left fun t =>
    (hp.mem t).resolve_right fun ht => enters ⟨t, ht⟩).reverse.ray).elim

omit [Lor.PathTheory] [Lor.LimitAPI] in
lemma Upper.loc_closed (h : Upper g W P S) : IsLocallyClosed P :=
  ⟨interior {x | x ∈ W → x ∈ P}, W, isOpen_interior, h.closed,
    Set.ext fun x => ⟨fun hx => ⟨mem_interior_iff_mem_nhds.mpr
      (eventually_nhdsWithin_iff.mp (h.rel x hx)), h.core hx⟩,
      fun p => (interior_subset p.1 : x ∈ W → _) p.2⟩⟩

lemma Upper.enlarge (h : Upper g W P S) (good : g.GoodOn univ)
    {O} (ho : IsOpen O) (sub : P ⊆ O) {τ}
    (clock : ∀ x ∈ S, g.TemporalAt τ x ∧ τ x = 0 ∧ ∀ᶠ y in 𝓝 x, τ y = 0 → y ∈ S) :
    ∃ X, IsOpen X ∧ P ⊆ X ∧ X ⊆ O ∧ g.Cauchy X S := by
  let U := {x | g.TemporalAt τ x ∧ (τ x = 0 → x ∈ S) ∧ x ∈ O ∧ (x ∈ W → x ∈ P)}
  have eq : {x ∈ interior U | τ x = 0} = S := by
    ext x
    refine ⟨fun hx => (interior_subset hx.1 : x ∈ U).2.1 hx.2, fun hx => ?_⟩
    obtain ⟨t, z, n⟩ := clock x hx
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, z⟩
    have e := t.eventually good (mem_univ x)
    rw [nhdsWithin_univ] at e
    exact e.and (n.and ((ho.eventually_mem (sub (h.start hx))).and
      (eventually_nhdsWithin_iff.mp (h.rel x (h.start hx)))))

  obtain ⟨C, o, mem, s⟩ := Lor.cauchy_neighborhood
    (good.mono (subset_univ (interior U))) isOpen_interior
    (fun x hx => (interior_subset hx : x ∈ U).1)
  rw [eq] at s
  have inc : C ⊆ U := mem.trans interior_subset
  refine ⟨P ∪ C, ?_, subset_union_left, union_subset sub (fun _ hx => (inc hx).2.2.1),
    h.cauchy s o (fun _ hx => (inc hx.1).2.2.2 hx.2)⟩
  rw [show P ∪ C = (P \ S) ∪ C by have := s.subset; grind]
  exact h.open_diff.union o

end Sweep

/-!
## Smoothness at a spacelike surface with smooth induced data

A local regularity lemma for smooth-slice Cauchy problems. Reparametrize
a patch of the surface to obtain global data for a smooth seed development.
Use local Cauchy uniqueness between the actual (possibly finite-regularity)
solution and the smooth seed germ: hence true smoothness (existence of a
smooth chart description) at every point of the marked surface. And when
the actual solution is smooth as well, the surface marking is too.
-/

section Mark

open Real in
/-- Reparametrize a small surface patch on all of three-space. -/
lemma compress {x : V 3} {P : V 3 → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ e : V 3 → V 3, e 0 = x ∧ Cd (flat 3) (flat 3) ∞ e ∧
      (∀ y, (jac (flat 3) (flat 3) e y).det ≠ 0) ∧ ∀ y, P (e y) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hp
  let a := r / (π / 2)
  have ha : 0 < a := by unfold a; positivity
  let e (y : V 3) : V 3 := fun i => x i + a * arctan (y i)
  have cd : Cd (flat 3) (flat 3) ∞ e :=
    cd_flat_iff.mpr (contDiff_pi.mpr fun i =>
      contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i).arctan))
  refine ⟨e, by simp [e], cd, fun y => ?_, fun y => ?_⟩
  · let G (z : V 3) : V 3 := fun i => tan ((z i - x i) / a)
    have back : G ∘ e = id := by
      ext
      simp [G, e, mul_div_cancel_left₀ _ ha.ne']
    have hg : CdAt (flat 3) (flat 3) 1 G (e y) := by
      refine cdAt_flat_iff.mpr (contDiffAt_pi.mpr fun i => ?_)
      refine (contDiffAt_tan.mpr ?_).comp (e y)
        (((contDiff_apply ℝ ℝ i).contDiffAt.sub contDiffAt_const).div_const a)
      simpa [e, mul_div_cancel_left₀ _ ha.ne'] using (cos_arctan_pos (y i)).ne'
    have he := jac_comp _ hg ((cd y).of_le (by decide))
    rw [back, jac_id] at he
    exact Matrix.det_ne_zero_of_left_inverse he.symm
  · apply h
    rw [dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, show e y i - x i = a * arctan (y i) from add_sub_cancel_left _ _,
      abs_mul, abs_of_pos ha]
    have h' := arctan_lt_pi_div_two (-(y i))
    rw [arctan_neg] at h'
    exact (mul_lt_mul_of_pos_left (abs_lt.mpr ⟨neg_lt.mp h', arctan_lt_pi_div_two _⟩) ha).trans_eq
      (div_mul_cancel₀ _ (by positivity))

theorem mark_regular [Cau.DevSeed] [SurfaceAPI] [PDE.LocalUnq]
    {N : Mfd 4} {g : Lor N} {k : ℕ∞ω} {U : Set N} {f : V 3 → N} {x}
    (lo : 30 ≤ k) (hi : k ≤ ∞) (vac : g.RicciFlat k U)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ U ∧ CdAt (flat 3) N 30 f y ∧
      (g.first (flat 3) f y).PosDef ∧ ContDiffAt ℝ ∞ (g.data f) y) :
    g.TrueSmooth (f x) ∧ CdAt (flat 3) N k f x := by
  have one : 1 ≤ k := (by decide : (1 : ℕ∞ω) ≤ 30).trans lo
  have reg := vac.toRegular.of_le one
  obtain ⟨e, rfl, ce, det, patch⟩ := compress h
  have cd y : CdAt (flat 3) N 30 (f ∘ e) y :=
    (patch y).2.1.comp y ((ce y).of_le (by decide))
  have pb y := g.first_precomp ((patch y).2.1.of_le (by decide))
    ((ce y).of_le (by decide))
  have space y : (g.first (flat 3) (f ∘ e) y).PosDef := by
    rw [pb]
    exact Matrix.PosDef.pull_of_det_ne (patch y).2.2.1 (det y)
  have smooth : (g.data (f ∘ e)).SmoothVac := by
    constructor
    · have eq : g.data (f ∘ e) = (g.data f).pullback e := by
        funext y
        have pb' := SurfaceAPI.dataK_precomp reg
          ((patch y).2.1.of_le (by decide)) ((ce y).of_le (by decide))
          (patch y).1 (patch y).2.2.1 (det y)
        simp only [Data.pullback, Lor.data, pb y, pb']
        rfl
      rw [eq]
      exact contDiff_iff_contDiffAt.mpr fun y =>
        Data.contDiffAt_pullback (patch y).2.2.2
          ((cdAt_flat_iff.mp (ce y)).of_le (by simp))
    · intro y
      have r := (vac.toRegular.of_le lo).of_le (by decide : (2 : ℕ∞ω) ≤ 30)
      exact r.vacAt_induced ((cd y).of_le (by decide)) (patch y).1 (space y)
        (vac.ricci _ (patch y).1)
  obtain ⟨M, g', W, σ, dev, eq⟩ := smooth.exists_dev
  obtain ⟨D, F, d, _, iso, mark⟩ := PDE.LocalUnq.exists_isoEmbΛ lo hi vac.einstein
    ((dev.toRicciFlat.of_le hi).einstein) isOpen_univ (cdOn_univ.mpr cd)
    (dev.cd.of_le (lo.trans hi))
    (fun y _ => (patch y).1) (fun y _ => dev.mem y)
    (fun y _ => space y)
    (fun y _ => congrArg Prod.fst (congrFun eq.symm y))
    (fun y _ => congrArg Prod.snd (congrFun eq.symm y)) (mem_univ 0)
  refine ⟨iso.trueSmooth one d (dev.toRegular.trueSmooth (iso.mapsTo d)), ?_⟩
  apply ((ce 0).of_le hi).cdAt_of_comp_right one (det 0)
  apply ((iso.cdAt d).of_le le_self_add).cdAt_of_comp_left one (iso.det _ d)
    (cd 0).continuousAt
  exact ((cdOn_univ.mp dev.cd 0).of_le hi).congr_of_eventuallyEq mark

end Mark

/-! ## Realize a two-chart solution as a smooth Cauchy development -/

variable {c : Canopy} {Y : Tab} {z : V 3} {r : ℝ} {d : Data}

lemma start (hz : z ∈ initial c) : z ∈ c.start :=
  (show c.side (tx 0 z) < c.last from hz).le

lemma Charts.connected (h : Charts r d c) : IsConnected (initial c) := by
  let A := c.side ∘ tx 0
  have cs : IsConnected {z : V 3 | rad z = 1} := by
    simp only [rad_eq_one, isConnected_iff_connectedSpace]
    exact (inferInstance : ConnectedSpace (sph 2))
  let K := Iio c.last ×ˢ {z : V 3 | rad z = 1}
  have eq : Middle.radialPt A '' K = initial c := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht : t < _, hθ⟩, rfl⟩
      exact (h.radial.radialPt_spec ht.le hθ).1.trans_lt ht
    · exact ⟨⟨A x, dir x⟩, ⟨hx, rad_dir (h.radial.ne_zero (start hx))⟩,
        h.radial.radialPt_self (start hx)⟩
  rw [← eq]
  exact (isConnected_Iio.prod cs).image _ fun _ p =>
    (h.radial.cd_radialPt p.1 p.2).continuousAt.continuousWithinAt

/-- Points at which the given atlas is smooth for the physical metric. -/
def smoothSet (Y : Tab) : Set Y.N :=
  {x | ∃ U, x ∈ U ∧ Y.g.RicciFlat ∞ U}

def top (c : Canopy) (f : Roof Y) : Set Y.N := (f.inner c).P ∪ (f.outer c).P
def cut (c : Canopy) (f : Roof Y) : Set Y.N := f.mark '' initial c

structure Ready (r : ℝ) (d : Data) (c : Canopy) (f : Roof Y) : Prop
    extends Charts r d c where
  data0 : Initial r d
  pl : f.Placed 220 c
  y : Y.Ok 0 220 univ
  regular : ∀ x, 0 < Y.Ω x → Y.g.TrueSmooth x → x ∈ smoothSet Y

lemma ready [Far.FrameAPI] [SpliceAPI] [Lor.PathCalc] [Lor.PushAPI]
    (s : Charts r d c) (i : Initial r d) : ∃ (Y : Tab) (f : Roof Y), Ready r d c f := by
  obtain ⟨X, R, ox, pl⟩ := s.ok.exists_roof
  have chart : IsChart X.N _ R.mid.symm :=
    ⟨pl.mid.toCopy.symm.iso.cd, pl.mid.iso.cd⟩
  have sub : R.mid.symm.source ⊆ X.Region univ := fun x hx =>
    ⟨mem_univ x, ((pl.mid.toCopy.symm.omega x hx).symm :
      X.Ω x = 1).symm ▸ zero_lt_one⟩
  obtain ⟨Y, e, _, oy, correction⟩ :=
    SpliceAPI.correct ox chart sub isClosed_empty (empty_subset _)
  refine ⟨Y, R.trans e, s, i, pl.trans correction.toPatch (subset_univ _), oy, ?_⟩
  intro x pos trueSmooth
  obtain ⟨U, xu, reg⟩ := correction.smooth x pos trueSmooth
    (by rintro ⟨_, bad, _⟩; exact bad.1)
  have vac := oy.einstein.ricciFlat
  exact ⟨U ∩ Y.Region univ, ⟨xu, mem_univ x, pos⟩,
    reg.mono (reg.isOpen.inter vac.isOpen) inter_subset_left,
    fun p hp => vac.ricci p hp.2⟩

variable {f : Roof Y} (h : Ready r d c f)
include h

lemma Ready.isOpen : IsOpen (initial c) :=
  isOpen_lt h.radial.cont continuous_const

lemma Ready.upper [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI] [Far.FrameAPI] :
    Upper Y.h (f.core c) (top c f) (cut c f) := by
  have p := h.pl
  have k := h.ok
  have eq : cut c f = (f.inner c).P ∩ (f.inner c).entry := by
    rw [cut, f.entry_eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(p.mark_mem_D (start hx)).mpr hx, x, start hx, rfl⟩
    · rintro _ ⟨w, x, hx, rfl⟩
      exact ⟨x, (p.mark_mem_D hx).mp w, rfl⟩
  rw [eq]
  refine upper_pair h.y.good (p.inner_ok k) (p.inner_full k)
    (p.inner_sweep k).sweep p.mid.closed
    (p.outer_ok k) (p.outer_full k) (p.outer_sweep k) p.far.closed
    (p.seam k) (p.outer_entry k) (f.outer_exit c) ?_ ?_ ?_
  · refine p.mid.closed_of c.mid_entry (fun x hx => ⟨?_, hx.2.2⟩)
    exact closure_minimal (s := c.mid.entry) (t := {p : V 4 | p 0 = 0}) (fun _ h => h.1)
      (isClosed_eq (continuous_apply 0) continuous_const) hx.1
  · rw [f.entry_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact p.mark_notMem hz
  · rw [p.inner_P, p.outer_P k]
    exact fun x hx => and_congr (p.outer_D k x hx) Iff.rfl

lemma Ready.source (hz : z ∈ initial c) : tx 0 z ∈ f.mid.source :=
  h.pl.mid.source (c.start_maps (start hz))

lemma Ready.embedding : IsEmbedding ((initial c).domRestrict f.mark) := by
  have t : IsEmbedding (tx 0 : V 3 → V 4) :=
    IsEmbedding.of_leftInverse (f := sp) (fun x => sp_tx _ _) continuous_sp
      (continuous_const.tx continuous_id)
  exact IsEmbedding.subtypeVal.comp (f.mid.toHomeomorphSourceTarget.isEmbedding.comp
    ((t.comp IsEmbedding.subtypeVal).codRestrict f.mid.source
      (fun x : initial c => h.source x.2)))

lemma Ready.clock [Lor.PathCalc] : ∃ τ, ∀ x ∈ cut c f,
    Y.h.TemporalAt τ x ∧ τ x = 0 ∧ ∀ᶠ y in 𝓝 x, τ y = 0 → y ∈ cut c f := by
  refine ⟨(fun p : V 4 => p 0) ∘ f.mid.symm, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have eq : f.mid.symm (f.mark x) = tx 0 x := f.mid.left_inv (h.source hx)
  have t : f.mark x ∈ f.mid.target := f.mid.map_source (h.source hx)
  refine ⟨h.pl.mid.toCopy.symm.iso.pull_temporalAt t ?_, by rw [Function.comp_apply, eq]; rfl, ?_⟩
  · erw [eq]
    exact h.ok.temporal _ (c.start_maps (start hx))
  · have sub := (f.mid.symm.continuousAt t).eventually
      ((continuous_sp.tendsto _).eventually (h.isOpen.eventually_mem (by rwa [eq, sp_tx])))
    filter_upwards [sub, f.mid.open_target.eventually_mem t] with y hz ht zero
    exact ⟨_, hz, (congrArg f.mid (by rw [← zero, Function.comp_apply, tx_sp])).trans
      (f.mid.right_inv ht)⟩

lemma Ready.physical : top c f ⊆ Y.Region univ := by
  rw [top, h.pl.inner_P, h.pl.outer_P h.ok]
  exact union_subset (fun _ hx => ⟨mem_univ _, hx.2⟩) (fun _ hx => ⟨mem_univ _, hx.2⟩)

variable [Lor.PushAPI] [SurfaceAPI] [SecondAPI]

lemma Ready.data_at (hz : z ∈ initial c) : Y.DataAt f.mark d z := by
  refine h.pl.data h.ok (start hz) ((h.isOpen.eventually_mem hz).mono fun x hx => ?_)
  have s := h.ok.sliced (c.start_maps (start hx))
  exact (Coord.sliceData_eq_induced s).symm.trans (h.data (start hx))

variable [Cau.DevSeed] [PDE.LocalUnq]

lemma Ready.mark (hz : z ∈ initial c) {V} {k}
    (lo : 30 ≤ k) (hi : k ≤ ∞) (vac : Y.g.RicciFlat k V) (inc : cut c f ⊆ V) :
    Y.g.TrueSmooth (f.mark z) ∧ CdAt (flat 3) Y.N k f.mark z := by
  apply mark_regular lo hi vac
  filter_upwards [h.isOpen.eventually_mem hz] with x hx
  have hx' := h.data_at hx
  exact ⟨inc ⟨x, hx, rfl⟩, hx'.cd, hx'.space,
    (h.data0 x (h.domain (start hx))).1.congr_of_eventuallyEq hx'.eq⟩

variable [Lor.PathTheory] [Lor.LimitAPI] [Far.FrameAPI] [PDE.RegularityPropagation]

lemma Ready.true_smooth (x : Y.N) (hx : x ∈ top c f) : Y.g.TrueSmooth x := by
  have u := h.upper
  have vac := h.y.einstein.ricciFlat
  by_contra fail
  obtain ⟨p, no, cp, first⟩ := (h.y.good.mono (subset_univ _)).exists_earliest
    u.loc_closed hx (fun q hq => (u.sweep q hq).elim)
    (Lor.isOpen_trueSmooth Y.g).isClosed_compl fail
  have off : p ∉ cut c f := by
    rintro ⟨z, hz, rfl⟩
    exact no (h.mark hz h.y.min h.y.max vac (u.start.trans h.physical)).1
  apply no
  apply PDE.RegularityPropagation.trueSmooth_of_past
    ((vac.of_le (by decide)).mono u.open_diff (sdiff_subset.trans h.physical))
    ⟨cp.left_mem, off⟩
  intro y cy ne
  rw [Y.same.causal_rel] at cy
  by_contra singular
  exact ne (first y singular (cy.mono sdiff_subset))

lemma Ready.development : ∃ P, top c f ⊆ P ∧ P ⊆ Y.Region univ ∧
    Y.g.Vacuum ∞ P ∧ Y.g.Cauchy P (cut c f) := by
  obtain ⟨τ, time⟩ := h.clock
  have so : IsOpen (smoothSet Y) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨U, hu, v⟩
    exact mem_of_superset (v.isOpen.mem_nhds hu) fun _ hx => ⟨U, hx, v⟩)

  obtain ⟨P, op, inc, sub, cauchy⟩ := h.upper.enlarge h.y.good
    (h.y.einstein.isOpen.inter so)
    (fun x hx => ⟨h.physical hx, h.regular x (h.physical hx).2 (h.true_smooth x hx)⟩) time
  have surface : IsConnected (cut c f) :=
    h.toCharts.connected.image _ (continuousOn_iff_continuous_domRestrict.mpr h.embedding.continuous)
  exact ⟨P, inc, sub.trans inter_subset_left,
    ⟨Lor.ricciFlat_of_locally h.y.einstein.reg₂ op (fun _ hx => (sub hx).2),
      cauchy.isConnected (h.y.good.mono (subset_univ _)) op surface⟩,
    by rwa [Y.same.cauchy]⟩

variable [Eikonal.API]

lemma Ready.solution : ∃ P D, Solution r d c Y f P D := by
  obtain ⟨P, inc, sub, vac, cauchy⟩ := h.development
  let D := P ∪ (f.outer c).D
  have eq : P = Y.Region D := by
    refine Subset.antisymm (fun _ hx => ⟨.inl hx, (sub hx).2⟩) ?_
    rintro _ ⟨hx | hx, pos⟩
    · exact hx
    exact inc (.inr ((h.pl.outer_P h.ok).symm ▸ show _ ∈ Y.Region _ from ⟨hx, pos⟩))
  have completion := h.pl.completed h.ok h.y vac.isOpen eq subset_union_right
    (fun _ hx => hx.imp (fun w => (sub w).2) id)
  exact ⟨P, D, h.toCharts, reaches h.toCharts h.pl,
    h.pl, vac, h.isOpen,
    fun _ hz => (h.mark hz (by decide) le_rfl vac.toRicciFlat cauchy.subset).2.cdWithinAt,
    h.embedding, fun _ hz => (h.data_at hz).space, fun _ hz => (h.data_at hz).eq.self_of_nhds,
    cauchy, inc, completion, (h.ok.ready.sky_ok completion).toFrame⟩

omit h

public theorem realize [SpliceAPI] : Realization where
  solution s i := by
    obtain ⟨Y, f, h⟩ := ready s i
    exact ⟨Y, f, h.solution⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Future.realize

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future
