module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Hub

/-!
# Approximation tables on discrete variables
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric

section

variable {P : Probe.{0}} {X Y : P.up.RAb}

/-- Approximation by exact tables on a given scope, on discrete variables.
The second comparison is equivalently against `A ⊓ U`.
-/
def Neat (a : Anchor X) (U A : X.Part) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ T, a.Exact T ∧ T ≤ U ∧ h (A ⊓ U) T ≤ ε ∧ h T A ≤ ε

variable {a : Anchor X} {b : Anchor Y} {U A : X.Part} {B : Y.Part} {f : X ⟶ Y}

lemma Neat.image_cut (hA : Neat a U A) (hf : a.Lift b f) :
    Neat b ⊤ ((A ⊓ U).image f) := by
  intro ε hε
  obtain ⟨T,g,u,p,q⟩ := hA ε hε
  rw [inf_top_eq]
  refine ⟨_, g.image hf, le_top, (h_image_le ..).trans p, (h_image_le ..).trans ?_⟩
  rwa [inf_comm, h_inf_of_le u]

lemma Neat.preimage (hB : Neat b ⊤ B) (hu : a.Exact U) (hf : a.Lift b f) :
    Neat a U (B.preimage f) := by
  intro ε hε
  obtain ⟨T,g,-,p,q⟩ := hB ε hε
  rw [inf_top_eq] at p
  refine ⟨_, hu.inf (g.trace.preimage hf), inf_le_left, ?_, ?_⟩
  · rw [h_inf_of_le inf_le_right]
    exact (h_mono_left inf_le_left _).trans ((h_preimage_le ..).trans p)
  · exact (h_mono_left inf_le_right _).trans ((h_preimage_le ..).trans q)

lemma neat_limit
    (hh : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B, Neat a ⊤ B ∧ h A B ≤ ε ∧ h B A ≤ ε) :
    Neat a ⊤ A := by
  intro ε hε
  have e : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨B,hB,p,q⟩ := hh _ e
  obtain ⟨T,g,-,u,v⟩ := hB _ e
  rw [inf_top_eq] at u ⊢
  refine ⟨T,g,le_top, (h_triangle _ B _).trans ?_, (h_triangle _ B _).trans ?_⟩
  · exact (add_le_add p u).trans_eq (ENNReal.add_halves _)
  · exact (add_le_add v q).trans_eq (ENNReal.add_halves _)

end

section Grid

variable {P : Probe.{0}} {X : P.up.RAb} {Y : Ban ℝ P.up}
variable (g : Grid X Y) (lc : Y.gauge.IsLC)

/-- One can use bounded tables on their grid for standardness. -/
lemma standard_bounded_iff (A : Y.obj.Part) :
    (g.tables lc).Standard A ↔
      ∀ ⦃r ε : ℝ⦄, 0 < r → 0 < ε →
        ∃ T, g.Good T ∧ T ≤ Y.ball (r+ε) ∧
          Y.gauge.Prec (A ⊓ Y.ball r) T ε ∧ Y.gauge.Prec T A ε := by
  constructor
  · intro h r ε hr hε
    obtain ⟨T,gg,p,q⟩ := h hr hε
    exact ⟨_, (g.tables lc).cut gg (r+ε), inf_le_right,
      p.bound inf_le_right hr.le le_rfl, q.mono inf_le_left le_rfl⟩
  · intro h r ε hr hε
    obtain ⟨T,gg,-,p,q⟩ := h hr hε
    exact ⟨T,gg,p,q⟩

lemma standard_iff_neat
    (sep : ∀ r : ℝ, r < 1 → (Y.ball r).preimage g.i ≤ ⊥)
    (A : X.Part) :
    (g.tables lc).Standard (A.image g.i) ↔
      ∀ r : ℝ, 0 < r → Neat g.a ((Y.ball r).preimage g.i) A := by
  constructor
  · intro h r hr ε hε
    -- Compare at precision d/2 < 1/2.
    obtain ⟨d,-,hd,de⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (lt_min hε (show (0 : ℝ≥0∞) < ENNReal.ofReal 1 by norm_num))
    obtain ⟨de,ds⟩ := lt_min_iff.mp de
    rw [ENNReal.ofReal_pos] at hd
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at ds
    obtain ⟨T,gg,p,q⟩ := h hr (half_pos hd)
    -- Return the apparent lattice points to a lattice-variable table.
    change g.Good T at gg
    have tt := gg.close (by decide : 0 < 1) (d/2)
    rw [Grid.mesh_one] at tt
    refine ⟨_, (g.exact_ball r).inf tt, inf_le_left, ?_, ?_⟩
    · rw [h_inf_of_le inf_le_right, ← h_image, Part.image_inf_preimage]
      exact p.le.trans <| (ENNReal.ofReal_le_ofReal (by linarith : d/2 ≤ d)).trans de.le
    · let F := (T + Y.ball (d/2)).preimage g.i
      have b : Y.gauge.Prec (F.image g.i) T (d/2) :=
        .of_le_ball (half_pos hd).le (Part.image_le_iff_le_preimage.mpr le_rfl)
      have c := b.trans q
      rw [add_halves] at c
      have k := c.le
      rw [h_image, Part.preimage_image_add, bot_unique (sep d ds)] at k
      exact (h_mono_left inf_le_right _).trans (by simpa using (k.trans de.le))
  · intro h r ε hr hε
    obtain ⟨T,gg,-,p,q⟩ := h r hr _ (ENNReal.ofReal_pos.mpr hε)
    refine ⟨T.image g.i, ⟨1,one_pos,T,gg,by rw [Grid.mesh_one]⟩,
      .of_h hε.le ?_, .of_h hε.le ((h_image_le ..).trans q)⟩
    rw [← Part.image_inf_preimage]
    exact (h_image_le ..).trans p

lemma box_cover {m : ℕ} (hm : m ≠ 0) :
    ⊤ ≤ Part.image ⊤ (m • 𝟙 X) + (Y.ball m).preimage g.i := by
  have pm : (0 : ℝ) < m := by positivity
  have := Y.scalar.isIso (isUnit_iff_ne_zero.mpr pm.ne')
  have h := Part.image_mono (Y.scalar (m : ℝ)) g.round
  have e : g.i ≫ Y.scalar (m : ℝ) = (m • 𝟙 X) ≫ g.i := by
    rw [Scalars.natCast, Preadditive.comp_nsmul, Preadditive.nsmul_comp]
    simp
  rw [Part.image_top, Part.image_add, ← Part.image_comp, Y.gauge.image_ball_scalar,
      Real.norm_of_nonneg pm.le, mul_one, e, Part.image_comp] at h
  simpa only [Part.preimage_top, Part.preimage_image_add] using (Part.preimage_mono g.i h)

end Grid

open Power

variable (R : Realization) (I : Type) [Finite I]

/-- Cut on tuples of lattice variables. -/
abbrev box (r : ℝ) : (Tuple (R.Wmod 0) I).Part :=
  ((R.W.arch.pow I).ball r).preimage R.tincl

/-- Version on `Power`. -/
abbrev cube (r : ℝ) : (Power (R.Wmod 0) I).Part :=
  (box R I r).preimage (tupleIso _ _).hom

/-- Standardness on the lattice. -/
theorem paint_disc_iff_neat (A : Subobject (Power (R.Wmod 0) I)) :
    R.paint.disc.Good A ↔
      ∀ r : ℝ, 0 < r → Neat (R.modAnchors 0 I) (box R I r) (coords A) := by
  rw [R.paint.disc_good]
  exact standard_iff_neat (R.grid.tuple I) (Grid.tuple_lc I R.W.finite)
    (fun _ hr => R.tincl_ball hr) _

variable (m : ℕ)

private abbrev project : Tuple (R.Wmod 0) I ⟶ Tuple (R.Wmod m) I :=
  piMap (fun _ => R.trans (dvd_zero m))

private lemma lift_project :
    (R.modAnchors 0 I).Lift (R.modAnchors m I) (project R I m) := by
  refine Anchor.lift_tuple _ fun i => ?_
  exact ((Anchor.lift_proj (fun _ : I => R.modAnchor 0) i).comp
    (R.lift_trans (dvd_zero m)))

omit [Finite I] in
private lemma project_kill :
    (m • 𝟙 _) ≫ project R I m = 0 := by
  apply pi_ext
  intro i
  rw [Preadditive.nsmul_comp, Preadditive.nsmul_comp, zero_comp]
  generalize (𝟙 _ ≫ project R I m) ≫ proj _ i = f
  rw [← Category.comp_id f, ← Preadditive.comp_nsmul, R.Wmod_char, comp_zero]

private lemma epi_project : Epi (project R I m) :=
  have : Epi ((tupleIso _ _).hom ≫ project R I m) := by
    unfold project
    rw [← tupleIso_natural]
    infer_instance
  epi_of_epi (tupleIso _ _).hom _

variable [NeZero m]

private lemma box_project :
    (box R I m).image (project R I m) = ⊤ := by
  have := epi_project R I m
  have h := Part.image_mono (project R I m) (box_cover (R.grid.tuple I) (NeZero.ne m))
  rw [Part.image_top, Part.image_add, ← Part.image_comp, project_kill] at h
  have z : Part.image ⊤ (0 : Tuple (R.Wmod 0) I ⟶ Tuple (R.Wmod m) I) = 0 :=
    bot_unique (Part.image_le_iff.mpr (fun _ _ _ => (Part.zero_apply _).mpr rfl))
  rw [z, zero_add] at h
  exact top_unique h

/-- Standardness on finite variables. -/
theorem paint_iff_neat (A : Subobject (Power (R.Wmod m) I)) :
    (Paint R m).Good A ↔ Neat (R.modAnchors m I) ⊤ (coords A) := by
  unfold Paint
  rw [R.paint.descends m A, paint_disc_iff_neat, coords_pull]
  constructor
  · intro h
    have p := h m (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))
    have q := p.image_cut (lift_project R I m)
    change Neat _ _ ((((coords A).preimage (project R I m)) ⊓ _).image _) at q
    rwa [inf_comm, Part.image_inf_preimage, box_project, top_inf_eq] at q
  · intro h r _
    exact h.preimage ((R.grid.tuple I).exact_ball r) (lift_project R I m)

omit [NeZero m] in
private lemma coords_eq (A : Subobject (Power (R.Wmod m) I)) :
    coords A = A.part.image (tupleIso _ _).hom := Subobject.part_push A _

variable {R I m}

/-- If a subgroup at finite level can be arbitrarily well approximated by
reductions of cut-off standard subgroups on the lattice, it is standard.
The proof actually produces tables by cutting and reducing tables.
-/
theorem paint_of_cuts (A : Subobject (Power (R.Wmod m) I))
    (hh : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (X : Subobject (Power (R.Wmod 0) I)) (r : ℝ),
        R.paint.disc.Good X ∧ 0 < r ∧
        let T := (X.part ⊓ cube R I r).image (powerMap I (R.trans (dvd_zero m)))
        h T A.part ≤ ε ∧ h A.part T ≤ ε) :
    (Paint R m).Good A := by
  rw [paint_iff_neat, coords_eq]
  refine neat_limit fun ε hε => ?_
  obtain ⟨X,r,g,hr,p,q⟩ := hh ε hε
  refine ⟨_, ?_, (h_image_le ..).trans q, (h_image_le ..).trans p⟩
  rw [← Part.image_comp, tupleIso_natural, Part.image_comp, cube,
      Part.image_inf_preimage, ← coords_eq]
  exact ((paint_disc_iff_neat ..).mp g r hr).image_cut (lift_project R I m)

/-! ### Interpreting bounded tables on lattice / real variables

The statement that bounded here really admits a bounded ground part.
-/

open Stone Privacy Box CoeffMod

variable (R I)

abbrev site := (R.modAnchors 0 I).base

private abbrev ground (r : ℝ) : (R.modAnchor 0).base.Part :=
  ((R.rect .base).ibox R.q ⌊r⌋₊).preimage ((R.rect .base).group R.q ℤ).arrow

/-- Box on the ground (product of the lattice balls). -/
def siteBox (r : ℝ) : (site R I).Part :=
  Part.pi (fun _ => ((R.rect .base).ibox R.q ⌊r⌋₊).preimage
    ((R.rect .base).group R.q ℤ).arrow)

private lemma box_image₁ (r : ℝ) :
    ((R.W.arch.ball r).preimage R.wincl).image (R.modAnchor 0).map =
      csPart (ground R r) := by
  let s := R.labelSub .base (cyc 0)
  have h :
      (((R.W.arch.ball r).preimage R.wincl).image s.anchor.map).image ((cs _).map s.j) =
        csPart ((R.rect .base).ibox R.q ⌊r⌋₊) := by
    erw [← Part.image_comp, s.anchor_fac, Part.image_comp, R.V_ibox .base]
    exact box_image_intoStar _ _ _ _ (Set.finite_Icc ..)
  let B : (R.ambientAnchor (cyc 0)).base.Part :=
    (R.rect .base).ibox R.q ⌊r⌋₊
  change _ = csPart B at h
  change _ = csPart (B.preimage s.j)
  erw [csPart_preimage, ← h, Part.preimage_image_of_mono]
  rfl

lemma box_image (r : ℝ) :
    (box R I r).image (R.modAnchors 0 I).map = csPart (siteBox R I r) := by
  rw [box, Ban.pi_ball_eq, tincl, Part.preimage_piMap]
  change Part.image _ ((Anchor.tuple (fun _ : I => R.modAnchor 0)).map) =
    csPart (Part.pi (fun _ => ground R r))
  dsimp only [Anchor.tuple]
  rw [Anchor.csPart_pi, Part.image_comp, Part.image_piMap]
  simp_rw [box_image₁]
  generalize Anchor.csPi (fun _ : I => (R.modAnchor 0).base) = e
  rw [← Part.preimage_image_of_mono ((Part.pi _).image e.inv) e.hom,
    ← Part.image_comp, Iso.inv_hom_id, Part.image_id]

abbrev land (A : (site R I).Part) :=
  (csPart A).preimage (R.modAnchors 0 I).map

variable {R I} {r : ℝ} {A : (site R I).Part}

lemma land_box (h : A ≤ siteBox R I r) :
    (land R I A).image (R.modAnchors 0 I).map = csPart A ∧
      land R I A ≤ box R I r := by
  have h' := csPart_le.mpr h
  rw [← box_image] at h'
  constructor
  · rw [land, Part.image_preimage]
    exact inf_eq_right.mpr (h'.trans (Part.image_mono _ le_top))
  · simpa only [Part.preimage_image_of_mono] using
      (Part.preimage_mono (R.modAnchors 0 I).map h')

/-- Bounded exact is the same as coming from a bounded ground part.
On bounded parts `land` indeed transports the star unchanged (`land_box`).
-/
lemma boxed_exact_iff (T : (Tuple (R.Wmod 0) I).Part) :
    ((R.modAnchors 0 I).Exact T ∧ T ≤ box R I r) ↔
    ∃ A ≤ siteBox R I r, T = land R I A := by
  constructor
  · rintro ⟨⟨A,hA⟩,ht⟩
    refine ⟨A, ?_, ?_⟩
    · rw [← csPart_le, ← hA, ← box_image]
      exact Part.image_mono _ ht
    · rw [land, ← hA, Part.preimage_image_of_mono]
  · rintro ⟨A,hA,rfl⟩
    exact ⟨⟨A, (land_box hA).1⟩, (land_box hA).2⟩

private lemma box_mesh (r : ℝ) (n : ℕ) (hn : 0 < n) :
    ((R.W.arch.pow I).ball r).preimage ((R.grid.tuple I).mesh n) =
      box R I (n * r) := by
  let Y := R.W.arch.pow I
  have := Y.scalar.isIso (isUnit_iff_ne_zero.mpr (by positivity : (n:ℝ)⁻¹ ≠ 0))
  have e : (Y.ball (n * r)).image (Y.scalar (n:ℝ)⁻¹) = Y.ball r := by
    rw [Y.gauge.image_ball_scalar, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel_left₀ (by positivity)]
  change (Y.ball r).preimage (R.tincl ≫ Y.scalar _) = _
  rw [← e, Part.preimage_comp, Part.preimage_image_of_mono]

/-- Bounded real tables: the same interpretation. -/
lemma good_bounded_iff (T : (R.W.arch.pow I).obj.Part) :
    ((R.grid.tuple I).Good T ∧ T ≤ (R.W.arch.pow I).ball r) ↔
    ∃ n : ℕ, 0 < n ∧
      ∃ A ≤ siteBox R I (n * r),
        T = (land R I A).image ((R.grid.tuple I).mesh n) := by
  constructor
  · rintro ⟨⟨n,hn,U,hu,rfl⟩,ht⟩
    rw [Part.image_le_iff_le_preimage, box_mesh r n hn] at ht
    obtain ⟨A,hA,rfl⟩ := (boxed_exact_iff _).mp ⟨hu,ht⟩
    exact ⟨n,hn,A,hA,rfl⟩
  · rintro ⟨n,hn,A,hA,rfl⟩
    rw [Part.image_le_iff_le_preimage, box_mesh r n hn]
    exact ⟨⟨n,hn,_,⟨A,(land_box hA).1⟩,rfl⟩,(land_box hA).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
