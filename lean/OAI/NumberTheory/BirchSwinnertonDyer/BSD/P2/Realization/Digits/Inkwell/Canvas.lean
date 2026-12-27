module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Snapshot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FormProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open Probe Probe.RAb
open scoped ENNReal

open P3.Vol P3.Vol.Ban Filter Topology

section Density
variable {P : Probe} [P.Saturated] {X : Ban ℝ P}

def tones (X : Ban ℝ P) (D : Subobject X.obj) : Subobject X.obj :=
  ⨆ q : ℚ, D.push (X.scalar q)

variable (X) (D : Subobject X.obj)

omit [P.Saturated] in
theorem le_tones (a : ℝ) :
    D.push (X.scalar a) ≤ X.gauge.closure (tones X D) := by
  rw [← Subobject.part_le_iff, Subobject.part_push, Balls.part_closure, Balls.cl]
  refine le_iInf₂ fun r hr => Part.image_le_iff.mpr fun {U x} hx => ?_
  apply Part.of_loc
  refine (X.gauge.loc x).mono ?_
  rintro V g ⟨s,hs,hs'⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a+r/s from by simp; positivity)
  have err : ‖a-(q:ℝ)‖ * s ≤ r := by
    rw [← le_div_iff₀ hs, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hit : (tones X D).part (X.scalar q (X.obj.res g x)) := by
    have h : D.push (X.scalar q) ≤ tones X D := le_iSup (fun q : ℚ => D.push (X.scalar q)) q
    rw [← Subobject.part_le_iff, Subobject.part_push] at h
    exact h (Part.mem_image _ (D.part.res g hx))
  rw [(X.scalar a).natural, show a = q + (a-q) by ring,
    Scalars.add, RAb.add_apply]
  exact Part.mem_add hit (X.gauge.mono_mem err (X.gauge.scalar_mem _ hs'))

def hue : X.Space where
  sub := X.gauge.closure (tones X D)
  closed := X.gauge.isClosed_closure _
  stable a := by
    rw [Subobject.push_le_iff_le_pull]
    refine ((X.gauge.isClosed_closure _).pull (Ban.continuous _)).closure_le_iff.mpr ?_
    refine iSup_le fun q => ?_
    rw [← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, ← Scalars.mul]
    exact le_tones ..

theorem le_hue : D ≤ (hue X D).sub := by
  have h := le_tones X D 1
  simp only [Scalars.one, Subobject.push_id] at h
  exact h

variable {X D}

theorem hue_le {G : X.Space} (h : D ≤ G.sub) : hue X D ≤ G :=
  G.closed.closure_le_iff.mpr (iSup_le fun _ =>
    le_trans (Subobject.push_mono _ h) (G.stable _))

variable {G : X.Space} {L : P.RAb} {i : L ⟶ G.obj.obj}

theorem growth (hi : IsForm i) {r : ℝ} (hr : 0 < r) :
    integralOrigin i - G.obj.ballOrigin ≤
      (h ((X.ball r).preimage (i ≫ G.ι.hom)) 0).toReal - G.dim * Real.log r :=
  hi.lower_count G.obj hr

/-- Compare with the very same count in any smaller space S containing D. -/
theorem unique (hi : IsLatticeMap i)
    (closed : X.gauge.IsClosed (imageSubobject (i ≫ G.ι.hom)))
    (S : X.Space) (hD : imageSubobject (i ≫ G.ι.hom) ≤ S.sub) (le : S ≤ G) : S = G := by
  have fg : G.rank ≠ ⊤ := G.finite_iff.mp hi.isForm.tgt
  have fs := ne_top_of_le_ne_top fg (Space.rank_mono le)
  have fs' : S.obj.Finite := S.finite_iff.mpr fs
  by_contra hne
  have hd : S.dim < G.dim := by
    rw [← Space.toReal_rank, ← Space.toReal_rank]
    exact (ENNReal.toReal_lt_toReal fs fg).mpr (Space.rank_lt (le.lt_of_ne hne) fs')
  let j : L ⟶ S.obj.obj := S.sub.factorThru _ (Subobject.image_le_iff.mp hD)
  have eq : j ≫ S.ι.hom = i ≫ G.ι.hom := S.sub.factorThru_arrow _ _
  have := hi.mono
  have : Mono j := mono_of_mono_fac eq
  have cj : S.obj.CanCount j := by
    refine ⟨fs', hi.isForm.src, LCFinite.of_isZero (isZero_kernel_of_mono _),
      (fs'.isLC.isClosed_iff _).mp ?_⟩
    rw [← Subobject.pull_push_of_mono S.ι.hom (imageSubobject j), ← Subobject.image_comp, eq]
    exact closed.pull (Ban.continuous _)
  let b := S.obj.countError j 1 + 1
  have lim : S.obj.countLimit j < (b:EReal) :=
    (cj.lower zero_lt_one).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one _))
  have bd := cj.tendsto.eventually (gt_mem_nhds lim)
  have div := Real.tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hd)
  obtain ⟨r,hr,l,u⟩ := ((eventually_gt_atTop (0:ℝ)).and ((div.eventually
    (eventually_gt_atTop (b - (integralOrigin i - G.obj.ballOrigin)))).and bd)).exists
  have u' : S.obj.countError j r < b := EReal.coe_lt_coe_iff.mp u
  rw [Ban.countError, S.obj_ball, ← Part.preimage_comp, eq] at u'
  linarith only [l,u',growth hi.isForm hr]

theorem closure_tones (hi : IsLatticeMap i)
    (closed : X.gauge.IsClosed (imageSubobject (i ≫ G.ι.hom))) :
    X.gauge.closure (tones X (imageSubobject (i ≫ G.ι.hom))) = G.sub := by
  refine congrArg Space.sub
    (unique hi closed _ (le_hue _ _) (hue_le ?_))
  rw [← G.image_ι]
  exact imageSubobject_comp_le ..

end Density

open P3 P3.Support Power

variable {R : Realization} (f : Word R)

abbrev Pair (R : Realization) := R.W.arch.pow Bool

def xy : R.W.arch ⟶ Pair R := Tuple.pair f.asHom.arch

instance : Mono (xy f).hom := by
  exact mono_of_mono_fac
    (congrArg Hom.hom (Tuple.pair_false f.asHom.arch) :
      (xy f).hom ≫ _ = 𝟙 _)

theorem xy_graph : Subobject.mk (xy f).hom = Tuple.graph f.asHom.arch := by
  rw [← imageSubobject_mono, Tuple.graph_eq]
  rfl

def space : (Pair R).Space where
  sub := Subobject.mk (xy f).hom
  stable := by
    rw [← imageSubobject_mono, ← Subobject.push_top]
    exact Stable.top.push _
  closed := by
    rw [xy_graph]
    exact R.paint.localPP.closed_graphRel _

def turn : R.W.arch.obj ≅ (space f).obj.obj := (Subobject.underlyingIso (xy f).hom).symm

theorem turn_ι : (turn f).hom ≫ (space f).ι.hom = (xy f).hom :=
  Subobject.underlyingIso_arrow _

def mark : f.asHom.Dom ⟶ (space f).obj.obj :=
  f.asHom.domLat.incl ≫ (turn f).hom

theorem lattice : IsLatticeMap (mark f) :=
  f.asHom.domLat.isLatticeMap.comp_iso (turn f).hom

theorem dim : (space f).dim = 1 :=
  (FiniteBan.dim_iso (lattice f).isForm.tgt R.W.finite (turn f).symm).trans R.W_dim

abbrev Tile (R : Realization) (m : ℕ) := Power (R.Wmod m) Bool

def glaze (R : Realization) : Tile R 0 ⟶ (Pair R).obj :=
  (tupleIso _ _).hom ≫ R.tincl

instance (R : Realization) : Mono (glaze R) := by dsimp only [glaze]; infer_instance

/-- The integral graph drawn in the real product. -/
def dye : Subobject (Pair R).obj := (disc f).push (glaze R)

theorem dye_part : (dye f).part = (coords (disc f)).image R.tincl := by
  rw [dye, glaze, Subobject.push_comp, Subobject.part_push]
  rfl

theorem closed_dye : (Pair R).gauge.IsClosed (dye f) := by
  change (Pair R).gauge.Closed (dye f).part
  rw [dye_part]
  exact R.closed_tincl (tupleRel (disc f)).isGroup_part

theorem dye_eq : dye f = imageSubobject (mark f ≫ (space f).ι.hom) := by
  rw [dye, disc_eq, ← Subobject.image_comp, mark, Category.assoc, turn_ι]
  congr 1
  refine RAb.pi_ext fun i => ?_
  rw [glaze, tincl, ← tupleIso_natural]
  simp only [Category.assoc, tupleIso_hom_proj, powerMap_π]
  rw [← Category.assoc]
  cases i
  · rw [spine_fst]
    rfl
  · rw [spine_snd, ← (spinePullback f).w]
    rfl

variable {f}

theorem toArch (h : R.paint.disc.Good (disc f)) : Standard f := by
  have painted : (R.paint.atArity Bool).Standard (dye f).part := by
    rw [dye_part]
    exact (R.paint.disc_good _).mp h
  have gen : (Pair R).gauge.closure (tones _ (dye f)) = Tuple.graph f.asHom.arch := by
    rw [dye_eq]
    exact (closure_tones (lattice f) (by rw [← dye_eq]; exact closed_dye _)).trans (xy_graph f)
  change (R.paint.atArity Bool).Standard (Tuple.graph f.asHom.arch).part
  rw [← gen, Balls.part_closure, Tables.standard_cl]
  exact Tables.standard_subobject_iSup _ fun _ =>
    R.paint.standard_push_scalar _ (closed_dye _) painted

variable (R)

def cell (t : ℝ) : (Tile R 0).Part :=
  ((Pair R).ball t).preimage (glaze R)

theorem mono_cell : Monotone (cell R) :=
  fun _ _ h => Part.preimage_mono _ ((Pair R).gauge.ball_mono h)

theorem add_cell {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cell R s + cell R t ≤ cell R (s+t) :=
  (Part.add_preimage_le ..).trans
    (Part.preimage_mono _ ((Pair R).gauge.add_ball hs ht))

theorem tiny_cell {t} (ht : t < 1) : cell R t ≤ 0 := by
  rw [cell, glaze, Part.preimage_comp]
  let g := (tupleIso (R.Wmod 0) Bool).hom
  refine le_trans (Part.preimage_mono g (R.tincl_ball ht)) ?_
  change _ ≤ ⊥
  simpa only [Part.image_bot] using (Part.preimage_image_of_mono ⊥ g).le

theorem scale_cell {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (cell R (n*t)).preimage (n • 𝟙 (Tile R 0)) = cell R t := by
  have := (Pair R).isIso_scalar (show (n:ℝ) ≠ 0 by positivity)
  have sq : (n • 𝟙 (Tile R 0)) ≫ glaze R = glaze R ≫ (Pair R).scalar n := by
    rw [Scalars.natCast, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id]
  have pow : ((Pair R).ball t).image ((Pair R).scalar n) = (Pair R).ball (n*t) := by
    simpa using (Pair R).gauge.image_ball_scalar (n:ℝ) t
  rw [cell, cell, ← Part.preimage_comp, sq, Part.preimage_comp, ← pow,
    Part.preimage_image_of_mono]

variable {R}

/-- Measure of points in the ball pulls back unchanged along either
integral-graph presentation. -/
theorem measure (r : ℝ) :
    h ((disc f).part ⊓ cell R r) 0 =
      h (((Pair R).ball r).preimage (mark f ≫ (space f).ι.hom)) 0 := by
  have := (lattice f).mono
  rw [cell, ← h_image_zero _ (glaze R), Part.image_inf_preimage, ← Subobject.part_push]
  rw [← dye, dye_eq, Subobject.part_image, ← Part.image_preimage, h_image_zero]

def fee (f : Word R) : ℝ≥0∞ :=
  ENNReal.ofReal ((space f).obj.ballOrigin - integralOrigin (mark f))

theorem graph_growth (r : ℝ) (hr : 0 < r) :
    lg r ≤ h ((disc f).part ⊓ cell R r) 0 + fee f := by
  have bd := growth (lattice f).isForm hr
  rw [dim, one_mul, ← measure] at bd
  have re : Real.log r ≤
      (h ((disc f).part ⊓ cell R r) 0).toReal +
      ((space f).obj.ballOrigin - integralOrigin (mark f)) := by
    linarith
  exact (ENNReal.ofReal_le_ofReal re).trans (ENNReal.ofReal_add_le.trans
    (add_le_add_left ENNReal.ofReal_toReal_le _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell
