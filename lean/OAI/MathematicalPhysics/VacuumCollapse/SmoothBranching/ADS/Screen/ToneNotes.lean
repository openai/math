module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ToneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneSlide

/-!
# Weighted equation calculus: inputs, interior estimates, localization

For ADS qscreen. Part of the implementation of `ToneTheory`.
The main thread, in order below:

* Entering this setting from regular solutions.
* Scalar components with radial weights: an algebra, with
  differentiation rules.
* Applying that to the Einstein equation, its linearization, and
  divergences.
* Painting fields back onto the regular cylinder, pricing the
  compatibility error, and working with germs where this doesn't
  change the fields at all.

Wall equations and putting it all together are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Global background and regular solutions at a screen

First part of Tone. Also going from regular variations
to lines, some elementary operations on weighted fields, and the
nondegeneracy and timelike conditions.
-/

section

open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]
variable {m r : K}

/-! ### Shells -/

namespace ToneSpan

variable {x : KV 4}

section
omit [Loom]

theorem radii (hr : ToneSpan m r) : r ∈ Set.Ioo 0 1 := by
  rcases hr with ⟨-, rfl⟩ | ⟨-, h⟩
  · have hp : 0 < life := Nat.cast_pos.mpr (s_pos (by decide))
    refine ⟨mul_pos (by norm_num) (mon_pos _), ?_⟩
    have hc : Price 0 (3 / 2 : K) := (Price.ofNat 2).of_le (by norm_num) (by norm_num)
    have h : High 0 gate := (hc.unit_mul (Price.mon life)).high hp
    exact (le_abs_self _).trans_lt (by simpa only [abs_one] using h.abs_lt ExactPrice.one.low)
  exact h

theorem atGate (hm : Mass m) : ToneSpan m gate := by
  rcases hm with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, radii (m := ftn) (Or.inl ⟨rfl, rfl⟩)⟩

end

theorem shell_subset (hr : ToneSpan m r) : shell r 1 ⊆ fieldSet m := by
  rintro x ⟨lx, ux⟩
  have pos : 0 < rhoDisk x := mul_pos (by norm_num) (hr.radii.1.trans_le lx)
  refine ⟨pos, ?_, HearWork.tube_iff.mpr ux⟩
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · unfold rhoDisk
    unfold gate at lx
    linarith only [lx]
  · simpa only [mul_zero] using pos.le

theorem exists_span (hm : Mass m) (hx : x ∈ fieldSet m) :
    ∃ r, ToneSpan m r ∧ x ∈ shell r 1 := by
  have ux := HearWork.tube_iff.mp hx.2.2
  rcases hm with rfl | rfl
  · refine ⟨gate, Or.inl ⟨rfl, rfl⟩, ?_, ux⟩
    have l := hx.2.1
    unfold rhoDisk at l
    unfold gate
    linarith only [l]
  · obtain ⟨r, hr, hr'⟩ := exists_between (pos_of_mul_pos_right hx.1 (by norm_num))
    exact ⟨r, Or.inr ⟨rfl, hr, hr'.trans_le ux⟩, hr'.le, ux⟩

end ToneSpan

namespace Chorus

variable {X R : Type} [Reps X R]

/-- Package the standing hypotheses of Tone. -/
structure Setting (S : Scope X) (m : K) (j : ℝ) : Prop where
  strike : S.Strike j
  mass : Mass m

namespace Setting

variable {S : Scope X} {j v w : ℝ} (s : Setting S m j)
variable {f g h : X → LabTen} {n : ℕ}
include s

theorem valid : S.Valid j := s.strike.toValid

theorem k_lower : 10 ≤ S.F.k := by
  have h : 1 ≤ Jj := Nat.one_le_cast.mpr (c_pos (by decide))
  linarith only [h, s.valid.family.lower]

theorem kpos : 0 < S.F.k := lt_of_lt_of_le (by norm_num) s.k_lower

theorem toll_pos : 0 < toll S.F.k := s.valid.family.toll_pos

theorem reserve_pos : 0 < reserve S.F.k := mul_pos (by norm_num) s.toll_pos

theorem heat_le : j ≤ 2 * S.F.k := by linarith only [s.valid.heat.2, s.k_lower]

theorem gate_span : ToneSpan m gate := ToneSpan.atGate s.mass

theorem span {x} (hx : x ∈ fieldSet m) : ∃ r, ToneSpan m r ∧ x ∈ shell r 1 :=
  ToneSpan.exists_span s.mass hx

/-! ### Closeness and determinants -/

theorem bg_close (a) (ha : a ∈ S.F.dom) (θ x) (hx : x ∈ kTube) :
    Price (reserve S.F.k) (S.bg a θ x - kBg x) :=
  Trim.bg_price (s.strike.fast a ha) s.reserve_pos.le θ (Trim.space_tube hx)

theorem master_close (hg : S.Master w g) (a) (ha : a ∈ S.F.dom)
    (θ x) (hx : x ∈ kTube) :
    Price (min w (reserve S.F.k)) (g a θ x - kBg x) := by
  have p := (hg.metric.bulk.price a ha θ x hx).mono (min_le_left w (reserve S.F.k))
  exact p.sub_trans ((s.bg_close a ha θ x hx).mono (min_le_right ..))

theorem master_key (hg : S.Master w g) (hw : 0 < w) : S.OnKey m g := by
  intro r hr a ha rpos θ x hx
  have xt := HearWork.tube_iff.mpr (hx.2.trans hr.radii.2.le)
  have n : Trim.Near x (g a θ x) :=
    ⟨Trim.space_tube xt, (s.master_close hg a ha θ x xt).high (lt_min hw s.reserve_pos)⟩
  exact (n.screen (rpos.trans_le hx.1).ne').2

omit s in
theorem song_nonsing (hg : S.Song m j w g) (a) (ha : a ∈ S.F.dom)
    (θ x) (hx : x ∈ fieldSet m) : (g a θ x).det ≠ 0 := by
  obtain ⟨_, hp, h⟩ := hg.det
  exact ((Trim.kBg_crate (Trim.space_tube hx.2.2)).det.via ((h a ha θ x hx).high hp)).ne_zero

/-! ### From the regular problem -/

theorem refines {a} (ha : a ∈ S.F.dom) :
    ((S.hot j).plan a).Refines (S.F.plan a) where
  tier := rfl
  strip t := by
    have e := div_self (s.valid.family.plan a ha |>.strip.pos t).ne'
    exact e.symm ▸ Price.one
  heat := by
    have e : (S.F.plan a).heat = none := (s.valid.range a ha).cold
    rw [e]
    rintro _ h
    cases h
  atom := reset_atom (S.F.plan a) (S.F.plan a).heat (some j)

theorem bg_agree {a b r} (h : S.sync a b r) :
    AgreeT r (S.bg a) (S.bg b) kTube := by
  have e := (s.valid.sync h).rel
  intro _ _ _ _ _
  rw [Scope.bg, Family.bg, Family.bg, bgT, bgT, e.d0, e.omega]

theorem bg_master [SecNorm] [SolverOps] [SolverTheory] (w) : S.Master w S.bg where
  metric := s.strike.run.solver.bg_metric w
  vac a ha := (SolverTheory.laws (s.strike.run.eval a ha)).bg_vac
  agree := s.bg_agree

variable [HearTheory]

theorem master_hot [PaletteTheory] (hg : S.Master w g) :
    (S.hot j).Metric S.σ w g where
  ready := hg.metric.ready
  bulk i :=
    { hg.metric.bulk i with
      bulk := fun a ha => ((hg.metric.bulk.bulk a ha).refine
        (s.valid.family.plan a ha) (s.valid.hot.plan a ha) (s.refines ha)) i }

theorem line_of_variation (hf : (S.hot j).Variation S.σ v f)
    (ha : ∀ {a b r}, S.sync a b r → AgreeT r (f a) (f b) kTube) :
    S.Line m j 0 v f where
  field := by
    rw [pitch_zero]
    exact FieldOK.bulk s.valid s.mass
      ⟨hf.bulk, fun a h => Trim.shell_full ▸ (hf.ready a h).deck, ha⟩
  symm a h θ x hx := (hf.ready a h).symm θ x (Trim.shell_full.symm ▸ hx.2.2)
  invt a h θ t v hv := (hf.ready a h).invt θ t v (Trim.shell_full.symm ▸ hv.2.2)
  radial a h θ x hx := (hf.ready a h).radialCollar θ x hx.2.2
  coef1 a h := (hf.ready a h).coef1
  atf a h := (hf.ready a h).atf
  odd a h := (hf.ready a h).odd

section

theorem master_song [LinearTheory] [PhasePaletteTheory] [PaletteTheory]
    (hg : S.Master w g) (hw : 0 < w) : S.Song m j w g where
  line := by
    apply s.line_of_variation
    · exact (s.master_hot hg).diff.mono hw.le
    · intro a b r hs θ φ hr x hx
      exact congrArg₂ (· - ·) (hg.agree hs hr hx) (s.bg_agree hs hr hx)
  det := by
    have p := lt_min hw s.reserve_pos
    refine ⟨_, p, fun a ha θ x hx => ?_⟩
    have h := s.master_close hg a ha θ x hx.2.2
    have b := (Trim.kBg_crate (Trim.space_tube hx.2.2)).price
    exact (b.via (h.mono p.le)).det_sub_unit b h
  outer a ha θ x hx _ := hg.metric.bulk.price a ha θ x hx.2.2

variable [SecNorm] [SolverOps] [SolverTheory]

theorem bg_lyric : S.Lyric m j 0 0 S.bg := by
  let g := (s.bg_master 0).metric
  constructor
  · rw [pitch_zero]
    exact FieldOK.bulk s.valid s.mass ⟨s.strike.run_hot.solver.bg_bulk,
      fun a ha => Trim.shell_full ▸ (g.ready a ha).deck, s.bg_agree⟩
  · exact fun a ha θ x hx => (g.ready a ha).symm θ x (Trim.shell_full.symm ▸ hx.2.2)
  · exact fun a ha θ t x hx => (g.ready a ha).invt θ t x (Trim.shell_full.symm ▸ hx.2.2)

end

omit [HearTheory] in
theorem d0_pos (a) (ha : a ∈ S.F.dom) : 0 < 1 + (S.σ a).d0 :=
  Trim.speed_pos ((s.strike.fast a ha).high s.reserve_pos)

/-! ### Tensor algebra -/

theorem zero_lyric : S.Lyric m j n v 0 where
  field := by
    unfold pitch
    simp only [Pi.zero_apply, smul_zero]
    exact FieldOK.zero s.valid s.mass
  symm _ _ _ _ _ := Matrix.isSymm_zero
  invt _ _ _ _ _ _ := by simp

theorem add_lyric (hf : S.Lyric m j n v f) (hg : S.Lyric m j n v g) :
    S.Lyric m j n v (f + g) where
  field := by
    unfold pitch
    simp only [Pi.add_apply, smul_add]
    exact hf.field.add hg.field s.valid s.mass
  symm a ha θ x hx := (hf.symm a ha θ x hx).add (hg.symm a ha θ x hx)
  invt a ha θ t x hx := by
    simp only [Pi.add_apply, hf.invt a ha θ t x hx, hg.invt a ha θ t x hx, mul_add, add_mul]

theorem smul_lyric {c : K} (hf : S.Lyric m j n v f) (hc : Price w c) :
    S.Lyric m j n (w + v) (c • f) where
  field := by
    have eq : pitch n (c • f) = c • pitch n f := by
      funext a θ x
      exact smul_comm (rhoDisk x ^ n) c (f a θ x)
    rw [eq]
    exact (FieldOK.const s.valid s.mass hc).smul hf.field s.valid s.mass
  symm a ha θ x hx := (hf.symm a ha θ x hx).smul c
  invt a ha θ t x hx := by
    simp only [Pi.smul_apply, hf.invt a ha θ t x hx, mul_smul_comm, smul_mul_assoc]

theorem song_lyric [SecNorm] [SolverOps] [SolverTheory] (hg : S.Song m j w g) :
    S.Lyric m j 0 0 g := by
  simpa only [sub_add_cancel] using s.add_lyric hg.line.toLyric s.bg_lyric

end Setting
end Chorus

end

/-!
## Weighted scalar fields

Scalar fields on the two-ended and outer domains.
A `Note` tracks singularity order and price of a component. The
weights multiply separately; determinants and matrix inverses will
be taken at weight and price both zero.
-/

section
namespace Chorus.Setting

open ZoomCalc Wave Wave.Lab Echo Hear Scope
open scoped Matrix

variable [Request] [Design] [Block] [Loom] {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j : ℝ}

/-- One weighted scalar field. -/
def Note (_ : Setting S m j) (n : ℕ) (v : ℝ) (f : X → TField K) : Prop :=
  S.FieldOK m j v (pitch n f)

/-- Matrix of notes. -/
def Chord {ι κ : Type} (s : Setting S m j) (n : ℕ) (v : ℝ)
    (f : X → TField (Matrix ι κ K)) : Prop :=
  ∀ i l, s.Note n v (fun a θ x => f a θ x i l)

/-! ### Elementary algebra -/

variable {s : Setting S m j} {n n' : ℕ} {v w : ℝ}
variable {f g : X → TField K}

namespace Note

theorem field (h : s.Note n v f) : S.FieldOK m j v (pitch n f) := h

theorem zero_iff : s.Note 0 v f ↔ S.FieldOK m j v f := by
  rw [Note, pitch_zero]

variable [HearTheory]

theorem mono (h : s.Note n v f) (le : w ≤ v) : s.Note n w f :=
  h.field.mono le

theorem const {c : K} (hc : Price v c) : s.Note 0 v (fun _ _ _ => c) :=
  zero_iff.mpr (FieldOK.const s.valid s.mass hc)

theorem zero : s.Note n v (fun _ _ _ => 0) := by
  unfold Note pitch
  simp only [smul_zero]
  exact FieldOK.zero s.valid s.mass

theorem one : s.Note 0 0 (fun _ _ _ => 1) := const Price.one

theorem add (hf : s.Note n v f) (hg : s.Note n v g) :
    s.Note n v (fun a θ x => f a θ x + g a θ x) := by
  unfold Note pitch
  simp only [smul_add]
  exact hf.field.add hg.field s.valid s.mass

theorem sub (hf : s.Note n v f) (hg : s.Note n v g) :
    s.Note n v (fun a θ x => f a θ x - g a θ x) := by
  unfold Note pitch
  simp only [smul_sub]
  exact hf.field.sub hg.field s.valid s.mass

theorem neg (hf : s.Note n v f) : s.Note n v (fun a θ x => -f a θ x) := by
  unfold Note pitch
  simp only [smul_neg]
  exact hf.field.neg s.valid s.mass

theorem sum {ι : Type} {f : ι → X → TField K} {r : Finset ι}
    (h : ∀ i ∈ r, s.Note n v (f i)) :
    s.Note n v (fun a θ x => ∑ i ∈ r, f i a θ x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem mul (hf : s.Note n v f) (hg : s.Note n' w g) :
    s.Note (n + n') (v + w) (fun a θ x => f a θ x * g a θ x) := by
  unfold Note
  refine (hf.field.smul hg.field s.valid s.mass).congr s.valid s.mass ?_
  intro a _ θ x _
  simp only [pitch, pow_add, smul_eq_mul]
  ring

theorem mul_left (hf : s.Note 0 0 f) (hg : s.Note n v g) :
    s.Note n v (fun a θ x => f a θ x * g a θ x) := by
  simpa only [zero_add] using hf.mul hg

theorem mul_right (hf : s.Note n v f) (hg : s.Note 0 0 g) :
    s.Note n v (fun a θ x => f a θ x * g a θ x) := by
  simpa only [add_zero] using hf.mul hg

theorem pow (hf : s.Note 0 0 f) (n : ℕ) : s.Note 0 0 (fun a θ x => f a θ x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul_right hf

theorem prod {ι : Type} {f : ι → X → TField K} {r : Finset ι}
    (h : ∀ i ∈ r, s.Note 0 0 (f i)) :
    s.Note 0 0 (fun a θ x => ∏ i ∈ r, f i a θ x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert i r hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul_right (ih fun i hi => h i (by simp [hi]))

theorem congr (hf : s.Note n v f)
    (e : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → f a θ x = g a θ x) :
    s.Note n v g := by
  refine hf.field.congr s.valid s.mass ?_
  intro a ha θ x hx
  rw [pitch, pitch, e a ha θ x hx]

theorem raise (hf : s.Note n v f) (le : n ≤ n') : s.Note n' v f := by
  induction le with
  | refl => exact hf
  | @step k _ ih =>
    unfold Note pitch
    simp only [pow_succ', mul_smul]
    simpa only [zero_add, pitch] using
      (FieldOK.rho s.valid s.mass).smul ih.field s.valid s.mass

end Note

namespace Chord

variable {ι κ : Type} {G : X → TField (Matrix ι κ K)}

theorem entry (h : s.Chord n v G) (i l) :
    s.Note n v (fun a θ x => G a θ x i l) := h i l

variable [HearTheory] [Fintype ι] [Fintype κ]

theorem field_iff :
    s.Chord n v G ↔ S.FieldOK m j v (pitch n G) := by
  constructor
  · intro h
    apply FieldOK.of_coord s.valid s.mass
    rintro ⟨i, l, ⟨⟩⟩
    exact h i l
  · intro h i l
    exact h.coord s.valid s.mass ⟨i, l, ⟨⟩⟩

theorem zero_iff : s.Chord 0 v G ↔ S.FieldOK m j v G := by
  rw [field_iff, pitch_zero]

variable [DecidableEq ι] {G : X → TField (Matrix ι ι K)}

theorem det (h : s.Chord 0 0 G) : s.Note 0 0 (fun a θ x => (G a θ x).det) := by
  simp only [Matrix.det_apply']
  exact Note.sum fun σ _ =>
    (Note.const (Price.intCast _)).mul_left (Note.prod fun _ _ => h _ _)

theorem adjugate (h : s.Chord 0 0 G) :
    s.Chord 0 0 (fun a θ x => (G a θ x).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det (G := fun a θ x => (G a θ x).updateRow j (Pi.single i 1))
  intro k l
  by_cases e : k = j
  · simp only [e, Matrix.updateRow_self, Pi.single_apply]
    exact Note.const (by split; exact Price.one; exact Price.zero)
  · simp only [Matrix.updateRow_ne e]
    exact h _ _

theorem inv (h : s.Chord 0 0 G) (hd : s.Note 0 0 (fun a θ x => (G a θ x).det⁻¹)) :
    s.Chord 0 0 (fun a θ x => (G a θ x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hd.mul_left (h.adjugate i j)

end Chord

/-! ### Volume and inverse -/

variable [HearTheory]

private theorem one_ops (hf : s.Note 0 0 f) (hp : 0 < v)
    (close : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v (f a θ x - 1)) :
    s.Note 0 0 (fun a θ x => (f a θ x)⁻¹) ∧
    s.Note 0 0 (fun a θ x => K.sqrt (f a θ x)) ∧
    ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → 0 < f a θ x := by
  rw [Note.zero_iff, Note.zero_iff]
  have h := Note.zero_iff.mp hf
  refine ⟨h.inv_near_one s.valid s.mass hp close,
    h.sqrt_near_one s.valid s.mass hp close, fun a ha θ x hx => ?_⟩
  have t := (Note.zero_iff.mp (hf.sub Note.one)).reprice s.valid s.mass close
  have p := (t.eval s.valid s.mass a ha).price_thru (s.valid.range a ha) s.mass θ x hx
  exact ExactPrice.one.low.pos_via zero_lt_one (p.high hp)

variable (s)

theorem rho_note : s.Note 0 0 (fun _ _ x => rhoDisk x) :=
  Note.zero_iff.mpr (FieldOK.rho s.valid s.mass)

theorem z_note : s.Note 0 0 (fun _ _ x => kZ x) :=
  Note.zero_iff.mpr (FieldOK.zCoord s.valid s.mass)

theorem factor_note : s.Note 0 0 (fun _ _ x => KSph.factor (space x)) := by
  simpa only [kZ, sub_add_cancel] using s.z_note.add Note.one

theorem inv_factor_note : s.Note 0 0 (fun _ _ x => (KSph.factor (space x))⁻¹) := by
  have h : s.Note 0 0 (fun _ _ _ => (2 : K)⁻¹) :=
    Note.const (Price.one.of_le (by norm_num) (by norm_num))
  refine ((Note.one.add ((s.rho_note.mul_left h).pow 2)).mul_left h).congr ?_
  intro a _ θ x _
  rw [KSph.factor, inv_div, div_eq_mul_inv, rhoDisk, ← krad_sq]
  ring

include s

theorem kBg_field : S.FieldOK m j 0 (fun _ _ => kBg) := by
  rw [← Chord.zero_iff (s := s)]
  intro i l
  simp only [kBg, Matrix.diagonal_apply]
  split
  · split
    · exact Note.one.neg
    · exact s.factor_note.pow 2
  · exact Note.zero

variable {G : X → LabTen}

theorem det_field (hG : S.FieldOK m j 0 G) :
    S.FieldOK m j 0 (fun a θ x => (G a θ x).det) :=
  Note.zero_iff.mp ((Chord.zero_iff (s := s)).mpr hG).det

theorem weights (hf : S.FieldOK m j 0 G)
    (close : ∃ p : ℝ, 0 < p ∧ ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m →
      Price p ((G a θ x).det - (kBg x).det)) :
    S.FieldOK m j 0 (fun a θ x => (G a θ x)⁻¹) ∧
    S.FieldOK m j 0 (fun a θ => Ext.EE.Spot.vol (G a θ)) := by
  rw [← Chord.zero_iff (s := s)] at hf ⊢
  rw [← Note.zero_iff (s := s)]
  let A := fun x : KV 4 => KSph.factor (space x)
  have ap (x) : 0 < A x := KSph.factor_pos _
  have d := s.inv_factor_note.pow 6
  let b := fun a θ x => -(G a θ x).det * (A x)⁻¹ ^ 6
  have be : s.Note 0 0 b := hf.det.neg.mul_left d
  have eq (a θ x) : (G a θ x).det = -(b a θ x * A x ^ 6) := by
    unfold b
    rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ap x).ne'), mul_one, neg_neg]
  obtain ⟨p, hp, he⟩ := close
  have hc : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price p (b a θ x - 1) := by
    intro a ha θ x hx
    have d₀ := Note.zero_iff.mp d
    have px := (d₀.eval s.valid s.mass a ha).price_thru (s.valid.range a ha) s.mass θ x
      ((S.range a).field_subset _ hx)
    have h := (he a ha θ x hx).neg.mul_at_unit px
    rw [Trim.kBg_det, ← pow_mul, show 2*3 = 6 from rfl, neg_sub, sub_mul, neg_mul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ (ap x).ne')] at h
    unfold b
    rwa [inv_pow, neg_mul, neg_sub_comm]
  obtain ⟨hi, hs, hpos⟩ := one_ops be hp hc
  constructor
  · apply hf.inv
    refine (hi.mul_left d).neg.congr ?_
    intro a _ θ x _
    conv_rhs => rw [eq, inv_neg, mul_inv, ← inv_pow (A x)]
  · refine (hs.mul_left (s.factor_note.pow 3)).congr ?_
    intro a ha θ x hx
    have hb := hpos a ha θ x hx
    change _ = K.sqrt |(G a θ x).det|
    rw [eq, abs_neg, abs_of_pos (mul_pos hb (pow_pos (ap x) _)), K.sqrt_mul hb.le,
      show A x ^ 6 = (A x ^ 3) ^ 2 from pow_mul (A x) 3 2,
      K.sqrt_sq (pow_pos (ap x) _).le]

variable [SecNorm] [SolverOps] [SolverTheory]

theorem song_chord (hg : S.Song m j w G) : s.Chord 0 0 G :=
  Chord.field_iff.mpr (s.song_lyric hg).field

theorem song_weights (hg : S.Song m j w G) :
    s.Chord 0 0 (fun a θ x => (G a θ x)⁻¹) ∧
    s.Note 0 0 (fun a θ x => Cal.rt (G a θ x).det) := by
  rw [Chord.zero_iff, Note.zero_iff]
  exact s.weights (Chord.zero_iff.mp (s.song_chord hg)) hg.det

end Chorus.Setting
end

/-!
## Differentiating unweighted fields

Unweight at each germ, use the derivative estimate
on the pitched field, and use the explicit derivative of radius to
commute through the weight. The result: each derivative simply
increases singularity order by one, in the full field class.
-/

section
namespace Chorus.Setting

open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom] {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j : ℝ}

/-- Budget per derivative. -/
structure Rate (_ : Setting S m j) (q : ℝ) : Prop where
  lower : 2 * S.F.k ≤ q
  deep : m ≠ 0 → S.w ≤ q

variable {s : Setting S m j} {q : ℝ}

theorem Rate.pos (hq : s.Rate q) : 0 < q :=
  lt_of_lt_of_le (mul_pos (by norm_num) s.kpos) hq.lower

theorem rate (s : Setting S m j) (hq : 0 ≤ q) (hd : m ≠ 0 → S.w ≤ q) :
    s.Rate (2 * S.F.k + q) :=
  ⟨le_add_of_nonneg_right hq,
    fun h => (hd h).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) s.kpos.le))⟩

/-! ### Stamped germs -/

variable {n : ℕ} {v : ℝ} {f : X → TField K}
variable {x : KV 4} {a : X}
variable [HearTheory]

theorem stamped_field (s : Setting S m j) (hf : S.FieldOK m j v f)
    (ha : a ∈ S.F.dom) (hx : x ∈ S.thru m) (θ) :
    HolAt (stamp (S.σ a).ν (f a) θ) x := by
  obtain ⟨d, -, h⟩ := (hf.eval s.valid s.mass a ha).germ (s.valid.range a ha) s.mass x hx
  let ν := (S.σ a).ν
  have p : Price 0 ν := (s.valid.speed.price a ha).2.2
  refine ⟨d, ?_⟩
  intro y hy hm
  apply h (θ + x 0 • ν) (g := fun t => (θ + y t 0 • ν, y t))
  · refine Arc.pair (Phase.arc_iff.mpr fun i => ?_) hy
    exact (Arc.const (θ.val i)).add ((hy.apply 0).smul (.const (ν.val i)))
  · intro t ht
    have l := hm ht
    refine ⟨?_, l⟩
    change High _ (_ - _)
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    simpa only [add_zero, Pi.sub_apply] using (High.apply l 0).smul_price p

theorem rho_hol (s : Setting S m j) (ha : a ∈ S.F.dom) (hx : x ∈ S.thru m) :
    HolAt rhoDisk x :=
  s.stamped_field (FieldOK.rho s.valid s.mass) ha hx 0

theorem thru_germ (s : Setting S m j) (ha : a ∈ S.F.dom) (hx : x ∈ S.thru m) :
    S.thru m ∈ nhdsZ x := by
  obtain ⟨d, hd, -⟩ := ((FieldOK.rho s.valid s.mass).eval s.valid s.mass a ha).germ
    (s.valid.range a ha) s.mass x hx
  exact Filter.mem_of_superset (disc_mem_nhdsZ d) hd

variable [ArcTheory]

theorem Note.germ (hf : s.Note n v f) (ha : a ∈ S.F.dom) (hx : x ∈ S.thru m) (θ) :
    HolAt (stamp (S.σ a).ν (f a) θ) x := by
  have h := s.stamped_field hf.field ha hx θ
  refine ((((s.rho_hol ha hx).inv hx.1.1.ne').pow n).mul h).congr ?_
  filter_upwards [s.thru_germ ha hx] with y hy
  simp only [stamp, pitch, smul_eq_mul, inv_pow]
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ hy.1.1.ne')]

/-! ### Radial derivative

Differentiate the identity for radius-squared (the radius germ
is already known to be holomorphic).
-/

omit [Loom] [HearTheory] [ArcTheory] in
private theorem dif_dot {n : ℕ} {y : KV 4} {p : KV 4 → KV n}
    (hp : ∀ i, HasDifZ (fun z => p z i) x y (p y i)) :
    HasDifZ (fun z => p z ⬝ᵥ p z) x y (p y ⬝ᵥ p x + p x ⬝ᵥ p y) := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDifZ.sum (f := fun z i => p z i * p z i) (fun i _ => (hp i).mul (hp i))

omit [Loom] [HearTheory] in
private theorem dif_rho (hh : HolAt rhoDisk x) (hne : rhoDisk x ≠ 0) (y : KV 4) :
    difZ rhoDisk x y = 4 * (space y ⬝ᵥ (rhoDisk x)⁻¹ • space x) := by
  have e : (fun z => rhoDisk z * rhoDisk z) =
      fun z => 4 * (space z ⬝ᵥ space z) := by
    funext z
    rw [rhoDisk, ← krad_sq]
    ring
  have h := hh.hasDifZ y
  have l := h.mul h
  rw [e] at l
  have r := dif_dot (p := space) (x := x) (y := y) fun i => HasDifZ.id.apply i.succ
  have d := ((HasDifZ.const 4).mul r).difZ
  rw [l.difZ, dotProduct_comm (space x) (space y)] at d
  rw [dotProduct_smul, smul_eq_mul]
  field_simp
  linarith only [d]

theorem rho_step (s : Setting S m j) (i : Fin 4) :
    s.Note 0 0 (fun _ _ x => kDderiv i rhoDisk x) := by
  let y : KV 4 := Pi.single i 1
  have d : s.Note 0 0 (fun _ _ x => space y ⬝ᵥ (rhoDisk x)⁻¹ • space x) := by
    apply Note.sum
    intro l _
    have p : Price 0 (space y l) := by
      change Price 0 (y l.succ)
      unfold y
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
    exact (Note.const p).mul_left (Note.zero_iff.mpr
      ((FieldOK.dir s.valid s.mass).coord s.valid s.mass ⟨l, ⟨⟩⟩))
  refine ((Note.const (Price.ofNat 4)).mul_left d).congr ?_
  intro a ha θ x hx
  exact (dif_rho (s.rho_hol ha hx) hx.1.1.ne' y).symm

/-! ### Passing one derivative -/

private theorem Note.commute (hf : s.Note n v f) (ha : a ∈ S.F.dom)
    (hx : x ∈ S.thru m) (θ) (i : Fin 4) :
    rhoDisk x * D (S.σ a).ν i (pitch n f a) θ x -
      n * kDderiv i rhoDisk x * pitch n f a θ x =
    rhoDisk x ^ (n + 1) * D (S.σ a).ν i (f a) θ x := by
  simp only [D, stamped, unstamp, kDderiv]
  let y := (Pi.single i 1 : KV 4)
  let u := θ - x 0 • (S.σ a).ν
  have e : stamp (S.σ a).ν (pitch n f a) u =
      fun z => rhoDisk z ^ n * stamp (S.σ a).ν (f a) u z := rfl
  have h := (((s.rho_hol ha hx).hasDifZ y).pow n).mul ((hf.germ ha hx u).hasDifZ y)
  rw [e, h.difZ, pitch]
  have p : stamp (S.σ a).ν (f a) u x = f a θ x := by
    rw [stamp, show u + x 0 • (S.σ a).ν = θ from sub_add_cancel ..]
  rw [p, smul_eq_mul]
  cases n with
  | zero => ring
  | succ n => rw [Nat.add_sub_cancel]; ring

theorem Note.step (hf : s.Note n v f) (hq : s.Rate q) (i : Fin 4) :
    s.Note (n + 1) (v - q) (fun a => D (S.σ a).ν i (f a)) := by
  have low := ((Note.const (Price.natCast n)).mul_left (s.rho_step i)).mul_left
    (Note.zero_iff.mpr hf.field)
  have low' := (Note.zero_iff.mp low).mono (sub_le_self v hq.pos.le)
  have d := hf.field.rhoD s.valid s.mass hq.lower hq.deep i
  refine (d.sub low' s.valid s.mass).congr s.valid s.mass ?_
  intro a ha θ x hx
  exact hf.commute ha hx θ i

end Chorus.Setting
end

/-!
## Stamped jets in radial weights

At each point we use the stamp that gives the input
value there. Then each entry of a first or second derivative array
is a scalar Note, as is each entry in the weighted jets of WAction.
The divergence of a source tensor (divB) is treated here too.
-/

section
namespace Chorus.Setting

open ZoomCalc Wave Wave.Lab Echo Hear Scope Ext
open scoped Matrix

variable [Request] [Design] [Block] [Loom] {X : Type}

local notation "Idx" => Fin 4

/-- Stamped at this point. -/
def localStamp (S : Scope X) {A : Type} (f : X → TField A)
    (a : X) (θ : Phase) (x : KV 4) : KV 4 → A :=
  let ν := (S.σ a).ν
  stamp ν (f a) (θ - x 0 • ν)

variable {S : Scope X}

theorem localStamp_self {A : Type} (f : X → TField A) (a θ x) :
    localStamp S f a θ x x = f a θ x := by
  simp only [localStamp, stamp, sub_add_cancel]

/-- For iteration we can stamp before or after a derivative. -/
theorem localStamp_step (i : Idx) (f : X → TField K) (a θ x) :
    localStamp S (fun a => D (S.σ a).ν i (f a)) a θ x =
      Cal.D i (localStamp S f a θ x) := by
  funext y
  simp only [localStamp, stamp, D, stamped, unstamp, add_sub_cancel_right]
  rfl

variable {R : Type} [Reps X R]
variable {m : K} {j : ℝ} {s : Setting S m j} {q : ℝ}
variable {n : ℕ} {v w : ℝ} {f g : X → LabTen}
variable [ArcTheory] [HearTheory]

theorem Note.step_two {f : X → TField K} (hf : s.Note n v f) (hq : s.Rate q)
    (i j : Idx) :
    s.Note (n + 2) (v - q - q)
      (fun a θ x => Cal.D i (Cal.D j (localStamp S f a θ x)) x) := by
  have h : s.Note (n + 2) (v - q - q) (fun a θ x =>
      Cal.D i (localStamp S (fun b => D (S.σ b).ν j (f b)) a θ x) x) :=
    (hf.step hq j).step hq i
  simp only [localStamp_step] at h
  exact h

theorem Chord.dm (hf : s.Chord n v f) (hq : s.Rate q) (i : Idx) :
    s.Chord (n + 1) (v - q) (fun a θ x => EE.Spot.dm (localStamp S f a θ x) x i) :=
  fun k l => (hf.entry k l).step hq i

theorem Chord.ddm (hf : s.Chord n v f) (hq : s.Rate q) (i j : Idx) :
    s.Chord (n + 2) (v - q - q) (fun a θ x => EE.Spot.ddm (localStamp S f a θ x) x i j) :=
  fun k l => (hf.entry k l).step_two hq i j

theorem Rate.dz (hq : s.Rate q) (i : Idx) :
    s.Note 1 (0 - q) (fun _ _ x => WAction.dz K kZ x i) :=
  s.z_note.step hq i

theorem Rate.ddz (hq : s.Rate q) (i j : Idx) :
    s.Note 2 (0 - q - q) (fun _ _ x => WAction.ddz K kZ x i j) :=
  s.z_note.step_two hq i j

omit [ArcTheory] [HearTheory] in
theorem Chord.stamped (hf : s.Chord n v f) :
    s.Chord n v (fun a θ x => localStamp S f a θ x x) := by
  simpa only [localStamp_self]

/-! ### Collecting terms with one more differentiated factor -/

section
omit [ArcTheory]

theorem Note.mul_one_left {u g : X → TField K} (h : s.Note 1 (0 - q) u)
    (hg : s.Note n v g) :
    s.Note (n + 1) (v - q) (fun a θ x => u a θ x * g a θ x) := by
  rw [Nat.add_comm, show v - q = (0 - q) + v from by ring]
  exact h.mul hg

theorem Note.mul_two_left {u g : X → TField K} (h : s.Note 2 (0 - q - q) u)
    (hg : s.Note n v g) :
    s.Note (n + 2) (v - q - q) (fun a θ x => u a θ x * g a θ x) := by
  rw [Nat.add_comm, show v - q - q = (0 - q - q) + v from by ring]
  exact h.mul hg

end

/-! ### Weighted action jet -/

structure Staff (s : Setting S m j) (q : ℝ) (n : ℕ) (v : ℝ)
    (F : X → TField (WAction.Raw.MJ Idx K)) : Prop where
  zero : s.Chord n v (fun a θ x => (F a θ x).1)
  one (i) : s.Chord (n + 1) (v - q) (fun a θ x => (F a θ x).2.1 i)
  two (i j) : s.Chord (n + 2) (v - q - q) (fun a θ x => (F a θ x).2.2 i j)

theorem Chord.staff (hf : s.Chord n v f) (hq : s.Rate q) :
    Staff s q n v (fun a θ x => WAction.wjet kZ (localStamp S f a θ x) x) where
  zero := hf.stamped
  one i k l :=
    (s.z_note.mul_left (hf.dm hq i k l)).sub
      (((Note.const (Price.ofNat 2)).mul_left (hq.dz i)).mul_one_left (hf.stamped k l))
  two i j k l := by
    have mix := (((hq.ddz i j).mul_two_left (hf.stamped k l)).add
      ((hq.dz j).mul_one_left (hf.dm hq i k l))).add ((hq.dz i).mul_one_left (hf.dm hq j k l))
    have tail : s.Note 2 (0 - q - q)
        (fun _ _ x => 6 * WAction.dz K kZ x i * WAction.dz K kZ x j) :=
      ((Note.const (Price.ofNat 6)).mul_left (hq.dz i)).mul_one_left (hq.dz j)
    exact (((s.z_note.pow 2).mul_left (hf.ddm hq i j k l)).sub
      (((Note.const (Price.ofNat 2)).mul_left s.z_note).mul_left mix)).add
      (tail.mul_two_left (hf.stamped k l))

variable [SecNorm] [SolverOps] [SolverTheory]

omit [ArcTheory] in
theorem song_stamp_weights (s : Setting S m j) (hg : S.Song m j w g) :
    s.Chord 0 0 (fun a θ x => (localStamp S g a θ x x)⁻¹) ∧
    s.Note 0 0 (fun a θ x => EE.Spot.vol (localStamp S g a θ x) x) := by
  simp only [EE.Spot.vol, localStamp_self]
  exact s.song_weights hg

/-! ### Divergence of a source -/

theorem Rate.christ (hq : s.Rate q) (hg : S.Song m j w g) (i j k : Idx) :
    s.Note 1 (0 - q) (fun a θ x => EE.Spot.christ (localStamp S g a θ x) x i j k) := by
  have u := (s.song_stamp_weights hg).1
  have d := (s.song_chord hg).dm hq
  have p : Price 0 (EE.half : K) := by
    apply Price.one.of_le <;> norm_num [EE.half]
  unfold EE.Spot.christ EE.christ
  exact (Note.const p).mul_left (Note.sum fun l _ =>
    (u i l).mul_left (((d j k l).add (d k j l)).sub (d l j k)))

theorem Rate.divDen (hq : s.Rate q) (hg : S.Song m j w g)
    (hf : s.Chord n v f) (i : Idx) :
    s.Note (n + 1) (v - q)
      (fun a θ x => EE.Spot.divDen (localStamp S g a θ x) (localStamp S f a θ x) x i) := by
  unfold EE.Spot.divDen EE.divDen
  exact (Note.sum fun l _ => hf.dm hq l l i).add
    (Note.sum fun k _ => Note.sum fun l _ =>
      (hq.christ hg i k l).mul_one_left (hf.stamped k l))

theorem Rate.divB_note (hq : s.Rate q) (hg : S.Song m j w g)
    (hf : s.Chord n v f) (i : Idx) :
    s.Note (n + 1) (v - q) (fun a θ x => S.divB g f a θ x i) := by
  have p : s.Note n v
      (fun a θ x => EE.pair (localStamp S g a θ x x) (localStamp S f a θ x x)) := by
    unfold EE.pair
    exact Note.sum fun k _ => Note.sum fun l _ =>
      ((s.song_chord hg).stamped k l).mul_left (hf.stamped k l)
  have z : s.Note 1 (0 - q)
      (fun a θ x => ((localStamp S g a θ x x)⁻¹ *ᵥ WAction.dz K kZ x) i) := by
    unfold Matrix.mulVec dotProduct
    exact Note.sum fun l _ => ((s.song_stamp_weights hg).1 i l).mul_left (hq.dz l)
  exact (s.z_note.mul_left (hq.divDen hg hf i)).add ((p.mul z).mono (by linarith only))

theorem divB (s : Setting S m j) (hf : S.Lyric m j n v f) (hg : S.Song m j w g)
    (hq : 0 ≤ q) (hd : m ≠ 0 → S.w ≤ q) :
    S.FieldOK m j (v - S.bend - q) (pitch (n + 1) (S.divB g f)) := by
  apply FieldOK.of_coord s.valid s.mass
  rintro ⟨i, ⟨⟩⟩
  have d := (s.rate hq hd).divB_note hg (Chord.field_iff.mpr hf.field) i
  exact d.field.mono (by unfold bend; linarith only [s.kpos])

end Chorus.Setting
end

/-!
## Playing the weighted Einstein polynomials

Stack the inputs into the graded algebra of Notes,
with grade n given by singularity order n *and* price −nq. Taking
the jet in a variation slot at some other price v is then possible by
factoring out the price difference.
-/

section
namespace Chorus.Setting

open ZoomCalc Wave Wave.Lab Echo Hear Scope Ext WAction

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j : ℝ} {s : Setting S m j}
variable {n : ℕ} {v q : ℝ}
variable [HearTheory]

local notation "Idx" => Fin 4
local notation "Points" => X × Phase × KV 4

def Rate.staffRel (hq : s.Rate q) : EE.Rel (Points → K) (Points → K) where
  r p f _ := s.Note p (-q * p) (fun a θ x => f (a, θ, x))
  mono hf le := (hf.raise le).mono
    (mul_le_mul_of_nonpos_left (by exact_mod_cast le) (neg_nonpos.mpr hq.pos.le))
  add hf hg := hf.add hg
  mul hf hg := (hf.mul hg).mono (by rw [Nat.cast_add, mul_add])
  neg hf := hf.neg
  zero := Note.zero
  one := Note.one.mono (by simp)
  half := by
    rw [Nat.cast_zero, mul_zero]
    exact Note.const (c := EE.half) (by apply Price.one.of_le <;> norm_num [EE.half])

/-! ### Stacking -/

def tutti {A : Type} (F : X → TField A) : Points → A :=
  fun p => F p.1 p.2.1 p.2.2

variable {H : X → TField (Raw.MJ Idx K)}
variable {F : X → TField (Raw.State Idx K)}

private theorem Staff.stack_jet (hh : Staff s q n (-q * n) H) (hq : s.Rate q) :
    hq.staffRel.jet 1 n (Raw.stackJet (tutti H)) (Raw.stackJet (tutti H)) where
  val i j := hh.zero i j
  first k i j := (hh.one k i j).mono (by push_cast; linarith only)
  second k l i j := (hh.two k l i j).mono (by push_cast; linarith only)

/-- Full graded input including volume and inverse. -/
structure Orchestra (s : Setting S m j) (q : ℝ) (F : X → TField (Raw.State Idx K)) : Prop where
  staff : Staff s q 0 0 (fun a θ x => (F a θ x).1)
  inv : s.Chord 0 0 (fun a θ x => (F a θ x).2.1)
  vol : s.Note 0 0 (fun a θ x => (F a θ x).2.2)

private theorem Orchestra.stack_state (hf : Orchestra s q F) (hq : s.Rate q) :
    hq.staffRel.state 1 0 (Raw.stackState (tutti F)) (Raw.stackState (tutti F)) where
  jet := Staff.stack_jet (H := fun a θ x => (F a θ x).1)
    (by simpa only [Nat.cast_zero, mul_zero] using hf.staff) hq
  inv i j := (hf.inv i j).mono (by simp)
  vol := hf.vol.mono (by simp)

private theorem chord_of_stack {G : Points → Matrix Idx Idx K} (hq : s.Rate q)
    (h : hq.staffRel.mat n (Raw.stackM G) (Raw.stackM G)) (le : v ≤ -q * n) :
    s.Chord n v (fun a θ x => G (a, θ, x)) :=
  fun i j => Note.mono (h i j) le

theorem Orchestra.play (hf : Orchestra s q F) (hq : s.Rate q) (o) :
    s.Chord 2 (-q - q) (fun a θ x => Raw.T o (F a θ x)) := by
  apply chord_of_stack (G := fun p => Raw.T o (tutti F p)) hq
  · rw [Raw.stack_T]
    exact hq.staffRel.T o (hf.stack_state hq)
  · push_cast; linarith only

private theorem Orchestra.solo (hf : Orchestra s q F) (hq : s.Rate q) (o)
    (hh : Staff s q n (-q * n) H) :
    s.Chord (n + 2) (-q * n - q - q) (fun a θ x => Raw.dT o (F a θ x) (H a θ x)) := by
  apply chord_of_stack (G := fun p => Raw.dT o (tutti F p) (tutti H p)) hq
  · rw [Raw.stack_dT, Nat.add_comm]
    exact hq.staffRel.dT o (hf.stack_state hq) (hh.stack_jet hq)
  · push_cast; linarith only

private theorem Chord.scale {p w : ℝ} {c : K} {G : X → TField (Matrix Idx Idx K)}
    (h : s.Chord n v G) (hc : Price p c) (le : w ≤ p + v) :
    s.Chord n w (fun a θ x => c • G a θ x) := by
  intro i j
  rw [← zero_add n]
  exact ((Note.const hc).mul (h i j)).mono le

private theorem Staff.scale {p w : ℝ} {c : K}
    (hh : Staff s q n v H) (hc : Price p c) (le : w ≤ p + v) :
    Staff s q n w (fun a θ x => c • H a θ x) where
  zero := hh.zero.scale hc le
  one i := (hh.one i).scale hc (by linarith only [le])
  two i j := (hh.two i j).scale hc (by linarith only [le])

theorem Orchestra.solo_at (hf : Orchestra s q F) (hq : s.Rate q) (o)
    (hh : Staff s q n v H) :
    s.Chord (n + 2) (v - q - q) (fun a θ x => Raw.dT o (F a θ x) (H a θ x)) := by
  let p := -q * n - v
  have e : (fun a θ x => Raw.dT o (F a θ x) (H a θ x)) =
      (fun a θ x => (mon p)⁻¹ • Raw.dT o (F a θ x) (mon p • H a θ x)) := by
    funext a θ x
    rw [(Raw.dT_linear _ _).map_smul, inv_smul_smul₀ (mon_pos _).ne']
  rw [e]
  exact (hf.solo hq o (hh.scale (Price.mon p) (by unfold p; linarith only))).scale
    (ExactPrice.mon p).inv.price (by unfold p; linarith only)

/-! ### Stripping powers of the defining function on the centered part -/

omit [HearTheory] in
theorem spot_z (s : Setting S m j) {a : X} {x : KV 4} (ha : a ∈ S.F.dom)
    (hx : x ∈ (S.range a).spot m j) : kZ x ≠ 0 := by
  have h := (HearWork.spot_high (s.valid.range a ha) hx.2).abs_lt ExactPrice.one.low
  rw [rhoDisk, abs_one] at h
  have e : |krad (space x)| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)] at h
    linarith only [h]
  rw [← sq_lt_one_iff_abs_lt_one, krad_sq] at e
  apply ne_of_gt
  rw [kZ, KSph.factor, sub_pos, lt_div_iff₀ (KSph.one_add_dot_pos _)]
  linarith only [e]

omit [Loom] [HearTheory] in
private theorem strip_away (F : KV 4 → KMat 4 4) {x} (hx : kZ x ≠ 0) :
    FG.stripM 4 F x = (kZ x)⁻¹ ^ 4 • F x := by
  ext i j
  have h : Collar.z x ≠ 0 := hx
  rw [FG.stripM, Matrix.of_apply, FG.strip, ite_eq_right h, ← inv_pow]
  rfl

private theorem inv_z_pow (s : Setting S m j) (n : ℕ) :
    S.Mantle m j 0 (fun _ _ x => (kZ x)⁻¹ ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Mantle.const s.valid s.mass Price.one
  | succ n ih =>
    simp only [pow_succ]
    have h := ih.smul (Mantle.inv_z s.valid s.mass) s.valid s.mass
    rw [add_zero] at h
    exact h

private theorem Chord.mantle_strip {f h : X → LabTen}
    (hf : s.Chord n v f)
    (e : ∀ a θ x, kZ x ≠ 0 → h a θ x = (kZ x)⁻¹ ^ 4 • f a θ x) :
    S.Mantle m j v (pitch n h) := by
  have d := (s.inv_z_pow 4).smul (Chord.field_iff.mp hf).mantle s.valid s.mass
  rw [zero_add] at d
  refine d.congr s.valid s.mass ?_
  intro a ha θ x hx
  rw [pitch, pitch, e a θ x (s.spot_z ha hx), smul_comm]

/-! ### The Einstein equations -/

variable {g h : X → LabTen} {w : ℝ}

private def input (S : Scope X) (g : X → LabTen) (a : X) (θ : Phase) (x : KV 4) :
    Raw.State Idx K :=
  let G := localStamp S g a θ x
  WAction.data kZ (EE.Spot.vol G) G x

variable [ArcTheory] [SecNorm] [SolverOps] [SolverTheory]

private theorem Rate.orchestra (hq : s.Rate q) (hg : S.Song m j w g) :
    Orchestra s q (input S g) :=
  ⟨(s.song_chord hg).staff hq, (s.song_stamp_weights hg).1, (s.song_stamp_weights hg).2⟩

theorem Rate.einstein (hq : s.Rate q) (hg : S.Song m j w g) :
    s.Chord 2 (-q - q) (fun a => Lab.S (S.σ a).ν (g a)) :=
  (hq.orchestra hg).play hq .den

theorem Rate.jacobi (hq : s.Rate q) (hg : S.Song m j w g) (hh : S.Lyric m j n v h) :
    s.Chord (n + 2) (v - q - q) (fun a => Lab.dS (S.σ a).ν (g a) (h a)) :=
  (hq.orchestra hg).solo_at hq .den ((Chord.field_iff.mpr hh.field).staff hq)

theorem Rate.res_mantle (hq : s.Rate q) (hg : S.Song m j w g) :
    S.Mantle m j (-q - q) (pitch 2 (S.res g)) :=
  (hq.einstein hg).mantle_strip fun a θ x hx => by
    let G := localStamp S g a θ x
    exact strip_away (WAction.S kZ (EE.Spot.vol G) G) hx

theorem Rate.linRes_mantle (hq : s.Rate q) (hg : S.Song m j w g) (hh : S.Lyric m j n v h) :
    S.Mantle m j (v - q - q) (pitch (n + 2) (S.linRes g h)) :=
  (hq.jacobi hg hh).mantle_strip fun a θ x hx => by
    let G := localStamp S g a θ x
    exact strip_away (WAction.dS kZ (EE.Spot.vol G) G (localStamp S h a θ x)) hx

end Chorus.Setting
end

/-!
## Painting singular fields onto the regular cylinder

Work always with an eighth power of the crop,
so we can pass from pitched fields to regular hot bulk fields
in one step. This avoids various joint and arc checks.
-/

section
namespace Chorus

open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom] {X R : Type}
variable {S : Scope X} {j : ℝ}

/-- Mask for this family. -/
def dye (S : Scope X) (j : ℝ) (a : X) : KV 4 → K :=
  mask (S.F.strip a) j

variable {a : X} {x : KV 4}

theorem dye_support (h : dye S j a x ≠ 0) : 1 / 2 ≤ xRat (S.F.strip a) j x := by
  by_contra! hx
  apply h
  rw [dye, mask]
  exact K.smoothTransition.zero_of_nonpos (by linarith only [hx])

theorem dye_symmetric (S : Scope X) (j) (a) (t) (y : KV 3) :
    dye S j a (ktx t (-y)) = dye S j a (ktx t y) := by
  have e (z : KV 3) : space (ktx t z) = z := ksp_ktx t z
  simp only [dye, mask, xRat, rhoDisk, ktx_zero, e, krad_neg]

theorem dye_price (S : Scope X) (j) (a) (x) (n : ℕ) :
    Price 0 (dye S j a x ^ n) := by
  have p : Price 0 (dye S j a x) :=
    Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
  simpa only [mul_zero] using p.pow n

namespace Setting

variable [Reps X R] {m : K} {v : ℝ}
variable {n : ℕ} {f : X → LabTen}
variable [HearTheory] (s : Setting S m j)
include s

/-! ### Support and price -/

section
omit [HearTheory]

theorem painted_region (ha : a ∈ S.F.dom) (hx : x ∈ kTube)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x) :
    x ∈ fieldSet m := by
  have lit : ¬ High 0 (xRat (S.F.strip a) j x) := by
    intro h
    have p := (Price.ofNat 2).mul_high h
    rw [zero_add] at p
    have k := p.abs_lt ExactPrice.one.low
    rw [abs_one] at k
    linarith only [hX, (le_abs_self _).trans_lt k]
  obtain ⟨-, p, e⟩ := HearWork.lit (s.valid.range a ha) s.mass lit
  exact ⟨p, e.le, hx⟩

theorem paint_price (hf : S.Margin m j (1 / 2) v f)
    (a) (ha : a ∈ S.F.dom) : PriceT v (S.paint j f a) := by
  intro θ x hx
  change Price v (dye S j a x ^ 8 • _)
  by_cases e : dye S j a x = 0
  · rw [e, zero_pow (by decide), zero_smul]
    exact Price.zero
  · have hX := dye_support e
    have p := hf a ha θ x (s.painted_region ha hx hX) hX
    simpa only [zero_add] using (dye_price S j a x 8).smul p

end

/-! ### Spending crops -/

theorem dye_field : S.FieldOK m j 0 (fun a _ => dye S j a) := by
  have h := (FieldOK.const s.valid s.mass (Price.one (A := K))).cropped s.valid s.mass
  unfold Hear.crop at h
  simp only [smul_eq_mul, mul_one] at h
  exact h

theorem dye_pow (n : ℕ) : S.FieldOK m j 0 (fun a _ x => dye S j a x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact FieldOK.const s.valid s.mass Price.one
  | succ n ih =>
    simp only [pow_succ]
    have h := ih.smul s.dye_field s.valid s.mass
    rw [add_zero] at h
    exact h

private theorem dye_over_radius (n : ℕ) :
    S.FieldOK m j (-(n : ℝ) * (j + S.F.k))
      (fun a _ x => (dye S j a x * (rhoDisk x)⁻¹) ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
    exact FieldOK.const s.valid s.mass Price.one
  | succ n ih =>
    simp only [pow_succ]
    have h := FieldOK.bulk s.valid s.mass (Bulk.cropped_invr s.valid)
    exact (ih.smul h s.valid s.mass).mono (by push_cast; linarith only)

theorem spend (hf : S.FieldOK m j v (pitch n f)) {l : ℕ} (le : n ≤ l) :
    S.FieldOK m j (v - n * (j + S.F.k)) (fun a θ x => dye S j a x ^ l • f a θ x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have h := ((s.dye_pow k).smul (s.dye_over_radius n) s.valid s.mass).smul hf s.valid s.mass
  refine (h.mono (v' := v - n * (j + S.F.k)) (by linarith only)).congr s.valid s.mass ?_
  intro a ha θ x hx
  rw [pitch, smul_eq_mul, ← mul_smul, mul_pow, inv_pow, mul_assoc, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hx.1.1.ne'), mul_one, pow_add, mul_comm]

omit s [HearTheory] [Reps X R] in
/-- Smaller than toll, for the painting step only. -/
abbrev whisper (S : Scope X) : ℝ := 100 * S.F.k

omit [HearTheory] in
theorem whisper_le : whisper S ≤ S.bend := by
  unfold whisper bend
  linarith only [s.kpos]

omit [HearTheory] in
theorem pitches_le (le : n ≤ 7) : (n : ℝ) * (j + S.F.k) ≤ whisper S := by
  have p := mul_le_mul_of_nonneg_left (add_le_add_left s.heat_le S.F.k)
    (Nat.cast_nonneg (α := ℝ) n)
  have q := mul_le_mul_of_nonneg_right
    (show (n : ℝ) ≤ 7 by exact_mod_cast le) s.kpos.le
  unfold whisper
  linarith only [p, q, s.kpos]

theorem paint_bulk (hf : S.FieldOK m j v (pitch n f)) (le : n ≤ 7) :
    S.Bulk j (v - whisper S) (S.paint j f) := by
  have h := ((s.spend hf le).mono (sub_le_sub_left (s.pitches_le le) v)).crop
  unfold Hear.crop at h
  unfold paint
  simp only [show (8 : ℕ) = 7 + 1 by rfl, pow_succ' _ 7, mul_smul]
  exact h

theorem paint_source (hf : S.Lyric m j n v f) (le : n ≤ 7) :
    (S.hot j).Source (v - whisper S) (S.paint j f) := by
  have h := s.paint_bulk hf.field le
  refine ⟨fun a ha => ⟨?_, h.deck a ha, ?_⟩, h.bulk⟩
  · intro θ x hx
    change (dye S j a x ^ 8 • f a θ x).IsSymm
    by_cases e : dye S j a x = 0
    · rw [e, zero_pow (by decide), zero_smul]
      exact Matrix.isSymm_zero
    · exact (hf.symm a ha θ x (s.painted_region ha hx (dye_support e))).smul _
  · intro θ t y hx
    change dye S j a _ ^ 8 • f a θ (ktx t (-y)) = _ * (dye S j a _ ^ 8 • f a θ _) * _
    rw [dye_symmetric, mul_smul_comm, smul_mul_assoc]
    by_cases e : dye S j a (ktx t y) = 0
    · rw [e, zero_pow (by decide), zero_smul, zero_smul]
    · rw [hf.invt a ha θ t y (s.painted_region ha hx (dye_support e))]

theorem paint_lyric (hf : S.Lyric m j n v f) (le : n ≤ 4) :
    S.Bulk j (v - S.bend) (S.paint j f) ∧
    (S.hot j).Source (v - S.bend) (S.paint j f) := by
  have n7 : n ≤ 7 := le.trans (by decide)
  have h := s.paint_bulk hf.field n7
  have l := sub_le_sub_left s.whisper_le v
  exact ⟨⟨h.bulk.mono l, h.deck, h.agree⟩, (s.paint_source hf n7).mono l⟩

end Setting
end Chorus
end

/-!
## Cutting off compatible source terms

Estimate the divergence of a painted source by
locality and a transition-region Leibniz rule. The derivative of
the cutoff itself needs no extra positive-mass width loss; it lives
equally well on the outer face by itself.
-/

section
namespace Chorus

open ZoomCalc Wave Wave.Lab Echo Hear Scope Ext

/-! ### Cutting a contravariant density -/

section
variable [Zoom] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [ArcTheory]
variable {x : ι → K} {u : (ι → K) → K} {f : WAction.Tensor ι K K}

private theorem dm_cut (hu : HolAt u x) (hf : ∀ i j, HolAt (fun y => f y i j) x)
    (a i j : ι) :
    EE.Spot.dm (fun y => u y • f y) x a i j =
      Cal.D a u x * f x i j + u x * EE.Spot.dm f x a i j :=
  ((hu.hasDifZ (Pi.single a 1)).mul ((hf i j).hasDifZ _)).difZ

private theorem divDen_cut (hu : HolAt u x) (hf : ∀ i j, HolAt (fun y => f y i j) x)
    (g : WAction.Tensor ι K K) (i) :
    EE.Spot.divDen g (fun y => u y • f y) x i =
      (∑ a, Cal.D a u x * f x a i) + u x * EE.Spot.divDen g f x i := by
  simp only [EE.Spot.divDen, EE.divDen, dm_cut hu hf, Matrix.smul_apply, smul_eq_mul,
    ← mul_left_comm (u x), Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, add_assoc]

theorem divB_cut (hu : HolAt u x) (hf : ∀ i j, HolAt (fun y => f y i j) x)
    (z) (g : WAction.Tensor ι K K) (i) :
    WAction.divB z g (fun y => u y • f y) x i =
      z x * (∑ a, Cal.D a u x * f x a i) + u x * WAction.divB z g f x i := by
  simp only [WAction.divB, Pi.add_apply, Pi.smul_apply, divDen_cut hu hf, EE.pair_smul,
    smul_eq_mul]
  ring

end

namespace Setting

variable [Request] [Design] [Block] [Loom] {X R : Type} [Reps X R]
variable {S : Scope X} {m : K} {j : ℝ} {n : ℕ} {v : ℝ}
variable {f : X → LabTen} {a : X} {x : KV 4}
variable [HearTheory] [ArcTheory] (s : Setting S m j)
include s

omit [ArcTheory] in
theorem dye_hol (ha : a ∈ S.F.dom) (hx : x ∈ S.thru m) (k : ℕ) :
    HolAt (fun y => dye S j a y ^ k) x :=
  s.stamped_field (s.dye_pow k) ha hx 0

theorem divB_dye (g : X → LabTen) (hf : S.Lyric m j n v f)
    (ha : a ∈ S.F.dom) (hx : x ∈ S.thru m) (θ i) :
    S.divB g (S.paint j f) a θ x i =
      kZ x * (∑ p, Cal.D p (fun y => dye S j a y ^ 8) x * f a θ x p i) +
      dye S j a x ^ 8 * S.divB g f a θ x i := by
  have c : s.Chord n v f := Chord.field_iff.mpr hf.field
  have h (k l) : HolAt (fun y => localStamp S f a θ x y k l) x :=
    (c k l).germ ha hx (θ - x 0 • (S.σ a).ν)
  have t := divB_cut (s.dye_hol ha hx 8) h kZ (localStamp S g a θ x) i
  rw [localStamp_self] at t
  exact t

omit [ArcTheory] in
private theorem dye_step (ha : a ∈ S.F.dom) (hx : x ∈ fieldSet m)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x) (i) :
    Price (-whisper S) (Cal.D i (fun y => dye S j a y ^ 8) x) := by
  let s₀ : Setting S 0 j := ⟨s.strike, .inr rfl⟩
  have d := (s₀.dye_pow 8).rhoD s₀.valid s₀.mass le_rfl (fun h => (h rfl).elim) i
  have p : Price (0 - 2 * S.F.k) (rhoDisk x • Cal.D i (fun y => dye S j a y ^ 8) x) :=
    (d.eval s₀.valid s₀.mass a ha).price 0 x (fieldSet_subset_zero hx)
  have h := (s.valid.price_inv_rho ha hX).smul p
  rw [inv_smul_smul₀ hx.1.ne'] at h
  exact h.mono (by unfold whisper; linarith only [s.heat_le, s.kpos])

variable {e : ℝ} {θ : Phase}

omit [ArcTheory] in
theorem divB_outer_price (g : X → LabTen) (le : n ≤ 4) (ha : a ∈ S.F.dom)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x)
    (hd : Price e (pitch (n + 1) (S.divB g f) a θ x)) :
    Price (e - S.bend) (S.divB g f a θ x) := by
  have h := s.valid.price_of_pitch ha hX (show Price e (rhoDisk x ^ (n+1) • _) from hd)
  exact h.mono (sub_le_sub_left ((s.pitches_le (by omega)).trans s.whisper_le) e)

theorem divB_transition (g : X → LabTen) (hf : S.Lyric m j n v f)
    (le : n ≤ 4) (ha : a ∈ S.F.dom) (hx : x ∈ fieldSet m)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x)
    (p : Price e (pitch n f a θ x))
    (hd : Price e (pitch (n + 1) (S.divB g f) a θ x)) :
    Price (e - S.bend) (S.divB g (S.paint j f) a θ x) := by
  have d := s.divB_outer_price g le ha hX hd
  have y : Price (e - n * (j + S.F.k)) (f a θ x) := s.valid.price_of_pitch ha hX p
  have z := ((Note.zero_iff.mp s.z_note).eval s.valid s.mass a ha).price θ x hx
  intro i
  rw [s.divB_dye g hf ha ((S.range a).field_subset _ hx)]
  apply Price.add (z.unit_mul (Price.sum fun l _ => ?_)) ((dye_price ..).unit_mul (d i))
  apply ((s.dye_step ha hx hX l).mul (y l i)).mono
  have b := s.pitches_le (le.trans (by decide))
  unfold whisper at *
  unfold bend
  linarith only [b, s.kpos]

end Setting
end Chorus
end

/-!
## Locality on the outer band

Painted fields have unchanged germs on X ≥ 1,
and zero germs on X ≤ 1/2. We also package germ equalities on
the outer band for using detuned operators.
-/

namespace Chorus

open ZoomCalc Wave Wave.Lab Echo Hear Scope

variable [Request] [Design] [Block] [Loom]

section
variable {R : Range} {j : ℝ} {x y : KV 4}

open HearWork

private theorem near_x (hr : R.Valid j) (hy : High (2 * R.k) (y - x))
    (hx : Price 0 (xRat R.P.s j x)) :
    High 0 (xRat R.P.s j y - xRat R.P.s j x) := by
  have rad : High (2 * R.k) (rhoDisk y - rhoDisk x) := by
    obtain ⟨p, hp, h⟩ := space_high hy
    exact ⟨p, hp, valZ_le_valZ.mp (radius_diff y x) p h⟩
  have strip : High (2 * R.k) (R.P.s.L (y 0) - R.P.s.L (x 0)) := by
    obtain ⟨p, hp, h⟩ := hy.apply 0
    exact ⟨p, hp, valZ_le_valZ.mp (L_lip hr.plan.strip _ _) p h⟩
  have db : High (2 * R.k) (b R.P.s j (y 0) - b R.P.s j (x 0)) := by
    unfold b
    rw [← mul_sub]
    exact ((Price.mon j).mul_high strip).mono (by linarith only [hr.heat.1])
  have u := hx.mul_high db
  rw [zero_add, mul_sub] at u
  unfold xRat at u ⊢
  rw [div_mul_cancel₀ _ (b_pos hr _).ne'] at u
  have v := (rad.sub u).mul_price (inv_b hr (y 0))
  rw [sub_sub_sub_cancel_right, sub_mul, mul_inv_cancel_right₀ (b_pos hr _).ne',
    ← div_eq_mul_inv] at v
  exact v.mono (by linarith only [j_lt hr])

omit [Loom] in
private theorem endpoint_high {t d : K} (h : High 0 d) (ht : 0 ≤ t) (le : t ≤ 2 * d) :
    High 0 t := by
  have p := (Price.ofNat 2).mul_high h
  rw [zero_add] at p
  obtain ⟨v, hv, h⟩ := p
  exact ⟨v, hv, h.of_le ht le⟩

private theorem high_plateau (hr : R.Valid j) (hy : High (2 * R.k) (y - x))
    (hx : 1 ≤ xRat R.P.s j x) :
    mask R.P.s j y = 1 := by
  by_cases p : Price 0 (xRat R.P.s j x)
  · unfold mask
    by_cases le : 1 ≤ 2 * xRat R.P.s j y - 1
    · exact K.smoothTransition.one_of_one_le le
    exact K.smoothTransition.one_of_small
      (endpoint_high (near_x hr hy p).neg (by linarith only [le]) (by linarith only [hx]))
  exact outer_mask hr p hy

private theorem low_plateau (hr : R.Valid j) (hy : High (2 * R.k) (y - x))
    (hx : xRat R.P.s j x ≤ 1 / 2) :
    mask R.P.s j y = 0 := by
  unfold mask
  by_cases le : 2 * xRat R.P.s j y - 1 ≤ 0
  · exact K.smoothTransition.zero_of_nonpos le
  have p := Price.one.of_le (x_nonneg hr x) (hx.trans (by norm_num))
  exact K.smoothTransition.zero_of_small
    (endpoint_high (near_x hr hy p) (by linarith only [le]) (by linarith only [hx]))

end

/-! ### Germs on bands -/

variable {X A : Type}

/-- Outer-band equality, using the sampled germs too. -/
def Dry (S : Scope X) (j : ℝ) (a : X) (f f' : TField A) : Prop :=
  ∀ {x}, 1 ≤ xRat (S.F.strip a) j x →
    ∀ θ, MatchAt (S.σ a).ν θ x (S.σ a).ν θ x f f'

variable {S : Scope X} {j : ℝ} {a : X} {x : KV 4}

theorem match_refl (ν θ x) (f : TField A) : MatchAt ν θ x ν θ x f f :=
  MatchAt.iff.mpr ⟨rfl, Filter.Eventually.of_forall fun _ => rfl⟩

private theorem match_of_high {ν θ : Phase} {f g : TField A} (p : ℝ)
    (h : ∀ y, High p (y - x) → ∀ θ', f θ' y = g θ' y) :
    MatchAt ν θ x ν θ x f g := by
  refine MatchAt.iff.mpr ⟨rfl, ?_⟩
  filter_upwards [disc_mem_nhdsZ (x := (0 : KV 4)) p] with u hu
  apply h
  rw [add_sub_cancel_left, ← sub_zero u]
  exact hu

namespace Dry
variable {f g f' g' : TField A}

theorem eq (h : Dry S j a f f') (hx : 1 ≤ xRat (S.F.strip a) j x) (θ) :
    f θ x = f' θ x := (h hx θ).eq

theorem refl (f : TField A) : Dry S j a f f := fun _ _ => match_refl ..

theorem add [Add A] (hf : Dry S j a f f') (hg : Dry S j a g g') :
    Dry S j a (f + g) (f' + g') :=
  fun hx θ => (hf hx θ).map₂ (hg hx θ) (· + ·)

end Dry

namespace Setting

variable {R : Type} [Reps X R] {m : K}
variable (s : Setting S m j)
include s

theorem dry_paint (ha : a ∈ S.F.dom) [MulAction K A] (f : X → TField A) :
    Dry S j a (S.paint j f a) (f a) := by
  intro x hx θ
  apply match_of_high (2 * S.F.k)
  intro y h _
  have t : mask (S.F.strip a) j y = 1 := high_plateau (s.valid.range a ha) h hx
  rw [paint, t, one_pow, one_smul]

private theorem clean_paint (ha : a ∈ S.F.dom) (hx : xRat (S.F.strip a) j x ≤ 1 / 2)
    (f : X → LabTen) (θ) :
    MatchAt (S.σ a).ν θ x (S.σ a).ν θ x (S.paint j f a) 0 := by
  apply match_of_high (2 * S.F.k)
  intro y h _
  have t : mask (S.F.strip a) j y = 0 := low_plateau (s.valid.range a ha) h hx
  rw [paint, t, zero_pow (by decide), zero_smul]
  rfl

/-! ### Divergence estimate on the whole disk -/

theorem divB_paint [HearTheory] [ArcTheory] [LinearTheory]
    (g) {n v f e} (hf : S.Lyric m j n v f) (le : n ≤ 4) (ha : a ∈ S.F.dom)
    (p : ∀ θ x, x ∈ fieldSet m →
      xRat (S.F.strip a) j x ≤ 2 → Price e (pitch n f a θ x))
    (d : ∀ θ x, x ∈ fieldSet m → Price e (pitch (n + 1) (S.divB g f) a θ x)) :
    PriceT (e - S.bend) (S.divB g (S.paint j f) a) := by
  intro θ x hx
  have r := match_refl (S.σ a).ν θ x (g a)
  rcases le_total (xRat (S.F.strip a) j x) (1/2) with low | hi
  · rw [Scope.divB, (r.divB (s.clean_paint ha low f θ)).eq, (divB_linear _ _ _ hx).zero]
    exact Price.zero
  · have mem := s.painted_region ha hx hi
    rcases le_total (xRat (S.F.strip a) j x) 1 with t | t
    · exact s.divB_transition g hf le ha mem hi (p θ x mem (t.trans (by norm_num))) (d θ x mem)
    · rw [Scope.divB, (r.divB (s.dry_paint ha f t θ)).eq]
      exact s.divB_outer_price g le ha hi (d θ x mem)

end Setting
end Chorus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
