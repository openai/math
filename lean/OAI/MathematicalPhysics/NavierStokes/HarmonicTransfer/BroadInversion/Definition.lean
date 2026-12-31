module

public import OAI.Analysis.AsymptoticField.RadialBesov.HalfOrderNorm
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.RadialBesov.RadialGain

/-!
# Energy predicates for broad inversion

Paper II, §A10.3. On the horizontal slab we measure uniformly on boxes
of full length `T` (allowing arbitrary sub-power factors). On bands we
add a radial half derivative. We also record a priori symbolic
regularity at *unit* scale horizontally; interpolation then makes
horizontal differentiation cost-free in energy estimates.
-/

open OAI.Analysis AsymptoticField.NearlyInternalMeasure
open AsymptoticField.RadialBesov
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion

open AsymptoticField Set
open scoped FastPack

variable [Scale]

abbrev BasePt := 𝓡 × 𝓡
abbrev BandPt := BasePt × 𝓡

def baseCap : Set BasePt := {v | ‖v‖ ≤ 1}
def bandCap : Set BandPt := baseCap ×ˢ {0}

structure Box (R : CRect) : Prop where
  size : R.Size ‖emissionTimescale‖
  sub : R.set ⊆ slab.dom

structure RangeI (I : CIvl) : Prop where
  unit : I.Unit
  sub : I.set ⊆ yBand.dom
  zero : 0 ∈ I.set

/-- Qualitative regularity on the slab (sheet version). -/
structure Sheet (f : BasePt → 𝓒) : Prop where
  reg : RegularOn f slab.dom
  jet : ∃ M, ∀ x ∈ slab.dom, JetBound baseCap f x M

/-- Qualitative regularity; no y rate required. -/
structure FieldOn (f : BandPt → 𝓒) : Prop where
  reg : RegularOn f ySlab.dom
  jet : ∃ M, ∀ x ∈ ySlab.dom, JetBound bandCap f x M

structure Energy (f : BasePt → 𝓒) (M : ℝ) : Prop extends Sheet f where
  bound : ∀ {R}, Box R → R.vol.l2 f ≤ M

/-- Measure also in the radial variable, at half-order. -/
inductive HalfOrder | plus | minus

abbrev HalfOrder.on (q : HalfOrder) (R : CRect) (I : CIvl) :
    (BandPt → 𝓒) → ℝ → Prop :=
  match q with
  | .plus => BPlus R.vol I
  | .minus => BMinus R.vol I

structure BandEnergy (q : HalfOrder) (f : BandPt → 𝓒) (M : ℝ) : Prop extends FieldOn f where
  bound : ∀ {R}, Box R → ∀ {I}, RangeI I → q.on R I f M

abbrev Plus := BandEnergy .plus
abbrev Minus := BandEnergy .minus

/-- A multiplier norm for either sign. -/
structure Factor (f : BandPt → 𝓒) (M : ℝ) : Prop extends FieldOn f where
  value : ∀ x ∈ ySlab.dom, ‖f x‖ ≤ M
  dy : ∀ x ∈ ySlab.dom, ‖dirDerivWithin univ (0, 1) f x‖ ≤ M

/-! ## Domains and qualitative regularity -/

/-- Enclose a pair of points in a full-length interval.
Used for boxes and radial test intervals. -/
lemma enHull {s : Set 𝓡} (hs : s.OrdConnected) (hz : 0 ∈ s)
    {a x y : 𝓡} (ha : a ∈ s) (hp : 0 ≤ a)
    (hn : ∀ {t}, t ∈ s → ‖t‖ ≤ ‖a‖) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ I : CIvl, I.set ⊆ s ∧ ‖I.len‖ = ‖a‖ ∧ 0 ∈ I.set ∧ a ∈ I.set ∧ x ∈ I.set ∧ y ∈ I.set := by
  have hlo := min_le_left 0 (min x y)
  have hhi := le_max_left a (max x y)
  have lo : min 0 (min x y) ∈ s := min_rec (fun _ => hz)
    fun _ => min_rec (fun _ => hx) (fun _ => hy)
  have hi : max a (max x y) ∈ s := max_rec (fun _ => ha)
    fun _ => max_rec (fun _ => hx) (fun _ => hy)
  refine ⟨⟨_, _, hlo.trans (hp.trans hhi)⟩, hs.out lo hi, le_antisymm ?_ ?_,
    ⟨hlo, hp.trans hhi⟩, ⟨hlo.trans hp, hhi⟩,
    ⟨min_le_of_right_le (min_le_left ..), le_max_of_le_right (le_max_left ..)⟩,
    ⟨min_le_of_right_le (min_le_right ..), le_max_of_le_right (le_max_right ..)⟩⟩
  · rw [CIvl.len, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hn hi) (by rw [norm_neg]; exact hn lo))
  · exact AsymptoticField.norm_mono hp
      (le_sub_iff_add_le.mpr ((add_le_of_nonpos_right hlo).trans hhi))

theorem exists_box {x} (hx : x ∈ slab.dom) : ∃ R, Box R ∧ x ∈ R.set := by
  have hp : 0 ≤ emissionTimescale := (cpowN_pos _).le
  have ht := Time.abs_le_mem (abs_of_nonneg hp).le
  obtain ⟨I, hs, hn, _, _, hi, _⟩ :=
    enHull Time.ordConnected Time.zero_mem ht hp Time.norm_le hx.1 hx.1
  have hz := le_add_of_nonneg_right (a := x.2) hp
  refine ⟨⟨I, ⟨_, _, hz⟩⟩, ⟨⟨hn, ?_⟩, fun _ h => ⟨hs h.1, trivial⟩⟩, hi, le_rfl, hz⟩
  change ‖x.2 + emissionTimescale - x.2‖ = _
  rw [add_sub_cancel_left]

theorem exists_rangeI {y} (hy : y ∈ yBand.dom) : ∃ I, RangeI I ∧ y ∈ I.set := by
  obtain ⟨I, hs, hn, hz, _, hy', _⟩ :=
    enHull yBand.ordConnected yBand.lo_mem yBand.hi_mem (zero_le_one (α := 𝓡))
      (fun h => (yBand.norm_le h).trans norm_one.ge) hy hy
  exact ⟨I, ⟨hn.trans norm_one, hs, hz⟩, hy'⟩

theorem bandCap_mem {v} : v ∈ bandCap ↔ ‖v.1‖ ≤ 1 ∧ v.2 = 0 := Iff.rfl

theorem t_mem_baseCap : (1, 0) ∈ baseCap := by simp [baseCap, Prod.norm_def]
theorem z_mem_baseCap : (0, 1) ∈ baseCap := by simp [baseCap, Prod.norm_def]

theorem t_mem_bandCap : ((1, 0), 0) ∈ bandCap := ⟨t_mem_baseCap, rfl⟩
theorem z_mem_bandCap : ((0, 1), 0) ∈ bandCap := ⟨z_mem_baseCap, rfl⟩

namespace FieldOn
variable {f g : BandPt → 𝓒}

theorem localReg (hf : FieldOn f) {x} (hx : x ∈ ySlab.dom) : RegularAt f x :=
  hf.reg.regAt (ySlab.isOpen.mem_nhds hx)

theorem congr (hf : FieldOn f) (h : EqOn f g ySlab.dom) : FieldOn g :=
  let ⟨_, j⟩ := hf.jet
  ⟨hf.reg.congr h.symm, _, fun _ hx => (j _ hx).congr
    (h.symm.eventuallyEq_of_mem (ySlab.isOpen.mem_nhds hx))⟩

theorem const (c : 𝓒) : FieldOn (fun _ => c) :=
  ⟨.const _, _, fun _ _ => .const _⟩

theorem zero : FieldOn (fun _ => 0) :=
  const _

theorem neg (hf : FieldOn f) : FieldOn (fun x => -f x) :=
  let ⟨_, jf⟩ := hf.jet
  ⟨hf.reg.neg, _, fun x h => (jf x h).neg⟩

theorem add (hf : FieldOn f) (hg : FieldOn g) : FieldOn (fun x => f x + g x) :=
  let ⟨_, jf⟩ := hf.jet
  let ⟨_, jg⟩ := hg.jet
  ⟨hf.reg.add hg.reg, _, fun x h => (jf x h).add (jg x h)⟩

theorem sub (hf : FieldOn f) (hg : FieldOn g) : FieldOn (fun x => f x - g x) :=
  let ⟨_, jf⟩ := hf.jet
  let ⟨_, jg⟩ := hg.jet
  ⟨hf.reg.sub hg.reg, _, fun x h => (jf x h).sub (jg x h)⟩

theorem mul (hf : FieldOn f) (hg : FieldOn g) : FieldOn (fun x => f x * g x) :=
  let ⟨_, jf⟩ := hf.jet
  let ⟨_, jg⟩ := hg.jet
  ⟨hf.reg.mul hg.reg, _, fun x h => (jf x h).mul (jg x h)⟩

theorem const_mul (hf : FieldOn f) (c : 𝓒) : FieldOn (fun x => c * f x) :=
  (const c).mul hf

end FieldOn

variable {R : CRect} {I : CIvl} {M N : ℝ}
variable {f g : BandPt → 𝓒} {u v : BasePt → 𝓒}

theorem FieldOn.cd (hf : FieldOn f) {w} (hw : w ∈ bandCap) :
    FieldOn (dirDerivWithin univ w f) :=
  let ⟨_, j⟩ := hf.jet
  ⟨hf.reg.cds_univ ySlab.isOpen [w], _, fun _ h => (j _ h).cd hw⟩

theorem FieldOn.cds (hf : FieldOn f) {vs : List BandPt} (hv : ∀ v ∈ vs, v ∈ bandCap) :
    FieldOn (cds univ vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    exact (ih hv.2).cd hv.1

theorem Sheet.band (hu : Sheet u) : FieldOn (fun x => u x.1) := by
  obtain ⟨M, j⟩ := hu.jet
  refine ⟨hu.reg.comp RegularOn.id.fst (fun _ h => h.1), M, fun x h => ?_⟩
  exact (j _ h.1).comp_linear (x := x) (.fst ..) (fun _ h => h.1)

theorem FieldOn.eval (hf : FieldOn f) {y} (hy : y ∈ yBand.dom) :
    Sheet (fun x => f (x, y)) := by
  obtain ⟨M, j⟩ := hf.jet
  refine ⟨hf.reg.comp (RegularOn.id.prod (.const y)) (fun _ h => ⟨h, hy⟩), M, fun x h => ?_⟩
  exact (j (x, y) ⟨h, hy⟩).left (fun _ hv => ⟨hv, rfl⟩)

theorem Box.product (hR : Box R) (hI : RangeI I) :
    R.set ×ˢ I.set ⊆ ySlab.dom := prod_mono hR.sub hI.sub

theorem Sheet.niBox {f} (hf : Sheet f) (hR : Box R) : NearlyInternalOn f R.set :=
  hf.reg.ni.mono hR.sub

theorem FieldOn.niBox {f} (hf : FieldOn f) (hR : Box R) (hI : RangeI I) :
    NearlyInternalOn f (R.set ×ˢ I.set) :=
  hf.reg.ni.mono (hR.product hI)

lemma box_exists : ∃ R, Box R :=
  let ⟨_, hx⟩ := slab.nonempty
  let ⟨_, hr, _⟩ := exists_box hx
  ⟨_, hr⟩

/-! ## Band energies

Two basic tools: sign-common rules (including stability under approximation,
for later horizontal interpolation); and passage from `Plus` to plain L²
on any radial slice, by trace. -/

/-- Rules for a local band energy on a single rectangle. -/
structure Gauges (R : CRect) (I : CIvl) (P : (BandPt → 𝓒) → ℝ → Prop) : Prop where
  zero : P 0 0
  nonneg {f A} : P f A → 0 ≤ A
  congr {f g A} : P f A → EqOn g f (R.set ×ˢ I.set) → P g A
  mono {f A B} : P f A → A ≤ B → P f B
  add {f g A B} : P f A → P g B → P (f + g) (max A B)
  mul {f A} : P f A → ∀ c : 𝓒, P (fun p => c * f p) (‖c‖ * A)
  pull {f A} : P f A → ∀ {φ}, IsCPull R.vol R.vol φ 1 →
    P (fun p => f (φ p.1, p.2)) (1 * A)
  closed {f A} : NearlyInternalOn f (R.set ×ˢ I.set) → 0 ≤ A →
    (∀ B > A, ∀ ε > 0, ∃ g, P g B ∧ ∀ p ∈ R.set ×ˢ I.set, ‖f p - g p‖ ≤ ε) →
    P f A

variable {q : HalfOrder}

lemma HalfOrder.rules (q : HalfOrder) : Gauges R I (q.on R I) := by
  cases q with
  | plus =>
    exact ⟨.zero .., BPlus.nonneg, BPlus.congr, BPlus.mono,
      BPlus.add, BPlus.const_mul, BPlus.pull, BPlus.approx (μ := R.vol)⟩
  | minus =>
    exact ⟨.zero .., BMinus.nonneg, BMinus.congr, BMinus.mono,
      BMinus.add, BMinus.const_mul, BMinus.pull, BMinus.approx (μ := R.vol)⟩

namespace BandEnergy

theorem congr (hf : BandEnergy q f M) (h : EqOn f g ySlab.dom) : BandEnergy q g M :=
  ⟨hf.toFieldOn.congr h,
    fun hr _ hi => q.rules.congr (hf.bound hr hi) (h.symm.mono (hr.product hi))⟩

theorem nonneg (hf : BandEnergy q f M) : 0 ≤ M :=
  let ⟨_, hr⟩ := box_exists
  let ⟨_, hi, _⟩ := exists_rangeI yBand.lo_mem
  q.rules.nonneg (hf.bound hr hi)

theorem mono (hf : BandEnergy q f M) (h : M ≤ N) : BandEnergy q f N :=
  ⟨hf.toFieldOn, fun hr _ hi => q.rules.mono (hf.bound hr hi) h⟩

theorem zero : BandEnergy q (fun _ => 0) 0 :=
  ⟨.zero, fun _ _ _ => q.rules.zero⟩

theorem add (hf : BandEnergy q f M) (hg : BandEnergy q g M) :
    BandEnergy q (fun x => f x + g x) M :=
  ⟨hf.toFieldOn.add hg.toFieldOn, fun hr _ hi =>
    q.rules.mono (q.rules.add (hf.bound hr hi) (hg.bound hr hi)) (max_self _).le⟩

theorem const_mul (hf : BandEnergy q f M) (c : 𝓒) :
    BandEnergy q (fun x => c * f x) (‖c‖ * M) :=
  ⟨hf.toFieldOn.const_mul c, fun hr _ hi => q.rules.mul (hf.bound hr hi) c⟩

theorem neg (hf : BandEnergy q f M) : BandEnergy q (fun x => -f x) M := by
  simpa using hf.const_mul (-1)

theorem sub (hf : BandEnergy q f M) (hg : BandEnergy q g M) :
    BandEnergy q (fun x => f x - g x) M := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

end BandEnergy

-- Typed specializations for convenience with dot notation.
theorem Plus.zero : Plus (fun _ => 0) 0 := BandEnergy.zero

theorem Minus.zero : Minus (fun _ => 0) 0 := BandEnergy.zero

/-! ## Horizontal energy -/

theorem Energy.band (hu : Energy u M) : Plus (fun x => u x.1) M :=
  ⟨hu.toSheet.band, fun hr _ hi =>
    .flat hi.unit (hu.toSheet.niBox hr) (hu.bound hr)⟩

theorem BandEnergy.eval (hf : Plus f M) {y} (hy : y ∈ yBand.dom) :
    Energy (fun x => f (x, y)) M :=
  let ⟨_, hi, hy'⟩ := exists_rangeI hy
  ⟨hf.toFieldOn.eval hy, fun hr => (hf.bound hr hi).trace hi.unit hy'⟩

theorem FieldOn.minus (hf : FieldOn f)
    (h : ∀ y ∈ yBand.dom, Energy (fun x => f (x, y)) M) : Minus f M := by
  refine ⟨hf, fun {R} hr {I} hi =>
    .singular (CRect.compact R) hi.unit (hf.niBox hr hi) 0 fun y hy => ?_⟩
  have hy' := hi.sub hy
  rw [sub_zero]
  exact (mul_le_of_le_one_left (R.vol.l2_nonneg _) (yBand.norm_le hy')).trans
    ((h y hy').bound hr)

theorem BandEnergy.minus (hf : Plus f M) : Minus f M :=
  hf.toFieldOn.minus fun _ => hf.eval

namespace Energy

theorem congr (hf : Energy u M) (h : EqOn u v slab.dom) : Energy v M :=
  (hf.band.congr (g := fun x => v x.1) (fun _ hx => h hx.1)).eval yBand.lo_mem

theorem nonneg (hf : Energy u M) : 0 ≤ M := hf.band.nonneg

theorem mono (hf : Energy u M) (h : M ≤ N) : Energy u N :=
  (hf.band.mono h).eval yBand.lo_mem

theorem zero : Energy (fun _ => 0) 0 := Plus.zero.eval yBand.lo_mem

theorem neg (hf : Energy u M) : Energy (fun x => -u x) M := hf.band.neg.eval yBand.lo_mem

theorem add (hf : Energy u M) (hg : Energy v M) : Energy (fun x => u x + v x) M :=
  (hf.band.add hg.band).eval yBand.lo_mem

theorem sub (hf : Energy u M) (hg : Energy v M) : Energy (fun x => u x - v x) M :=
  (hf.band.sub hg.band).eval yBand.lo_mem

theorem const_mul (hf : Energy u M) (c : 𝓒) :
    Energy (fun x => c * u x) (‖c‖ * M) :=
  (hf.band.const_mul c).eval yBand.lo_mem

end Energy

lemma rect_mass {R : CRect} {d} (h : R.Size d) : √‖R.vol.mass‖ = d := by
  rw [CRect.vol, CMeasure.mass_prod, CIvl.mass_vol, CIvl.mass_vol, norm_mul,
    ← h.1, h.2.trans h.1.symm, Real.sqrt_mul_self (norm_nonneg _)]

lemma sheet_nonneg {f : BasePt → 𝓒} {M} (h : ∀ x ∈ slab.dom, ‖f x‖ ≤ M) : 0 ≤ M :=
  let ⟨_, hx⟩ := slab.nonempty
  (norm_nonneg _).trans (h _ hx)

theorem Sheet.energy (hu : Sheet u) (hm : ∀ x ∈ slab.dom, ‖u x‖ ≤ M) :
    Energy u (‖emissionTimescale‖ * M) := by
  refine ⟨hu, fun {R} hr => ?_⟩
  rw [← rect_mass hr.size, mul_comm]
  exact R.vol.l2_le (hu.niBox hr) (sheet_nonneg hm) fun _ h => hm _ (hr.sub h)

/-! ## Taking a radial primitive based at zero -/

abbrev lifted (vs : List BasePt) : List BandPt := vs.map (fun v => (v, 0))

theorem liftable {ws} (hw : ∀ w ∈ ws, w ∈ bandCap) :
    ∃ vs, ws = lifted vs := by
  refine ⟨ws.map Prod.fst, ?_⟩
  rw [lifted, List.map_map, List.map_congr_left (g := id), List.map_id]
  exact fun v h => Prod.ext rfl (bandCap_mem.mp (hw _ h)).2.symm

abbrev primitive (f : BandPt → 𝓒) (x : BandPt) :=
  intervalIntegral 0 x.2 (fun t => f (x.1, t))

private lemma prim_reg (hf : FieldOn f) : RegularOn (primitive f) ySlab.dom := by
  refine RegularOn.ci ?_ (.const _) RegularOn.id.snd
    (.of_isOpen ySlab.isOpen) ySlab.isOpen.uniqueDiffOn
  exact hf.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) fun _ h =>
    ⟨h.1.1, yBand.ordConnected.uIcc_subset yBand.lo_mem h.1.2 h.2⟩

theorem prim_cds (hf : FieldOn f) (ws) (hw : ∀ w ∈ ws, w ∈ bandCap) :
    EqOn (cds univ ws (primitive f)) (primitive (cds univ ws f)) ySlab.dom := by
  obtain ⟨vs, rfl⟩ := liftable hw
  rintro ⟨x, y⟩ h
  have s := yBand.ordConnected.uIcc_subset yBand.lo_mem h.2
  have r := hf.reg.mono (prod_mono Subset.rfl s)
  exact ((prim_reg hf |>.regAt (ySlab.isOpen.mem_nhds h)).cds_left vs).symm.trans <|
    (r.cds_intervalIntegral_const_open (f := fun x y => f (x, y)) slab.isOpen h.1 vs).trans <|
      intervalIntegral_congr fun t ht => (hf.localReg (x := (x, t)) ⟨h.1, s ht⟩).cds_left vs

private theorem prim_field (hf : FieldOn f) : FieldOn (primitive f) := by
  obtain ⟨m, j⟩ := hf.jet
  refine ⟨prim_reg hf, m, fun x hx =>
    ⟨(prim_reg hf).regAt (ySlab.isOpen.mem_nhds hx), fun vs hv => ?_⟩⟩
  have hs : uIcc 0 x.2 ⊆ yBand.dom := yBand.ordConnected.uIcc_subset yBand.lo_mem hx.2
  rw [prim_cds hf vs hv hx]
  exact (norm_intervalIntegral_le (((hf.cds hv).reg.ni.holdLeft hx.1).mono hs)
    (fun t ht => (j (x.1, t) ⟨hx.1, hs ht⟩).bound vs hv)).trans
      (mul_le_of_le_one_left (j _ hx).nonneg (by rw [sub_zero]; exact yBand.norm_le hx.2))

theorem BandEnergy.primitive (hf : Minus f M) : Plus (BroadInversion.primitive f) M :=
  ⟨prim_field hf.toFieldOn, fun hr _ hi => (hf.bound hr hi).primitive hi.unit hi.zero⟩

/-! ## Multipliers -/

theorem Factor.of_jet {P : Set BandPt}
    (hr : RegularOn f ySlab.dom) (hj : ∀ x ∈ ySlab.dom, JetBound P f x M)
    (hh : bandCap ⊆ P) (hv : (0, 1) ∈ P) : Factor f M :=
  ⟨⟨hr, M, fun x hx => (hj x hx).mono_set hh⟩,
    fun x hx => (hj x hx).norm, fun x hx => ((hj x hx).cd hv).norm⟩

namespace Factor

theorem nonneg (hf : Factor f M) : 0 ≤ M :=
  let ⟨_, hx⟩ := ySlab.nonempty
  (norm_nonneg _).trans (hf.value _ hx)

private theorem mult (hf : Factor f M) (hr : Box R) (hi : RangeI I) :
    BMultiplier R.vol I f (dirDerivWithin univ (0, 1) f) M := by
  have s := hr.product hi
  exact ⟨hf.toFieldOn.niBox hr hi,
    (hf.reg.cds_univ ySlab.isOpen [(0, 1)]).ni.mono s,
    hf.nonneg, fun _ h => hf.value _ (s h), fun _ h => hf.dy _ (s h),
    fun x hx y hy =>
      (hasDerivAt_dirDerivWithin_right
        (hf.toFieldOn.localReg (x := (x, y)) (s ⟨hx, hy⟩)).diff).hasDerivWithinAt⟩

theorem timesPlus (hf : Factor f M) (hg : Plus g N) :
    Plus (fun x => f x * g x) (M * N) :=
  ⟨hf.toFieldOn.mul hg.toFieldOn, fun hr _ hi =>
    (hg.bound hr hi).mul hi.unit (hf.mult hr hi)⟩

theorem timesMinus (hf : Factor f M) (hg : Minus g N) :
    Minus (fun x => f x * g x) (M * N) :=
  ⟨hf.toFieldOn.mul hg.toFieldOn, fun {R} hr _ hi =>
    (hg.bound hr hi).mul (CRect.compact R) hi.unit (hf.mult hr hi)⟩

end Factor

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
