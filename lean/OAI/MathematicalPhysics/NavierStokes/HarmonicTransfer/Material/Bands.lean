module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Garden
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.Integer
import OAI.Combinatorics.Fin.SmallCardinal
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Bands on a thread

A19 (material cores). Tools for painting on the torus in Col. In
particular, bounded windows cover the bands; we get smooth
corridors lying inside closed bands, covering the corresponding
open bands even if slopes vanish at the edges.
Geometry and chart assumptions here do not require straight coordinates.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Material

open Analysis.AsymptoticField Set Metric Filter
open scoped Matrix FastCol Topology

variable [Scale]

variable {d : Thread} {Z : AsymptoticVector3 → AsymptoticVector3} {A : ℝ}

lemma Thread.openRep_slab (d : Thread) : OpenRep d.slab :=
  (OpenRep.Ioo _ _).preimage (f := fun q : AsymptoticVector3 => q 2) (by fun_prop)

lemma Thread.isOpen_slab (d : Thread) : IsOpen d.slab := d.openRep_slab.isOpen

/-- Endpoints across a specified marker level. No extremal
endpoints needed (a closed sublevel need not itself be `KSet`). -/
structure Thread.Bracket (d : Thread) (r a b : 𝓡) : Prop where
  lt : a < b
  slab : Icc a b ⊆ Ioo d.lo d.hi
  left : d.ρ a = r
  right : d.ρ b = r
  covers : {z | d.ρ z < r} ⊆ Ioo a b
  inside : Icc a b ⊆ {z | d.ρ z ≤ r}

lemma Graded.bracket (h : Graded A d) {r} (hr : r ∈ Ico 1 9) :
    ∃ a b, d.Bracket r a b := by
  obtain ⟨l, hl, u, hu, buf⟩ := h.buffer
  obtain ⟨q, qs, hq⟩ := h.puncture
  have hq' := lt_of_lt_of_le hq hr.1
  have lo : r ≤ d.ρ d.lo :=
    not_lt.mp fun h => hl.1.not_ge (buf _ (h.trans hr.2)).1
  have hi : r ≤ d.ρ d.hi :=
    not_lt.mp fun h => hu.2.not_ge (buf _ (h.trans hr.2)).2
  obtain ⟨a, a0, ae, _⟩ := (h.reg.ni.mono (subset_univ _)).hit hq'.le lo
  obtain ⟨b, b0, be, _⟩ := (h.reg.ni.mono (subset_univ _)).hit hq'.le hi
  rw [uIcc_of_ge qs.1.le] at a0
  rw [uIcc_of_le qs.2.le] at b0
  have qa := a0.2.lt_of_ne (by rintro rfl; exact hq'.ne ae)
  have qb := b0.1
  refine ⟨a, b, qa.trans_le qb, ?_, ae, be, ?_, ?_⟩
  · exact fun _ hz => ⟨hl.1.trans_le ((buf _ (ae.trans_lt hr.2)).1.trans hz.1),
      lt_of_le_of_lt (hz.2.trans (buf _ (be.trans_lt hr.2)).2) hu.2⟩
  · intro z hz
    exact ⟨not_le.mp fun e => ae.not_lt ((h.connected r).out hz hq' ⟨e, qa.le⟩),
           not_le.mp fun e => be.not_lt ((h.connected r).out hq' hz ⟨qb, e⟩)⟩
  · intro z hz
    exact not_lt.mp fun c =>
      (lt_irrefl _) ((h.connected (d.ρ z)).out (ae.trans_lt c) (be.trans_lt c) hz)

/-- The vertical coordinate can be read back through the chart. -/
private lemma Wrap.vertical (h : Wrap A d Z) {q r} (hq : q ∈ d.slab)
    (hr : r ∈ d.slab) (e : Z q = Z r) : q 2 = r 2 :=
  sub_eq_zero.mp ((h.embedded _ hq _ hr).mp e).vertical

/-! ## Coarse budgets -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {x : X} {f : X → Y}

/-- Coarse round jet budget. -/
abbrev Soft (A : ℝ) (f : X → Y) (x : X) := JetBound (closedBall 0 A⁻¹) f x A

namespace Soft

lemma raise {B} (h : Soft A f x) (ha : 1 ≤ A) (hb : A ≤ B) : Soft B f x :=
  (h.mono hb).mono_set (closedBall_subset_closedBall (inv_anti₀ (zero_lt_one.trans_le ha) hb))

lemma fine {B} (h : Soft A f x) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    PositiveOrderJetBound (closedBall 0 (A ^ 2 * B)⁻¹) f x (closedBall 0 B⁻¹) := by
  have t := h.map
  rw [um_box_eq] at t
  exact t.narrow_ball (by trop [ha, hb]) (by trop [ha, hb]) (by trop [ha, hb])

variable {W : Type} {W₀ : ℕ → Type} [Model W W₀]
variable [NormedAddCommGroup W] [NormedSpace 𝓡 W]
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace W W₀]

lemma chain {g : Y → W} (hg : Soft A g (f x)) (hf : Soft A f x) (ha : 1 ≤ A) :
    Soft (A ^ 3) (fun x => g (f x)) x := by
  rw [pow_succ]
  exact (hg.comp (hf.fine ha ha)).mono (by trop [ha])

end Soft
end

/-! ## Corridors -/

private def ramp (a b : AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => a i + (b i - a i) * cstep (x i)

private lemma ramp_regular (a b : AsymptoticVector3) : Regular (ramp a b) := by
  unfold Regular ramp
  fun_prop

private lemma sweep {a b y : 𝓡} (hy : y ∈ Icc a b) :
    ∃ t ∈ Icc 0 1, a + (b - a) * cstep t = y := by
  have ni : NearlyInternalOn (fun t => a + (b - a) * cstep t) (uIcc 0 1) := by fun_prop
  obtain ⟨t, ht, e, _⟩ := ni.hit (c := y) (by simpa using hy.1) (by simpa using hy.2)
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨t, ht, e⟩

private lemma probeJet (x : AsymptoticVector3) (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    PositiveOrderJetBound (closedBall 0 r) (fun y => y i) x {v | ‖v‖ ≤ r} :=
  (PositiveOrderJetBound.id (x := x) (mem_closedBall_self hr) Subset.rfl).clm
    (R := {v : 𝓡 | ‖v‖ ≤ r}) (ContinuousLinearMap.proj i : AsymptoticVector3 →L[𝓡] 𝓡) fun v hv =>
      (norm_le_pi_norm v i).trans (mem_closedBall_zero_iff.mp hv)

private lemma ramp_jet {a b : AsymptoticVector3} (h : 1 ≤ A) (ha : ∀ i, ‖a i‖ ≤ A)
    (hb : ∀ i, ‖b i‖ ≤ A) (x) : Soft A (ramp a b) x := by
  have hx : 0 < A⁻¹ := by positivity
  refine JetBound.pi (by positivity) fun i => ?_
  have c := (cjet_cstep (x i)).comp (f := fun y : AsymptoticVector3 => y i)
    (x := x) ((probeJet x i hx.le).mono
    (fun _ hv => le_trans hv (inv_le_one_of_one_le₀ h)))
  refine (((JetBound.const (a i)).mono (ha _)).add
    ((((JetBound.const _).mono (hb i)).sub ((JetBound.const _).mono (ha i))).mul c)).mono ?_
  simp

lemma Graded.vertical_cost (h : Graded A d) {z} (hz : z ∈ Ioo d.lo d.hi) : ‖z‖ ≤ A := by
  have c := col_step (mem_uIcc.mpr (.inl ⟨hz.1.le, hz.2.le⟩))
  rw [← sub_add_cancel z d.lo]
  exact um_add (c.trans (um_sub h.hi h.lo)) h.lo

/-- Smoothly sweep the band. Even outside the cube we stay in
the band, which will also give compactness of the image. -/
private lemma Wrap.cube (h : Wrap A d Z) {a b} (hab : a ≤ b)
    (hs : Icc a b ⊆ Ioo d.lo d.hi) :
    ∃ f : AsymptoticVector3 → AsymptoticVector3, Regular f ∧ (∀ x, Soft (A ^ 3) f x) ∧
      Z '' {q | q 2 ∈ Icc a b} ⊆ f '' Icc 0 1 ∧
      ∀ x, f x ∈ Z '' {q | q 2 ∈ Icc a b} := by
  let l : AsymptoticVector3 := ![0, 0, a]
  let u : AsymptoticVector3 := ![d.period, 2 * cpi, b]
  let r := ramp l u
  have mem (x) : r x 2 ∈ Icc a b := by
    change a + (b - a) * _ ∈ _
    have p := sub_nonneg.mpr hab
    exact ⟨le_add_of_nonneg_right (mul_nonneg p (cstep_nonneg _)),
      (add_le_add_right (mul_le_of_le_one_right p (cstep_le_one _)) _).trans
        (add_sub_cancel _ _).le⟩
  have s x : r x ∈ d.slab := hs (mem x)
  have n := h.large
  have zero : ‖(0 : 𝓡)‖ ≤ A := by trop [n]
  have low : ∀ i, ‖l i‖ ≤ A :=
    cases_fin_three zero zero (h.vertical_cost (hs (left_mem_Icc.mpr hab)))
  have circ : ‖2 * cpi‖ ≤ A := by rw [norm_mul, norm_ofNat_col, norm_cpi, mul_one]; exact n
  have high : ∀ i, ‖u i‖ ≤ A :=
    cases_fin_three h.period circ (h.vertical_cost (hs (right_mem_Icc.mpr hab)))
  refine ⟨Z ∘ r, h.regular.comp (ramp_regular l u) (fun x _ => s x),
    fun x => Soft.chain (f := r) (g := Z)
      (h.price _ (s x)) (ramp_jet n low high x) n, ?_, fun x => ⟨r x, mem x, rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨_, hx, i⟩ := exists_period_lift h.positive (q 0)
  obtain ⟨_, hy, j⟩ := exists_period_lift (mul_pos two_pos cpi_pos) (q 1)
  obtain ⟨x, px, rfl⟩ := sweep hx
  obtain ⟨y, py, rfl⟩ := sweep hy
  obtain ⟨z, pz, e⟩ := sweep hq
  let t : AsymptoticVector3 := ![x, y, z]
  refine ⟨t, ⟨cases_fin_three px.1 py.1 pz.1, cases_fin_three px.2 py.2 pz.2⟩, ?_⟩
  exact ((h.embedded _ (hs hq) _ (s t)).mpr ⟨i, j, sub_eq_zero.mpr e.symm⟩).symm

private lemma Wrap.compact_band (h : Wrap A d Z) {a b} (hab : a ≤ b)
    (hs : Icc a b ⊆ Ioo d.lo d.hi) :
    KSet (Z '' {q | q 2 ∈ Icc a b}) := by
  obtain ⟨f, r, -, l, u⟩ := h.cube hab hs
  obtain ⟨K, k, m⟩ := exists_kSet_superset
    (B := closedBall (0 : AsymptoticVector3) 1) isBounded_closedBall
  have i : Icc 0 1 ⊆ K :=
    fun _ hx => m (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun j => (norm_mono (hx.1 j) (hx.2 j)).trans (by exact norm_one.le)))
  rw [Subset.antisymm (l.trans (image_mono i)) (image_subset_iff.mpr fun x _ => u x)]
  exact k.image (r.ni.mono (subset_univ _))

/-! ## Descent prices -/

section
variable {x : AsymptoticVector3}

lemma Soft.reverse (h : Soft A Z x) (ha : 1 ≤ A)
    (hd : A⁻¹ ≤ ‖(jacobianWithin univ Z x).det‖) (v) :
    ‖v‖ ≤ A ^ 5 * ‖dirDerivWithin univ v Z x‖ := by
  have pos : 0 < A⁻¹ := by positivity
  have unit := norm_pos_iff.mp (pos.trans_le hd)
  exact h.dirDerivWithin_lower pos unit (by trop [hd, ha]) v

lemma Soft.down {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    (h : Soft A Z x) (ha : 1 ≤ A)
    (hd : A⁻¹ ≤ ‖(jacobianWithin univ Z x).det‖) {f : AsymptoticVector3 → Y} (hf : Soft A (f ∘ Z) x) :
    Soft (A ^ 13) f (Z x) := by
  have pos : 0 < A⁻¹ := by positivity
  have unit := norm_pos_iff.mp (pos.trans_le hd)
  rw [Soft, ← um_box_eq] at hf
  have s := h
  rw [Soft, ← um_box_eq] at s
  have t := hf.descend_ball s.map (bijective_fderiv_of_det unit) (h.reverse ha hd)
    (by trop [ha]) (by trop [ha]) (show 0 < (A ^ 7)⁻¹ by trop [ha])
    (by trop [ha]) (by trop [ha])
  rw [Soft, ← um_box_eq]
  exact (t.mono_ball (by trop [ha])).mono (by trop [ha])

lemma Wrap.unit (h : Wrap A d Z) {q} (hq : q ∈ d.slab) : (jacobianWithin univ Z q).det ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by have := h.large; positivity) (h.det _ hq))

lemma Wrap.angle_bound (h : Wrap A d Z) {q} (hq : q ∈ d.slab) :
    (A ^ 5)⁻¹ ≤ ‖dirDerivWithin univ (asymptoticUnitVec 1) Z q‖ := by
  rw [← one_div, div_le_iff₀' (by have := h.large; positivity)]
  simpa only [norm_asymptoticUnitVec] using Soft.reverse
    (h.price _ hq) h.large (h.det _ hq) (asymptoticUnitVec 1)

lemma Wrap.live (h : Wrap A d Z) {q} (hq : q ∈ d.slab) :
    dirDerivWithin univ (asymptoticUnitVec 1) Z q ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by have := h.large; positivity) (h.angle_bound hq))

lemma Wrap.open_image (h : Wrap A d Z) : OpenRep (Z '' d.slab) :=
  OpenRep.image_of_reg d.openRep_slab h.regular fun _ hq => bijective_fderiv_of_det (h.unit hq)
end

/-- Paint throughout the straight space including outside the band, by
descent. Off labels of marked value less than nine, the paint is blank. -/
lemma Wrap.paint (h : Wrap A d Z) {f : AsymptoticVector3 → 𝓡} {blank : 𝓡} (cb : ‖blank‖ ≤ A)
    (off : ∀ x, x ∉ Z '' d.below 9 → f x = blank)
    (reg : RegularOn (f ∘ Z) d.slab)
    (jet : ∀ q ∈ d.slab, Soft A (f ∘ Z) q) :
    Regular f ∧ (∀ x, Soft (A ^ 13) f x) := by
  obtain ⟨a, ha, b, hb, buf⟩ := h.buffer
  let L := {q : AsymptoticVector3 | q 2 ∈ Icc a b}
  have ls : Icc a b ⊆ Ioo d.lo d.hi :=
    fun _ hz => ⟨ha.1.trans_le hz.1, lt_of_le_of_lt hz.2 hb.2⟩
  have hab : a ≤ b := by
    obtain ⟨q, _, hx⟩ := h.puncture
    exact nonempty_Icc.mp ⟨_, buf _ (hx.trans (by norm_num))⟩
  let V := (Z '' L)ᶜ
  have vo : OpenRep V := (h.compact_band hab ls).cSet.openRep_compl
  have eq : EqOn f (fun _ => blank) V :=
    fun x hx => off x (by rintro ⟨q, hq, rfl⟩; exact hx ⟨q, buf _ hq.2, rfl⟩)
  have sub : Z '' L ⊆ Z '' d.slab := image_mono fun q h => ls h
  have cover : univ ⊆ (Z '' d.slab) ∪ V :=
    fun x _ => or_iff_not_imp_left.mpr fun hx hi => hx (sub hi)
  constructor
  · have e := h.regular.descend reg d.openRep_slab fun _ hq => bijective_fderiv_of_det (h.unit hq)
    exact (e.union ((RegularOn.const _).congr eq) h.open_image vo).mono cover
  · intro x
    rcases cover (mem_univ x) with ⟨q, hq, rfl⟩ | vx
    · exact Soft.down (h.price q hq) h.large (h.det q hq) (jet q hq)
    · exact ((JetBound.const blank).mono (cb.trans (le_self_pow₀ h.large (by decide)))).congr
        (eq.eventuallyEq_of_mem (vo.isOpen.mem_nhds vx))

lemma Graded.raise {B} (h : Graded A d) (hab : A ≤ B) : Graded B d :=
  { h with
    large := h.large.trans hab
    lo := h.lo.trans hab
    hi := h.hi.trans hab
    period := h.period.trans hab
    jet := fun z => Soft.raise (h.jet z) h.large hab }

lemma Wrap.raise {B} (h : Wrap A d Z) (hab : A ≤ B) : Wrap B d Z :=
  { h with
    toGraded := h.toGraded.raise hab
    price := fun q hq => Soft.raise (h.price q hq) h.large hab
    det := fun q hq =>
      (inv_anti₀ (zero_lt_one.trans_le h.large) hab).trans (h.det q hq) }

/-- A vertical profile read through the label. -/
structure Painted (A : ℝ) (d : Thread) (Z : AsymptoticVector3 → AsymptoticVector3) (g : 𝓡 → 𝓡)
    (blank : 𝓡) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  jet : ∀ x, Soft A f x
  reading : ∀ q ∈ d.slab, f (Z q) = g (q 2)
  off : ∀ x, x ∉ Z '' d.below 9 → f x = blank

private lemma Wrap.applies (h : Wrap A d Z) {g : 𝓡 → 𝓡} {blank}
    (cb : ‖blank‖ ≤ A) (off : ∀ z, d.ρ z = 9 → g z = blank)
    (reg : Regular g) (jet : ∀ z ∈ Ioo d.lo d.hi, Soft A g z) :
    ∃ f, Painted (A ^ 13) d Z g blank f := by
  classical
  let f (x) := if hx : x ∈ Z '' d.slab then g (hx.choose 2) else blank
  have eq : EqOn (f ∘ Z) (fun q => g (q 2)) d.slab := by
    intro q hq
    have hx : Z q ∈ Z '' d.slab := ⟨q, hq, rfl⟩
    dsimp [f]
    rw [dite_eq_left hx, h.vertical hx.choose_spec.1 hq hx.choose_spec.2]
  have ff : ∀ x, x ∉ Z '' d.below 9 → f x = blank := by
    intro x hx
    by_cases s : x ∈ Z '' d.slab
    · obtain ⟨q, hq, rfl⟩ := s
      exact (eq hq).trans (off _ (le_antisymm (h.range _).2
        (not_lt.mp fun e => hx ⟨q, ⟨hq, e⟩, rfl⟩)))
    · exact dite_eq_right s
  obtain ⟨smooth, price⟩ := h.paint cb ff
    ((reg.comp (f := fun q : AsymptoticVector3 => q 2) (by fun_prop) (mapsTo_univ ..)).congr eq)
    (fun q hq =>
      ((jet (q 2) hq).comp (x := q) (f := fun v : AsymptoticVector3 => v 2)
        ((probeJet q _ (by have := h.large; positivity)).mono
          fun _ => mem_closedBall_zero_iff.mpr)).congr
        (eq.eventuallyEq_of_mem (d.isOpen_slab.mem_nhds hq)))
  exact ⟨f, smooth, price, fun _ hq => eq hq, ff⟩

lemma Wrap.mark (h : Wrap A d Z) :
    ∃ f, Painted (A ^ 13) d Z d.ρ 9 f :=
  h.applies (by rw [norm_ofNat_col]; exact h.large) (fun _ => id) h.reg (fun z _ => h.jet z)

def Thread.altitude (d : Thread) (z : 𝓡) :=
  z * cstep (2 * (9 - d.ρ z))

lemma Thread.altitude_eq (d : Thread) {z} (h : d.ρ z ≤ 8.5) :
    d.altitude z = z := by
  rw [altitude, cstep_one_of_one_le (by linarith), mul_one]

lemma Wrap.climb (h : Wrap A d Z) :
    ∃ f, Painted ((A ^ 2) ^ 13) d Z d.altitude 0 f := by
  have a := h.large
  have b : A ≤ A ^ 2 := le_self_pow₀ a (by decide)
  refine (h.raise b).applies (by simp [sq_nonneg])
    (fun z e => by simp [Thread.altitude, e]) ?_ ?_
  · unfold Thread.altitude
    have : RegularOn d.ρ univ := h.reg
    unfold Regular
    fun_prop
  · intro z hz
    have j : Soft A (fun z => 2 * (9 - d.ρ z)) z :=
      ((JetBound.const _).mul ((JetBound.const _).sub (h.jet z))).mono
        (by rw [norm_ofNat_col, norm_ofNat_col]; simpa using a)
    have k := j.fine a (le_refl 1)
    rw [mul_one, inv_one] at k
    have s := (cjet_cstep (2 * (9 - d.ρ z))).comp (x := z) (f := fun z => 2 * (9 - d.ρ z))
      (k.mono fun _ => mem_closedBall_zero_iff.mp)
    have i : Soft (A ^ 2) (fun z => z) z :=
      .id ((h.vertical_cost hz).trans b) (fun _ hv =>
        (mem_closedBall_zero_iff.mp hv).trans ((inv_le_one_of_one_le₀ (a.trans b)).trans
          (a.trans b)))
    exact (i.mul s).mono (mul_one _).le

lemma Painted.label {f} (h : Painted A d Z d.ρ 9 f)
    {r} (hr : r ≤ 9) :
    Z '' d.below r = {x | f x < r} := by
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hq, lt⟩, rfl⟩
    exact (h.reading _ hq).trans_lt lt
  · intro x hx
    change f x < r at hx
    have e : x ∈ Z '' d.below 9 :=
      not_not.mp fun hn => (h.off x hn).not_lt (hx.trans_le hr)
    obtain ⟨q, ⟨hq, _⟩, rfl⟩ := e
    exact ⟨q, ⟨hq, (h.reading _ hq).symm.trans_lt hx⟩, rfl⟩

lemma Wrap.corridor (h : Wrap A d Z) {B f} (hf : Painted B d Z d.ρ 9 f)
    {r} (hr : r ∈ Ico 1 9) :
    ∃ g : AsymptoticVector3 → AsymptoticVector3, Regular g ∧ (∀ x, Soft (A ^ 3) g x) ∧
      {x | f x < r} ⊆ g '' Icc (-1) 1 ∧
      g '' Icc (-1) 1 ⊆ {x | f x ≤ r} := by
  obtain ⟨a, b, k⟩ := h.bracket hr
  obtain ⟨g, reg, jet, l, u⟩ := h.cube k.lt.le k.slab
  refine ⟨g, reg, jet, ?_, ?_⟩
  · rw [← hf.label hr.2.le]
    refine Subset.trans (image_mono ?_) (l.trans (image_mono (Icc_subset_Icc ?_ le_rfl)))
    · exact fun q h => Ioo_subset_Icc_self (k.covers h.2)
    · exact fun _ => neg_nonpos.mpr zero_le_one
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨q, hq, e⟩ := u x
    rw [← e]
    exact (hf.reading _ (k.slab hq)).le.trans (k.inside hq)

end HarmonicTransfer.Material

end

end OAI.MathematicalPhysics.NavierStokes
