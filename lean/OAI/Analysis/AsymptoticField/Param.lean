module

public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.Analysis.AsymptoticField.ISum
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Calculus with parameter integrals and sums

* Differentiate under an arbitrary NI functional (in particular under
  interval integrals or hyperfinite sums). Only the parameter variables
  need be smooth; we ask NI joint dependence of the family of derivatives.

  Proof via the fundamental theorem of calculus. Increments along segments
  are integrals of the derivative. The formula is preserved on applying
  the functional, by Fubini (`IsNIFunctional.comm_intervalIntegral`); the conclusion then
  follows by a converse to FTC.

* Moving endpoints by reparametrizing over the unit interval.
* Jet bounds, including on running primitives.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

namespace IsNIFunctional

variable [Scale] {I Y Z : Type} {I₀ Y₀ Z₀ : ℕ → Type}
variable [Model I I₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
variable {T : Set I} {L : (I → Y) → Z}
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {S : Set X} {f : X → I → Y}

/-- Differentiation under an NI functional; does not assume uniqueness. -/
theorem hasFDerivWithinAt (h : IsNIFunctional T L) (hs : StarLocal S)
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (S ×ˢ T))
    {D : X → I → X →L[𝓡] Y}
    (hd : ∀ x ∈ S, ∀ i ∈ T, HasFDerivWithinAt (fun y => f y i) (D x i) S x)
    (hn : ∀ v, NearlyInternalOn (fun p => D p.1 p.2 v) (S ×ˢ T))
    {x : X} (hx : x ∈ S) :
    ∃ A : X →L[𝓡] Z, HasFDerivWithinAt (fun y => L (f y)) A S x ∧
      ∀ v, A v = L (fun i => D x i v) := by
  -- Assemble the linear maps on S.
  classical
  have g {x} (hx : x ∈ S) v := (hn v).holdLeft hx
  let l x (hx : x ∈ S) : X →ₗ[𝓡] Z :=
    { toFun := fun v => L (fun i => D x i v)
      map_add' := fun v w => by simp only [map_add]; exact h.add (g hx v) (g hx w)
      map_smul' := fun c v => by simp only [map_smul]; exact h.smul (g hx v) c }
  let A x := if hx : x ∈ S then (l x hx).toContinuousLinearMap else 0
  have e {x} (hx : x ∈ S) v : A x v = L (fun i => D x i v) := by
    unfold A; rw [dite_eq_left hx]; rfl
  refine ⟨_, hasFDerivWithinAt_of_intervalIntegral_segment hs (fun v => ?_) ?_ hx, e hx⟩
  · exact (h.ni (f := fun y i => D y i v) (hn v)).congr fun _ hy => e hy v

  -- The increment formula on segments passes through L by Fubini.
  intro x v hm
  let d (t : 𝓡) i := D (x + t • v) i v
  refine (intervalIntegral_congr (g := fun t => L (d t)) (fun _ ht => e (hm ht) v)).trans ?_
  rw [h.comm_intervalIntegral (f := d), ← h.sub
    (hf.holdLeft (by simpa using hm right_mem_uIcc))
    (hf.holdLeft (by simpa using hm left_mem_uIcc))]
  · apply h.congr
    intro i hi
    exact intervalIntegral_fderiv_segment (hf.holdRight hi) (fun _ hx => hd _ hx i hi) hm
  · exact (hn v).comp (f := fun p : 𝓡 × I => (x + p.1 • v, p.2))
      (by fun_prop) fun _ hp => ⟨hm hp.1, hp.2⟩

theorem diff (h : IsNIFunctional T L) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hf : NearlyInternalOn (fun p : X × I => f p.1 p.2) (S ×ˢ T))
    (hd : ∀ t ∈ T, DifferentiableOn 𝓡 (fun x => f x t) S)
    (hn : ∀ v, NearlyInternalOn
      (fun p : X × I => dirDerivWithin S v (fun x => f x p.2) p.1) (S ×ˢ T)) :
    DifferentiableOn 𝓡 (fun x => L (f x)) S ∧
      ∀ x ∈ S, ∀ v, dirDerivWithin S v (fun y => L (f y)) x =
        L (fun t => dirDerivWithin S v (fun y => f y t) x) := by
  have hd' (x) (hx : x ∈ S) := h.hasFDerivWithinAt hs hf
    (D := fun x t => fderivWithin 𝓡 (fun y => f y t) S x)
    (fun x hx t ht => (hd t ht x hx).hasFDerivWithinAt) hn hx
  refine ⟨fun x hx => ⟨_, (hd' x hx).choose_spec.1⟩, fun x hx v => ?_⟩
  obtain ⟨_, hL, he⟩ := hd' x hx
  rw [dirDerivWithin, hL.fderivWithin (hu x hx)]
  exact he v

/-- Smooth in x with nearly-internal parameter t is enough. -/
theorem regOn (h : IsNIFunctional T L) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hf : ∀ t ∈ T, RegularOn (fun x => f x t) S)
    (hn : ∀ vs, NearlyInternalOn (fun p : X × I => cds S vs (fun x => f x p.2) p.1) (S ×ˢ T)) :
    RegularOn (fun x => L (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds S vs (fun y => L (f y)) x =
        L (fun t => cds S vs (fun y => f y t) x) := by
  let g (vs : List X) (x t) := cds S vs (fun y => f y t) x
  have hd (vs) := h.diff (f := g vs) hs hu (hn vs) (fun t ht => ((hf t ht).cds hu vs).diff)
    (fun v => hn (v :: vs))
  have e (vs) : EqOn (cds S vs (fun y => L (f y))) (fun y => L (g vs y)) S := by
    induction vs with
    | nil => intro x hx; rfl
    | cons v vs ih =>
      intro x hx
      apply (cds_congr ih hx [v]).trans
      exact (hd vs).2 x hx v
  refine ⟨(regularOn_iff_cds hu).mpr fun vs => ?_, fun x hx vs => e vs hx⟩
  exact ⟨(h.ni (f := g vs) (hn vs)).congr (e vs), (hd vs).1.congr (e vs)⟩

theorem regularOn_open (h : IsNIFunctional T L) (hs : IsOpen S)
    (hf : ∀ t ∈ T, RegularOn (fun x => f x t) S)
    (hn : ∀ vs, NearlyInternalOn (fun p : X × I => cds univ vs (fun x => f x p.2) p.1) (S ×ˢ T)) :
    RegularOn (fun x => L (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds univ vs (fun y => L (f y)) x =
        L (fun t => cds univ vs (fun y => f y t) x) := by
  obtain ⟨u, e⟩ := h.regOn (.of_isOpen hs) hs.uniqueDiffOn hf fun vs =>
    (hn vs).congr fun _ hp => cds_of_mem_nhds (hs.mem_nhds hp.1) vs
  refine ⟨u, fun x hx vs => ?_⟩
  simpa only [cds_of_mem_nhds (hs.mem_nhds hx)] using e x hx vs

variable [NormedAddCommGroup I] [NormedSpace 𝓡 I]

theorem regularOn_joint (h : IsNIFunctional T L) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hf : RegularOn (fun p : X × I => f p.1 p.2) (S ×ˢ T)) :
    RegularOn (fun x => L (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds S vs (fun y => L (f y)) x =
        L (fun t => cds S vs (fun y => f y t) x) := by
  exact h.regOn hs hu (fun _ ht => hf.holdRight ht) (fun vs => (hf.sliceCds_left_with hu vs).ni)

theorem regularOn_joint_open (h : IsNIFunctional T L) (hs : IsOpen S)
    (hf : RegularOn (fun p : X × I => f p.1 p.2) (S ×ˢ T)) :
    RegularOn (fun x => L (f x)) S ∧
      ∀ x ∈ S, ∀ vs, cds univ vs (fun y => L (f y)) x =
        L (fun t => cds univ vs (fun y => f y t) x) :=
  h.regularOn_open hs (fun _ ht => hf.holdRight ht) (fun vs => (hf.sliceCds_left_prod hs vs).ni)

end IsNIFunctional

/-! ### The integral and sum -/

variable [Scale]
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {a b c d : 𝓡}

/-- Commutation of an integral with a hyperfinite sum. -/
theorem intervalIntegral_isum {g : 𝓡 → 𝓡 → Y}
    (hg : NearlyInternalOn (fun p : 𝓡 × 𝓡 => g p.1 p.2) (uIcc c d ×ˢ irange a b)) :
    intervalIntegral c d (fun t => isum a b (g t)) =
      isum a b (fun k => intervalIntegral c d (fun t => g t k)) := by
  exact (isNIFunctional_isum ..).comm_intervalIntegral hg

variable [FiniteDimensional 𝓡 X]
variable {S : Set X}

section
variable {f : X → 𝓡 → Y}

namespace RegularOn

theorem intervalIntegral_const (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S) :
    RegularOn (fun x => intervalIntegral a b (f x)) S :=
  ((isNIFunctional_intervalIntegral a b).regularOn_joint hs hu hf).1

theorem intervalIntegral_const_open (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hs : IsOpen S) : RegularOn (fun x => intervalIntegral a b (f x)) S :=
  intervalIntegral_const hf (.of_isOpen hs) hs.uniqueDiffOn

theorem cds_intervalIntegral_const (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S) {x : X} (hx : x ∈ S) (vs : List X) :
    AsymptoticField.cds S vs (fun y => intervalIntegral a b (f y)) x =
      intervalIntegral a b (fun t => AsymptoticField.cds S vs (fun y => f y t) x) :=
  ((isNIFunctional_intervalIntegral a b).regularOn_joint hs hu hf).2 x hx vs

theorem cds_intervalIntegral_const_open (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hs : IsOpen S) {x : X} (hx : x ∈ S) (vs : List X) :
    AsymptoticField.cds univ vs (fun y => intervalIntegral a b (f y)) x =
      intervalIntegral a b (fun t => AsymptoticField.cds univ vs (fun y => f y t) x) := by
  exact ((isNIFunctional_intervalIntegral a b).regularOn_joint_open hs hf).2 x hx vs

theorem isum_const_open (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ irange a b))
    (hs : IsOpen S) : RegularOn (fun x => isum a b (f x)) S :=
  ((isNIFunctional_isum a b).regularOn_joint_open hs hf).1

theorem cds_isum_const_open (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ irange a b))
    (hs : IsOpen S) {x : X} (hx : x ∈ S) (vs : List X) :
    AsymptoticField.cds univ vs (fun y => isum a b (f y)) x =
      isum a b (fun t => AsymptoticField.cds univ vs (fun y => f y t) x) := by
  exact ((isNIFunctional_isum a b).regularOn_joint_open hs hf).2 x hx vs

/-! ### Moving endpoints -/

private theorem normalize {l r : X → 𝓡}
    (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) {p | p.1 ∈ S ∧ p.2 ∈ uIcc (l p.1) (r p.1)})
    (hl : RegularOn l S) (hr : RegularOn r S) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S) :
    ∃ g, RegularOn g S ∧
      EqOn (fun x => intervalIntegral (l x) (r x) (f x)) (fun x => (r x - l x) • g x) S ∧
      ∀ x, l x = r x → g x = f x (l x) := by
  let g (x t) := f x (l x + t * (r x - l x))
  have hg : RegularOn (fun p : X × 𝓡 => g p.1 p.2) (S ×ˢ uIcc 0 1) := by
    have hm : MapsTo Prod.fst (S ×ˢ uIcc (0 : 𝓡) 1) S := fun _ hp => hp.1
    have ht := (hl.comp id.fst hm).add (id.snd.mul ((hr.sub hl).comp id.fst hm))
    apply hf.comp (id.fst.prod ht)
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨hx, lerp_uIcc ht _ _⟩
  refine ⟨_, hg.intervalIntegral_const hs hu, fun x hx => ?_, fun x h => by simp [g, h]⟩
  exact intervalIntegral_unit
    (hf.ni.comp ((NearlyInternalOn.const x).prod .id) (fun _ ht => ⟨hx, ht⟩))

/-- Regularity for moving endpoints; note the domain need not be rectangular. -/
theorem ci {l r : X → 𝓡}
    (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) {p | p.1 ∈ S ∧ p.2 ∈ uIcc (l p.1) (r p.1)})
    (hl : RegularOn l S) (hr : RegularOn r S) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S) :
    RegularOn (fun x => intervalIntegral (l x) (r x) (f x)) S := by
  obtain ⟨_, hg, e, -⟩ := hf.normalize hl hr hs hu
  exact ((hr.sub hl).smul hg).congr e

end RegularOn

/-- Leibniz integral rule for moving endpoints in an interval. -/
theorem RegularOn.dirDerivWithin_intervalIntegral {I : Set 𝓡} {l r : X → 𝓡}
    (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ I))
    (hl : RegularOn l S) (hr : RegularOn r S) (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (hi : I.OrdConnected) (hml : MapsTo l S I) (hmr : MapsTo r S I)
    {x : X} (hx : x ∈ S) (v : X) :
    AsymptoticField.dirDerivWithin S v
      (fun y => AsymptoticField.intervalIntegral (l y) (r y) (f y)) x =
      AsymptoticField.intervalIntegral (l x) (r x)
        (fun t => AsymptoticField.dirDerivWithin S v (fun y => f y t) x) +
      AsymptoticField.dirDerivWithin S v r x • f x (r x) -
        AsymptoticField.dirDerivWithin S v l x • f x (l x) := by
  -- A short integral from a fixed endpoint to an equally placed variable
  -- one factors smoothly as the length times an average; at length zero
  -- the average is the value of the integrand.
  have short {r : X → 𝓡} (hr : RegularOn r S) (hm : MapsTo r S I) :
      RegularOn (fun y => AsymptoticField.intervalIntegral (r x) (r y) (f y)) S ∧
      AsymptoticField.dirDerivWithin S v (fun y => AsymptoticField.intervalIntegral (r x)
        (r y) (f y)) x = AsymptoticField.dirDerivWithin S v r x • f x (r x) := by
    obtain ⟨g, hg, e, h⟩ := RegularOn.normalize
      (hf.mono (fun _ hp => ⟨hp.1, hi.uIcc_subset (hm hx) (hm hp.1) hp.2⟩))
      (.const (r x)) hr hs hu
    have hz : RegularOn (fun _ => r x) S := .const _
    refine ⟨((hr.sub hz).smul hg).congr e, (cds_congr e hx [v]).trans ?_⟩
    rw [cds_singleton, ((hr.sub hz).cdr hu hx).dirDerivWithin_smul (hg.cdr hu hx),
      (hr.cdr hu hx).dirDerivWithin_sub (hz.cdr hu hx), h x rfl, dirDerivWithin_const,
      sub_zero, sub_self, zero_smul, add_zero]
  have e : EqOn (fun y => AsymptoticField.intervalIntegral (l y) (r y) (f y))
      (fun y => AsymptoticField.intervalIntegral (l x) (r x) (f y) +
        AsymptoticField.intervalIntegral (r x) (r y)
          (f y) - AsymptoticField.intervalIntegral (l x) (l y) (f y)) S := by
    intro y hy
    have n : NearlyInternalOn (f y) I := hf.ni.holdLeft hy
    dsimp only
    rw [n.intervalIntegral_adjacent hi (hml hx) (hmr hx)
      (hmr hy), n.intervalIntegral_sub_intervalIntegral hi (hml hx) (hml hy) (hmr hy)]
  have m := hf.mono (prod_mono Subset.rfl (hi.uIcc_subset (hml hx) (hmr hx)))
  have d := m.intervalIntegral_const hs hu
  obtain ⟨dr, er⟩ := short hr hmr
  obtain ⟨dl, el⟩ := short hl hml
  apply (cds_congr e hx [v]).trans
  rw [cds_singleton, ((d.add dr).cdr hu hx).dirDerivWithin_sub (dl.cdr hu hx),
    (d.cdr hu hx).dirDerivWithin_add (dr.cdr hu hx), er, el,
    show AsymptoticField.dirDerivWithin S v
      (fun y => AsymptoticField.intervalIntegral (l x) (r x) (f y)) x = _
      from m.cds_intervalIntegral_const hs hu hx [v]]
  rfl

/-! ### Symbol estimates -/

variable {P : Set X} {A : ℝ}

theorem JetBound.ci (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hs : IsOpen S) {x : X} (hx : x ∈ S)
    (hb : ∀ t ∈ uIcc a b, JetBound P (fun y => f y t) x A) :
    JetBound P (fun y => intervalIntegral a b (f y)) x (‖b - a‖ * A) := by
  refine ⟨(hf.intervalIntegral_const_open hs).regAt (hs.mem_nhds hx), fun vs hvs => ?_⟩
  rw [hf.cds_intervalIntegral_const_open hs hx]
  exact norm_intervalIntegral_le ((hf.sliceCds_left_prod hs vs).ni.holdLeft hx)
    (fun t ht => (hb t ht).bound vs hvs)

theorem regularOn_intervalIntegral_cjet
    (hf : NearlyInternalOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hr : ∀ t ∈ uIcc a b, RegularOn (fun x => f x t) S)
    (hp : P ∈ 𝓝 0) (hth : JetThick S P)
    (hb : ∀ t ∈ uIcc a b, ∀ x ∈ S, JetBound P (fun y => f y t) x A) :
    RegularOn (fun x => intervalIntegral a b (f x)) S ∧
      (∀ x ∈ S, JetBound P (fun y => intervalIntegral a b (f y)) x (‖b - a‖ * A)) ∧
      ∀ x ∈ S, ∀ vs, cds univ vs (fun y => intervalIntegral a b (f y)) x =
        intervalIntegral a b (fun t => cds univ vs (fun y => f y t) x) := by
  have hs := hth.isOpen hp
  have hn := hf.cds_cjet hr hs hp hth hb
  obtain ⟨h, he'⟩ := (isNIFunctional_intervalIntegral a b).regularOn_open hs hr hn
  refine ⟨h, fun x hx => ⟨h.regAt (hs.mem_nhds hx), fun vs hvs => ?_⟩, he'⟩
  rw [he' x hx]
  exact norm_intervalIntegral_le ((hn vs).holdLeft hx) fun t ht => (hb t ht x hx).bound vs hvs

end

/-! ### Estimate for a primitive in the first variable

Reparametrize onto the unit interval. The integration cost is
the length of the time interval, enlarged if necessary to the
jet radius in that variable.
-/

open Metric

section
variable {I : Set 𝓡} {f : 𝓡 × X → Y}

theorem RegularOn.intervalIntegral_first (hf : RegularOn f (I ×ˢ S)) (hI : IsOpen I) (hS : IsOpen S)
    (hi : I.OrdConnected) (ha : a ∈ I) :
    RegularOn (fun z : 𝓡 × X => AsymptoticField.intervalIntegral a z.1
      (fun s => f (s, z.2))) (I ×ˢ S) :=
  RegularOn.ci (hf.comp (by fun_prop) (fun _ hz => ⟨hi.uIcc_subset ha hz.1.1 hz.2, hz.1.2⟩))
    (.const _) (by fun_prop) (.of_isOpen (hI.prod hS)) (hI.prod hS).uniqueDiffOn

variable {x : 𝓡 × X} {Q : Set X} {r R A : ℝ}

omit [ModelVectorSpace Y Y₀] in
private theorem slice {t : 𝓡} (ht : t ∈ uIcc 0 1)
    (hj : JetBound (closedBall 0 r ×ˢ Q) f (a + t * (x.1 - a), x.2) A) :
    JetBound (closedBall 0 r ×ˢ Q) (fun z => f (a + t * (z.1 - a), z.2)) x A := by
  let L := (t • ContinuousLinearMap.fst 𝓡 𝓡 X).prod (ContinuousLinearMap.snd ..)
  let c : 𝓡 × X := (a - t * a, 0)
  have e (z : 𝓡 × X) : (a + t * (z.1 - a), z.2) = c + L z :=
    Prod.ext (by
      change a + t * _ = a - t * a + t * z.1
      rw [mul_sub, ← add_sub_assoc, add_sub_right_comm])
      (zero_add _).symm
  simp only [e] at hj ⊢
  apply hj.comp_affine
  intro v hv
  refine ⟨mem_closedBall_zero_iff.mpr (show ‖t * v.1‖ ≤ r from ?_), hv.2⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le' ht)).trans
    (mem_closedBall_zero_iff.mp hv.1)

private theorem factor (hr : r ≤ R) (hR : ‖x.1 - a‖ ≤ R) :
    JetBound (closedBall 0 r ×ˢ Q) (fun z => z.1 - a) x R := by
  simp only [← neg_add_eq_sub] at *
  exact (JetBound.id hR (fun _ h => h)).comp_affine (P := closedBall 0 r ×ˢ Q)
    (-a) (ContinuousLinearMap.fst ..)
    (fun _ hv => (mem_closedBall_zero_iff.mp hv.1).trans hr)

theorem RegularOn.cjet_intervalIntegral_first
    (hf : RegularOn f (I ×ˢ S)) (hI : IsOpen I) (hS : IsOpen S)
    (hi : I.OrdConnected) (ha : a ∈ I) (hx : x ∈ I ×ˢ S)
    (hj : ∀ t ∈ uIcc a x.1, JetBound (closedBall 0 r ×ˢ Q) f (t, x.2) A)
    (hr : r ≤ R) (hR : ‖x.1 - a‖ ≤ R) :
    JetBound (closedBall 0 r ×ˢ Q)
      (fun z => AsymptoticField.intervalIntegral a z.1 (fun s => f (s, z.2))) x (R * A) := by
  have mem {b t} (ht : t ∈ uIcc 0 1) := lerp_uIcc (show t ∈ Icc 0 1 by
    rwa [← uIcc_of_le zero_le_one]) a b
  have hg : JetBound (closedBall 0 r ×ˢ Q)
      (fun z => AsymptoticField.intervalIntegral 0 1 (fun t => f (a + t * (z.1 - a), z.2))) x
        (‖(1 : 𝓡) - 0‖ * A) := by
    apply JetBound.ci _ (hI.prod hS) hx (fun t ht => slice ht (hj _ (mem ht)))
    exact hf.comp (by fun_prop)
      (fun _ hp => ⟨hi.uIcc_subset ha hp.1.1 (mem hp.2), hp.1.2⟩)
  rw [sub_zero, norm_one, one_mul] at hg
  apply ((factor hr hR).smul hg).congr
  filter_upwards [(hI.prod hS).mem_nhds hx] with z hz
  exact intervalIntegral_unit ((hf.ni.holdRight hz.2).mono (hi.uIcc_subset ha hz.1))

end

/-! ### Scalar-domain primitives and unit period -/

variable {f : 𝓡 → Y}

theorem norm_intervalIntegral_unit_period (hf : NearlyInternal f) (hp : Function.Periodic f 1)
    (hz : intervalIntegral 0 1 f = 0) {A : ℝ} (ha : ∀ t, ‖f t‖ ≤ A) (x) :
    ‖intervalIntegral 0 x f‖ ≤ A := by
  obtain ⟨y, hy, e⟩ := exists_Ico_period (ni_intervalIntegral_right hf 0)
    (intervalIntegral_right_periodic hf hp hz _) zero_lt_one 0 x
  rw [e]
  exact norm_intervalIntegral_le_short (hf.mono (subset_univ _))
    (by simpa using col_unit_le ⟨hy.1, by simpa using hy.2.le⟩)
    (fun t _ => ha t)

theorem RegularOn.intervalIntegral_right {I : Set 𝓡} {a} (hr : RegularOn f I) (o : IsOpen I)
    (c : I.OrdConnected) (ha : a ∈ I) :
      RegularOn (fun x => AsymptoticField.intervalIntegral a x f) I :=
  RegularOn.ci (hr.comp RegularOn.id.snd (fun _ h => c.uIcc_subset ha h.1 h.2))
    (.const _) .id (.of_isOpen o) o.uniqueDiffOn

theorem regular_intervalIntegral_right (hr : Regular f)
    (a : 𝓡) : Regular (fun x => intervalIntegral a x f) :=
  RegularOn.intervalIntegral_right hr isOpen_univ ordConnected_univ trivial

theorem cjet_intervalIntegral_unit_period (hr : Regular f) (hp : Function.Periodic f 1)
    (hz : intervalIntegral 0 1 f = 0) {A : ℝ} {P : Set 𝓡} (hj : ∀ t, JetBound P f t A)
    (hu : ∀ v ∈ P, ‖v‖ ≤ 1) (x : 𝓡) :
    JetBound P (fun t => intervalIntegral 0 t f) x A :=
  .of_deriv ((regular_intervalIntegral_right hr 0).regAt univ_mem) (hj x)
    (Eventually.of_forall (hasDerivAt_intervalIntegral hr.ni 0))
    (norm_intervalIntegral_unit_period hr.ni hp hz (fun t => (hj t).norm) x)
    fun v hv => mul_le_of_le_one_left (hj x).nonneg (hu v hv)

end AsymptoticField

end

end OAI.Analysis
