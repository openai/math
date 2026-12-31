module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Proof.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Couple

/-!
# Regularity and multilinearity of interaction trees

Support the algebraic and limit arguments of F supplement A3, also
AdS degree bounds. We need locality and fee control for raw current,
fields and action. The challenge is nonquadratic Einstein expressions
and many levels of symbolic substitution. We use a `Solo.Bill`:
it allows for an algebraic property, a label and a fee. One induction
works for applications including multilinearity in the legs.
This file assembles `Tree.Theory`, then (`Split`, `Soft`) proves
boundary behavior for poles of trees and assembles `Tree.Cuts`.

For fee control we assign credit $1000|I|-400$ to each nonempty label.
It pays for the field built through $I$ (plus unit overhead). At a
recursion step with top $I$, temporarily *reduce* the credit at $I$;
we don't need it for the incoming top field (zero), and retain strict
superadditivity at proper splits. So via the discounted `FolioTheory`
we can pass through a full step of density formation, propagator, etc.
and stay within the original credit at $I$.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Rates
open scoped Matrix Classical
open Finset
open Solo (Bill Coffer Rod)

variable {σ : Type}

/-! ## Weights -/

def credit (I : Finset σ) : ℕ := 1000 * I.card - 400

theorem credit_empty : credit (∅ : Finset σ) = 0 := by
  unfold credit
  rw [Finset.card_empty, Nat.mul_zero, Nat.zero_sub]

def purse (T I : Finset σ) : ℕ := credit I - if I = T then 300 else 0

theorem purse_empty (T : Finset σ) : purse T ∅ = 0 := by
  rw [purse, credit_empty, Nat.zero_sub]

theorem purse_away {T I : Finset σ} (h : I ≠ T) : purse T I = credit I := by
  simp [purse, h]

theorem purse_full (I : Finset σ) : purse ∅ I = credit I := by
  by_cases h : I = ∅
  · rw [h, purse_empty, credit_empty]
  · exact purse_away h

theorem purse_peak {I : Finset σ} (hi : I.Nonempty) :
    purse I I + 300 = credit I := by
  have := card_pos.mpr hi
  unfold purse credit
  rw [ite_eq_left rfl]
  omega

theorem purse_slack (T : Finset σ) [DecidableEq σ] {I J : Finset σ}
    (hi : I.Nonempty) (hj : J.Nonempty) (hd : Disjoint I J) :
    purse T I + purse T J + 100 ≤ purse T (I ∪ J) := by
  have low : credit (I ∪ J) - 300 ≤ purse T (I ∪ J) := by
    unfold purse; split <;> omega
  have high K : purse T K ≤ credit K := Nat.sub_le ..
  refine (Nat.add_le_add_right (Nat.add_le_add (high I) (high J)) _).trans (le_trans ?_ low)
  unfold credit
  rw [card_union_of_disjoint hd]
  have ni := card_pos.mpr hi
  have nj := card_pos.mpr hj
  omega

theorem purse_merge (T : Finset σ) [DecidableEq σ] {I J : Finset σ}
    (hd : Disjoint I J) : purse T I + purse T J ≤ purse T (I ∪ J) := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [purse_empty]
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simp [purse_empty]
  have := purse_slack T hi hj hd
  omega

section
variable {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
variable (P : Bill σ A B) (T : Finset σ)

def funded : Bill σ A B where
  r I k := P.r I (purse T I + k)
  mono h he := P.mono h (Nat.add_le_add_left he _)
  add := P.add
  neg := P.neg
  zero _ := P.zero'
  one := by simpa [purse_empty] using P.one
  half := by simpa [purse_empty] using P.half
  mul hd ha hb := by
    have := purse_merge T hd
    exact P.mono (P.mul hd ha hb) (by omega)

theorem discount : (funded P T).Discount where
  mul hi hj hd ha hb := by
    have := purse_slack T hi hj hd
    unfold funded at *
    dsimp only at *
    exact P.mono (P.mul hd ha hb) (by omega)

end

/-! ## Variation jet for flux -/

variable {R : Type} [Field R] [CharZero R]

section Dir
variable [Finite σ] (p : σ → V R) (Y : Finset σ → M R) (i : σ)

def direction : Rod (Series σ R) :=
  let h := (series Y).map (scale i)
  (h, (planeD p).dm h, (planeD p).ddm h)

theorem dir_part (I : Finset σ) :
    (direction p Y i).part I =
      Rod.plane (mom p I) (if i ∈ I then Y I else 0) := by
  have hm (a b : Fin 4) : ((series Y).map (scale i)) a b (MI.mark I) =
      (if i ∈ I then Y I else 0) a b := by
    rw [Matrix.map_apply, scale_mark, series_mark]
    split <;> rfl
  unfold direction Rod.part Rod.plane
  refine Prod.ext (Matrix.ext hm) (Prod.ext ?_ ?_)
  · ext c a b
    change planeD p c _ (MI.mark I) = _
    rw [planeD_apply, hm]
    rfl
  · ext c d a b
    change planeD p c (planeD p d _) (MI.mark I) = _
    rw [planeD_apply, planeD_apply, hm, ← mul_assoc]
    rfl

theorem flux_read (I : Finset σ) :
    flux p Y i I = - (Coffer.flat p Y).boundary (direction p Y i) I := by
  have he : - (Coffer.flat p Y).boundary (direction p Y i) I =
      readV ((Coffer.flat p Y).boundarySeries (direction p Y i)) I := rfl
  rw [he, read_flux, Coffer.boundarySeries, Coffer.flat_volSeries, Coffer.flat_upperSeries]
  rfl

end Dir

/-! ## Family arithmetic -/

variable {S X Z : Type} [Field S] [CharZero S]
variable (P : Bill σ (X → R) (Z → S))
variable {I L : Finset σ} {j k : ℕ}

section

private theorem mulL {a b : X → R} {c d : Z → S} (ha : P.r ∅ j a c) (hb : P.r I k b d) :
    P.r I (j + k) (fun x => a x * b x) (fun z => c z * d z) :=
  P.mul_left ha hb

private theorem mulR {a b : X → R} {c d : Z → S} (ha : P.r I j a c) (hb : P.r ∅ k b d) :
    P.r I (j + k) (fun x => a x * b x) (fun z => c z * d z) := by
  change P.r _ _ (a * b) (c * d)
  rw [mul_comm a, mul_comm c, add_comm j]
  exact P.mul_left hb ha

private theorem sum_apply {ι : Type} {s : Finset ι} {f : X → ι → R} {g : Z → ι → S}
    (h : ∀ i ∈ s, P.r I k (fun x => f x i) (fun z => g z i)) :
    P.r I k (fun x => ∑ i ∈ s, f x i) (fun z => ∑ i ∈ s, g z i) := by
  convert P.sum h using 1 <;> (funext; rw [Finset.sum_apply])

variable {a b : X → M R} {c d : Z → M S}

theorem monoMat (ha : P.mat I j a c) (he : j ≤ k) : P.mat I k a c :=
  fun i l => P.mono (ha i l) he

private theorem mulMatL (ha : P.mat ∅ j a c) (hb : P.mat I k b d) :
    P.mat I (j + k) (fun x => a x * b x) (fun z => c z * d z) := by
  intro i l
  simp only [Matrix.mul_apply]
  exact sum_apply P (fun t _ => mulL P (ha i t) (hb t l))

private theorem mulMatR (ha : P.mat I j a c) (hb : P.mat ∅ k b d) :
    P.mat I (j + k) (fun x => a x * b x) (fun z => c z * d z) := by
  intro i l
  simp only [Matrix.mul_apply]
  exact sum_apply P (fun t _ => mulR P (ha i t) (hb t l))

end

variable {g : X → M R} {g' : Z → M S}

theorem prop {f v : X → V R} {f' v' : Z → V S}
    (hg : P.mat ∅ 1 g g') (hf : vec P.empty 1 f f') (hv : vec P.empty 1 v v')
    (hd : P.r ∅ 1 (fun x => (sq (g x) (f x))⁻¹) (fun z => (sq (g' z) (f' z))⁻¹))
    {J : X → M R} {J' : Z → M S} (hJ : P.mat I k J J') :
    P.mat I (k + 7) (fun x => propagator (g x) (f x) (v x) (J x))
      (fun z => propagator (g' z) (f' z) (v' z) (J' z)) := by
  have hon (i l : Fin 4) : P.r ∅ 2
      (fun _ => (1 : M R) i l) (fun _ => (1 : M S) i l) := by
    simp only [Matrix.one_apply]
    split
    · exact P.mono P.one (by decide)
    · exact P.zero'
  have hp : P.mat ∅ 2 (fun x => SW.proj (f x) (v x)) (fun z => SW.proj (f' z) (v' z)) :=
    fun i l => P.sub (hon i l) (mulL P (hv i) (hf l))
  have hpt : P.mat ∅ 2 (fun x => (SW.proj (f x) (v x))ᵀ) (fun z => (SW.proj (f' z) (v' z))ᵀ) :=
    fun i l => hp l i

  have hc : P.r I (1 + k) (fun x => EE.half * EE.pair (g x) (J x))
      (fun z => EE.half * EE.pair (g' z) (J' z)) := by
    rw [← zero_add (1 + k)]
    apply mulL
    · exact P.half
    · unfold EE.pair
      exact sum_apply P (fun i _ => sum_apply P (fun l _ => mulL P (hg i l) (hJ i l)))
  have hr : P.mat I (1 + k + 1) (fun x => revLower (g x) (J x))
      (fun z => revLower (g' z) (J' z)) :=
    fun i l => P.sub ((mulMatR P (mulMatL P hg hJ) hg) i l) (mulR P hc (hg i l))
  rw [show k + 7 = 1 + (2 + (1 + k + 1) + 2) by omega]
  exact fun i l => mulL P (P.neg hd) ((mulMatR P (mulMatL P hpt hr) hp) i l)

variable {p : X → σ → V R} {p' : Z → σ → V S}
variable {Y : X → Finset σ → M R} {Y' : Z → Finset σ → M S}

theorem momVec (ha : Across P.empty L g g' p p') (hi : I ⊆ L) :
    vec P.empty 1 (fun x => mom (p x) I) (fun z => mom (p' z) I) := by
  intro i
  simp only [mom, Finset.sum_apply]
  exact sum_apply P (fun t ht => ha.momenta t (hi ht) i)

theorem plane (ha : Across P.empty L g g' p p') (hi : I ⊆ L)
    {a : X → M R} {b : Z → M S} (hab : P.mat I k a b) :
    P.HasRod I (k + 2) (fun x => Rod.plane (mom (p x) I) (a x))
      (fun z => Rod.plane (mom (p' z) I) (b z)) := by
  have hm := momVec P ha hi
  exact ⟨monoMat P hab (by omega),
    fun i r s => P.mono (mulL P (hm i) (hab r s)) (by omega),
    fun i j r s => P.mono (mulL P (mulL P (hm i) (hm j)) (hab r s)) (by omega)⟩

/-! ## One pass through the plane-wave equations -/

variable [Finite σ]

structure Step (P : Bill σ (X → R) (Z → S)) (L : Finset σ) (k : ℕ)
    (p : X → σ → V R) (p' : Z → σ → V S)
    (Y : X → Finset σ → M R) (Y' : Z → Finset σ → M S) : Prop where
  current : P.mat L k (fun x => current (p x) (Y x) L) (fun z => current (p' z) (Y' z) L)
  action : P.r L k (fun x => action (p x) (Y x) L) (fun z => action (p' z) (Y' z) L)
  flux (i : σ) (a : Fin 4) :
    P.r L k (fun x => flux (p x) (Y x) i L a) (fun z => flux (p' z) (Y' z) i L a)

variable [Solo.FolioTheory]

private theorem step0 (hd : P.Discount)
    (ha : Across P.empty L (fun x => Y x ∅) (fun z => Y' z ∅) p p')
    (hy : ∀ I, I ⊆ L → P.mat I 1 (fun x => Y x I) (fun z => Y' z I)) :
    Step P L 200 p p' Y Y' := by
  have h : P.Input L (fun x => Coffer.flat (p x) (Y x))
      (fun z => Coffer.flat (p' z) (Y' z)) := by
    refine ⟨P.zero', P.mono P.one (by decide), ?_, ?_, ?_⟩
    · simp only [Coffer.di, Coffer.flat_root]
      exact P.mono ha.di (by decide)
    · simp only [Coffer.di, Coffer.flat_root]
      exact ha.unit
    · intro I hi
      simp only [Coffer.flat_jet]
      exact plane P ha hi (hy I hi)

  have out := h.discount hd
  have dir (i) : P.HasDir L (fun x => direction (p x) (Y x) i)
      (fun z => direction (p' z) (Y' z) i) := by
    intro I hi
    simp only [dir_part]
    apply plane P ha hi (k := 1)
    split
    · exact hy I hi
    · exact fun _ _ => P.zero'
  constructor
  · have hc := out.density
    simp only [Coffer.flat_density] at hc
    intro i j
    have n := P.neg (hc i j)
    simpa only [Matrix.neg_apply, ← Pi.neg_def, neg_neg] using n
  · have n := out.lagr
    simp only [Coffer.flat_lagr] at n
    simpa only [← Pi.neg_def, neg_neg] using P.neg n
  · intro i a
    simp only [flux_read]
    exact P.neg (out.boundary (dir i) a)

theorem step (ha : Across P.empty L g g' p p') (T : Finset σ) (hi : I ⊆ L)
    (head : ∀ x, Y x ∅ = g x) (head' : ∀ z, Y' z ∅ = g' z)
    (hy : ∀ J, J ⊆ I → P.mat J (purse T J + 1) (fun x => Y x J) (fun z => Y' z J)) :
    Step P I (purse T I + 200) p p' Y Y' := by
  have base : Across (funded P T).empty I (fun x => Y x ∅) (fun z => Y' z ∅) p p' := by
    have lifting : ∀ {k a b}, P.empty.r k a b → (funded P T).empty.r k a b :=
      fun e => P.mono e (Nat.le_add_left ..)
    rw [funext head, funext head']
    exact ⟨fun i j => lifting (ha.metric i j), lifting ha.di, lifting ha.unit,
      fun i h i' => lifting (ha.momenta i (hi h) i')⟩
  have q := step0 (funded P T) (discount P T) (Y := Y) (Y' := Y') base hy
  exact ⟨q.current, q.action, q.flux⟩

/-! ## Build price -/

variable {h : X → σ → M R} {h' : Z → σ → M S}
variable {v : X → Finset σ → V R} {v' : Z → Finset σ → V S}
variable {D : Set (Finset σ)}

abbrev Leaves (P : Bill σ (X → R) (Z → S)) (L : Finset σ)
    (h : X → σ → M R) (h' : Z → σ → M S) :=
  ∀ i ∈ L, P.mat {i} 1 (fun x => h x i) (fun z => h' z i)

/-- The self-funding recursion estimate. -/
theorem built (ha : Across P.empty L g g' p p') (hh : Leaves P L h h')
    (hd : AcrossHard P.empty L g g' p p' D) (hv : AcrossGauge P.empty L v v' D)
    (I) (hi : I ⊆ L) :
    P.mat I (credit I + 1)
      (fun x => build (g x) (p x) (h x) D (v x) I)
      (fun z => build (g' z) (p' z) (h' z) D (v' z) I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    cases I using by_count with
    | empty =>
      simp only [build_empty, credit_empty, Nat.zero_add]
      exact ha.metric
    | single i =>
      simp only [build_singleton]
      exact monoMat P (hh i (singleton_subset_iff.mp hi)) (Nat.le_add_left ..)
    | many I hn =>
      by_cases hm : I ∈ D
      · have step' := step P ha I hi
          (Y := fun x => bud (build (g x) (p x) (h x) D (v x)) I)
          (Y' := fun z => bud (build (g' z) (p' z) (h' z) D (v' z)) I)

          (fun x => by rw [bud_strict (empty_ssubset.mpr (manyNE hn)), build_empty])
          (fun z => by rw [bud_strict (empty_ssubset.mpr (manyNE hn)), build_empty])
          (by
            intro J hj
            rcases subset_iff_ssubset_or_eq.mp hj with hs | rfl
            · simp only [bud_strict hs, purse_away (ne_of_lt hs)]
              exact ih J hs (hj.trans hi)
            · simp only [bud_self]
              exact fun _ _ => P.zero')
        simp only [build_in hn hm]
        exact monoMat P (prop P ha.metric (momVec P ha hi)
          (hv I hi hm hn) (hd I hi hm hn) step'.current)
          (by rw [← purse_peak (manyNE hn)]; omega)
      · simp only [build_out hn hm]
        exact fun _ _ => P.zero'

theorem output (ha : Across P.empty L g g' p p')
    (head : ∀ x, Y x ∅ = g x) (head' : ∀ z, Y' z ∅ = g' z)
    (hy : ∀ J, J ⊆ L → P.mat J (credit J + 1) (fun x => Y x J) (fun z => Y' z J)) :
    Step P L (credit L + 200) p p' Y Y' := by
  rw [← purse_full]
  exact step P ha _ Subset.rfl head head' (fun J hj => by rw [purse_full]; exact hy J hj)

theorem built_output (ha : Across P.empty L g g' p p') (hh : Leaves P L h h')
    (hd : AcrossHard P.empty L g g' p p' D) (hv : AcrossGauge P.empty L v v' D) :
    Step P L (credit L + 200) p p'
      (fun x => build (g x) (p x) (h x) D (v x))
      (fun z => build (g' z) (p' z) (h' z) D (v' z)) :=
  output P ha (fun _ => build_empty ..) (fun _ => build_empty ..) (built P ha hh hd hv)

omit [Finite σ] [Solo.FolioTheory] in
theorem margin (L : Finset σ) : credit L + 300 ≤ fee L := by unfold fee credit; omega

variable {u : X → V R} {u' : Z → V S}

omit [Finite σ] [Solo.FolioTheory] in
private theorem evalQuad (hu : vec P.empty 1 u u') (hg : P.mat I k g g') :
    P.r I (1 + (k + 1)) (fun x => u x ⬝ᵥ (g x *ᵥ u x)) (fun z => u' z ⬝ᵥ (g' z *ᵥ u' z)) := by
  unfold Matrix.mulVec dotProduct
  exact sum_apply P (fun i _ => mulL P (hu i)
    (sum_apply P (fun j _ => mulR P (hg i j) (hu j))))

theorem optic_price (ha : Across P.empty L g g' p p') (hh : Leaves P L h h')
    (hd : AcrossHard P.empty L g g' p p' Set.univ) (hu : vec P.empty 1 u u')
    (hr : AcrossGauge P.empty L
      (fun x => ray (p x) (u x)) (fun z => ray (p' z) (u' z)) {I | I ⊂ L})
    (hn : 2 ≤ L.card) :
    P.r L (fee L)
      (fun x => optic (g x) (p x) (h x) (u x) L)
      (fun z => optic (g' z) (p' z) (h' z) (u' z) L) := by
  have ht := (built_output P ha hh (fun I hi _ => hd I hi trivial) hr).current
  have hp := prop P ha.metric (momVec P ha Subset.rfl)
    (v := fun _ => 0) (v' := fun _ => 0) (fun _ => P.zero')
    (hd L Subset.rfl trivial hn) ht
  unfold optic tip
  exact P.mono (P.neg (evalQuad P hu hp)) (le_trans (by omega) (margin L))

/-! ## Regularity contracts -/

variable {Q : EE.Rel (X → R) (Z → S)}

private theorem across (ha : Across Q L g g' p p')
    (head : ∀ x, Y x ∅ = g x) (head' : ∀ z, Y' z ∅ = g' z)
    (hy : ∀ J, J ⊆ L → mat Q (credit J + 1) (fun x => Y x J) (fun z => Y' z J)) :
    AcrossOutput Q L p p' Y Y' := by
  have t := output (Bill.ofRel Q) (g := g) (g' := g') (p := p) (p' := p') (L := L)
    (Y := Y) (Y' := Y') ha head head' hy
  have h := margin L
  exact ⟨fun i j => Q.mono (hy L Subset.rfl i j) (by omega),
    fun i j => Q.mono (t.current i j) (by omega),
    Q.mono t.action (by omega),
    fun i j => Q.mono (t.flux i j) (by omega)⟩

theorem acrossOutput (ha : Across Q L (fun x => Y x ∅) (fun z => Y' z ∅) p p')
    (hy : ∀ I, I ⊆ L → mat Q 1 (fun x => Y x I) (fun z => Y' z I)) :
    AcrossOutput Q L p p' Y Y' :=
  across ha (fun _ => rfl) (fun _ => rfl)
    (fun I hi a b => Q.mono (hy I hi a b) (Nat.le_add_left ..))

theorem acrossBuild (ha : Across Q L g g' p p') (hh : AcrossInputs Q L h h')
    (hd : AcrossHard Q L g g' p p' D) (hv : AcrossGauge Q L v v' D) :
    AcrossOutput Q L p p'
      (fun x => build (g x) (p x) (h x) D (v x))
      (fun z => build (g' z) (p' z) (h' z) D (v' z)) :=
  across ha (fun _ => build_empty ..) (fun _ => build_empty ..)
    (built (Bill.ofRel Q) ha hh hd hv)

theorem acrossOptic (ha : Across Q L g g' p p') (hh : AcrossInputs Q L h h')
    (hd : AcrossHard Q L g g' p p' Set.univ) (hu : vec Q 1 u u')
    (hr : AcrossGauge Q L (fun x => ray (p x) (u x)) (fun z => ray (p' z) (u' z)) {I | I ⊂ L})
    (hn : 2 ≤ L.card) :
    Q.r (fee L)
      (fun x => optic (g x) (p x) (h x) (u x) L)
      (fun z => optic (g' z) (p' z) (h' z) (u' z) L) :=
  optic_price (Bill.ofRel Q) ha hh hd hu hr hn

end Rates
end

section
namespace Rates

open scoped Matrix Classical
open Finset
open Solo (Bill)

/-! ## Multilinearity via squarefree relations

Hold all legs fixed except the input on one leg. We test whether
three expressions automatically agree off that leg, and satisfy the
desired linear relation at labels containing it. In disjoint label
products only one factor can see that leg.
-/

variable {R σ : Type} [Field R]

def Test (i : σ) (s t : R) (I : Finset σ) (a b c : R) : Prop :=
  (i ∉ I → a = c ∧ b = c) ∧ (i ∈ I → c = s * a + t * b)

section
variable {i : σ} {s t : R} {I J : Finset σ} {a b c a' b' c' : R}

theorem Test.const : Test i s t ∅ a a a :=
  ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩

theorem Test.zero : Test i s t I 0 0 0 := by simp [Test]

theorem Test.add (h : Test i s t I a b c) (h' : Test i s t I a' b' c') :
    Test i s t I (a + a') (b + b') (c + c') := by
  constructor
  · intro hi
    obtain ⟨rfl, rfl⟩ := h.1 hi
    obtain ⟨rfl, rfl⟩ := h'.1 hi
    exact ⟨rfl, rfl⟩
  · intro hi
    rw [h.2 hi, h'.2 hi, mul_add, mul_add, add_add_add_comm]

theorem Test.neg (h : Test i s t I a b c) : Test i s t I (-a) (-b) (-c) := by
  constructor
  · intro hi
    obtain ⟨rfl, rfl⟩ := h.1 hi
    exact ⟨rfl, rfl⟩
  · intro hi
    rw [h.2 hi, mul_neg, mul_neg, neg_add]

theorem Test.mul [DecidableEq σ] (h : Test i s t I a b c) (h' : Test i s t J a' b' c')
    (hd : Disjoint I J) : Test i s t (I ∪ J) (a * a') (b * b') (c * c') := by
  constructor
  · intro hi
    obtain ⟨rfl, rfl⟩ := h.1 fun e => hi (mem_union_left _ e)
    obtain ⟨rfl, rfl⟩ := h'.1 fun e => hi (mem_union_right _ e)
    exact ⟨rfl, rfl⟩
  · intro hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨rfl, rfl⟩ := h'.1 (disjoint_left.mp hd hi)
      rw [h.2 hi, add_mul, mul_assoc, mul_assoc]
    · obtain ⟨rfl, rfl⟩ := h.1 (disjoint_left.mp hd.symm hi)
      rw [h'.2 hi, mul_add, mul_left_comm _ s, mul_left_comm _ t]

end

variable [CharZero R]

def linearBill (i : σ) (s t : R) : Bill σ (Bool → R) (Unit → R) where
  r I _ f z := Test i s t I (f false) (f true) (z ())
  mono h _ := h
  zero _ := Test.zero
  one := Test.const
  half := Test.const
  add := Test.add
  neg := Test.neg
  mul hd h h' := Test.mul h h' hd

variable [Finite σ]
variable (g : M R) (p : σ → V R)
variable (L : Finset σ) (D : Set (Finset σ)) (v : Finset σ → V R)

structure Laws (a b c : σ → M R) (s t : R) : Prop where
  field : build g p c D v L = s • build g p a D v L + t • build g p b D v L
  current : current p (build g p c D v) L =
    s • current p (build g p a D v) L + t • current p (build g p b D v) L
  action : action p (build g p c D v) L =
    s • action p (build g p a D v) L + t • action p (build g p b D v) L
  optic (u) (hn : 2 ≤ L.card) :
    optic g p c u L = s • optic g p a u L + t • optic g p b u L

variable [Solo.FolioTheory]

theorem laws {a b c : σ → M R} {i : σ} (hi : i ∈ L) {s t : R}
    (he : c i = s • a i + t • b i)
    (hoff : ∀ j ∈ L, j ≠ i → a j = c j ∧ b j = c j) :
    Laws g p L D v a b c s t := by
  let P := linearBill i s t
  let F : Bool → σ → M R := fun e => if e then b else a
  have ha : Across P.empty L (fun _ => g) (fun _ => g) (fun _ => p) (fun _ => p) :=
    ⟨fun _ _ => Test.const, Test.const, Test.const, fun _ _ _ => Test.const⟩

  have hh : Leaves P L F (fun _ => c) := by
    intro j hj r k
    change Test i s t {j} (a j r k) (b j r k) (c j r k)
    constructor
    · intro hn
      obtain ⟨ha', hb'⟩ := hoff j hj (by rintro rfl; exact hn (mem_singleton_self _))
      rw [ha', hb']
      exact ⟨rfl, rfl⟩
    · intro hm
      obtain rfl := mem_singleton.mp hm
      rw [he]
      rfl
  have hd D' : AcrossHard P.empty L (fun _ => g) (fun _ => g) (fun _ => p) (fun _ => p) D' :=
    fun _ _ _ _ => Test.const
  have hv : AcrossGauge P.empty L (fun _ => v) (fun _ => v) D :=
    fun _ _ _ _ _ => Test.const
  have h := built_output P ha hh (hd D) hv
  -- rewrite the inputs in these four goals so they occur literally as F false, F true
  have f : a = F false := rfl
  have f' : b = F true := rfl
  rw [f, f']
  exact ⟨Matrix.ext fun r k => (built P ha hh (hd D) hv L Subset.rfl r k).2 hi,
    Matrix.ext fun r k => (h.current r k).2 hi, h.action.2 hi,
    fun u hn => (optic_price P ha hh (hd _) (u := fun _ => u) (u' := fun _ => u)
      (fun _ => Test.const) (fun _ _ _ _ _ => Test.const) hn).2 hi⟩

omit [Solo.FolioTheory] in
private theorem local_agree {a b : σ → M R} (he : ∀ i ∈ L, a i = b i) (I) (hi : I ⊆ L) :
    build g p a D v I = build g p b D v I :=
  build_congr (fun i h => he i (hi h)) (fun _ _ => Iff.rfl)

theorem multi_action : Multi R L (fun h => action p (build g p h D v) L) :=
  ⟨fun he => (outputs_congr (fun _ _ => rfl) (local_agree g p L D v he)).2.1,
    fun hi _ _ he hoff => (laws g p L D v hi he hoff).action⟩

theorem treeFacts : TreeFacts g p L where
  multi_build D v :=
    ⟨fun he => local_agree g p L D v he L Subset.rfl,
      fun hi _ _ he hoff => (laws g p L D v hi he hoff).field⟩
  multi_current D v :=
    ⟨fun he => current_congr p (local_agree g p L D v he),
      fun hi _ _ he hoff => (laws g p L D v hi he hoff).current⟩
  multi_action D v := multi_action g p L D v
  multi_amp := by unfold amp; exact multi_action g p L (channel L) 0
  multi_optic u hn :=
    ⟨fun he => by
        dsimp only [optic, tip]
        rw [current_congr p (local_agree g p L {I | I ⊂ L} (ray p u) he)],
      fun hi _ _ he hoff => (laws g p L Set.univ 0 hi he hoff).optic u hn⟩
  embed_amp e _ _ _ hp hh := by
    symm
    exact amp_match g e (fun i h => (hp i h).symm) (fun i h => (hh i h).symm)

end Rates
end

/-!
# Boundaries of interaction trees

Completes the assembly of `Tree.Theory`. Then uses it to prove cut
factorization (`Split`) and soft law (`Soft`), F supplement A3.
We approach a pole where particular channels go singular:
omit building at those channels for regularity; changes when putting
them back are controlled by
* single-label Ward identity (for the split approached by the
  conserving, on-shell amplitude);
* decomposition into stresses (for a hard group with softly
  unbalanced total momentum).
-/

open scoped Matrix Classical Topology
open Finset Filter

section

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

theorem fieldFacts [EE.Theory] [Solo.FolioTheory]
    (p : σ → V R) {Y : Finset σ → M R} {L} (hy : FieldOK Y L) :
    FieldFacts p Y L where
  current_empty he := by subst L; exact current_empty
  symm := current_symm hy p
  singleton he := by subst L; exact current_singleton hy
  conserved := current_conserved hy
  change_top hn _ hz e := change_top hn hy hz e p
  ward hi := ward hy hi
  missing hi := missing hy hi
  opposite hn e hm hi hj := by
    subst L
    apply Couple.opposite hn hm hy.metric hi hj.symm
    rw [EE.gaugeSymbol, hj.trace, hj.transverse, mul_zero, zero_smul, sub_self]

end

theorem makeTheory [EE.Theory] [SW.Theory] [Solo.FolioTheory] : Theory where
  fieldFacts := fieldFacts
  inputFacts := inputFacts
  shellFacts hx _ := shellFacts hx
  treeFacts g p L := Rates.treeFacts g p L
  pullFacts hf hy hy' := Transform.pull hf.ne_factor hf.det_ne hy hf.covector hy'
  frameFacts hf _ _ hs := Transform.frameFacts hf hs
  acrossOutput := Rates.acrossOutput
  acrossBuild := Rates.acrossBuild
  acrossOptic ha hh hd _ _ := Rates.acrossOptic ha hh hd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tree.Proof.makeTheory

variable {σ : Type}

/-! ## Shared algebraic preparations -/

structure Rim (D : Set (Finset σ)) (I : Finset σ) : Prop where
  many : 2 ≤ I.card
  out : I ∉ D
  inside : ∀ J, J ⊂ I → J ∈ D

section
variable {R : Type} [Field R] [CharZero R] [Finite σ]
  {g : M R} {p : σ → V R} {h : σ → M R} {v : Finset σ → V R}
  {D D' : Set (Finset σ)} {I : Finset σ}

theorem build_pair (hd : IsLowerSet D) (hd' : IsLowerSet D') (hi : I ∈ D ↔ I ∈ D') :
    build g p h D v I = build g p h D' v I := by
  cases I using by_count with
  | empty => simp
  | single => simp
  | many I hn =>
    by_cases hm : I ∈ D
    · exact build_congr (fun _ _ => rfl)
        (fun _ hj => iff_of_true (hd hj hm) (hd' hj (hi.mp hm)))
    · rw [build_out hn hm, build_out hn (hi.not.mp hm)]

theorem Rim.source (hi : Rim D I) :
    current p (build g p h D v) I = tip g p h v I := by
  apply current_congr
  intro J hj
  refine build_congr (fun _ _ => rfl) ?_
  intro K hk
  rcases subset_iff_ssubset_or_eq.mp (hk.trans hj) with e | rfl
  · exact iff_of_true (hi.inside _ e) e
  · exact iff_of_false hi.out (by simp)

theorem build_tip (hd : IsLowerSet D) (hi : I ∈ D) (hn : 2 ≤ I.card) :
    build g p h D v I = propagator g (mom p I) (v I) (tip g p h v I) := by
  rw [build_in hn hi]
  apply congrArg
  apply current_congr
  intro J hj
  rcases subset_iff_ssubset_or_eq.mp hj with hj' | rfl
  · rw [bud_strict hj']
    exact build_pair hd strict_lower (iff_of_true (hd hj hi) hj')
  · rw [bud_self, build_out hn (by simp)]

end

/-! ## Shared limit preparations -/

namespace Limits
variable {R X : Type} [NormedField R] [CharZero R] {l : Filter X}

variable {A B : X → M R} {A₀ B₀ : M R}
variable {p : X → σ → V R} {p₀ : σ → V R}

section
omit [CharZero R]

theorem tmat :
    Tendsto A l (𝓝 A₀) ↔ ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (A₀ i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem tpair (ha : Tendsto A l (𝓝 A₀)) (hb : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x => EE.pair (A x) (B x)) l (𝓝 (EE.pair A₀ B₀)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    (tmat.mp ha _ _).mul (tmat.mp hb _ _)

theorem tdot {a b : X → V R} {a₀ b₀ : V R} (g : M R)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => dot g (a x) (b x)) l (𝓝 (dot g a₀ b₀)) := by
  simp only [dot, Matrix.mulVec, dotProduct]
  refine tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp ha _).mul ?_
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hb j)

theorem tmom (hp : Tendsto p l (𝓝 p₀)) (I) :
    Tendsto (fun x => mom (p x) I) l (𝓝 (mom p₀ I)) :=
  tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hp i

theorem tsq (hp : Tendsto p l (𝓝 p₀)) (g : M R) (I) :
    Tendsto (fun x => sq g (mom (p x) I)) l (𝓝 (sq g (mom p₀ I))) := by
  unfold sq
  exact tdot g (tmom hp I) (tmom hp I)

end

theorem trev (g : M R) (ha : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun x => revLower g (A x)) l (𝓝 (revLower g A₀)) := by
  have hc : Tendsto (fun _ => g) l (𝓝 g) := tendsto_const_nhds
  unfold revLower
  exact ((hc.mul ha).mul hc).sub ((tendsto_const_nhds.mul (tpair hc ha)).smul hc)

def converge (l : Filter X) : EE.Rel (X → R) (Unit → R) where
  r _ f g := Tendsto f l (𝓝 (g ()))
  mono h _ := h
  add := Tendsto.add
  mul := Tendsto.mul
  neg := Tendsto.neg
  zero := tendsto_const_nhds
  one := tendsto_const_nhds
  half := tendsto_const_nhds

theorem across (g : M R) (hp : Tendsto p l (𝓝 p₀)) (L) :
    Across (converge l) L (fun _ => g) (fun _ => g) p (fun _ => p₀) where
  metric _ _ := tendsto_const_nhds
  di := tendsto_const_nhds
  unit := tendsto_const_nhds
  momenta i _ a := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp i) a

/-- A recipe regular through a label. -/
structure Regular (l : Filter X) (g : M R) (p : X → σ → V R) (p₀ : σ → V R)
    (h : X → σ → M R) (h₀ : σ → M R) (v : X → Finset σ → V R) (v₀ : Finset σ → V R)
    (L : Finset σ) (D : Set (Finset σ)) : Prop where
  momentum : Tendsto p l (𝓝 p₀)
  waves : Tendsto h l (𝓝 h₀)
  hard : Hard g p₀ L D
  gauge : ∀ I, I ⊆ L → I ∈ D → 2 ≤ I.card → Tendsto (fun x => v x I) l (𝓝 (v₀ I))

namespace Regular

variable [Finite σ] [Theory]
  {L : Finset σ} {D : Set (Finset σ)}
  {h : X → σ → M R} {h₀ : σ → M R}
  {v : X → Finset σ → V R} {v₀ : Finset σ → V R} {g : M R}
  (r : Regular l g p p₀ h h₀ v v₀ L D)
include r

theorem output {J} (hj : J ⊆ L) :
    AcrossOutput (converge l) J p (fun _ => p₀)
      (fun x => build g (p x) (h x) D (v x)) (fun _ => build g p₀ h₀ D v₀) :=
  (across g r.momentum J).acrossBuild
    (fun i _ => tmat.mp (tendsto_pi_nhds.mp r.waves i))
    (fun I hi hd hn => (tsq r.momentum g I).inv₀ (r.hard I (hi.trans hj) hd hn))
    (fun I hi hd hn => tendsto_pi_nhds.mp (r.gauge I (hi.trans hj) hd hn))

theorem taction :
    Tendsto (fun x => action (p x) (build g (p x) (h x) D (v x)) L) l
      (𝓝 (action p₀ (build g p₀ h₀ D v₀) L)) :=
  (r.output Subset.rfl).action

theorem tcurrent {I} (hi : I ⊆ L) :
    Tendsto (fun x => current (p x) (build g (p x) (h x) D (v x)) I) l
      (𝓝 (current p₀ (build g p₀ h₀ D v₀) I)) :=
  tmat.mpr (r.output hi).current

theorem ttip {I} (hi : I ⊆ L) (rim : Rim D I) :
    Tendsto (fun x => tip g (p x) (h x) (v x) I) l (𝓝 (tip g p₀ h₀ v₀ I)) := by
  simpa only [rim.source] using r.tcurrent hi

end Regular

variable [Theory]

theorem stress (g : M R)
    {k q : X → V R} {k₀ q₀ : V R}
    (hk : Tendsto k l (𝓝 k₀)) (hq : Tendsto q l (𝓝 q₀))
    (ha : Tendsto A l (𝓝 A₀)) (hb : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x => Couple.stress g (k x) (q x) (A x) (B x)) l
      (𝓝 (Couple.stress g k₀ q₀ A₀ B₀)) := by
  let p := fun x (i : Bool) => if i then q x else k x
  let p₀ := fun (i : Bool) => if i then q₀ else k₀
  have hp : Tendsto p l (𝓝 p₀) := tendsto_pi_nhds.mpr (by rintro (_|_); exact hk; exact hq)
  have hy (I) :
      Tendsto (fun x => Couple.waves g (A x) (B x) I) l (𝓝 (Couple.waves g A₀ B₀ I)) := by
    unfold Couple.waves
    split_ifs
    · exact tendsto_const_nhds
    · exact ha
    · exact hb
    · exact tendsto_const_nhds
  have hw : AcrossOutput (converge l) {false, true} p (fun _ => p₀)
      (fun x => Couple.waves g (A x) (B x)) (fun _ => Couple.waves g A₀ B₀) := by
    refine Theory.acrossOutput ?_ (fun I _ => tmat.mp (hy I))
    simpa only [Couple.waves, ite_true] using across g hp {false, true}
  exact tmat.mpr hw.current

end Limits
open Limits

/-! ## Isolated split

The action pole at a regular split is the exchange term. To see
the *single* pole cleanly, use partial solutions. Starting from the
regular field (omitting both sides and larger labels), build at just
one side; that's already enough to compute the amplitude.
-/

namespace Split
variable [DecidableEq σ]

/-- A partition $L = I \sqcup J$, at least two legs on each side. -/
structure Partition (L I J : Finset σ) : Prop where
  left : I ⊆ L
  right : J ⊆ L
  manyL : 2 ≤ I.card
  manyR : 2 ≤ J.card
  complL : L \ I = J
  complR : L \ J = I

def safe (L I J : Finset σ) : Set (Finset σ) :=
  {T | T ∈ channel L ∧ ¬ I ⊆ T ∧ ¬ J ⊆ T}

variable {L I J : Finset σ}

omit [DecidableEq σ] in
theorem lower : IsLowerSet (safe L I J) :=
  fun _ _ he h => ⟨channel_lower he h.1, fun hi => h.2.1 (hi.trans he),
    fun hj => h.2.2 (hj.trans he)⟩

omit [DecidableEq σ] in
theorem swap : safe L I J = safe L J I :=
  Set.ext fun _ => and_congr_right fun _ => and_comm

namespace Partition
variable (s : Partition L I J)
include s

theorem symm : Partition L J I :=
  ⟨s.right, s.left, s.manyR, s.manyL, s.complR, s.complL⟩

theorem channelL : I ∈ channel L := by
  rw [← s.complR]
  exact compl_channel s.right s.manyR

theorem size : 4 ≤ L.card :=
  le_trans (Nat.add_le_add_right s.manyL 2) s.channelL.2

theorem left_rim : Rim (safe L I J) I where
  many := s.manyL
  out h := h.2.1 Subset.rfl
  inside T ht := by
    refine ⟨channel_lower ht.1 s.channelL, ht.2, fun hj => ?_⟩
    obtain ⟨j, hm⟩ := manyNE s.manyR
    have he : j ∈ L \ I := by rwa [s.complL]
    exact (mem_sdiff.mp he).2 (ht.1 (hj hm))

theorem right_rim : Rim (safe L I J) J := by
  rw [swap]
  exact s.symm.left_rim

theorem lower_insert : IsLowerSet (insert I (safe L I J)) := by
  intro T U he hm
  rcases hm with e | hm
  · subst_vars
    rcases subset_iff_ssubset_or_eq.mp he with h | h
    · exact Or.inr (s.left_rim.inside _ h)
    · exact Or.inl h
  · exact Or.inr (lower he hm)

theorem small {T : Finset σ} (ht : T ⊆ L) (hn : T.card ≤ 1) : T ∈ safe L I J := by
  have := s.size
  refine ⟨⟨ht, by omega⟩, ?_, ?_⟩
  · exact fun h => (by decide : ¬ 2 ≤ 1) ((s.manyL.trans (card_le_card h)).trans hn)
  · exact fun h => (by decide : ¬ 2 ≤ 1) ((s.manyR.trans (card_le_card h)).trans hn)

theorem cover : Cover L (insert I (safe L I J)) := by
  intro T ht
  by_cases hi : I ⊆ T
  · rcases subset_iff_ssubset_or_eq.mp hi with hi' | e
    · refine Or.inr (Or.inr (s.right_rim.inside _ ?_))
      rw [← s.complL]; exact complement_strict hi' ht
    · exact Or.inl (Or.inl e.symm)
  by_cases hj : J ⊆ T
  · rcases subset_iff_ssubset_or_eq.mp hj with hj' | rfl
    · refine Or.inr (Or.inr (s.left_rim.inside _ ?_))
      rw [← s.complR]; exact complement_strict hj' ht
    · exact Or.inr (Or.inl s.complR)
  by_cases hn : T.card + 2 ≤ L.card
  · exact Or.inl (Or.inr ⟨⟨ht, hn⟩, hi, hj⟩)
  · refine Or.inr (Or.inr (s.small sdiff_subset ?_))
    rw [card_sdiff_of_subset ht]; omega

section
variable {R : Type} [Field R] [CharZero R] [Finite σ] [Theory]
  {g : M R} {p : σ → V R} {h : σ → M R}

theorem on_insert (hx : Shell g p h L) :
    action p (build g p h (insert I (safe L I J)) 0) L = amp g p h L := by
  have hard : Hard g p L (insert I (safe L I J)) := by
    intro T ht hm
    apply hx.hard T ht
    rcases hm with e | hm
    · rw [e]; exact s.channelL
    · exact hm.1
  exact (hx.shellFacts ((by decide : 3 ≤ 4).trans s.size)).partial_solution
    (built_field hx.toInputs) (build_empty ..) (fun _ _ => build_singleton ..) s.lower_insert
    (hx.toInputs.inputFacts.solve s.lower_insert hard _) s.cover

theorem pole [EE.Theory] (hx : Shell g p h L) :
    sq g (mom p I) * amp g p h L =
      sq g (mom p I) * action p (build g p h (safe L I J) 0) L -
        EE.pair (revLower g (tip g p h 0 I)) (tip g p h 0 J) := by
  have agree (T) (_ : T ⊆ L) (hne : T ≠ I) :
      build g p h (insert I (safe L I J)) 0 T = build g p h (safe L I J) 0 T :=
    build_pair s.lower_insert lower (by simp [hne])
  have e := single_change (built_field hx.toInputs) (built_field hx.toInputs)
    hx.conserve s.left (manyNE s.manyL) agree
  rw [s.on_insert hx, build_tip s.lower_insert (Set.mem_insert _ _) s.manyL,
    build_out s.manyL s.left_rim.out, sub_zero, s.complL, s.right_rim.source] at e
  have pr (H : M R) : propagator g (mom p I) 0 H =
      -(sq g (mom p I))⁻¹ • revLower g H := by simp [propagator]
  rw [Pi.zero_apply, pr, EE.smul_pair] at e
  have hn := hx.hard I s.left s.channelL s.manyL
  rw [sub_eq_iff_eq_add.mp e, mul_add, ← mul_assoc, mul_neg, mul_inv_cancel₀ hn,
    neg_one_mul, sub_eq_neg_add]

end

theorem limit [Theory] [EE.Theory]
    {R X : Type} [NormedField R] [CharZero R] [Finite σ] {l : Filter X}
    {g : M R} {p : X → σ → V R} {h : X → σ → M R} {p₀ h₀}
    (hp : Tendsto p l (𝓝 p₀)) (hh : Tendsto h l (𝓝 h₀))
    (ev : ∀ᶠ x in l, Shell g (p x) (h x) L)
    (zero : sq g (mom p₀ I) = 0)
    (only : ∀ S, S ⊆ L → 2 ≤ S.card → S.card + 2 ≤ L.card →
      S ≠ I → S ≠ J → sq g (mom p₀ S) ≠ 0) :
    Tendsto (fun x => sq g (mom (p x) I) * amp g (p x) (h x) L) l
      (𝓝 (-EE.pair (revLower g (tip g p₀ h₀ 0 I)) (tip g p₀ h₀ 0 J))) := by
  have r : Regular l g p p₀ h h₀ (fun _ => 0) 0 L (safe L I J) := by
    refine ⟨hp, hh, ?_, fun _ _ _ _ => tendsto_const_nhds⟩
    intro T ht hm hn
    exact only T ht hn hm.1.2 (by rintro rfl; exact hm.2.1 Subset.rfl)
      (by rintro rfl; exact hm.2.2 Subset.rfl)
  have ht := ((tsq hp g I).mul r.taction).sub
    (tpair (trev g (r.ttip s.left s.left_rim)) (r.ttip s.right s.right_rim))
  rw [zero, zero_mul, zero_sub] at ht
  exact ht.congr' (ev.mono fun x hx => (s.pole hx).symm)

end Partition
end Split

/-! ## Soft law

We study a hard group whose total momentum is $-tq$, for $t$ tending
to zero. Multiply its tip by $t$; this has a removable singularity
(`regularized`). The contributions in the limit come entirely from
the penultimate channels (one leg omitted); these yield stresses
computed on opposite waves. No on-shell assumption on the soft test.
-/

namespace Soft

variable [DecidableEq σ] {L : Finset σ}

theorem penultimate (hn : 3 ≤ L.card) {i} (hi : i ∈ L) :
    Rim (channel L) (L.erase i) where
  many := by rw [card_erase_of_mem hi]; omega
  out hm := by
    have he := hm.2
    rw [card_erase_of_mem hi] at he
    omega
  inside _ := erased_channel hi

omit [DecidableEq σ] in
theorem proper {I} (hm : I ∈ channel L) : I ⊂ L := by
  refine ⟨hm.1, fun e => ?_⟩
  have := card_le_card e
  have := hm.2
  omega

omit [DecidableEq σ] in
theorem masks {I} (hne : I.card + 1 ≠ L.card) :
    I ∈ {J | J ⊂ L} ↔ I ∈ channel L := by
  refine ⟨fun (hi : I ⊂ L) => ⟨hi.1, ?_⟩, proper⟩
  have := card_lt_card hi
  omega

theorem cases_strict {I} (hi : I ⊂ L) :
    I ∈ channel L ∨ ∃ i ∈ L, I = L.erase i := by
  by_cases hn : I.card + 1 = L.card
  · obtain ⟨i, hm, he⟩ := exists_of_ssubset hi
    right
    exact ⟨i, hm, eq_of_subset_of_card_le (subset_erase.mpr ⟨hi.1, he⟩)
      (by rw [card_erase_of_mem hm]; omega)⟩
  · exact Or.inl ((masks hn).mp hi)

variable [Finite σ]

section Algebra
variable {R : Type} [Field R] [CharZero R] (g : M R)

/-- Remaining denominator after cancelling a soft pole. -/
def gap (k : V R) (t : R) (q : V R) : R :=
  2 * dot g q k + t * sq g q

def project (k v : V R) (J : M R) : M R :=
  let P := 1 - Matrix.vecMulVec v k
  Pᵀ * revLower g J * P

variable (p : σ → V R) (h : σ → M R) (v : Finset σ → V R)

/-- Contribution of a penultimate propagator, after cancellation of its pole. -/
def term (L : Finset σ) (t : R) (q : V R) (i : σ) : M R :=
  let I := L.erase i
  Couple.stress g (p i) (mom p I) (h i)
    ((-(gap g (p i) t q)⁻¹) • project g (mom p I) (v I) (tip g p h v I))

def regularized (L : Finset σ) (t : R) (q : V R) : M R :=
  t • current p (build g p h (channel L) v) L + ∑ i ∈ L, term g p h v L t q i

variable {g p} {t : R} {q : V R}

omit [CharZero R] in
theorem dot_swap (hg : g.IsSymm) (k q : V R) :
    dot g k q = dot g q k := by
  rw [dot, dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hg.inv.eq,
    dotProduct_comm]

omit [CharZero R] [Finite σ] in
theorem gap_eq (hg : g.IsSymm) (hc : mom p L + t • q = 0)
    {i} (hi : i ∈ L) (hnull : sq g (p i) = 0) :
    sq g (mom p (L.erase i)) = t * gap g (p i) t q := by
  have hq : mom p (L.erase i) = -(p i + t • q) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc, mom, sum_erase_add _ _ hi]; exact hc
  rw [hq, sq, dot, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul]
  change sq g (p i) + t * dot g (p i) q + t * (dot g q (p i) + t * sq g q) = _
  rw [dot_swap hg (p i), hnull, gap]
  ring

theorem erase_prop (hg : g.IsSymm) (hc : mom p L + t • q = 0) (ht : t ≠ 0)
    (hn : 3 ≤ L.card) {i} (hi : i ∈ L) (hnull : sq g (p i) = 0) :
    let I := L.erase i
    t • (build g p h {J | J ⊂ L} v I - build g p h (channel L) v I) =
      (-(gap g (p i) t q)⁻¹) • project g (mom p I) (v I) (tip g p h v I) := by
  dsimp only
  have hr := penultimate hn hi
  rw [build_out hr.many hr.out, sub_zero, build_tip strict_lower (erase_ssubset hi) hr.many]
  dsimp only [propagator, project]
  rw [gap_eq hg hc hi hnull, smul_smul, mul_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

theorem decompose (hg : EE.IsMetric g) (hc : mom p L + t • q = 0) (ht : t ≠ 0)
    (hn : 3 ≤ L.card) (hnull : ∀ i ∈ L, sq g (p i) = 0) :
    t • tip g p h v L = regularized g p h v L t q := by
  have m : EE.IsMetric (build g p h {I | I ⊂ L} v ∅) := by simpa
  rw [regularized, tip, ← sub_eq_iff_eq_add', ← smul_sub, Couple.expose hn p m
    (fun _ _ hne => build_pair strict_lower channel_lower (masks hne))]
  apply sum_congr rfl
  intro i hi
  rw [build_empty, build_singleton, erase_prop h v hg.isSymm hc ht hn hi (hnull i hi)]
  rfl

omit [CharZero R] in
theorem gap_zero (g : M R) (k q : V R) :
    gap g k 0 q = 2 * dot g q k := by simp [gap]

variable [Theory] {h}

theorem tip_properties (hn : 3 ≤ L.card) (hx : Shell g p h L) {i} (hi : i ∈ L) :
    (tip g p h v (L.erase i)).IsSymm ∧ mom p (L.erase i) ᵥ* tip g p h v (L.erase i) = 0 := by
  rw [← (penultimate hn hi).source]
  have f := hx.toInputs.inputFacts
  have ok := ok_mono (f.field (channel L) v) (erase_subset i L)
  refine ⟨(ok.fieldFacts p).symm, (ok.fieldFacts p).conserved ?_⟩
  intro J hj
  exact f.solve channel_lower hx.hard v J (erased_channel hi hj).1 (erased_channel hi hj)

theorem at_zero (hn : 3 ≤ L.card) (hx : Shell g p h L)
    (hp : ∀ i ∈ L, Polar g (p i) (h i)) (W : M R) :
    EE.pair (regularized g p h v L 0 q) W = amp g p h L * softFactor g p L q W := by
  rw [regularized, zero_smul, zero_add, EE.sum_pair, softFactor, mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hs, hc⟩ := tip_properties v hn hx hi
  dsimp only [term, project]
  rw [Couple.residue hx.metric (Patch.mom_erase hx.conserve hi) (hp i hi) hs hc,
    gap_zero, EE.smul_pair, pair_outer, (hx.shellFacts hn).tip hi,
    neg_mul _ (amp ..), neg_neg, div_eq_inv_mul, mul_assoc]
  exact mul_left_comm ..

end Algebra

variable {R X : Type} [NormedField R] [CharZero R] {l : Filter X}

theorem tproject (g : M R) {k w : X → V R} {J : X → M R} {k₀ w₀ J₀}
    (hk : Tendsto k l (𝓝 k₀)) (hw : Tendsto w l (𝓝 w₀)) (hj : Tendsto J l (𝓝 J₀)) :
    Tendsto (fun x => project g (k x) (w x) (J x)) l (𝓝 (project g k₀ w₀ J₀)) := by
  let P (k w : V R) := 1 - Matrix.vecMulVec w k
  have hp : Tendsto (fun x => P (k x) (w x)) l (𝓝 (P k₀ w₀)) := by
    dsimp only [P]
    apply tendsto_const_nhds.sub
    refine tmat.mpr (fun i j => ?_)
    simpa only [Matrix.vecMulVec_apply] using
      (tendsto_pi_nhds.mp hw i).mul (tendsto_pi_nhds.mp hk j)
  have ht : Tendsto (fun x => (P (k x) (w x))ᵀ) l (𝓝 (P k₀ w₀)ᵀ) :=
    tmat.mpr (fun i j => tmat.mp hp j i)
  dsimp only [project]
  exact (ht.mul (trev g hj)).mul hp

structure Approach (l : Filter X) (g : M R)
    (p : X → σ → V R) (p₀ : σ → V R)
    (h : X → σ → M R) (h₀ : σ → M R)
    (v : X → Finset σ → V R) (v₀ : Finset σ → V R)
    (L : Finset σ) (t : X → R) (q : X → V R) (q₀ : V R) : Prop where
  size : 3 ≤ L.card
  momentum : Tendsto p l (𝓝 p₀)
  waves : Tendsto h l (𝓝 h₀)
  shell : Shell g p₀ h₀ L
  polar : ∀ i ∈ L, Polar g (p₀ i) (h₀ i)
  gauge : ∀ I, I ⊂ L → 2 ≤ I.card → Tendsto (fun x => v x I) l (𝓝 (v₀ I))
  soft : Tendsto q l (𝓝 q₀)
  sep : ∀ i ∈ L, dot g q₀ (p₀ i) ≠ 0
  scale : Tendsto t l (𝓝 0)
  ev : ∀ᶠ x in l, t x ≠ 0 ∧ mom (p x) L + t x • q x = 0 ∧
    ∀ i ∈ L, Polar g (p x i) (h x i)

namespace Approach

variable {g : M R} {p : X → σ → V R} {p₀ : σ → V R}
  {h : X → σ → M R} {h₀ : σ → M R}
  {v : X → Finset σ → V R} {v₀ : Finset σ → V R}
  {t : X → R} {q : X → V R} {q₀ : V R}
  (a : Approach l g p p₀ h h₀ v v₀ L t q q₀)
include a

section
omit [DecidableEq σ] [Finite σ]

theorem regular : Regular l g p p₀ h h₀ v v₀ L (channel L) :=
  ⟨a.momentum, a.waves, a.shell.hard, fun I _ hm => a.gauge I (proper hm)⟩

theorem tgap (i) :
    Tendsto (fun x => gap g (p x i) (t x) (q x)) l (𝓝 (gap g (p₀ i) 0 q₀)) := by
  unfold gap sq
  exact (tendsto_const_nhds.mul (tdot g a.soft (tendsto_pi_nhds.mp a.momentum i))).add
    (a.scale.mul (tdot g a.soft a.soft))

theorem gap_ne {i} (hi : i ∈ L) : gap g (p₀ i) 0 q₀ ≠ 0 := by
  rw [gap_zero]
  exact mul_ne_zero (by norm_num) (a.sep i hi)

end

theorem hard : ∀ᶠ x in l, Hard g (p x) L {I | I ⊂ L} := by
  unfold Hard
  let := Fintype.ofFinite σ
  refine eventually_all.mpr (fun I => eventually_all.mpr (fun hs =>
    eventually_all.mpr (fun hm => eventually_all.mpr (fun hn => ?_))))
  rcases cases_strict hm with hi | ⟨i, hi, rfl⟩
  · exact (tsq a.momentum g I).eventually_ne (a.shell.hard I hs hi hn)
  · filter_upwards [a.ev, (a.tgap i).eventually_ne (a.gap_ne hi)] with x hx he
    rw [gap_eq a.shell.metric.isSymm hx.2.1 hi (hx.2.2 i hi).null]
    exact mul_ne_zero hx.1 he

variable [Theory]

theorem tterm {i} (hi : i ∈ L) :
    Tendsto (fun x => term g (p x) (h x) (v x) L (t x) (q x) i)
      l (𝓝 (term g p₀ h₀ v₀ L 0 q₀ i)) := by
  dsimp only [term]
  have hk := tmom a.momentum (L.erase i)
  have hr := penultimate a.size hi
  refine stress g (tendsto_pi_nhds.mp a.momentum i) hk (tendsto_pi_nhds.mp a.waves i) ?_
  exact ((a.tgap i).inv₀ (a.gap_ne hi)).neg.smul
    (tproject g hk (a.gauge _ (erase_ssubset hi) hr.many)
      (a.regular.ttip (erase_subset i L) hr))

theorem tip_limit :
    Tendsto (fun x => t x • tip g (p x) (h x) (v x) L)
      l (𝓝 (regularized g p₀ h₀ v₀ L 0 q₀)) := by
  have ht : Tendsto (fun x => regularized g (p x) (h x) (v x) L (t x) (q x))
      l (𝓝 (regularized g p₀ h₀ v₀ L 0 q₀)) := by
    unfold regularized
    exact (a.scale.smul (a.regular.tcurrent Subset.rfl)).add
      (tendsto_finsetSum L fun _ hi => a.tterm hi)
  exact ht.congr' (a.ev.mono fun x hx => (decompose (h x) (v x) a.shell.metric
    hx.2.1 hx.1 a.size (fun i hi => (hx.2.2 i hi).null)).symm)

theorem limit {W : X → M R} {W₀} (hW : Tendsto W l (𝓝 W₀)) :
    Tendsto (fun x => t x * EE.pair (tip g (p x) (h x) (v x) L) (W x)) l
      (𝓝 (amp g p₀ h₀ L * softFactor g p₀ L q₀ W₀)) := by
  rw [← at_zero v₀ a.size a.shell a.polar]
  simpa only [EE.smul_pair] using tpair a.tip_limit hW

end Approach
end Soft

theorem makeCuts [Theory] [EE.Theory] : Cuts where
  cut hi hi₂ hj₂ _ _ _ _ _ _ hp hh ev zero only :=
    Split.Partition.limit
      ⟨hi, sdiff_subset, hi₂, hj₂, rfl, Finset.sdiff_sdiff_eq_self hi⟩ hp hh ev zero only
  soft hn _ _ g p h p₀ h₀ hp hh shell polar q q₀ hq sep t ht ev v v₀ hv _ _ hW _ _ := by
    have a : Soft.Approach _ g p p₀ h h₀ v v₀ _ t q q₀ :=
      ⟨le_trans (by decide : 3 ≤ 4) hn, hp, hh, shell, polar, hv, hq, sep, ht, ev⟩
    exact ⟨a.hard, a.limit hW⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tree.Proof.makeCuts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Proof
