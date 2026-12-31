module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Lines
public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer.Beam
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Play
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Enlarge

/-!
# Imposing tests on panels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}


open scoped RealInnerProductSpace

variable {m : Mesh}

namespace Transverse

def Fee (g : Gap F) (M : F.Model) (k : F) (P e : Curve m) (cost : ℝ) :=
  g M.val k ≠ ⊤ ∧ (g M.val k).toReal = ‖P‖^2/2 - ⟪P,e⟫ + cost/2

lemma tighten {g : Gap F} {M₁ : F.Model} {k₁ k₂ k₃} {P e₁ e₂ e₃ : Curve m} {w₁ w₂ w₃}
    (hm : M ≤ M₁)
    (f₁ : Fee g M₁ k₁ P e₁ w₁) (f₂ : Fee g N k₂ P e₂ w₂) (f₃ : Fee g N k₃ P e₃ w₃)
    (h : g k₁ k₂ = 0) (h₂ : k₂ ≤ N.val) (h₃ : k₃ ≤ k₂) :
    Budgeted g M (k₁ ⊓ k₃) P (e₁+e₃-e₂) (w₁+w₃-w₂) := by
  have b : g M.val (k₁ ⊓ k₃) ≤ g M₁.val k₁ + g k₂ k₃ := by
    rw [g.split _ inf_le_left]
    refine add_le_add (g.mono_left hm) ?_
    rw [inf_comm k₁,g.inf_diag]
    exact (g.mono_left inf_le_right).trans (g.mono_left_zero h)
  have fin : g k₂ k₃ ≠ ⊤ := ne_top_of_le_ne_top f₃.1 (g.mono_left h₂)
  have pair := ENNReal.add_ne_top.mpr ⟨f₁.1,fin⟩
  refine ⟨ne_top_of_le_ne_top pair b,(ENNReal.toReal_mono pair b).trans ?_⟩
  rw [ENNReal.toReal_add f₁.1 fin,f₁.2,inner_sub_right,inner_add_right]
  have e := congrArg ENNReal.toReal (g.add h₂ h₃)
  rw [ENNReal.toReal_add f₂.1 fin,f₂.2,f₃.2] at e
  exact le_of_eq (by linear_combination e)

variable {z : PhasePair G p} {u : B.D} {X Y P : Curve m}

variable (F) in
def check (z : PhasePair G p) (d) (X P : Curve m) :=
  polygon p (P - (X - B.footCurve m z d)) (F.line d).val

lemma check_eq (z : PhasePair G p) (d) (X P : Curve m) :
    check F z d X P = (F.line d).val ⊓
      ⨅ s : m.Index, beacon F z s.val d (P.eval s.val - X.eval s.val) := by
  simp [check,polygon,Surface.footCurve,beacon,cone,
    sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

lemma check_mono (h : ∀ s : m.Index, X.eval s.val ≤ Y.eval s.val) :
    check F z d X P ≤ check F z d Y P := by
  rw [check_eq,check_eq]
  exact inf_le_inf_left _ (iInf_mono fun s => F.triangle_anti _ _
    (add_le_add_left (sub_le_sub_left (h s) _) _) _)

lemma zero_inf {L : Type*} [CompleteLattice L] {I : Type*} [Fintype I]
    (g : Gap L) {x} {f : I → L} (h : ∀ i, g x (f i) = 0) : g x (⨅ i, f i) = 0 := by
  classical
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset I) using Finset.induction_on <;> simp_all

lemma Current.sync_check [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] (k : Current R p L)
    (hd : Clasp d) (hu : Clasp u) (h : d ≤ u)
    (le : ∀ s : m.Index, X.eval s.val ≤ Y.eval s.val) :
    ∀ᵐ z ∂legMeasure G p, ∀ P,
      R.j p z (check F z d X P) (check F z u Y P) = 0 := by
  filter_upwards [k.sync hd hu h] with z sync P
  let g := R.j p z
  refine g.zero_trans (g.zero (check_mono le)) ?_
  rw [check_eq,check_eq]
  refine g.inf_zero.mpr ⟨g.zero (inf_le_left.trans (show (F.line d).val ≤ (F.line u).val from
    F.line_mono h)),zero_inf g fun s => ?_⟩
  exact g.zero_trans (g.zero (inf_le_right.trans (iInf_le _ s))) (sync s.pos _)

end Transverse

open Transverse

namespace Section.Framer

variable {I : Type} (A : Framer F I) {D E : I → B.D}
  {b c : I → Curve m}

def test (D : I → B.D) (b : I → Curve m) (z : PhasePair G p) (P) :=
  A.blend fun i => check F z (D i) (b i) P

lemma test_mono (le : ∀ (s : m.Index) i, (b i).eval s.val ≤ (c i).eval s.val)
    (z : PhasePair G p) (P) :
    A.test D b z P ≤ A.test D c z P :=
  A.blend_mono fun i => check_mono (fun s => le s i)

lemma test_sight (b : I → Curve m) (z : PhasePair G p) (P) (s : m.Index) :
    A.test (fun _ => d) b z P ≤ A.sight p s.val d (viewRay b s) z (P.eval s.val) := by
  refine A.blend_mono fun i => ?_
  change check F z _ _ _ ≤ cone p s.val _ (_ - ((b i).eval s.val - _))
  rw [check_eq, sub_sub_eq_add_sub,add_sub_right_comm]
  exact inf_le_right.trans (iInf_le _ s)

variable [Fintype I]

lemma test_le (D) (b : I → Curve m) (z : PhasePair G p) (P) :
    A.test D b z P ≤ (A.panel D).val :=
  A.blend_mono fun _ => polygon_le ..

lemma test_push {K : Type} [Fintype K] (f : I → K) (D) (b : K → Curve m)
    (z : PhasePair G p) (P) :
    (A.push f).test D b z P = A.test (D ∘ f) (b ∘ f) z P :=
  CellFrame.blend_push (f := fun j => check F z (D j) (b j) P)
    (fun _ => A.framed_polygon (A.splits_line _) ..) f

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]

lemma sync_test (k : Current R p L)
    (hd : ∀ i, Clasp (D i)) (he : ∀ i, Clasp (E i)) (h : D ≤ E)
    (le : ∀ (s : m.Index) i, (b i).eval s.val ≤ (c i).eval s.val) :
    ∀ᵐ z ∂legMeasure G p, ∀ P,
      R.j p z (A.test D b z P) (A.test E c z P) = 0 := by
  filter_upwards [ae_all_iff.mpr fun i => k.sync_check (hd i) (he i) (h i)
    (fun s => le s i)] with z sync P
  rw [test,test,CellFrame.gap_blend]
  exact Finset.sum_eq_zero fun i _ =>
    (R.j p z).zero_trans ((R.j p z).zero inf_le_left) (sync i P)

lemma reaches_sight (k : Current R p L)
    (hd : ∀ i, Clasp (D i)) {u} (hu : Clasp u) (h : ∀ i, D i ≤ u)
    (b : I → Curve m) :
    ∀ᵐ z ∂legMeasure G p, ∀ P (s : m.Index),
      R.j p z (A.test D b z P) (A.sight p s.val u (viewRay b s) z (P.eval s.val)) = 0 := by
  filter_upwards [A.sync_test k hd (fun _ => hu) h
    (b := b) (c := b) (fun _ _ => le_rfl)] with z hz P s
  exact (R.j p z).zero_trans (hz P) ((R.j p z).zero (A.test_sight ..))

variable {A}

lemma Good.test_fee (ha : A.Good) (k : Current R p L)
    (hd : ∀ i, Clasp (D i)) (b : I → Curve m)
    {z} {v : I → Curve m} (hv : ∀ i, B.footCurve m z (D i) = v i) :
    ∀ᶠ P in deep m, Fee (R.j p z) (A.panel D) (A.test D b z P) P
      (avg A.mass (b-v)) (bill A.mass (b-v)) := by
  filter_upwards [eventually_all.mpr fun i => deep_sub (b i - v i)] with P hp
  let fee i := A.mass i * ‖P-(b i-v i)‖^2/2
  have nn (i) : 0 ≤ fee i :=
    div_nonneg (mul_nonneg (A.mass_nn i) (sq_nonneg _)) (by norm_num)
  have e : R.j p z (A.panel D).val (A.test D b z P) = e+ (∑ i, fee i) := by
    rw [panel,val_mix,test,CellFrame.gap_blend,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => nn i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [check,hv]
    exact ha.area k (k.line (hd i)).adm (A.splits_line _) z i (hp i)
  unfold Fee
  rw [e,ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nn i),
    ← bill_shift A.mass_total]
  exact ⟨ENNReal.ofReal_ne_top, (Finset.sum_div ..).symm⟩

end Section.Framer
end OAI.NumberTheory.Langlands.BlochKato
