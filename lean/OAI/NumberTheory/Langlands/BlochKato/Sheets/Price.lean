module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Statement
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# The Hessian, the ordinary transverse degree and its bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology _root_.Filter
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-! The `F.Affine` API of Transverse already gives the affine formula
together with admissibility calculus, uniqueness, additivity, diamonds.
Here we collect a few more explicit formulations and bounds.
-/

namespace Price

variable (M : F.Model) {x y : F.Generic}

abbrev slope (h : x ≤ y) (i : Bool) := ((M.axis i).slice' h).hn
abbrev mixed (h : x ≤ y) := (slope M h false).pair (slope M h true)
abbrev variance (x y : F.Generic) (i : Bool) :=
  ((Raw.axis M i).energy x y).toReal - (M.chargesOn x y i)^2 / (rk y - rk x)

abbrev euler (x y : F.Generic) (q : B.D) := ((twist q M).chiOn x y).toReal

/-- sw:X2 Hessian and bounds on one step of a regular filtration. -/
structure Bounds (h : x ≤ y) : Prop where
  finite (q) : ((euler M x y q) : EReal) = (twist q M).chiOn x y
  affine {w} : M.SpectralOn x y w ↔ w = M.spectral y - M.spectral x
  hessian (q d e) : euler M x y (q+d+e) - euler M x y (q+d) -
    euler M x y (q+e) + euler M x y q = (rk y - rk x) * B.cross d e
  ordinary : M.fund x y ≤ mixed M h
  energy {l : ℝ≥0} (hl : 0 < l) : M.fund x y ≤
    ((Raw.polar M l 1).energy x y).toReal / (4*(l:ℝ))
  nonneg (i) : 0 ≤ variance M x y i
  centered :
    mixed M h - M.chargesOn x y false * M.chargesOn x y true / (rk y - rk x) ≤
      Real.sqrt (variance M x y false) * Real.sqrt (variance M x y true)

def Laws (F : Fam B.D) : Prop :=
  ∀ M : F.Model, M.Admissible → ∀ {x y}, (h : F.Cell x y) → Bounds M h.le


section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {A B : Score L}

private abbrev center (A : Score L) := A + Score.constant (-A.mean / rk (⊤ : L))

private lemma l2_center (ha : A.L2) : (center A).L2 :=
  ha.add' (Score.bounded_constant _).l2

private lemma pair_center (ha : A.L2) (hb : B.L2) :
    (center A).pair (center B) = A.pair B - A.mean * B.mean / rk (⊤ : L) := by
  rw [center, ((A.realizes_fst (center B))).add_pair
    (Grid.realizes_constant ..) (Score.realizes_snd ..) ha
    (Score.bounded_constant _).l2 (l2_center hb)]
  rw [Score.constant_pair, center, (A.realizes_fst B).pair_add
    (Score.realizes_snd ..) (Grid.realizes_constant ..) ha hb
    (Score.bounded_constant _).l2,Score.pair_constant,
    Score.mean_add hb.l1 (Score.bounded_constant _).l2.l1, Score.mean_constant]
  by_cases h : rk (⊤ : L) = 0
  · simp [h]
  field_simp
  ring


private lemma cs (ha : A.L2) (hb : B.L2) :
    A.pair B ≤ Real.sqrt (A.pair A) * Real.sqrt (B.pair B) := by
  let a : Score2 L := ⟨A,ha⟩
  let b : Score2 L := ⟨B,hb⟩
  rw [← a.pairing_eq b, ← a.pairing_eq a, ← b.pairing_eq b,
    pairing_self,pairing_self,Real.sqrt_sq dist_nonneg,Real.sqrt_sq dist_nonneg]
  exact le_trans (le_abs_self _) (abs_pairing_le _ _)

end

theorem laws (ax : F.AxisFacts) (rr : F.RRFacts)
    (recog : ∀ M : F.Model, Raw.Recognition M)
    (joint : Joint.Laws F) (aff : F.Affine) (dense : DenseRange B.score.vec)
    (fund : ∀ M : F.Model, M.Admissible → ∀ {x y}, F.Cell x y → ∀ c : ℝ,
      (∀ d, B.D.deg d = 0 → euler M x y d ≤ c) → M.fund x y ≤ c) :
    Laws F := by
  intro M ok x y h
  let pg (N : F.Model) : Joint.Page x y := ⟨N,h.le,rr.regular_good h.left,rr.regular_good h.right⟩
  have slopes := (joint.regular (pg M) h ok.finite).2.2.slopes
  have mean i : (slope M h.le i).mean = M.chargesOn x y i := (slopes i).first
  have l2 i : (slope M h.le i).L2 := (slopes i).l2
  have cov i j :
      (center (slope M h.le i)).pair (center (slope M h.le j)) =
        (slope M h.le i).pair (slope M h.le j) -
          M.chargesOn x y i * M.chargesOn x y j / (rk y - rk x) := by
    rw [pair_center (l2 _) (l2 _),mean,mean, RankIcc.rk_eq]
    rfl
  have var i : variance M x y i = (center (slope M h.le i)).pair (center (slope M h.le i)) := by
    rw [cov,variance,← ((recog M).cell_axis h i).pair,sq]
  have finite d := (aff.twist ok d).finite
  have fix d (z : B.D.deg d = 0) : (twist d M).axis = M.axis := by
    ext i p
    simp [ax.axis_twist,z]
  constructor
  · exact fun d => EReal.coe_toReal (rr.chiOn_ne_top _ h) (rr.chiOn_finite (finite d) h)
  · exact ⟨fun k => k.unique dense (aff.formula ok h), fun k => k.symm ▸ aff.formula ok h⟩
  · intro q d e
    simp only [euler,aff.formula ok h _,map_add,polar,B.form_add,Pi.add_apply,
      LinearMap.add_apply,inner_add_right]
    ring
  · apply fund M ok h
    intro d z
    unfold mixed slope
    rw [← fix d z]
    exact (joint.regular (pg _) h (finite d)).2.2.upper
  · intro l hl
    apply fund M ok h
    intro d z
    rw [((recog _).cell_polar h hl zero_lt_one).energy,
      Fam.Model.mix, ← fix d z, ← Fam.Model.mix,
      ← ((recog _).cell_polar h hl zero_lt_one).energy]
    obtain ⟨m,f,_⟩ := joint.regular (pg _) h (finite d)
    exact (joint.converse _ m f).polar hl
  · intro i
    rw [var]
    exact Score.pair_self_nonneg _
  · rw [mixed,var,var,← cov]
    exact cs (l2_center (l2 _)) (l2_center (l2 _))

end Price

end OAI.NumberTheory.Langlands.BlochKato.Sheets
