module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Meter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost

/-! # The analytic fold, with marked recurrence bound -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace Filter
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U : Opens ℂ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired P4.Fold
open scoped ENNReal Topology

section

variable {X Y : ℤ → Ban ℂ S} (k : Offset) (f : ∀ n, X n ⟶ Y (k.l n))

theorem canRoll_of_finite {t : ℝ} (h : ∑' n, ocost (f n) t ≠ ∞) :
    CanRoll (Y := Y) k f := by
  let a i : ∀ m : Slice (k.p i), parity X i ⟶ Y m :=
    Equiv.piCongrLeft _ (k.slice i) (fun n => pπ X n i n.2 ≫ f n)
  have ha i (n : Slice i) : a i (k.slice i n) = pπ X n i n.2 ≫ f n :=
    Equiv.piCongrLeft_apply_apply ..
  have hb i : Ban.CanLiftPi (a i) := by
    apply Ban.canLiftPi_of_finite (t := t)
    refine ne_top_of_le_ne_top h ?_
    rw [← (k.slice i).tsum_eq]
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
    rw [ha]
    exact (ocost_pπ_comp X n i n.2 (f n) _).le
  exact Step.canRoll (g := fun i => Ban.bliftPi (a i) (hb i)) ⟨fun n i e => ha i ⟨n,e⟩⟩

theorem roll_cost {g : ∀ i, parity X i ⟶ parity Y (k.p i)} (h : Rolls k f g) (i t) :
    ocost (g i) t ≤ ∑' n, ocost (f n) t := by
  refine (Ban.ocost_bpi_le ..).trans ?_
  rw [← (k.slice i).tsum_eq]
  refine le_trans (ENNReal.tsum_le_tsum fun n => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
  change ocost (g i ≫ pπ Y (k.l n) _ (k.follows n.2)) _ ≤ _
  rw [h.comm _ _ n.2, ocost_pπ_comp]

end

abbrev offset (t : Tag) : Offset where
  l := t.dst
  p := t.dst
  compat := by cases t <;> simp
  translation := by
    use t.dst 0
    cases t <;> simp [add_assoc]

lemma basic_steps {C : Type*} [Category C] [Preadditive C]
    {R : ℤ → C} {A : ZMod 2 → C} (π : Shuttle R A) :
    Steps π (.basic _) (.basic _) :=
  ⟨.zero ..,.zero ..,.zero ..,.id _⟩

variable {R : ℤ → Ban ℂ S} {F : Crew R} {c : ℂ}

open Classical in
def Crew.fold (F : Crew R) : Crew (parity R) where
  d z := if h : ∃ d, Steps (pπ R) (F.d z) d then h.choose else 0
  diff z := by
    split
    · rename_i h
      exact h.choose_spec.isDiff (joint_pπ _) (F.diff z)
    · constructor <;> simp

omit [S.Saturated] in
lemma Crew.fold_eq {z : ℂ} {d} (h : Steps (pπ R) (F.d z) d) : F.fold.d z = d := by
  have hh : ∃ d, Steps (pπ R) (F.d z) d := ⟨_,h⟩
  simp [fold,hh,hh.choose_spec.unique h (joint_pπ _)]

def JointMark (b : Notes R) := ∀ t : Tag, ∃ p : Growth, ∀ r : ℝ, 0 ≤ r →
  (∑' j, ∑' k : ℕ, (k+1:ℝ≥0∞) * ocost (b.get t j k) (-r - 2 * Real.log (k+1))) ≤
    ENNReal.ofReal (p r)

def Concert (F : Crew R) (c : ℂ) := ∃ b : Notes R, JointMark b ∧ Tune F c b

def bundle (b : Notes R) : Notes (parity R) :=
  .of fun t i k => roll (offset t) (fun j => b.get t j k) i

namespace JointMark

variable {b : Notes R} (h : JointMark b)
include h

lemma marked (t j) : Marked (b.get t j) :=
  ⟨(h t).choose, fun r hr =>
    le_trans (ENNReal.le_tsum (f := fun i => ∑' k : ℕ, (k + 1 : ℝ≥0∞) *
      ocost (b.get t i k) (-r - 2 * Real.log (k+1))) j) ((h t).choose_spec r hr)⟩

lemma rolls (t k) :
    Rolls (offset t) (fun j => b.get t j k) (fun i => (bundle b).get t i k) := by
  obtain ⟨p,hp⟩ := h t
  simp only [bundle,Blocks.of_apply]
  apply canRoll_of_finite (t := -(0 : ℝ) - 2 * Real.log (k+1))
  refine ne_of_lt (lt_of_le_of_lt (le_trans ?_ (hp 0 le_rfl)) ENNReal.ofReal_lt_top)
  exact ENNReal.tsum_le_tsum fun j => le_trans (le_mark k _)
    (ENNReal.le_tsum (f := fun i : ℕ => (i + 1 : ℝ≥0∞) *
      ocost (b.get t j i) (-0 - 2 * Real.log (i+1))) k)

lemma marked_bundle (t i) : Marked ((bundle b).get t i) := by
  obtain ⟨p,hp⟩ := h t
  refine ⟨p, fun r hr => le_trans ?_ (hp r hr)⟩
  conv_rhs => rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (roll_cost _ _ (h.rolls t k) i _)

variable (h' : Tune F c b)
include h'

lemma diff : IsDiff (bundle b + .basic _) := by
  let π := (pπ R).map (Formal.embed _)
  have joint : Joint π := by
    intro i W a d e
    apply Formal.ext; intro k
    apply joint_pπ; intro n en
    have := congrArg (fun f => f k) (e n en)
    simpa [π, Shuttle.map] using this
  have step t : Step π π (offset t) (b.get t) ((bundle b).get t) := by
    constructor; intro n i en
    apply Formal.ext; intro k
    simpa [π,Shuttle.map] using (h.rolls t k).comm _ _ en
  have steps : Steps π b (bundle b) := ⟨step .a,step .b,step .c,step .p⟩
  exact (steps.add (basic_steps _)).isDiff joint h'.diff

lemma agrees {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Steps (pπ R) (F.d (c+z)) (F.fold.d (c+z)) ∧ ∀ t i,
      HasSum (fun k => z^k • (bundle b).get t i k) ((F.fold.d (c+z) - .basic _).get t i) := by
  let d : Blocks (parity R) := .of fun t i => ∑' k, z^k • (bundle b).get t i k
  have hs t i : HasSum (fun k => z^k • (bundle b).get t i k) (d.get t i) := by
    simp only [d, Blocks.of_apply]
    exact ((h.marked_bundle t i).recurs.scale hz).summable.hasSum
  have step t : Rolls (offset t) ((F.d (c+z) - .basic _).get t) (d.get t) := by
    constructor; intro n i en
    refine ((hs t i).post _).unique ?_
    refine (((h'.meter t n).agrees hz).pre _).congr_fun fun k => ?_
    exact ((h.rolls t k).smul _).comm _ _ en
  have steps : Steps (pπ R) (F.d (c+z) - .basic _) d := ⟨step .a,step .b,step .c,step .p⟩
  have full := steps.add (basic_steps _)
  rw [sub_add_cancel] at full
  rw [Crew.fold_eq full,add_sub_cancel_right]
  exact ⟨full,hs⟩

lemma tune : Tune F.fold c (bundle b) :=
  ⟨h.diff h', fun t i => ⟨h.marked_bundle t i, fun hz => (h.agrees h' hz).2 t i⟩⟩

end JointMark

lemma Concert.steps (h : Concert F c) {z : ℂ} (hz : z ∈ Metric.closedBall c 1) :
    Steps (pπ R) (F.d z) (F.fold.d z) := by
  obtain ⟨_,hj,ht⟩ := h
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  simpa using (hj.agrees ht hz).1

lemma Concert.tuned (h : Concert F c) : Tuned F.fold c := by
  obtain ⟨_,hj,ht⟩ := h
  exact ⟨_,hj.tune ht⟩

abbrev lanes (R : ℤ → ArcCat ⊤ S) : ℤ → Ban ℂ S := fun n => (R n).base

abbrev ensemble (F : plane S) : Crew (lanes F.R) where
  d z := F.blocks.map (atPt z)
  diff z := (F.map (atPt z)).isDiff

namespace Recurrent

variable {F : plane S} (h : Recurrent F)
include h

lemma jointMark (D : Disk) (hd : 0 < D.r) :
    JointMark ((F.blocks - .basic _).map (expands D (on_top D))) := by
  intro t
  have := h.bound t D hd
  cases t <;> exact this

lemma nCol (t j) : NColumn (diff F t j) :=
  Compatible.nColumn (t := (diff F t j).raw)
    ⟨fun D _ hd => by
      have hm := (h.jointMark D hd).marked t j
      cases t <;> exact hm.recurs.thin,
    fun D d _ => (h.column t j).fits.agrees D d⟩

lemma concert (c : ℂ) : Concert (ensemble F) c := by
  let D : Disk := ⟨c,1,zero_le_one⟩
  have hj := h.jointMark D zero_lt_one
  refine ⟨_,hj,?_,fun t j => ⟨hj.marked t j,?_⟩⟩
  · simp only [Blocks.map_sub,Blocks.map_basic]
    erw [sub_add_cancel]
    exact (F.map _).isDiff
  · intro z hz
    have := (h.column t j).hasSum_value D (on_top D) hz
    rw [value_mem _ (Set.mem_univ _),show D.c + _ = c + z by simp [D]] at this
    unfold diff at this
    rw [← Blocks.map_get, ← Blocks.map_get] at this
    conv at this => arg 2; rw [Blocks.map_sub, Blocks.map_basic]
    exact this

omit h in
abbrev fiber (_ : Recurrent F) (z : ℂ) := (ensemble F).fold.ev z

theorem steps_fiber (z : ℂ) :
    Steps (pπ (lanes F.R)) (F.blocks.map (atPt z)) (h.fiber z).blocks :=
  (h.concert z).steps (by simp)

end Recurrent
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
