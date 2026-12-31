module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.GainBasic
public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# The largest optimizer, via a sequential maximal principle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- A sequential maximal principle: if monotone sequences in `P` have upper bounds
in `P`, then one can get maximal with respect to increasing both position and value. -/
lemma raises_maximal {L : Type*} [Preorder L] {P : L → Prop} {v : L → ℝ}
    (hne : ∃ x, P x)
    (hseq : ∀ u : ℕ → L, Monotone u → (∀ n, P (u n)) → ∃ x, P x ∧ ∀ n, u n ≤ x)
    (hv : Monotone v) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y → v y ≤ v x := by
  -- At each step, try to exceed a given rational.
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  have step (n : ℕ) (x : Subtype P) :
      ∃ y : Subtype P, x ≤ y ∧ (∀ z, P z → (x : L) ≤ z → q n < v z → q n < v y) := by
    by_cases h : ∃ z, P z ∧ (x : L) ≤ z ∧ q n < v z
    · obtain ⟨z,hz,hxz,hqz⟩ := h
      exact ⟨⟨z,hz⟩,hxz,fun _ _ _ _ => hqz⟩
    · exact ⟨x, le_rfl, fun z a b c => (h ⟨z,a,b,c⟩).elim⟩
  choose f hle hf using step
  obtain ⟨x₀,h₀⟩ := hne
  let u : ℕ → Subtype P := Nat.rec ⟨x₀,h₀⟩ f
  obtain ⟨x,hx,hux⟩ := hseq (fun n => (u n).1) (monotone_nat_of_le_succ fun n => hle n (u n))
    (fun n => (u n).2)
  refine ⟨x,hx,fun y hy hxy => le_of_not_gt fun hgt => ?_⟩
  obtain ⟨r,hxr,hry⟩ := exists_rat_btwn hgt
  obtain ⟨n,rfl⟩ := hq r
  exact not_lt_of_ge (hv (hux (n+1))) (hxr.trans (hf n _ _ hy ((hux n).trans hxy) hry))

namespace Slots

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

variable {ι : Type} {S : Space} {A : Slots G ι S}

def score (g : Chart G ι → Cut S → ℝ) (l : ℝ)
    (Q : Chart G ι) (X : Cut S) : ℝ :=
  g Q X - l * X.rk

/-- Elementary requirements on gain. -/
structure Viable (A : Slots G ι S) (g : Chart G ι → Cut S → ℝ) (Q : Chart G ι) (p : ℝ) : Prop where
  lo : g Q (A.obj Q).lo = 0
  lip {X Y} (hx : (A.obj Q).Has X) (hy : (A.obj Q).Has Y) :
    g Q X - g Q Y ≤ p * X.gap Y
  supermod {X Y} (hx : (A.obj Q).Has X) (hy : (A.obj Q).Has Y) :
    g Q X + g Q Y ≤
      g Q (X ⊔ Y) + g Q (X ⊓ Y)

variable {g : Chart G ι → Cut S → ℝ} {Q : Chart G ι} {p l : ℝ} {X Y K : Cut S}

lemma high_iff_score : A.High g l Q X ↔ (A.obj Q).Has X ∧
    ∀ {Y}, (A.obj Q).Has Y → Y ≤ X → score g l Q Y ≤ score g l Q X := by
  unfold score
  constructor
  · exact fun hx => ⟨hx.has, fun hy hle => by linarith [hx.bound hy hle]⟩
  · exact fun ⟨hx,H⟩ => ⟨hx, fun hy hle => by linarith [H hy hle]⟩

lemma seed_le : A.seed g l Q K ≤ K :=
  Cut.span_le fun x => x.2.1

lemma High.le_seed (hx : A.High g l Q X) (hle : X ≤ K) : X ≤ A.seed g l Q K := by
  unfold seed
  exact Cut.le_span (f := Subtype.val (p := fun Y => Y ≤ K ∧ A.High g l Q Y))
    (Cut.bdd_range K fun x => x.2.1) ⟨X,hle,hx⟩

namespace Viable

open Langlands

variable (v : A.Viable g Q p)
include v

lemma score_add (l : ℝ) (hx : (A.obj Q).Has X) (hy : (A.obj Q).Has Y) :
    score g l Q X + score g l Q Y ≤
      score g l Q (X ⊔ Y) + score g l Q (X ⊓ Y) := by
  unfold score
  linarith [v.supermod hx hy, congr_arg (l * ·) (X.rk_sup_add_rk_inf Y)]

lemma le_score_sup (hx : (A.obj Q).Has X) (hy : A.High g l Q Y) :
    score g l Q X ≤ score g l Q (X ⊔ Y) :=
  (add_le_add_iff_right _).mp <| (v.score_add l hx hy.has).trans <|
    add_le_add le_rfl ((high_iff_score.mp hy).2 (hx.inf hy.has) inf_le_right)

lemma lim_score {α : Type*} {F : Filter α} [F.NeBot]
    {u : α → Cut S} (hu : Tendsto u F (𝓝 X)) (hu' : ∀ n, (A.obj Q).Has (u n))
    {b : ℝ} (hb : ∀ n, b ≤ score g l Q (u n)) :
    b ≤ score g l Q X := by
  have hx : (A.obj Q).Has X :=
    isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall hu')
  have H := (hu.cut_gap (tendsto_const_nhds (x := X))).const_mul p
  have L := (H.const_add (g Q X)).sub (hu.cut_rk.const_mul l)
  rw [Cut.gap_self, mul_zero, add_zero] at L
  refine ge_of_tendsto' L fun n => ?_
  have h := v.lip (hu' n) hx
  refine (hb n).trans (sub_le_sub ?_ le_rfl)
  exact (sub_le_iff_le_add'.mp h)

/-- Shrink as much as possible without reducing score. -/
lemma shrink (l : ℝ) (hx : (A.obj Q).Has X) :
    ∃ Y, Y ≤ X ∧ A.High g l Q Y ∧ score g l Q X ≤ score g l Q Y := by
  let P (Y : Cut S) := (A.obj Q).lo ≤ Y ∧ Y ≤ X ∧
    score g l Q X ≤ score g l Q Y
  have chain (u : ℕ → Cut S) (hm : Antitone u) (h : ∀ n, P (u n)) :
      ∃ Y, P Y ∧ ∀ n, Y ≤ u n := by
    let := Ranked.conditionallyCompleteLattice (α := Cut S)
    have b : BddBelow (range u) := ⟨⊥,fun _ _ => bot_le⟩
    exact ⟨_, ⟨le_ciInf fun n => (h n).1,
      (ciInf_le b 0).trans (h 0).2.1, v.lim_score (tendsto_atTop_ciInf hm b)
        (fun n => ⟨(h n).1, (h n).2.1.trans hx.2⟩) (fun n => (h n).2.2)⟩, ciInf_le b⟩
  have max : ∃ Y, P Y ∧ ∀ Z, P Z → Z ≤ Y → -Z.rk ≤ -Y.rk :=
    raises_maximal (L := (Cut S)ᵒᵈ) (P := P)
      (v := fun y => -(OrderDual.ofDual y).rk) ⟨X,hx.1,le_rfl,le_rfl⟩ chain
      (fun _ _ h => neg_le_neg (Cut.rk_mono h))
  obtain ⟨Y, ⟨hy,hyx,hsc⟩,Hm⟩ := max
  refine ⟨Y, hyx, high_iff_score.mpr ⟨⟨hy, hyx.trans hx.2⟩, ?_⟩, hsc⟩
  intro Z hz hzy
  refine le_of_not_gt fun hgt => ?_
  have le := Hm Z ⟨hz.1, hzy.trans hyx, hsc.trans hgt.le⟩ hzy
  exact hgt.ne (by rw [Cut.eq_of_le_of_rk_ge hzy (neg_le_neg_iff.mp le)])

lemma score_seed (l : ℝ)
    (hx : (A.obj Q).Has X) (hle : X ≤ K) :
    score g l Q X ≤ score g l Q (A.seed g l Q K) := by
  classical
  obtain ⟨Y, hyx, hy, he⟩ := v.shrink l hx
  apply he.trans
  let B := {x // x ≤ K ∧ A.High g l Q x}
  let r : B → Cut S := Subtype.val
  have hspan : BddAbove (range r) := Cut.bdd_range K fun x => x.2.1
  have hh (s : Finset B) : (A.obj Q).Has (Y ⊔ s.sup r) :=
    ⟨hy.has.1.trans le_sup_left, sup_le hy.has.2 (Finset.sup_le fun x _ => x.2.2.has.2)⟩
  rw [← sup_of_le_right (hy.le_seed (hyx.trans hle))]
  apply v.lim_score (tendsto_const_nhds.sup_nhds (Cut.tendsto_span hspan)) hh
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.sup_insert, sup_comm (r x), ← sup_assoc]
    exact ih.trans (v.le_score_sup (hh _) x.2.2)

lemma high_seed (l : ℝ) (hk : (A.obj Q).Has K) :
    A.High g l Q (A.seed g l Q K) := by
  obtain ⟨_,hle,hy,_⟩ := v.shrink l hk
  exact high_iff_score.mpr ⟨⟨hy.has.1.trans (hy.le_seed hle), seed_le.trans hk.2⟩,
    fun hx hxle => v.score_seed l hx (hxle.trans seed_le)⟩

lemma seed_bound (l : ℝ) (hk : (A.obj Q).Has K)
    (hx : (A.obj Q).Has X) (hle : X ≤ K) :
    g Q X - g Q (X ⊓ A.seed g l Q K) ≤
      l * X.gap (A.seed g l Q K) := by
  have h := (v.high_seed l hk).has
  have hs := v.score_seed l (hx.sup h) (sup_le hle seed_le)
  rw [Cut.gap_eq, mul_sub]
  unfold score at hs
  linarith [v.supermod hx h]

lemma le_max (hx : (A.obj Q).Has X) :
    g Q X ≤ p * (A.obj Q).size X := by
  simpa [v.lo,hx.size_eq_gap] using v.lip hx (A.obj Q).has_lo

lemma le_seed_penalty (l : ℝ) (hk : (A.obj Q).Has K)
    (hx : (A.obj Q).Has X) (hle : X ≤ K) :
    g Q X ≤ p * (A.obj Q).size X - (p-l)*X.gap (A.seed g l Q K) := by
  have h := v.le_max (hx.inf (v.high_seed l hk).has)
  have b := v.seed_bound l hk hx hle
  rw [(A.obj Q).gap_eq_size_sub_size] at b ⊢
  linarith

lemma high_lower (hx : A.High g l Q X) :
    l * (A.obj Q).size X ≤ g Q X := by
  simpa [v.lo,Ivl.size_def] using hx.bound (A.obj Q).has_lo hx.has.1

end Viable
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
