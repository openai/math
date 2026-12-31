module

public import OAI.NumberTheory.Langlands.ED.Code.StarProof.Vest

/-!
# Spokes from bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

namespace StarProof

variable {n I J K : Type} [Fintype n]

variable {r s : Batch I J} {B : Mat} {u : Plane}
variable [Phases]

def wireGrid (n : Type) (B : Mat) (u : Plane) (r s : Batch I J) :
    Grid n (I × J) (I × J) :=
  fun _ => of (wire B u r s)

variable [Division] [TorsionData]

def legGrid (D : Leg B u K) (r : Batch I J) (L : Rows n) :
    Grid n (r.left B u L).Coord K :=
  fun x => of (fun i k => D r.dir (r.base i.1) k (orderedWord _ _ i.2) (L *ᵥ x))

variable [Fintype I] [Fintype J] [Fintype K]

set_option backward.isDefEq.respectTransparency.types false in
private lemma grid_eq {D : Leg B u K} {E : Leg (-B) (-u) K}
    {W p q} (h : Bridge D E W p q)
    (ha : AmplePair B r.dir s.dir) (hs : r.dir = p ∨ s.dir = q)
    (rOk : r.OK B) (sOk : s.OK (-B)) (cover : Covered r s)
    (L : Rows n) (x) :
    legGrid E s L x * (legGrid D r L x)ᵀ =
      testGrid (s.testSide B u L) s.panel x *
        wireGrid n B u r s x * admitGrid (r.left B u L) r.panel x := by
  classical
  ext j i
  let C (v : (I × J) × (I × J)) := v.1.1 = i.1 ∧ v.2.1 = j.1 ∧
    Periods (s.loc v.2 - r.loc v.1)
  have crossing : Crossings r.dir s.dir (r.base i.1) (s.base j.1)
      (fun v : Subtype C => r.panel.pt v.val.1.2)
      (fun v => s.panel.pt v.val.2.2) := by
    constructor
    · rintro ⟨v,h₁,h₂,h₃⟩; simpa only [Batch.loc,h₁,h₂] using h₃
    · intro a b hab
      obtain ⟨k,l,hk,hl⟩ := cover _ _ a b hab
      refine ⟨⟨((i.1,k),(j.1,l)),rfl,rfl,?_⟩,hk,hl⟩
      have hk' := (Periods.of_vp r.dir).smul (red_eq_iff.mp hk)
      have hl' := (Periods.of_vp s.dir).smul (red_eq_iff.mp hl)
      convert (hab.sub hl').add hk' using 1
      simp only [Batch.loc,along,sub_smul]
      abel
    · rintro ⟨v,h₁,h₂,_⟩ ⟨w,e₁,e₂,_⟩ eq
      exact Subtype.ext (Prod.ext
        (Prod.ext (h₁.trans e₁.symm) (rOk.panel.distinct (congrArg Prod.fst eq)))
        (Prod.ext (h₂.trans e₂.symm) (sOk.panel.distinct (congrArg Prod.snd eq))))
  let T (v : (I × J) × (I × J)) :=
    testGrid (s.testSide B u L) s.panel x j v.2 * wire B u r s v.2 v.1 *
      admitGrid (r.left B u L) r.panel x v.1 i
  have hz : ∑ v : {v // ¬C v}, T v.val = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨v,hv⟩ _
    simp only [T, testGrid, admitGrid, of_apply, Stripe.val, wire]
    split_ifs <;> first | exact (hv ⟨by assumption,by assumption,by assumption⟩).elim | simp
  simp only [mul_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun _ _ => mul_comm ..)]
  refine Eq.trans ?_ (Fintype.sum_prod_type T)
  rw [← Fintype.sum_subtype_add_sum_subtype C T, hz, add_zero]
  refine (h.cross ha hs crossing (orderedWord _ _ i.2) (orderedWord _ _ j.2) (L *ᵥ x)).trans ?_
  apply Finset.sum_congr rfl
  rintro ⟨v,h₁,h₂,h₃⟩ _
  simp only [T,testGrid,admitGrid,of_apply,Stripe.val,wire,ite_eq_left h₃,ite_eq_left h₁,ite_eq_left h₂]
  simp only [Batch.loc,h₁,h₂,Batch.testSide,Batch.left,neg_dotProduct,dotProduct_mulVec]
  field_simp [sOk.panel.nz]

variable [TorsionLaws] [Division.Laws] [UnaryLaws]

omit [Fintype K] in
private lemma legGrid_LM {D : Leg B u K} {W} (ok : r.OK B) (h : LegOK D W r.dir)
    (L : Rows n) :
    LM (W.pull L + (r.left B u L).width)
      (twice (double (vp (perp B r.dir) ᵥ* L))) (legGrid D r L) := by
  choose b e using fun i => ordered (lt_trans zero_lt_one ok.positive)
    (twist B u r.dir (r.base i))
  have g := pullSplits (h.splits ok.distinct ok.size b) L
  simp only [e, Width.add_pull, evalWidth, Width.smul_pull, Width.sq_pull] at g
  exact spend g

variable [InfiniteLaws] [SurfaceLaws]
variable {C : Ac.{0}} {T : Target C} {A : Diagram n C} (ha : IsPencil T Set.univ A)
include ha

lemma spokes {c : Config I J} (hc : c.OK B) (u) (L : Rows n) :
    Nonempty (Spokes T A c B u L) := by
  obtain ⟨D,E,W,h⟩ := SurfaceLaws.bridge hc.ample.symm hc.ample.neg u
    (hc.ample.pairs false false) (κ := Middle B) (Fintype.card_fin _)
  have : W = centerWidth B := Width.ext (fun _ _ => by rw [h.width, centerWidth_val hc.ample.symm])
  subst W
  let U := middleWidth B L
  let F (r : Batch I J) : Grid n (Middle B) (r.left B u L).Coord :=
    fun x => (legGrid D r L x)ᵀ
  let G (s : Batch I J) : Grid n (s.testSide B u L).Coord (Middle B) := legGrid E s L
  have hf (j) :
      RE (U - -((c.pos j).left B u L).width)
        (twice (double (vp (perp B (c.pos j).dir) ᵥ* L))) (F (c.pos j)) := by
    rw [sub_neg_eq_add]
    exact (legGrid_LM (hc.pos j) (h.left (hc.ample.pairs ..)) L).transpose
  have hg (k) :
      LM (((c.neg k).testSide B u L).width - U)
        (twice (double (vp (perp (-B) (c.neg k).dir) ᵥ* L))) (G (c.neg k)) := by
    let s := c.neg k
    rw [show (s.testSide B u L).width - U =
        (-centerWidth B).pull L + (s.left (-B) (-u) L).width by
      have e : (-centerWidth B).pull L = -U := map_neg (Width.pullLinear ℚ L) _
      simp [e, Stripe.width, Batch.testSide, Batch.left, sub_eq_add_neg, add_comm]]
    exact legGrid_LM (hc.neg k) (h.right (hc.ample.pairs ..)) L
  refine ⟨⟨_,_, fun j => (hf j).paid ha, fun k => (hg k).paid ha, ?_⟩⟩
  intro j k star
  let r := c.pos j
  let s := c.neg k
  let V := wireGrid n B u r s
  have ew : run A 0 0 V = wireMap T (A 0) B u r s := by
    apply bipro.ext
    intro a b
    simp only [run,wireMap,bipro.entry_matrix]
    rw [show (fun x => V x a b) = wire B u r s a b • 1 by
        funext; simp [V,wireGrid], ha.act_smul_left, ha.act_one, Mor.seq_aid]
  have wR : Reg (0-0) V := by
    intro a b
    rw [sub_self]
    convert (gamma _).smul_mem (wire B u r s a b) gamma_one using 1
    funext; simp [V,wireGrid]
  have rR := (admitLM (hc.pos j).panel ((hc.pos j).left_good u L)).reg
  have sR := (testRE (hc.neg k).panel ((hc.neg k).test_good u L)).reg
  rw [← ew]
  change _ = run A _ _ (admitGrid _ _) ≫ₐ _ ≫ₐ run A _ _ (testGrid _ _)
  rw [run_seq ha (hf j).reg (hg k).reg, run_seq ha wR sR,
    run_seq ha rR (wR.seq sR)]
  exact congrArg (run A _ _) (funext (grid_eq h (hc.ample.pairs ..)
    (by rcases star with rfl|rfl <;> simp)
    (hc.pos j) (hc.neg k) (hc.cover j k) L))

end StarProof

end OAI.NumberTheory.Langlands.ED.Code
