module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Extent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic

/-!
# Evaluation through a small slot

Arithmetic calculations used in Arch-ID.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith
open scoped Ac

/-- Slot quotient/kernel pair. -/
structure Lens {R : Arith} (T : R.Bundle) where
  K : T.Cut
  rational : T.Rational K
  neutral : T.Neutral

variable {R : Arith} {T : R.Bundle} {X Y : T.Cut}

lemma rat (h : T.Clear X) : T.Rational X :=
  Bundle.d_ne_bot.mp (by rw [show T.d X = 0 from h]; exact (EReal.bot_lt_zero).ne')

lemma deg_sat (h : T.Clear X) : R.deg (T.sat X).obj = 0 :=
  EReal.coe_eq_zero.mp ((rat h).d_eq.symm.trans h)

private lemma both (h : T.Neutral) (hx : T.Clear X) (hy : T.Clear Y) :
    R.deg (T.sat X ⊔ T.sat Y).obj = 0 ∧ R.deg (T.sat X ⊓ T.sat Y).obj = 0 := by
  have e := R.deg_sup_add_deg_inf (T.sat X) (T.sat Y)
  rw [deg_sat hx, deg_sat hy, zero_add] at e
  constructor <;>
    linarith only [e, h.obj.nonpos (T.sat X ⊔ T.sat Y), h.obj.nonpos (T.sat X ⊓ T.sat Y)]

private lemma zero_deg (h : T.Neutral) {U : Sb T.obj} (hz : R.deg U.obj = 0)
    (hf : T.fiber U = X) : T.Clear X ∧ T.sat X = U := by
  subst X
  have l : T.d (T.fiber U) ≤ R.deg U.obj := by rw [hz,EReal.coe_zero]; exact h.nonpos _
  exact ⟨(l.antisymm (T.deg_le_d_fiber _)).trans (EReal.coe_eq_zero.mpr hz),
    (Bundle.eq_sat_of_d_le rfl l).symm⟩

lemma clear_sup (h : T.Neutral) (hx : T.Clear X) (hy : T.Clear Y) :
    T.Clear (X ⊔ Y) ∧ T.sat (X ⊔ Y) = T.sat X ⊔ T.sat Y :=
  zero_deg h (both h hx hy).1 (by rw [T.fiber_sup, (rat hx).fiber_sat, (rat hy).fiber_sat])

lemma clear_inf (h : T.Neutral) (hx : T.Clear X) (hy : T.Clear Y) : T.Clear (X ⊓ Y) :=
  (zero_deg h (both h hx hy).2 (by
    rw [T.fiber_inf, (rat hx).fiber_sat, (rat hy).fiber_sat])).1

lemma clear_push {S : R.Bundle} (h : T.Neutral) (k : S.Neutral) (f : Mor T.obj S.obj)
    (hx : T.Clear X) :
    S.Clear ((T.map S f).push X) ∧ S.sat ((T.map S f).push X) = f.push (T.sat X) := by
  apply zero_deg k
  · have e := ((h.obj.sub _ (deg_sat hx)).deg_ker_range k.obj ((T.sat X).incl ≫ₐ f)).2
    rwa [Mor.range_seq,Sb.range_incl] at e
  · rw [T.fiber_push,(rat hx).fiber_sat]

lemma clear_pull {S : R.Bundle} (h : T.Neutral) (k : S.Neutral) (f : Mor S.obj T.obj)
    (hx : T.Clear X) : S.Clear ((S.map T f).pull X) := by
  have e := (k.obj.deg_ker_range (h.obj.quot _ (deg_sat hx)) (f ≫ₐ (T.sat X).proj)).1
  rw [Mor.ker_seq,Sb.ker_proj] at e
  exact (zero_deg k e (by rw [S.fiber_pull,(rat hx).fiber_sat])).1

namespace Lens

variable (l : Lens T)

/-- Target of evaluation. -/
abbrev S := T.drop l.K
abbrev π : Mor T.obj l.S.obj := T.dropProj l.K
abbrev gen : Mor T.gen l.S.gen := T.dropGen l.K

def hit (X : T.Cut) : Mor (T.sat X).obj l.S.obj := (T.sat X).incl ≫ₐ l.π

/-- Generic image of cut in slot. -/
def A (X : T.Cut) : l.S.Cut := l.gen.push X

/-- Residual slot. -/
abbrev Q (X : T.Cut) := l.S.drop (l.A X)
abbrev q (X : T.Cut) : Mor l.S.obj (l.Q X).obj := l.S.dropProj (l.A X)

lemma neutral_tail (l : Lens T) (hx : T.Clear X) : R.NeutralObj (T.sat X).obj :=
  l.neutral.obj.sub _ (deg_sat hx)

lemma generated : Generated l.S.obj :=
  (Generated.mk l.neutral.obj).epic (T.dropProj_epic l.K)

lemma generated_Q (X : T.Cut) : Generated (l.Q X).obj :=
  l.generated.epic (l.S.dropProj_epic (l.A X))

lemma rk_A (X : T.Cut) : rk (l.A X) = gap X l.K := by
  have e := (len R.G).sb_push_add (T.dropGen l.K) X
  rw [l.rational.ker_dropGen] at e
  exact eq_sub_of_add_eq e

lemma rat_A (hx : T.Rational X) : l.S.Rational (l.A X) :=
  hx.push _ _

lemma range_hit (X : T.Cut) : (l.hit X).range = l.π.push (T.sat X) := by
  rw [hit,Mor.range_seq,Sb.range_incl]

lemma fiber_hit (hx : T.Rational X) : l.S.fiber (l.hit X).range = l.A X := by
  rw [l.range_hit,T.fiber_push,hx.fiber_sat]
  rfl

lemma rk_hit (hx : T.Rational X) : R.rk (l.hit X).range.obj = gap X l.K := by
  rw [← l.S.rank_fiber,l.fiber_hit hx]
  exact l.rk_A _

lemma deg_Q (hx : T.Clear X) : (l.Q X).deg ≤ l.S.deg := by
  have le := l.S.deg_le_d_fiber (l.hit X).range
  rw [l.fiber_hit (rat hx), (l.rat_A (rat hx)).d_eq,EReal.coe_le_coe_iff] at le
  change R.deg (l.S.sat (l.A X)).quot ≤ R.deg l.S.obj
  rw [R.deg_quot, sub_le_self_iff]
  exact ((Generated.mk (l.neutral_tail hx)).range (l.hit X)).nonneg.trans le

lemma deg_S : l.S.deg = -(T.d l.K).toReal := by
  change R.deg (T.sat l.K).quot = _
  rw [R.deg_quot,l.neutral.obj.deg,l.rational.d_eq,EReal.toReal_coe,zero_sub]

lemma rank_S : l.S.rank = T.rank - rk l.K := by
  rw [T.rank_eq_rk,l.S.rank_eq_rk]
  have e := R.rk_exact (T.sat l.K).short
  rw [← T.rank_fiber, l.rational.fiber_sat] at e
  exact eq_sub_of_add_eq' e.symm

/-- Lower bound on actual degree using kernel slope. -/
lemma deg_hit {c : ℝ} (h : ∀ X ≤ l.K, T.d X ≤ ((-c * rk X : ℝ) : EReal))
    (hx : T.Clear X) :
    c * rk (X ⊓ l.K) ≤ R.deg (l.hit X).range.obj := by
  rw [l.range_hit, R.deg_push]
  change _ ≤ R.deg _ - R.deg ((T.sat X) ⊓ (T.sat l.K).proj.ker).obj
  rw [deg_sat hx, Sb.ker_proj, ← (rat hx).sat_inf l.rational,zero_sub]
  rw [le_neg,← neg_mul]
  have := h (X ⊓ l.K) inf_le_right
  rwa [((rat hx).inf l.rational).d_eq, EReal.coe_le_coe_iff] at this

section reduction

variable (v : R.Place) (d : ℝ)

/-- Image on reduction. -/
def beam (X : T.Cut) : Sb (v.reduce (-d) 0 l.S.obj) :=
  ((v.reduce (-d) 0).map (l.hit X)).range

/-- Image of saturation on reduction. -/
def flash (X : T.Cut) : Sb (v.reduce (-d) 0 l.S.obj) :=
  v.spRat (-d) 0 l.S (l.A X)

lemma beam_eq (X : T.Cut) :
    l.beam v d X =
      ((v.reduce (-d) 0).map l.π).push (v.spRat (-d) 0 T X) := by
  rw [beam,hit, AF.map_seq,Mor.range_seq]
  rfl

lemma beam_mono (hx : T.Rational X) (hy : T.Rational Y) (le : X ≤ Y) :
    l.beam v d X ≤ l.beam v d Y := by
  rw [l.beam_eq,l.beam_eq]
  exact Mor.push_mono _ (v.spRat_mono _ _ hx hy le)

lemma beam_sup (hx : T.Clear X) (hy : T.Clear Y) :
    l.beam v d (X ⊔ Y) = l.beam v d X ⊔ l.beam v d Y := by
  rw [l.beam_eq, l.beam_eq, l.beam_eq, Place.spRat, (clear_sup l.neutral hx hy).2,
    (v.reduce_rightExact ..).sub_sup, Mor.push_sup]
  rfl

lemma beam_bot (le : v.spRat (-d) 0 T X ≤ v.spRat (-d) 0 T l.K) : l.beam v d X = ⊥ := by
  rw [l.beam_eq]
  apply bot_unique
  refine (Mor.push_mono _ le).trans ?_
  let F := v.reduce (-d) 0
  change (F.map (T.sat l.K).proj).push (F.map (T.sat l.K).incl).range ≤ _
  rw [← Mor.range_seq, ← AF.map_seq,Sb.incl_proj, AF.map_zero,Mor.range_zero]

lemma flash_ker (X : T.Cut) : l.flash v d X = ((v.reduce (-d) 0).map (l.q X)).ker :=
  (v.reduce_rightExact _ _ (l.S.sat (l.A X)).short.exact (Sb.proj_epic _)).1.range

lemma beam_le (hx : T.Rational X) : l.beam v d X ≤ l.flash v d X := by
  rw [l.beam_eq]
  exact v.push_spRat_le _ _ hx (l.rat_A hx) _ le_rfl

lemma bead (X Y : T.Cut) :
    gap (l.beam v d X) (l.flash v d Y) =
      extent v d (l.hit X ≫ₐ l.q Y) := by
  rw [l.flash_ker,beam,extent,AF.map_seq,Mor.range_seq,R.deg_push]
  rfl

lemma cost_le {Z : T.Cut} (hx : T.Clear X) (hy : T.Clear Y) (hz : T.Clear Z)
    (le : X ≤ Y ⊔ Z) :
    gap (l.beam v d X) (l.flash v d Y) ≤ extent v d (l.hit Z ≫ₐ l.q Y) := by
  have e := l.beam_mono v d (rat hx) (rat (clear_sup l.neutral hy hz).1) le
  rw [l.beam_sup v d hy hz] at e
  rw [← l.bead]
  rw [gap_eq,gap_eq]
  apply sub_le_sub_right
  apply rk_mono
  exact sup_le (e.trans (sup_le ((l.beam_le v d (rat hy)).trans le_sup_right) le_sup_left))
    le_sup_right

lemma collision {Z : T.Cut} (hx : T.Clear X) (hy : T.Clear Y) (hz : T.Clear Z)
    (le : X ≤ Y ⊔ Z) (h : l.beam v d Z = ⊥) :
    (v.reduce (-d) 0).map (l.hit X ≫ₐ l.q Y) = 0 := by
  have e := l.beam_mono v d (rat hx) (rat (clear_sup l.neutral hy hz).1) le
  rw [l.beam_sup v d hy hz,h,sup_bot_eq] at e
  have e' := e.trans (l.beam_le v d (rat hy))
  rw [l.flash_ker] at e'
  rw [AF.map_seq]
  exact Mor.range_le_ker_iff.mp e'

variable {d : ℝ}

lemma rk_flash (hd : 0 ≤ d) (hx : T.Rational X) :
    rk (l.flash v d X) = v.weight * d * gap X l.K := by
  rw [flash,Arith.rk_sb,v.deg_spRat _ _ (l.rat_A hx),
      show width (-d) 0 = d by simp [width,hd], ← l.rk_A]
  rfl

lemma rk_top (hd : 0 ≤ d) :
    rk (⊤ : Sb (v.reduce (-d) 0 l.S.obj)) = v.weight * d * l.S.rank := by
  rw [Arith.rk_sb, R.deg_top,v.deg_reduce, l.S.rank_eq_rk,
      show width (-d) 0 = d by simp [width,hd]]

lemma spend {u : R.Place} (cop : v.Coprime u) (hd : 0 ≤ d) {d' : ℝ} (hd' : 0 ≤ d')
    (hx : T.Clear X) (full : gap X l.K = l.S.rank)
    (van : l.beam u d' X = ⊥) :
    v.weight * d * l.S.rank - (l.S.deg - u.weight * d' * l.S.rank)
      ≤ rk (l.beam v d X) := by
  have e := deficit_add_le cop hd hd' (l.hit X) l.generated
  have hz : extent u d' (l.hit X) = 0 := by
    change rk (l.beam u d' X) = _
    rw [van,Arith.rk_sb,R.deg_bot]
  rw [hz, l.rk_hit (rat hx), full,sub_zero] at e
  have hn := ((Generated.mk (l.neutral_tail hx)).range (l.hit X)).nonneg
  change v.weight * d * l.S.rank - (R.deg l.S.obj - u.weight * d' * l.S.rank)
    ≤ extent v d (l.hit X)
  linarith only [e, hn]

/-- Leakage-to-rank inequality. -/
lemma rank_bound (hd : 0 ≤ d) {c : ℝ}
    (slope : ∀ X ≤ l.K, T.d X ≤ ((-c * rk X : ℝ) : EReal))
    (hx : T.Clear X) (full : gap X l.K = l.S.rank) :
    c * (rk X - l.S.rank) ≤ l.S.deg - v.weight * d * l.S.rank + rk (l.beam v d X) := by
  have e := deficit_le v hd (l.hit X) l.generated
  rw [l.rk_hit (rat hx), full] at e
  have h := l.deg_hit slope hx
  rw [show rk (X ⊓ l.K) = rk X - l.S.rank by rw [← full,gap,sub_sub_cancel]] at h

  change _ ≤ R.deg l.S.obj - _ + extent v d (l.hit X)
  linarith only [e,h]

lemma rank_sup_bound (hd : 0 ≤ d) {c : ℝ}
    (slope : ∀ X ≤ l.K, T.d X ≤ ((-c * rk X : ℝ) : EReal))
    (hx : T.Clear X) (hy : T.Clear Y)
    (full : gap X l.K = l.S.rank)
    (van : l.beam v d Y = ⊥) :
    c * (rk (X ⊔ Y) - l.S.rank) ≤
      l.S.deg - v.weight * d * l.S.rank + rk (l.beam v d X) := by
  have full' : gap (X ⊔ Y) l.K = l.S.rank := by
    refine le_antisymm ?_ (full.ge.trans (gap_mono_left le_sup_left _))
    rw [← l.rk_A]
    exact (len R.G).sb_le _
  simpa only [l.beam_sup _ _ hx hy, van, sup_bot_eq] using
    l.rank_bound v hd slope (clear_sup l.neutral hx hy).1 full'

open scoped Finset
variable {ι : Type}

/-- One spanning row of the paired-cuts proof. -/
lemma row_bound (hd : 0 ≤ d) (hx : T.Clear X)
    {W V : ι → T.Cut} (hW : ∀ i, T.Clear (W i)) (hV : ∀ i, T.Clear (V i))
    {P : T.Cut} (hP : T.Clear P) (hx' : ∀ i, X ≤ W i ⊔ V i)
    {q : ℕ} (hq : 0 < q)
    (span : ∀ j (s : Finset ι), j ∉ s → #s < q → P ≤ W j ⊔ s.inf W)
    {e : ℝ} (lower : v.weight * d * l.S.rank - e ≤ rk (l.beam v d P))
    (upper : ∀ i, gap (W i) l.K ≤ (1 - (q : ℝ)⁻¹) * l.S.rank)
    (s : Finset ι) (hs : #s = q) :
    rk (l.beam v d X) ≤ q * e + ∑ i ∈ s, extent v d (l.hit (V i) ≫ₐ l.q (W i)) := by
  classical
  let a := v.weight * d * l.S.rank
  let r i := extent v d (l.hit (V i) ≫ₐ l.q (W i))
  let F i := l.beam v d X ⊔ l.flash v d (W i)
  have aux (s : Finset ι) (hs : #s ≤ q) :
      rk (s.inf F) ≤ a + #s * (e - (q:ℝ)⁻¹*a) + ∑ i ∈ s, r i := by
    induction s using Finset.induction_on with
    | empty => simp [l.rk_top _ hd,a]
    | @insert i s hi ih =>

      rw [Finset.card_insert_of_notMem hi] at hs ⊢
      rw [Finset.inf_insert, Finset.sum_insert hi,Nat.cast_add,Nat.cast_one]
      have ff : rk (F i) ≤ r i + (1-(q:ℝ)⁻¹)*a := by
        have e := l.cost_le v d hx (hW i) (hV i) (hx' i)
        rw [gap_eq, l.rk_flash _ hd (rat (hW i))] at e
        dsimp [r,F,a]
        linarith only [e,
          mul_le_mul_of_nonneg_left (upper i) (mul_nonneg v.weight_pos.le hd)]
      have infcl : ∀ t : Finset ι, T.Clear (t.inf W) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.inf_empty, Bundle.Clear,T.d_top,l.neutral.deg,EReal.coe_zero]
        | @insert j t _ ih =>
          rw [Finset.inf_insert]; exact clear_inf l.neutral (hW j) ih
      have both : a - e ≤ rk (F i ⊔ s.inf F) := by
        refine lower.trans (rk_mono ?_)
        refine (l.beam_mono v d (rat hP)
          (rat (clear_sup l.neutral (hW i) (infcl s)).1) (span i s hi hs)).trans ?_
        rw [l.beam_sup v d (hW i) (infcl s)]
        refine sup_le_sup ((l.beam_le v d (rat (hW i))).trans le_sup_right)
          (Finset.le_inf fun j hj => ?_)
        exact (l.beam_mono v d (rat (infcl s)) (rat (hW j)) (Finset.inf_le hj)).trans
          ((l.beam_le v d (rat (hW j))).trans le_sup_right)
      linarith only [ih (by omega), ff, both, rk_sup_add_rk_inf (F i) (s.inf F)]

  have h := aux s hs.le
  rw [hs,mul_sub,← mul_assoc _ _ a,mul_inv_cancel₀
    (show (q:ℝ) ≠ 0 by positivity),one_mul,add_sub_cancel] at h
  exact le_trans (rk_mono (Finset.le_inf fun _ _ => le_sup_left)) h

end reduction
end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
