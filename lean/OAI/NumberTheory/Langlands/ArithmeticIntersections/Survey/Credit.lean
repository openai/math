module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Climate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Answer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Full recognition credit by subdivision -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
open First Pave Bench Search _root_.Filter

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {F : GField}
    {m : o.Axes} {W : o.Width} {g : ℕ} (P : Survey M F m W g)

local notation "w" => W.w * (F.d : ℝ)
local notation "D" => fuel g

variable {S : (fuel g).Ω → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
    (H : ∀ i : (fuel g).Ω, Score (P i.2).L → Score (S i))
    (h : ∀ i, S i → EReal)

variable {P H h} {c : F.G} {r : Fin g → ℝ} {d : Block} {f : ∀ n, Score (P n).L}

variable [Theory]

-- Like Pave.Common's simplex_split
open Set Search.Payload in
private lemma simplex_partition {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {u : ℝ} {P : Pavement (Fin g) S L} {b c : Block} (R : P.Valid u)
    (hd : d.Weak u) (hb : b.Weak u) (hc : c.Weak u)
    (band : d.band = b.band ∪ c.band) (disj : Disjoint b.band c.band)
    (e : b.h = d.h) (f : c.h = d.h) (s) (hr : 0 ≤ r) :
    P.simplex d s r = P.simplex b s r + P.simplex c s r := by
  obtain ⟨t, ht⟩ := R.other s
  obtain ⟨G,C⟩ := R.results.canvas hd ht
  have B := C.realizes hb ⟨by rw [band]; exact subset_union_left,e.le⟩ hr
  have E := C.realizes hc ⟨by rw [band]; exact subset_union_right,f.le⟩ hr
  rw [(C.realizes hd le_rfl hr).eq_iff (B.add E)]
  refine .of_forall fun x => ?_
  induction x using Search.Payload.induction with
  | bot => simp [drawing]
  | pt p =>
    classical
    simp only [drawing, indicator, box_event, e, f, band, mem_union, or_and_right, cases_point,
      ite_or]
    split_ifs with h h' <;> try simp
    exact (Set.disjoint_left.mp disj h.1 h'.1).elim

private def half (d : Block) (x : ℝ) : Block := ⟨x,d.ℓ/2,d.h⟩

omit [Theory] in
private lemma half_good (hd : d.Good w) (x) : (half d x).Good w :=
  ⟨half_pos hd.ℓ_pos,hd.h_pos,(half_lt_self hd.ℓ_pos).le.trans hd.3,
    (mul_le_mul_of_nonneg_right (half_lt_self hd.ℓ_pos).le hd.h_pos.le).trans hd.4⟩

private lemma Shape.bisect (t : P.Valid) (hd : d.Good w) (hr : 0 ≤ r)
    (hs : P.Shape c d r f) :
    ∃ f₁ f₂, P.Shape c (half d d.x) r f₁ ∧ P.Shape c (half d (d.x + d.ℓ/2)) r f₂ ∧
      ∀ᶠ n in UFrame.omega.f, f n = f₁ n + f₂ n := by
  have : ∀ n, Nonempty (Fin g → (P n).site) := fun n => ⟨((P n).b c).opp⟩
  obtain ⟨s,h⟩ := UFrame.omega.eventually_exists.mp hs
  refine ⟨fun n => (P n).simplex c _ (s n) r, fun n => (P n).simplex c _ (s n) r,
    .of_forall (fun n => ⟨_,rfl⟩),.of_forall (fun n => ⟨_,rfl⟩),?_⟩
  filter_upwards [h,t.plot] with n hn hp
  exact hn.trans (simplex_partition (hp.bench c).toValid hd.weak
    (half_good hd _).weak (half_good hd _).weak (by
      unfold Block.band half
      dsimp
      rw [Set.Ioc_union_Ioc_eq_Ioc]
      · ring_nf
      all_goals linarith [hd.ℓ_pos])
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) rfl rfl _ hr)

namespace Climate

variable [PNT.Chebotarev] (t : P.Climate H h) {a : ℝ} (ha : 0 ≤ a)
include ha t

private def factor (x : ℝ) := (1 - Real.exp (-x)) / x

private lemma halfCredit (k : ℕ)
    (hd : d.Good w) (hr : 0 ≤ r) (hs : P.Shape c d r f) {b : ℝ}
    (hb : b < d.ℓ * d.h / (w) / 2 * tail 1 r a * factor (d.ℓ / 2^k)) :
    ∃ z > b, Credit (L := fun n => (P n).L) D H h P.rack a f z := by
  induction k generalizing b d f with
  | zero =>
    have hℓ := hd.ℓ_pos
    have hW := t.width
    have hF : (0:ℝ) < F.d := by exact_mod_cast F.d_pos
    let s := d.h / F.d * (1 - Real.exp (-d.ℓ)) / W.w
    have hs₀ : 0 < s := by
      have hh := hd.h_pos
      have he : 0 < 1 - Real.exp (-d.ℓ) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hℓ))
      unfold s; positivity
    have hs₁ : s ≤ 1 := by
      unfold s
      field_simp
      have hb' : 1 - Real.exp (-d.ℓ) ≤ d.ℓ := by linarith [Real.add_one_le_exp (-d.ℓ)]
      linarith [mul_le_mul_of_nonneg_right hb' hd.h_pos.le, hd.4]
    have hb' : b < s / 2 * tail 1 r a := by
      refine hb.trans_eq ?_
      rw [pow_zero, div_one, factor]
      unfold s
      field_simp
    obtain ⟨V,hv,eq,hv',ans⟩ := fill ha hr hs₀ hs₁ hb'
    exact ⟨_,ans,.single (t.witness hd hr hs hv hv' eq)⟩
  | succ k ih =>
    obtain ⟨f₁,f₂,h₁,h₂,he⟩ := hs.bisect t.valid hd hr
    rw [pow_succ', ← div_div] at hb
    have hb' : b/2 < d.ℓ/2 * d.h / (w) / 2 * tail 1 r a * factor (d.ℓ/2 / 2^k) := by
      refine (div_lt_div_of_pos_right hb (by norm_num)).trans_eq ?_
      ring_nf
    obtain ⟨x,hx,cx⟩ := ih (half_good hd _) h₁ hb'
    obtain ⟨y,hy,cy⟩ := ih (half_good hd _) h₂ hb'
    exact ⟨x+y,by linarith only [hx,hy],(cx.add cy).ae (he.mono (fun _ hh => hh.symm))⟩

public lemma credit (hd : d.Good w) (hr : 0 ≤ r) (hs : P.Shape c d r f) {b : ℝ}
    (hb : b < d.ℓ * d.h / (w) / 2 * tail 1 r a) :
    ∃ z > b, Credit (L := fun n => (P n).L) D H h P.rack a f z := by
  open scoped _root_.Topology in
  have ht : Tendsto factor (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : HasDerivAt (fun x => 1 - Real.exp (-x)) 1 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).neg.exp.const_sub 1
    apply h.tendsto_slope_zero_right.congr
    intro
    simp [factor,div_eq_mul_inv,mul_comm]
  open scoped _root_.Topology in
  have ha' : Tendsto (fun k : ℕ => d.ℓ / 2^k) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),
      .of_forall (fun _ => div_pos hd.ℓ_pos (by positivity))⟩
  have ht' := (ht.comp ha').const_mul (d.ℓ * d.h / (w) / 2 * tail 1 r a)
  rw [mul_one] at ht'
  obtain ⟨k,hk⟩ := (ht'.eventually (lt_mem_nhds hb)).exists
  exact t.halfCredit ha k hd hr hs hk

end Climate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
