module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Rect.Product

/-!
Register certificates for thermal play. Local tuples Y simultaneously give:
* one-sided control of each X via the same monotone trace-preserving map;
* at most exp(P) distinct endpoints per place, persistently through tensor.
This lets us charge one test rather than an exponentially expensive union.
Here we prove certificate transport and the key call comparison and exponential
budgets. We then wrap this into the game itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge

open SharedCat P2 P2.H Score _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped SimpleScore

variable {k : Knob} {s : Stage k} {A : Arith} {ι : Type*} [Fintype ι]
  {R : Region A ι} {V W N : A.C}

namespace Packet

structure Cert (p : Packet s R V) (t : ℝ)
    (X : Option (Cube s) → SimpleScore (Cut W))
    (Y : Option (Cube s) → ι → SimpleScore (Cut W)) : Prop where
  rational (l v) : (Y l v).Rational
  signed (l) : Signed l (X l).toScore (response s R t⁻¹ (Y l))
  persistent (v i j) :
    p.f (some i) v = p.f (some j) v → Y (some i) v = Y (some j) v


variable {p : Packet s R V} {t : ℝ}
    {X : Option (Cube s) → SimpleScore (Cut W)}
    {Y : Option (Cube s) → ι → SimpleScore (Cut W)}

open scoped Classical in
theorem Cert.card (h : p.Cert t X Y) (v) :
    (Finset.univ.image (fun i => Y (some i) v)).card ≤ Real.exp s.P := by
  classical
  obtain ⟨S,hc,hS⟩ := p.distinct v
  let φ (z : SimpleScore (Cut V)) : SimpleScore (Cut W) :=
    if hz : ∃ i, p.f (some i) v = z then Y (some hz.choose) v else 0
  have hφ (i) : φ (p.f (some i) v) = Y (some i) v := by
    let hz : ∃ j, p.f (some j) v = p.f (some i) v := ⟨i,rfl⟩
    unfold φ
    rw [_root_.dite_eq_left hz]
    exact h.persistent v _ _ hz.choose_spec
  apply le_trans _ hc
  norm_cast
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := φ))
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨_,hS i,hφ i⟩

def join (F : Option (Cube s) → SimpleScore (Cut W)) : SimpleScore (Cut W) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => F (some i))

theorem le_join (F : Option (Cube s) → SimpleScore (Cut W)) (i) :
    F (some i) ≤ join F :=
  Finset.le_sup' (fun i => F (some i)) (Finset.mem_univ i)

theorem rational_join {F : Option (Cube s) → SimpleScore (Cut W)}
    (h : ∀ l, (F l).Rational) : (join F).Rational :=
  Finset.sup'_induction _ _ (fun _ a _ b => a.sup b) (fun _ _ => h _)

theorem join_le {F : Option (Cube s) → SimpleScore (Cut W)} {z : Score (Cut W)}
    (h : ∀ i, (F (some i)).toScore ≤ z) : (join F).toScore ≤ z := by
  unfold join
  refine Finset.sup'_induction (p := fun x => SimpleScore.toScore x ≤ z) _ _ ?_ (fun i _ => h i)
  intro a ha b hb
  rw [SimpleScore.toScore_sup]
  exact sup_le ha hb

private theorem excess_mono {x y z w : Score (Cut W)}
    (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) (hw : w.Bounded)
    (hle : x ≤ z) (hle' : w ≤ y) (a) :
    x.excess y a ≤ z.excess w a := by
  refine le_trans (b := x.excess w a) ?_ ?_
  · rw [excess_inf hx.l1 hy.l1, excess_inf hx.l1 hw.l1]
    exact sub_le_sub le_rfl (trace_mono
      (hx.l1.inf (hw.l1.shift _)) (hx.l1.inf (hy.l1.shift _))
      (inf_le_inf le_rfl (shift_mono hle' le_rfl)))
  · exact sub_le_sub (trace_mono (hx.l1.sup (hw.l1.shift _))
      (hz.l1.sup (hw.l1.shift _)) (sup_le_sup hle le_rfl)) le_rfl

section
variable [Neutral W]

theorem Cert.excess (h : p.Cert t X Y) (ht : 0 < t) (a) :
    (join X).toScore.excess (X none).toScore a ≤
    ∑ v, R.weight v *
      (join (fun l => Y l v)).toScore.excess (Y none v).toScore a := by
  let J v := join (fun l => Y l v)
  have hJ (v) : (J v).Rational := rational_join (fun l => h.rational l v)
  have hu := bounded_response s R hJ t⁻¹
  have hw := bounded_response s R (h.rational none) t⁻¹
  have hz : (join X).toScore ≤ response s R t⁻¹ J := by
    refine join_le (fun i => le_trans (h.signed (some i)) ?_)
    exact response_mono s R (h.rational _) hJ (fun v => le_join (fun l => Y l v) i) _
  refine (excess_mono (join X).bounded_toScore (X none).bounded_toScore
    hu hw hz (h.signed none) a).trans ?_
  let B v := (Y none v).shift a
  let D v := J v ⊔ B v
  have hB (v) : (B v).Rational := (h.rational _ v).shift a
  have hD (v) : (D v).Rational := (hJ v).sup (hB v)
  have ht' := inv_pos.mpr ht
  have hle : response s R t⁻¹ J ⊔ response s R t⁻¹ B ≤ response s R t⁻¹ D :=
    sup_le (response_mono s R hJ hD (fun _ => le_sup_left) _)
      (response_mono s R hB hD (fun _ => le_sup_right) _)
  rw [Score.excess, ← response_shift s R p.weight_one (h.rational _) _ ht']
  refine (sub_le_sub (trace_mono (hu.l1.sup (bounded_response s R hB _).l1)
    (bounded_response s R hD _).l1 hle) le_rfl).trans ?_
  rw [trace_response s R hD ht', trace_response s R hB ht', ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_sub, ← SimpleScore.trace_toScore (D v), ← SimpleScore.trace_toScore (B v)]
  simp only [D,B,J,SimpleScore.toScore_sup, SimpleScore.toScore_shift,
    Score.excess, le_refl]

theorem Cert.zero (p : Packet s R V) (t : ℝ) :
    p.Cert (W := W) t (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ => SimpleScore.rational_zero, ?_,fun _ _ _ _ => rfl⟩
  intro l
  rw [response_zero s R p.weight_one, SimpleScore.toScore_zero]
  cases l <;> exact le_rfl

end

def rectangle (W N : A.C) :
    SimpleScore.Rect (size (X := Cut W)) (size (X := Cut N))
      (size (X := Cut (W ⊗ N))) where
  left :=
    { toFun := fun x => x ⊗ₖ ⊤
      map_sup' := fun _ _ => sup_tensorCut ..
      map_inf' := fun _ _ => inf_tensorCut ..
      map_top' := tensorCut_top_top ..
      map_bot' := bot_tensorCut .. }
  right :=
    { toFun := fun y => ⊤ ⊗ₖ y
      map_sup' := fun _ _ => tensorCut_sup ..
      map_inf' := fun _ _ => tensorCut_inf ..
      map_top' := tensorCut_top_top ..
      map_bot' := tensorCut_bot .. }
  volume x y := by
    change size (x ⊗ₖ (⊤ : Cut N) ⊓ ⊤ ⊗ₖ y) = _
    rw [← tensorCut_eq_inf, size_tensorCut]


theorem rectangle_sum (x : SimpleScore (Cut W)) (y : SimpleScore (Cut N)) :
    (rectangle W N).sum x y = x ⊠ₐ y := rfl

theorem tensor_toScore (x : SimpleScore (Cut W)) (y : SimpleScore (Cut N)) :
    (x ⊠ₐ y).toScore = x.toScore ⊠ₛ y.toScore := by
  rw [SimpleScore.tensor, SimpleScore.toScore_add]
  rfl

theorem tensor_mono {x x' : Score (Cut W)} {y y' : Score (Cut N)}
    (hx : x ≤ x') (hy : y ≤ y') : x ⊠ₛ y ≤ x' ⊠ₛ y' :=
  add_mono (fun a => tensorCut_mono (hx a) le_rfl) (fun a => tensorCut_mono le_rfl (hy a))

theorem Cert.tensor [TensorSlope A] [Neutral W] [Neutral N]
    {X' : Option (Cube s) → SimpleScore (Cut N)}
    {Y' : Option (Cube s) → ι → SimpleScore (Cut N)}
    (h : p.Cert t X Y) (h' : p.Cert t X' Y') :
    p.Cert t (fun l => X l ⊠ₐ X' l) (fun l v => Y l v ⊠ₐ Y' l v) := by
  refine ⟨fun l v => (h.rational l v).tensor (h'.rational l v), ?_, ?_⟩
  · intro l
    rw [tensor_toScore, response_tensor s R (h.rational _) (h'.rational _)]
    have a := h.signed l
    have b := h'.signed l
    cases l <;> exact tensor_mono a b
  · intro v i j e
    rw [h.persistent _ _ _ e, h'.persistent _ _ _ e]

section
variable [Neutral V]

theorem Fine.cert {H : Option (Cube s) → SimpleScore (Cut V)}
    {c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hf : ∀ l, p.Fine l (t*c) c (H l)) :
    p.Cert t (fun l => (H l).scale (t*c)) (fun l v => (p.letter l v).scale (t*c)) := by
  refine ⟨fun l v => (p.rational l v).scale _, ?_, ?_⟩
  · intro l
    rw [SimpleScore.toScore_scale,response_scaled s R ht hc,p.response_letter _ hc]
    cases l
    · exact scale_mono _ (hf none).signed
    · exact scale_mono _ (hf (some _)).signed
  · intro v i j e
    simp only [letter,e]

end

open SimpleScore

private theorem mgf_sup (x y z : SimpleScore (Cut W)) :
    (x ⊔ y).mgf z size ≤ x.mgf z size + y.mgf z size := by
  rw [← displacement_exp, ← displacement_exp, ← displacement_exp, ← FiniteLaw.add_apply]
  apply FiniteLaw.exp_le_of_call
  intro a
  rw [FiniteLaw.add_apply, displacement_call, displacement_call, displacement_call]
  exact call_sup_le _ _ _ size_isVol _

private theorem mgf_sup' (z : SimpleScore (Cut W)) {b : ℝ}
    {S : Finset (SimpleScore (Cut W))} (hS : S.Nonempty)
    (h : ∀ x ∈ S, x.mgf z size ≤ b) :
    (S.sup' hS id).mgf z size ≤ S.card * b := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton x =>
    simpa using h x (Finset.mem_singleton_self _)
  | cons x S hx hS ih =>
    rw [Finset.sup'_cons hS, Finset.card_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ b]
    refine (mgf_sup _ _ _).trans (_root_.add_le_add (h _ ?_) (ih ?_))
    · simp
    · exact fun y hy => h y (Finset.mem_cons.mpr (.inr hy))


theorem Cert.mgf [Neutral W] (h : p.Cert t X Y) (ht : 0 < t) :
    (join X).mgf (X none) size ≤ ∑ v, R.weight v *
      (join (fun l => Y l v)).mgf (Y none v) size := by
  have hE : ((join X).displacement (X none) size) Real.exp ≤
      (∑ v, R.weight v •
        (join (fun l => Y l v)).displacement (Y none v) size) Real.exp := by
    apply FiniteLaw.exp_le_of_call
    intro a
    simp only [FiniteLaw.sum_apply, FiniteLaw.smul_apply, displacement_call,
      call_toScore_trace]
    exact h.excess ht a
  simpa only [FiniteLaw.sum_apply, FiniteLaw.smul_apply, displacement_exp] using hE

structure Paid (p : Packet s R V) (t : ℝ)
    (X : Option (Cube s) → SimpleScore (Cut W))
    (Y : Option (Cube s) → ι → SimpleScore (Cut W))
    (b : ℝ) : Prop where
  pos : 0 < b
  cert : p.Cert t X Y
  earns (i v) : (Y (some i) v).mgf (Y none v) size ≤ b

variable {b : ℝ}

theorem Paid.test [Neutral W] (h : p.Paid t X Y b) (ht : 0 < t) :
    (join X).mgf (X none) size ≤ Real.exp s.P * b := by
  classical
  refine (h.cert.mgf ht).trans ?_
  suffices h' : ∀ v, (join (fun l => Y l v)).mgf (Y none v) size ≤ Real.exp s.P * b by
    calc
      _ ≤ ∑ v, R.weight v * (Real.exp s.P * b) := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (h' v) (R.shift v).weight_pos.le
      _ = _ := by rw [← Finset.sum_mul, p.weight_one, one_mul]
  intro v
  have hS := Finset.univ_nonempty.image (fun i => Y (some i) v)
  rw [show join (fun l => Y l v) = Finset.sup' _ hS id
    from (Finset.sup'_image hS id).symm]
  refine (mgf_sup' _ hS ?_).trans (mul_le_mul_of_nonneg_right (h.cert.card v) h.pos.le)
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact h.earns i v

theorem Paid.zero [Neutral W] (p : Packet s R V) (t : ℝ) (hm : mass W = 1) :
    p.Paid (W := W) t (fun _ => 0) (fun _ _ => 0) 1 := by
  refine ⟨zero_lt_one, Cert.zero p t, fun _ _ => ?_⟩
  simp [mgf,SimpleScore.pair_self,law_total,size_top,hm]

theorem Paid.tensor [TensorSlope A] [Neutral W] [Neutral N]
    {X' : Option (Cube s) → SimpleScore (Cut N)}
    {Y' : Option (Cube s) → ι → SimpleScore (Cut N)} {b'}
    (h : p.Paid t X Y b) (h' : p.Paid t X' Y' b') :
    p.Paid t (fun l => X l ⊠ₐ X' l) (fun l v => Y l v ⊠ₐ Y' l v) (b*b') := by
  refine ⟨mul_pos h.pos h'.pos,h.cert.tensor h'.cert,fun i v => ?_⟩
  rw [← rectangle_sum, ← rectangle_sum, Rect.mgf_sum _ _ _ _ _
    size_isVol size_isVol LengthLattice.isSize]
  refine mul_le_mul (h.earns i v) (h'.earns i v) ?_ h.pos.le
  exact pair_nonneg _ _ size_isVol (by intros; positivity)


open FiniteLaw

variable {u c : ℝ}

theorem letter_mgf (p : Packet s R V) (i v) (hu : Small s u) :
    ((p.letter (some i) v).scale u).mgf ((p.letter none v).scale u) size ≤
      1 + (1/2 + δ s)*u^2 := by
  rw [mgf, SimpleScore.pair_scale _ _ _ hu.pos.le hu.pos.le, map_apply]
  apply le_trans (b := (p.letter (some i) v).pair (p.letter none v) size
    (fun z => 1 + u*(z.1-z.2) + u^2 * ((z.1-z.2)^2/2) + u^2 * (δ s/4)))
  · refine pair_mono _ _ size_isVol ?_
    intro x hx y hy
    dsimp only
    rw [← mul_sub]
    apply hu.upper
    rcases p.letter_range (some i) v with ⟨a,b⟩
    rcases p.letter_range none v with ⟨c,d⟩
    rw [abs_le]
    constructor
    · linarith [le_jump a hx, jump_le d hy]
    · linarith [le_jump c hy, jump_le b hx]
  rw [eval_add, pair_constant (c := u^2 * _), eval_add, eval_add, pair_total,
    eval_const_mul, eval_sub, pair_fst_eval _ _ _ (fun x => x),
    pair_snd_eval _ _ _ (fun x => x), law_id, law_id, ← SimpleScore.trace,
    ← SimpleScore.trace, p.trace_letter, p.trace_letter, eval_const_mul, eval_div, ← dsq,
    ← d₂_toScore_sq, size_bot, p.size_one]
  linarith [mul_le_mul_of_nonneg_left (p.letter_sq i v) (sq_nonneg u),
    mul_nonneg (sq_nonneg u) (δ_pos s).le]

private theorem sq_eq (g : SimpleScore (Cut V)) :
    g.sq size = g.toScore.d₂ 0 ^ 2 := by
  rw [← SimpleScore.toScore_zero, d₂_toScore_sq, dsq,
    show (0 : SimpleScore (Cut V)) = SimpleScore.const 0 from rfl,
    pair_const_right,map_apply]
  simp only [sub_zero,SimpleScore.sq]

variable [Neutral V]

theorem Fine.gain {l a} {g : SimpleScore (Cut V)}
    (h : p.Fine l u c g) (hu : Small s u)
    (ha : 1 ≤ |a|) (ha' : |a| ≤ 1/β s) :
    1 + a*u*(2*s.P) + (a*u)^2 * ((p.G l).sq size/2 - δ s) ≤
      g.law size (fun x => Real.exp (a*u*x)) := by
  apply le_trans (b := g.law size (fun x =>
    1 + a*u*x + (a*u)^2 * (x^2/2) - (a*u)^2 * (δ s/4)))
  · rw [eval_sub, law_constant (c := (a*u)^2 * _), eval_add, eval_add, law_total,
      eval_const_mul, law_id, eval_const_mul, eval_div, ← SimpleScore.sq,
      size_bot, p.size_one, sub_zero, one_mul, sq_eq, sq_eq]
    exact hu.lower_trace ha h.trace h.sq
  · refine law_mono _ size_mono fun x hx => hu.lower ?_ ha'
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (le_jump h.lo hx))]
    exact jump_le (h.hi.trans (p.G_range l).2) hx

theorem Fine.paid {H : Option (Cube s) → SimpleScore (Cut V)}
    (ht : 0 < t) (hc : 0 < c) (hu : Small s (t*c))
    (hf : ∀ l, p.Fine l (t*c) c (H l)) :
    p.Paid t (fun l => (H l).scale (t*c)) (fun l v => (p.letter l v).scale (t*c))
      (1 + (1/2 + δ s)*(t*c)^2) := by
  have := δ_pos s
  exact ⟨by positivity, Fine.cert ht hc hf, fun i v => p.letter_mgf i v hu⟩

/-! ## Setting up play -/

def arena (W : A.C) (hm : mass W = 1) : Arena where
  L := Cut W
  vol := size
  full := by exact size_isFull
  unit := (size_top _).trans hm

variable (p) in
def setup : Setup where
  I := Cube s
  θ := β s
  θ_pos := β_pos s
  θ_lt := β_lt s
  J := steps s
  δ := δ s
  δ_pos := δ_pos s
  δ_lt := δ_lt s
  K := Real.exp s.P
  K_pos := Real.exp_pos _
  K_le := (Cube.card s).symm ▸ exp_budget s
  M := M s
  M_one := M_one s
  A := 2*s.P
  A_nonneg := by positivity
  A_le := by linarith [M_big s, s.P_pos]
  probe := arena V p.mass_one
  G := p.G
  G_lo l := (p.G_range l).1
  G_hi l := (p.G_range l).2
  dsq_lo i := by
    have h := (p.G_sq i).1
    rw [d₂_toScore_sq] at h
    exact h
  dsq_hi i := by
    have h := (p.G_sq i).2
    rw [d₂_toScore_sq] at h
    exact h

variable (p)

def Plays (t : ℝ) (B : p.setup.Board) : Prop :=
  ∃ (W : A.C) (_ : Neutral W) (hm : mass W = 1),
    ∃ X Y b, p.Paid (W := W) t X Y b ∧ B = ⟨arena W hm,X,b⟩

theorem plays_zero (t : ℝ) :
    p.Plays t (p.setup.zero p.setup.probe) :=
  ⟨V,inferInstance,p.mass_one,_,_,_,Paid.zero p t p.mass_one,rfl⟩

theorem move {H : Option (Cube s) → SimpleScore (Cut V)} (hu : Small s u)
    (hf : ∀ l, p.Fine l u c (H l)) : p.setup.Move u H := by
  refine ⟨fun l => (hf l).lo, fun l => (hf l).hi, fun l => ?_⟩
  have ha : 1 ≤ |p.setup.a l| ∧ |p.setup.a l| ≤ 1/β s := by
    cases l
    · exact (a_bounds s).2
    · change 1 ≤ |1/β s| ∧ |1/β s| ≤ 1/β s
      rw [abs_of_pos (one_div_pos.mpr (β_pos s))]
      exact ⟨(a_bounds s).1,le_rfl⟩
  exact (hf l).gain hu ha.1 ha.2

variable [TensorSlope A]

theorem game (ht : 0 < t) (hs : ∀ c, 0 < c → c ≤ 1 → Small s (t*c)) :
    p.setup.Game t (p.Plays t) where
  pass := by
    rintro _ ⟨W,_,_,_,_,_,h,rfl⟩
    exact ⟨h.pos,h.test ht⟩
  extend := by
    rintro _ ⟨W,_,hm,X,Y,b,h,rfl⟩
    have hm' : mass (W ⊗ V) = 1 := by rw [mass_tensor,hm,p.mass_one,one_mul]
    refine ⟨arena _ hm',rectangle W V,?_,?_⟩
    · have h' := h.tensor (Paid.zero p t p.mass_one)
      simp only [mul_one, ← rectangle_sum, Rect.sum_zero] at h'
      exact ⟨_,inferInstance,hm',_,_,_,h',rfl⟩
    · rintro _ ⟨j,hj,rfl⟩
      have hc := pow_pos (ratio_pos s) j
      have hu := hs _ hc (pow_le_one₀ (ratio_pos s).le (ratio_le s))
      choose H hf using fun l => p.exists_fine l hu hj
      exact ⟨H,p.move hu hf,_,inferInstance,hm',_,_,_,h.tensor (Fine.paid ht hc hu hf),rfl⟩

theorem ready : p.setup.Ready := by
  unfold Setup.Ready
  filter_upwards [small_moves s] with t ⟨ht,hs⟩
  exact ⟨_,_,p.game ht hs,p.plays_zero t⟩

/-- Pair packing conclusion. -/
theorem closePair : p.ClosePair := by
  obtain ⟨i,j,hne,h⟩ := p.setup.packing p.ready
  apply p.closePair_of_G hne
  rw [d₂_toScore_sq]
  refine h.trans ?_
  rw [Setup.error, show p.setup.N = 2^s.m from Cube.card s]
  exact packing_error s

end Packet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
