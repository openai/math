module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RfAmplitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Pricing.Forms

/-!
# Dyadic pricing for the deterministic remainder

Rf8. Pass from quadratic and cubic terms with optional cutoff windows to
individual dyadic interactions. There are rules with direct prices and a
rule with normal-form gain. Apply to the deterministic error terms,
with the power counting grouped under `Deals`. The final expansion is
in `Desk`; `provides_residual` obtains the contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Pricing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll

open Micro Ultra Set
open scoped FastInstances
open Freq (N)

variable {I : Type} {X : Indices}

section
open scoped Ultra.Grow

/-! ## The book, giving internal data and operations -/

structure Book (I : Type) (X : Indices) where
  s : Sys I X
  T : ℝ
  r : ℝ → FSeq 3 I
  r' : ℝ → FSeq 3 I
  v : ℝ → Piece → FSeq 3 I
  v' : ℝ → Piece → FSeq 3 I

abbrev Book.span (f : Book I X) := Icc 0 f.T

variable [Freq]

structure Ready [Engine] [Fintype I] (f : Hy (Book I X)) : Prop where
  hs : Good f.s
  hist : Ev (StrongHist N f.T f.r f.r')
  active (t : Hy ℝ) : Ev (t ∈ f.span) → Active (f.r t)
  run : Ev (RunPieces N f.T f.v f.v')
  amp (t : Hy ℝ) : Ev (t ∈ f.span) → Amp f.s t (f.v t) (f.v' t)

abbrev Better (f : Hy (Book I X)) := Mild f.s f.T f.r f.r'

abbrev Source (I : Type) := ℝ → FSeq 3 I

/-- Winning means having paid the raw cost and (assuming `Better`)
the response cost, both with a power saving. -/
abbrev Win (f : Hy (Book I X)) (x : Hy (Source I)) :=
  Deferred f.s f.T (Better f) x

variable {f : Hy (Book I X)} {t : Hy ℝ}

namespace Win

variable {x y : Hy (Source I)}

theorem zero : Win f 0 :=
  ⟨fun _ => CheapAt.zero, fun _ => .zero⟩

theorem add (h : Win f x) (k : Win f y) : Win f (x + y) :=
  ⟨fun ht => (h.raw ht).add (k.raw ht), fun g => (h.resp g).add (k.resp g)⟩

theorem neg (h : Win f x) : Win f (-x) :=
  ⟨fun ht => (h.raw ht).neg, fun g => (h.resp g).neg⟩

theorem congr (h : Win f x) (e : Ev (EqOn x y f.span)) : Win f y :=
  ⟨fun ht => (h.raw ht).congr (filter_all _ => (¡e) ¡ht), fun g => (h.resp g).congr e⟩

theorem pool {x : Hy (ℝ → Source I)} (h : ∀ p : Hy ℝ, Dyad p → Win f (x p)) :
    Win f (∑ p ∈ dyads N, x p) where
  raw ht := by
    simp only [Finset.sum_apply]
    exact CheapAt.hsum dyads_card fun p hp => (h p hp).raw ht
  resp g := CheapResponse.hsum dyads_card fun p hp => (h p hp).resp g

end Win

namespace Ready

variable [Engine] [Fintype I] (hf : Ready f)
include hf

theorem time : Ev (f.T ∈ Icc 0 1) := hf.hist.mono fun g => g.time

theorem base [GalAPI] : Ev (GenBase N f.s) :=
  filter_all _ => (¡(hf.hs.galData)).genBase (¡Freq.huge.one_lt).le

variable [GalAPI] [Later] [EnergyAPI] {x : Hy (Source I)}

theorem direct (hc : Ev (ContinuousOn x f.span))
    (hx : ∀ t : Hy ℝ, Ev (t ∈ f.span) → RBall subpow.Little (vsob 0.505) (x t) N⁻¹) :
    Win f x :=
  ⟨fun ht => (hx _ ht).vsob_weak (by norm_num),
    fun _ _ ht => response sharp_le hf.hs hf.time hc hx ht⟩

/-- To win for continuous, finitely localized sources, we can assume
they're not negligible at some time. -/
theorem paying (hc : Ev (ContinuousOn x f.span))
    (hs : ∀ t : Hy ℝ, Shelled (x t))
    (h : ∀ t : Hy ℝ, Ev (t ∈ f.span) → ¬ x t ≋ 0 → Win f x) :
    Win f x := by
  by_cases he : ∃ t : Hy ℝ, Ev (t ∈ f.span) ∧ ¬ x t ≋ 0
  · obtain ⟨t, ht, hu⟩ := he
    exact h t ht hu
  refine hf.direct hc fun t ht => ?_
  have e : x t ≋ 0 := of_not_not fun hu => he ⟨t, ht, hu⟩
  exact (e.dust_vsob (hs t) _).tiny_little subpow_le_poly Freq.tame.inv

end Ready

/-! ## Windows -/

inductive Cut
  | mu (f : Flavor)
  | nu (f : Flavor)
  | z
  | out

def Cut.atN : Cut → ℝ → ℝ
  | .mu f => f.mu
  | .nu f => f.nu
  | .z => fun n => n ^ (0.97 : ℝ)
  | .out => fun n => n ^ (0.60 : ℝ)

theorem Cut.one (k : Cut) : Ev (1 ≤ k.atN N) := by
  filter_upwards [Freq.huge.one_lt] with _ g
  cases k
  case mu f | nu f => cases f <;> exact Real.one_le_rpow g.le (by norm_num)
  all_goals exact Real.one_le_rpow g.le (by norm_num)

inductive Window
  | all
  | lo (k : Cut)
  | hi (k : Cut)

namespace Window

def op : Window → ℝ → FOp 3 I I
  | .all, _ => LinearMap.id
  | .lo k, n => lpLow (k.atN n)
  | .hi k, n => LinearMap.id - lpLow (k.atN n)

def Live (W : Window) (p : Hy ℝ) : Prop :=
  match W with
  | .all => True
  | .lo k => p ≲ₛ k.atN N
  | .hi k => k.atN N ≲ₛ p

variable (W : Window) {p : Hy ℝ}

def part (n p : ℝ) : FOp 3 I I := W.op n ∘ₗ lpBand p

theorem pass : Pass (W.op (I := I) N) := by
  cases W with
  | all => exact .id
  | lo k => exact .low k.one
  | hi k => exact .sub .id (.low k.one)

theorem band (dp : Dyad p) : Band 16 p (W.part (I := I) N p) :=
  (Band.lp16 dp.one_le).post W.pass

omit [Freq] in
theorem sum {n : ℝ} (hn : 1 ≤ n) {x : FSeq 3 I} (hx : Capped n x) :
    ∑ p ∈ dyads n, W.part n p x = W.op n x := by
  simp only [part, LinearMap.comp_apply, ← map_sum, sum_dyads_lpBand hn hx]

theorem live (dp : Dyad p) {x : Hy (FSeq 3 I)} (h : ¬ W.part N p x ≋ 0) : W.Live p := by
  cases W with
  | all => trivial
  | lo k =>
    change p ≲ₛ k.atN N
    by_contra hh
    have s : Ev (3 * k.atN N < p / 3) := by fgrow [dp.one_le, k.one, hh]
    refine h (.of_eq ?_)
    filter_upwards [dp.one_le, k.one, s] with _ hp hk g
    refine ((inSupp_lpLow hk).read (y := 0) ?_).trans (map_zero _)
    intro i hi
    exact supported_lpBand hp _ _ fun l => g.not_ge ((mem_ann.mp l).1.trans hi)
  | hi k =>
    change k.atN N ≲ₛ p
    by_contra hh
    have s : Ev (3 * p ≤ k.atN N) := by fgrow [dp.one_le, k.one, hh]
    refine h (.of_eq ?_)
    filter_upwards [dp.one_le, k.one, s] with _ hp hk g
    exact sub_eq_zero.mpr (lpLow_eq (zero_lt_one.trans_le hk) ((supported_lpBand hp x).mono
      ((ann_subset_fball ..).trans (fball_mono g)))).symm

end Window

/-! ## Input price profiles -/

inductive Tag
  | stat (i : Piece)
  | rem

namespace Tag

/-- Prices α for a peak input, β for an ℓ² input; dα and dβ if allowing
one relative time derivative (costing also undifferentiated fields). -/
def α : Tag → ℝ → ℝ → ℝ
  | .stat i => i.size
  | .rem => fun n p => p ^ (0.995 : ℝ) / n

def β : Tag → ℝ → ℝ → ℝ
  | .stat i => i.size
  | .rem => fun n p => p ^ (-0.505 : ℝ) / n

def dα : Tag → ℝ → ℝ → ℝ
  | .stat i => i.dsize
  | .rem => fun n p => p ^ (1.965 : ℝ) / n

def dβ : Tag → ℝ → ℝ → ℝ
  | .stat i => i.dsize
  | .rem => fun n p => p ^ (0.465 : ℝ) / n

def Range (i : Tag) (p : Hy ℝ) : Prop :=
  match i with
  | .stat k => k.InBand p
  | .rem => p ≲ₛ N

theorem Range.up {i : Tag} {p : Hy ℝ} (h : i.Range p) : p ≲ₛ N := by
  cases i with
  | stat k => exact Piece.InBand.upper h
  | rem => exact h

variable {p : Hy ℝ}

theorem tame (i : Tag) (dp : Dyad p) : Tame (i.dα N p) ∧ Tame (i.dβ N p) := by
  cases i with
  | stat k => exact ⟨k.dsize_tame dp, k.dsize_tame dp⟩
  | rem =>
    constructor <;> exact (dp.tame.rpow_posBase dp.pos _).div Freq.tame

theorem inc (i : Tag) (dp : Dyad p) : i.α N p ≲ₛ i.dα N p ∧ i.β N p ≲ₛ i.dβ N p := by
  cases i with
  | stat k =>
    suffices k.size N p ≲ₛ k.dsize N p from ⟨this, this⟩
    by_cases h : k = .z
    · simp only [Piece.dsize, ite_eq_left h]
      fgrow [dp.one_le]
    · simp only [Piece.dsize, ite_eq_right h]
      exact .refl _
  | rem =>
    dsimp only [α, dα, β, dβ]
    fgrow [dp.one_le, Freq.huge.pos]

end Tag

/-- A filtered input for one term. -/
structure Leg where
  tag : Tag
  win : Window

namespace Leg

def x (i : Leg) (f : Book I X) (t : ℝ) : FSeq 3 I :=
  match i.tag with
  | .stat k => f.v t k
  | .rem => f.r t

def dx (i : Leg) (f : Book I X) (n t : ℝ) : FSeq 3 I :=
  match i.tag with
  | .stat k => f.v' t k - f.s.lin n t (f.v t k)
  | .rem => f.r' t - f.s.lin n t (f.r t)

def val (i : Leg) (f : Book I X) (n t : ℝ) : FSeq 3 I :=
  i.win.op n (i.x f t)

def part (i : Leg) (f : Book I X) (n p t : ℝ) : FSeq 3 I :=
  i.win.part n p (i.x f t)

/-- Possible input scale. -/
def Live (i : Leg) (p : Hy ℝ) : Prop :=
  Ev (1 ≤ p) ∧ i.tag.Range p ∧ i.win.Live p

theorem Live.up {i : Leg} {p : Hy ℝ} (h : i.Live p) : p ≲ₛ N := h.2.1.up

section

omit [Freq]

variable (i : Leg) {f : Book I X} {n : ℝ}
  (hr : StrongHist n f.T f.r f.r') (hv : RunPieces n f.T f.v f.v')
include hr hv

theorem sum (hn : 1 ≤ n) {t} (ht : t ∈ f.span) :
    ∑ p ∈ dyads n, i.part f n p t = i.val f n t := by
  refine i.win.sum hn (x := i.x f t) ?_
  obtain ⟨_ | _, _⟩ := i
  · exact hv.capped ht _
  · exact hr.capped ht

theorem motion :
    PathDerivOn f.span (i.x f) (fun t => f.s.lin n t (i.x f t) + i.dx f n t) := by
  obtain ⟨_ | _, _⟩ := i <;> simp only [x, dx, add_sub_cancel]
  · exact hv.deriv _
  · exact hr.deriv

end

end Leg

variable {p q r o : Hy ℝ} [Fintype I]

namespace Ready

variable [Engine] (hf : Ready f)
include hf

theorem cont (i : Leg) (dp : Dyad p) :
    Ev (ContinuousOn (i.part f N p) f.span) := by
  filter_upwards [hf.hist, hf.run, (i.win.band (I := I) dp).pass.continuous]
    with _ hr hv g
  exact g.comp_continuousOn (i.motion hr hv).continuousOn

theorem bal (ht : Ev (t ∈ f.span)) :
    OBall subpow (vsob 0.505) (f.r t) N⁻¹ := by
  refine RBall.trans (RBall.of_ball (filter_all _ => (¡(hf.hist)).ball _ ¡ht))
    (by fgrow [radius_soft, Freq.huge.pos])

theorem capStat (ht : Ev (t ∈ f.span)) (k : Piece) : Ev (Capped N (f.v t k)) :=
  filter_all _ => (¡(hf.run)).capped ¡ht _

variable (ht : Ev (t ∈ f.span))
include ht

theorem act [VertexAPI] (i : Leg) : Active (i.x f t) := by
  obtain ⟨_ | _, _⟩ := i
  · exact ((hf.amp _ ht).profile _ (hf.capStat ht _)).active
  · exact hf.active t ht

theorem modPart [VertexAPI] (i : Leg) (dp : Dyad p) : ModArr (i.part f N p t) :=
  ((hf.act ht i).pass (i.win.band dp).pass).mod

variable [Later] [PassAPI]

theorem live (i : Leg) (dp : Dyad p) (h : ¬ i.part f N p t ≋ 0) : i.Live p := by
  refine ⟨dp.one_le, ?_, i.win.live dp h⟩
  by_contra hh
  obtain ⟨(k|_), W⟩ := i
  · exact h (((hf.amp _ ht).on_band k (hf.capStat ht _) dp (W.band dp)).tail hh)
  · have b := (hf.active _ ht).high_band (W.band dp) hh 0
    simp only [vsob_zero] at b
    exact h b.to_fuzz

end Ready

omit [Fintype I] in
theorem bufferBand (dp : Dyad p) :
    Band (4 * 2048) p (buf (I := I) 2048 p) :=
  Band.buf (.of_forall (by norm_num)) (by ugrow []) dp.one_le

theorem fromSob (dp : Dyad p) {x : Hy (FSeq 3 I)} {a : ℝ}
    (hx : OBall subpow (vsob a) x N⁻¹) :
    Peak subpow (buf 2048 p x) (bern p * (p ^ (-a) * N⁻¹)) ∧
    OBall subpow 1 (buf 2048 p x) (p ^ (-a) * N⁻¹) := by
  have b := bufferBand (I := I) dp
  have s := b.box.mono fun g => g.out.write x
  have h := ((b.pass.obd _ _).ap₁ hx).ann_down (by norm_num) s
  exact ⟨h.peak_ann dp.one_le (by norm_num) s, h⟩

variable [VertexAPI] [Later] [PassAPI]

namespace Ready

variable [Engine] (hf : Ready f) (ht : Ev (t ∈ f.span))
include hf ht

theorem price (i : Leg) (dp : Dyad p) :
    Peak subpow (buf 2048 p (i.x f t)) (i.tag.α N p) ∧
    OBall subpow 1 (buf 2048 p (i.x f t)) (i.tag.β N p) := by
  obtain ⟨(k|_), W⟩ := i
  · have b := ((hf.amp _ ht).on_band k (hf.capStat ht _) dp (bufferBand dp)).peak
    exact ⟨b, b.ball⟩
  · obtain ⟨u, v⟩ := fromSob dp (hf.bal ht)
    refine ⟨u.trans ?_, v.trans ?_⟩
    · dsimp only [Tag.α, bern]
      fgrow [dp.pos, Freq.huge.pos]
    · dsimp only [Tag.β, div_eq_mul_inv]
      exact .refl _

theorem priceD (hb : Better f) (i : Leg) (dp : Dyad p) :
    Peak subpow (buf 2048 p (i.dx f N t)) (i.tag.dα N p) ∧
    OBall subpow 1 (buf 2048 p (i.dx f N t)) (i.tag.dβ N p) := by
  obtain ⟨(k|_), W⟩ := i
  · have b := ((hf.amp _ ht).on_bandD k
      (filter_all _ => (¡(hf.run)).capped' ¡ht _) dp (bufferBand dp)).peak
    exact ⟨b, b.ball⟩
  · obtain ⟨u, v⟩ := fromSob dp (hb ht)
    refine ⟨u.trans ?_, v.trans ?_⟩
    · dsimp only [Tag.dα, bern]
      fgrow [dp.pos, Freq.huge.pos]
    · simp only [Tag.dβ, div_eq_mul_inv, neg_neg]
      exact .refl _

end Ready

end

section

variable [Freq] {f : Hy (Book I X)} {p q r o t : Hy ℝ} {i j k : Leg} {W : Window}

/-! ## Prices sufficient to win a quadratic term -/

def QRate (i j : Tag) (p q o : Hy ℝ) (a : ℝ) : Prop :=
  o ^ a * (qCost p q * i.α N p * j.β N q) ≺ₛ N⁻¹

def dPrice (i j : Tag) (n p q o : ℝ) : ℝ :=
  divCost p q o * i.dα n p * j.dβ n q

/-- Normal-form rule: high inputs, winning the raw price at negative
regularity and the ticket price at positive regularity. -/
def QNormal (i j : Tag) (p q o : Hy ℝ) : Prop :=
  (1 ≺ₛ p) ∧ (1 ≺ₛ q) ∧ QRate i j p q o (-0.465) ∧
    o ^ (0.505 : ℝ) * dPrice i j N p q o ≺ₛ N⁻¹

def QDeal (i j : Leg) (W : Window) : Prop :=
  ∀ p q o : Hy ℝ, i.Live p → j.Live q → Ev (1 ≤ o) → o ≲ₛ N → W.Live o →
    QRate i.tag j.tag p q o 0.505 ∨ QRate j.tag i.tag q p o 0.505 ∨
    QNormal i.tag j.tag p q o

namespace Book

def qTerm (f : Book I X) (n : ℝ) (i j : Leg) (W : Window) : Source I :=
  fun t => W.op n (f.s.q n t (i.val f n t) (j.val f n t))

def qAtom (f : Book I X) (n : ℝ) (i j : Leg) (W : Window) (p q o : ℝ) : Source I :=
  fun t => W.part n o (f.s.q n t (i.part f n p t) (j.part f n q t))

def pair (f : Book I X) (i j : Leg) (t : ℝ) : Pair I :=
  outer (i.x f t) (j.x f t)

def dPair (f : Book I X) (n : ℝ) (i j : Leg) (t : ℝ) : Pair I :=
  outer (i.dx f n t) (j.x f t) + outer (i.x f t) (j.dx f n t)

omit [Freq]

variable {f : Book I X} {n : ℝ}

theorem pair_motion (hr : StrongHist n f.T f.r f.r') (hv : RunPieces n f.T f.v f.v') :
    PairMotion f.s n f.T (f.pair i j) (f.dPair n i j) := by
  intro k t ht
  refine ((i.motion hr hv k.1 t ht).mul (j.motion hr hv k.2 t ht)).congr_deriv ?_
  simp only [pair, onFst_outer, onSnd_outer, dPair, Pi.add_apply, outer_apply, add_mul, mul_add]
  abel

theorem q_sum (hn : 1 ≤ n) (hr : StrongHist n f.T f.r f.r') (hv : RunPieces n f.T f.v f.v') :
    EqOn (∑ p ∈ dyads n, ∑ q ∈ dyads n, ∑ o ∈ dyads n, f.qAtom n i j W p q o)
      (f.qTerm n i j W) f.span := by
  intro t ht
  simp only [Finset.sum_apply, qAtom, W.sum hn (f.s.capped_q hn _ _ _)]
  simp only [← map_sum, j.sum hr hv hn ht, ← LinearMap.sum_apply, i.sum hr hv hn ht, qTerm]

end Book

omit [Freq] in
theorem buffer (i : Leg) {p : ℝ} (hp : 1 ≤ p) (f : Book I X) (n t : ℝ) :
    i.win.part n p (buf 2048 p (i.x f t)) = i.part f n p t :=
  congrArg (i.win.op n) ((inSupp_lpBand hp).read fun _ h =>
    buf_eqOn (by norm_num) hp _ (ann_mono (by norm_num) (by norm_num) (zero_le_one.trans hp) h))

theorem output {x : Hy (FSeq 3 I)} {cost : Hy ℝ}
    (hx : OBall subpow 1 x cost) (W : Window) (d : Dyad o)
    (a : ℝ) (small : o ^ a * cost ≺ₛ N⁻¹) :
    RBall subpow.Little (vsob a) (W.part N o x) N⁻¹ :=
  (((W.band d).pass.obd _ _ |>.ap₁ hx).ann_up (by norm_num)
    ((W.band d).box.mono fun g => g.out.write _) a).trans_rel (.inr small)

theorem testBuffered {x y : Hy (FSeq 3 I)} {A B C : Hy ℝ}
    (dp : Dyad p) (dq : Dyad q) {v : Hy (FVertex I I I)}
    (box : Ev (VertexAnn 2048 p q o v)) (fee : Fee sharp p q o v C)
    (hx : Peak subpow (buf 2048 p x) A) (hy : OBall subpow 1 (buf 2048 q y) B) :
    OBall subpow 1 (v (outer x y)) (C * A * B) := by
  refine (fee.peak.left hx hy).congr ?_
  filter_upwards [dp.one_le, dq.one_le, box] with _ hp hq g
  rw [fire_def]
  change v (outer (buf 2048 p x) (buf 2048 q y)) = _
  simpa only [crossOp_outer] using read_buf_cross g.inp (by norm_num) hp hq (outer x y)

theorem dPrice_tame (i j : Tag) (dp : Dyad p) (dq : Dyad q) (d : Dyad o) :
    Tame (dPrice i j N p q o) :=
  ((tame_divCost dp.tame dq.tame d.tame).mul (i.tame dp).1).mul (j.tame dq).2

-- Crude consequence of the output side of a triangle (or quad).

theorem out_up [Later] {m : Hy ℝ}
    (hm : m ≲ₛ N) (hh : 1 ≺ₛ o → o ≲[sharp] m) : o ≲ₛ N := by
  by_cases lo : o ≲ₛ 1
  · fgrow [lo, Freq.huge.one_lt]
  · exact ((hh lo).mono sharp_le).trans hm

theorem max_up (hp : p ≲ₛ N) (hq : q ≲ₛ N) : max p q ≲ₛ N := by
  have h : Ev (max p q = p ∨ max p q = q) := .of_forall (max_choice ..)
  rcases ev_or.mp h with g | g
  · exact .trans (.of_ev_eq g) hp
  · exact .trans (.of_ev_eq g) hq

variable [Fintype I] [Later]

namespace Ready

variable [Engine] [VertexAPI] [PassAPI] (hf : Ready f)
  (dp : Dyad p) (dq : Dyad q)
include hf dp dq

-- The ticket tests are paid by the derivative prices of buffered legs.

theorem payTests (hb : Better f) (ht : Ev (t ∈ f.span)) (i j : Leg)
    {v : Hy (FVertex I I I)} (box : Ev (VertexAnn 2048 p q o v))
    (fee : Fee sharp p q o v (divCost p q o)) :
    OBall subpow 1 (v (f.pair i j t)) (dPrice i.tag j.tag N p q o) ∧
    OBall subpow 1 (v (f.dPair N i j t)) (dPrice i.tag j.tag N p q o) := by
  have x := (hf.price ht i dp).1.trans (i.tag.inc dp).1
  have y := (hf.price ht j dq).2.trans (j.tag.inc dq).2
  simp only [Book.dPair, map_add]
  exact ⟨testBuffered dp dq box fee x y,
    (testBuffered dp dq box fee (hf.priceD ht hb i dp).1 y).add
      (testBuffered dp dq box fee x (hf.priceD ht hb j dq).2)⟩

variable (d : Dyad o)
include d

theorem normal_response [Ticket]
    (hr : DivRegion p q o) (hb : Better f) (ht : Ev (t ∈ f.span)) (i j : Leg) (W : Window) :
    OBall subpow (vsob 0.505)
      (respond (f.s.lin N) 0 (f.qAtom N i j W p q o) t)
      (o ^ (0.505 : ℝ) * dPrice i.tag j.tag N p q o) := by
  have motion : Ev (PairMotion f.s N f.T (f.pair i j) (f.dPair N i j)) :=
    filter_all _ => Book.pair_motion ¡(hf.hist) ¡(hf.run)
  refine (hf.hs.ticket_response hr (i.win.band dp) (j.win.band dq) (W.band d)
    hf.time motion (fun _ g => (hf.act g i).mod.outer (hf.act g j).mod)
    sharp_le (dPrice_tame _ _ dp dq d).2
    (fun _ g _ => hf.payTests dp dq hb g i j) ht 0.505).congr ?_
  filter_upwards [Freq.huge.one_lt] with _ hn
  refine congrArg (fun x => respond (f.s.lin N) 0 x t) (funext fun r => ?_)
  exact f.s.vertex_outer hn.le r _ _ _ _ _

variable [RawAPI]

theorem q_direct (W : Window) {a : ℝ}
    (g : QRate i.tag j.tag p q o a) (ht : Ev (t ∈ f.span)) :
    RBall subpow.Little (vsob a) (f.qAtom N i j W p q o t) N⁻¹ := by
  refine output ?_ W d a g
  refine (hf.hs.raw.q_peak t (i.win.band dp) (j.win.band dq) sharp_le
    (hf.price ht i dp).1 (hf.price ht j dq).2).congr ?_
  filter_upwards [dp.one_le, dq.one_le] with _ hp hq
  rw [buffer i hp, buffer j hq]

theorem q_live (ht : Ev (t ∈ f.span))
    (nz : ¬ f.qAtom N i j W p q o t ≋ 0) :
    i.Live p ∧ j.Live q ∧ o ≲ₛ N ∧ W.Live o := by
  have x := hf.modPart ht i dp
  have y := hf.modPart ht j dq
  have tiny : Tiny (t - t) := by simp only [sub_self]; exact Tiny.zero
  have a : i.Live p := hf.live ht i dp (fun h => nz ((W.band d).pass.to_fuzz (by
    simpa only [map_zero, LinearMap.zero_apply] using hf.hs.raw.q_fuzz tiny x y h (.refl _))))
  have b : j.Live q := hf.live ht j dq (fun h => nz ((W.band d).pass.to_fuzz (by
    simpa only [map_zero] using hf.hs.raw.q_fuzz tiny x y (.refl _) h)))
  have tri : Triangle p q o := of_not_not fun h => nz
    (hf.hs.raw.q_tiny t (i.win.band dp) (j.win.band dq) (W.band d) h
      (hf.act ht i).mod (hf.act ht j).mod)
  exact ⟨a, b, out_up (max_up a.up b.up) tri.out, W.live d nz⟩

variable [Ticket] [EnergyAPI] [GalAPI]

theorem q_atom (deal : QDeal i j W) :
    Win f (f.qAtom N i j W p q o) := by
  have hc : Ev (ContinuousOn (f.qAtom N i j W p q o) f.span) := by
    filter_upwards [hf.base, hf.cont i dp, hf.cont j dq, (W.band (I := I) d).pass.continuous]
      with _ g x y c
    exact c.comp_continuousOn (g.q_on continuousOn_id x y)
  refine hf.paying hc (fun _ => (W.band d).shelled d _) ?_
  intro t ht nz
  obtain ⟨a, b, u, w⟩ := hf.q_live dp dq d ht nz
  rcases deal p q o a b d.one_le u w with g|g|⟨hp, hq, g, h⟩
  · exact hf.direct hc fun _ => hf.q_direct dp dq d W g
  · refine hf.direct hc fun _ h' => (hf.q_direct (i := j) (j := i) dq dp d W g h').congr ?_
    exact .of_forall (congrArg _ (f.s.q_comm ..))
  · have hr : DivRegion p q o := ⟨a.1, b.1, d.one_le, hp, hq, a.up, b.up, u⟩
    exact ⟨fun h' => hf.q_direct dp dq d W g h', fun hb _ h' =>
      (hf.normal_response dp dq d hr hb h' i j W).trans_rel (.inr h)⟩

omit dp dq d

theorem q_win (deal : QDeal i j W) : Win f (f.qTerm N i j W) := by
  refine Win.congr ?_ (filter_all _ => Book.q_sum (¡Freq.huge.one_lt).le ¡(hf.hist) ¡(hf.run))
  exact Win.pool fun _ dp => Win.pool fun _ dq => Win.pool fun _ d =>
    hf.q_atom dp dq d deal

end Ready

/-! ## Cubic terms -/

def CRate (i j k : Tag) (p q r o : Hy ℝ) : Prop :=
  o ^ (0.505 : ℝ) * (cCost p q r * i.α N p * j.α N q * k.β N r) ≺ₛ N⁻¹

def CDeal (i j k : Leg) : Prop :=
  ∀ p q r o : Hy ℝ, i.Live p → j.Live q → k.Live r → Ev (1 ≤ o) → o ≲ₛ N →
    CRate i.tag j.tag k.tag p q r o ∨
    CRate i.tag k.tag j.tag p r q o ∨ CRate j.tag k.tag i.tag q r p o

namespace Book

def cTerm (f : Book I X) (n : ℝ) (i j k : Leg) : Source I :=
  fun t => f.s.c n t (i.val f n t) (j.val f n t) (k.val f n t)

def cAtom (f : Book I X) (n : ℝ) (i j k : Leg) (p q r o : ℝ) : Source I :=
  fun t => lpBand o (f.s.c n t (i.part f n p t) (j.part f n q t) (k.part f n r t))

omit [Freq] [Later] [Fintype I] in
theorem c_sum {f : Book I X} {n : ℝ} (hn : 1 ≤ n)
    (hr : StrongHist n f.T f.r f.r') (hv : RunPieces n f.T f.v f.v') :
    EqOn (∑ p ∈ dyads n, ∑ q ∈ dyads n, ∑ r ∈ dyads n, ∑ o ∈ dyads n,
      f.cAtom n i j k p q r o) (f.cTerm n i j k) f.span := by
  intro t ht
  simp only [Finset.sum_apply, cAtom, sum_dyads_lpBand hn (f.s.capped_c hn _ _ _ _)]
  simp only [← map_sum, k.sum hr hv hn ht, ← LinearMap.sum_apply,
    j.sum hr hv hn ht, i.sum hr hv hn ht, cTerm]

end Book

namespace Ready

variable [Engine] [VertexAPI] [PassAPI] [RawAPI] (hf : Ready f)
  (dp : Dyad p) (dq : Dyad q) (dr : Dyad r) (d : Dyad o)
include hf dp dq dr d

theorem c_direct (g : CRate i.tag j.tag k.tag p q r o) (ht : Ev (t ∈ f.span)) :
    RBall subpow.Little (vsob 0.505) (f.cAtom N i j k p q r o t) N⁻¹ := by
  refine output (x := f.s.c N t (i.part f N p t) (j.part f N q t) (k.part f N r t))
    ?_ .all d _ g
  refine (hf.hs.raw.c_peak t (i.win.band dp) (j.win.band dq) (k.win.band dr) sharp_le
    (hf.price ht i dp).1 (hf.price ht j dq).1 (hf.price ht k dr).2).congr ?_
  filter_upwards [dp.one_le, dq.one_le, dr.one_le] with _ hp hq hr
  rw [buffer i hp, buffer j hq, buffer k hr]

theorem c_live (ht : Ev (t ∈ f.span)) (nz : ¬ f.cAtom N i j k p q r o t ≋ 0) :
    i.Live p ∧ j.Live q ∧ k.Live r ∧ o ≲ₛ N := by
  have x := hf.modPart ht i dp
  have y := hf.modPart ht j dq
  have z := hf.modPart ht k dr
  have tiny : Tiny (t - t) := by simp only [sub_self]; exact Tiny.zero
  have w := (Band.lp (I := I) d.one_le)
  have a := hf.live ht i dp (fun h => nz (w.pass.to_fuzz (by
    simpa only [map_zero, LinearMap.zero_apply] using
      hf.hs.raw.c_fuzz tiny x y z h (.refl _) (.refl _))))
  have b := hf.live ht j dq (fun h => nz (w.pass.to_fuzz (by
    simpa only [map_zero, LinearMap.zero_apply] using
      hf.hs.raw.c_fuzz tiny x y z (.refl _) h (.refl _))))
  have c := hf.live ht k dr (fun h => nz (w.pass.to_fuzz (by
    simpa only [map_zero] using hf.hs.raw.c_fuzz tiny x y z (.refl _) (.refl _) h)))
  have quad : Quad p q r o := of_not_not fun h => nz
    (hf.hs.raw.c_tiny t (i.win.band dp) (j.win.band dq) (k.win.band dr) w h
      (hf.act ht i).mod (hf.act ht j).mod (hf.act ht k).mod)
  exact ⟨a, b, c, out_up (max_up (max_up a.up b.up) c.up) quad.out⟩

variable [EnergyAPI] [GalAPI]

theorem c_atom (deal : CDeal i j k) :
    Win f (f.cAtom N i j k p q r o) := by
  have w := Band.lp (I := I) d.one_le
  have hc : Ev (ContinuousOn (f.cAtom N i j k p q r o) f.span) := by
    filter_upwards [hf.base, hf.cont i dp, hf.cont j dq, hf.cont k dr, w.pass.continuous]
      with _ g x y z c
    exact c.comp_continuousOn (g.c_on continuousOn_id x y z)
  refine hf.paying hc (fun _ => w.shelled d _) ?_
  intro t ht nz
  obtain ⟨a, b, c, u⟩ := hf.c_live dp dq dr d ht nz
  refine hf.direct hc fun _ h' => ?_
  rcases deal p q r o a b c d.one_le u with g|g|g
  · exact hf.c_direct dp dq dr d g h'
  · refine (hf.c_direct (i := i) (j := k) (k := j) dp dr dq d g h').congr ?_
    exact .of_forall (congrArg _ (f.s.c_swap₂₃ ..))
  · refine (hf.c_direct (i := j) (j := k) (k := i) dq dr dp d g h').congr ?_
    exact .of_forall (congrArg _ ((f.s.c_swap₂₃ ..).trans (f.s.c_swap₁₂ ..)))

omit dp dq dr d

theorem c_win (deal : CDeal i j k) : Win f (f.cTerm N i j k) := by
  refine Win.congr ?_ (filter_all _ => Book.c_sum (¡Freq.huge.one_lt).le ¡(hf.hist) ¡(hf.run))
  exact Win.pool fun _ dp => Win.pool fun _ dq => Win.pool fun _ dr => Win.pool fun _ d =>
    hf.c_atom dp dq dr d deal

end Ready

end

/-! ## The actual deals in Rf8 -/

def stat (k : Piece) (w : Window) : Leg := ⟨.stat k, w⟩
def rem (w : Window) : Leg := ⟨.rem, w⟩

namespace Deals

-- Hints for the exponent arithmetic.

theorem mx (p q : Hy ℝ) :
    Ev (max p q = p) ∨ Ev (max p q = q) :=
  ev_or.mp (.of_forall (max_choice ..))

theorem mx_symm (p q : Hy ℝ) : Ev (max p q = max q p) :=
  .of_forall (max_comm ..)

theorem mn (p q o : Hy ℝ) :
    Ev (min (min p q) o = p) ∨ Ev (min (min p q) o = q) ∨ Ev (min (min p q) o = o) := by
  rw [← ev_or, ← ev_or]
  exact .of_forall (by
    intro _
    rcases min_choice (min p q) o with h|h
    · rw [h]
      exact (min_choice p q).imp_right Or.inl
    exact .inr (.inr h))

variable [Freq]

-- Remove the names of the pieces, unfold scale hypotheses and
-- target prices, and do the power arithmetic.

local macro "qfinish" p:ident q:ident o:ident x:ident y:ident ho:ident u:ident w:ident : tactic =>
  `(tactic|
    (simp only [Leg.Live, stat, rem, Tag.Range, Piece.InBand, Window.Live, and_true,
       Cut.atN, Flavor.mu, Flavor.nu, Piece.flavor] at $x:ident $y:ident
     have ww := And.intro $ho $w
     simp only [Window.Live, Cut.atN, and_true] at ww
     simp only [QNormal, QRate, stat, rem, dPrice, qCost, divCost, Tag.α, Tag.β,
       Tag.dα, Tag.dβ, Piece.size, Piece.dsize, reduceCtorEq, ite_false]
     fgrow [Freq.huge.pos, Freq.large, $x, $y, ww, $u, mx $p $q, mx_symm $p $q, mn $p $q $o]))

local macro "qnormal" : tactic =>
  `(tactic|
    (intro p q o x y ho u w
     right; right
     qfinish p q o x y ho u w))

local macro "qdirect" : tactic =>
  `(tactic|
    (intro p q o x y ho u w
     left
     qfinish p q o x y ho u w))

-- The two interactions going to low output in the bill: we win the
-- complementary high output. Then A-W and H-H at any output.

theorem ah : QDeal (stat .a .all) (stat .h .all) (.hi .out) := by qnormal
theorem av : QDeal (stat .a .all) (stat .v .all) (.hi .out) := by qnormal
theorem aw : QDeal (stat .a .all) (stat .w .all) .all := by qnormal
theorem hh : QDeal (stat .h .all) (stat .h .all) .all := by qnormal

-- The high Z complement and the rest of the H interactions.

theorem hz : QDeal (stat .h .all) (stat .z (.hi .z)) .all := by qdirect
theorem hv : QDeal (stat .h .all) (stat .v .all) .all := by qdirect
theorem hw : QDeal (stat .h .all) (stat .w .all) .all := by qdirect

-- All remaining statistical-field pairs.

theorem zz : QDeal (stat .z .all) (stat .z .all) .all := by qdirect
theorem zv : QDeal (stat .z .all) (stat .v .all) .all := by qdirect
theorem zw : QDeal (stat .z .all) (stat .w .all) .all := by qdirect
theorem vv : QDeal (stat .v .all) (stat .v .all) .all := by qdirect
theorem vw : QDeal (stat .v .all) (stat .w .all) .all := by qdirect
theorem ww : QDeal (stat .w .all) (stat .w .all) .all := by qdirect

-- Between a piece and the remainder, extract the interaction with
-- the flavor-specific low part of the remainder, and pay the rest.

theorem highR (i : Piece) :
    QDeal (stat i .all) (rem (.hi (.mu i.flavor))) .all := by
  cases i
  case a =>
    -- Direct if output below N^0.98, NF if above;
    -- we can ask for the disjunction directly.
    intro p q o x y ho u w
    refine Or.imp_right Or.inr ?_
    qfinish p q o x y ho u w
  all_goals qdirect

-- Remainder against itself. Keep one input under the soft low cut
-- against a high input. Low-low and high-high are won directly,
-- placing the ℓ² on whichever has higher frequency.

local macro "qeither" : tactic =>
  `(tactic|
    (intro p q o x y ho u w
     refine Or.imp_right Or.inl ?_
     qfinish p q o x y ho u w))

theorem lowLow : QDeal (rem (.lo (.mu .soft))) (rem (.lo (.mu .soft))) .all := by qeither
theorem hiHi : QDeal (rem (.hi (.mu .soft))) (rem (.hi (.mu .soft))) .all := by qeither
theorem lowGap : QDeal (rem (.lo (.mu .soft))) (rem (.lo (.nu .soft))) .all := by qeither

-- A piece is always input through its flavor's gate, up to
-- negligible interactions.

theorem gated (i : Piece) (p : Hy ℝ) :
    ¬(stat i (.lo (.nu i.flavor))).Live p := by
  cases i
  all_goals
    dsimp only [Leg.Live, stat, Tag.Range, Piece.InBand, Window.Live,
      Piece.flavor, Cut.atN, Flavor.nu]
    fgrow [Freq.huge.pos, Freq.large]

theorem gateQ (i : Piece) (j : Leg) :
    QDeal j (stat i (.lo (.nu i.flavor))) .all :=
  fun _ _ _ _ h => (gated i _ h).elim

theorem gateC (i : Piece) (j k : Leg) :
    CDeal j k (stat i (.lo (.nu i.flavor))) :=
  fun _ _ _ _ _ _ h => (gated i _ h).elim

-- Cubic. A non-leading piece in ℓ² gives savings vs either other slot.
-- Same for high remainder at the hard cutoff.

variable {p q r o : Hy ℝ}

theorem alpha {i : Leg} (x : i.Live p) : i.tag.α N p ≲ₛ p / N := by
  obtain ⟨_ | _, _⟩ := i
  · exact Piece.InBand.size x.2.1 (x.1.mono (zero_lt_one.trans_le ·))
  · dsimp only [Tag.α]
    fgrow [Freq.huge.pos, x.1]

theorem smallC {i j k : Leg}
    (h : ∀ r : Hy ℝ, k.Live r → k.tag.β N r ≲ₛ N ^ (-0.73 : ℝ) * (r / N)) :
    CDeal i j k := by
  intro p q r o x y z ho u
  left
  have m : Ev (1 ≤ max (max p q) r) := z.1.mono fun g => g.trans (le_max_right ..)
  unfold CRate cCost
  fgrow [Freq.large, Freq.huge.pos, x.1, y.1, z.1, ho, u, alpha x, alpha y, h r z,
    m, max_up (max_up x.up y.up) z.up]

theorem pieceC (i j : Leg) (k : Piece) (h : k ≠ .a) (w : Window) :
    CDeal i j (stat k w) :=
  smallC fun _ z => Piece.InBand.small z.2.1 (z.1.mono (zero_lt_one.trans_le ·)) h

theorem remHigh (i j : Leg) : CDeal i j (rem (.hi (.mu .hard))) := by
  refine smallC fun r z => ?_
  dsimp only [rem, Tag.β]
  fgrow [Freq.huge.one_lt, z.1, show N ^ (0.9999 : ℝ) ≲ₛ r from z.2.2]

-- Three remainder inputs: put ℓ² on a largest one.

theorem remC (A B C : Window) : CDeal (rem A) (rem B) (rem C) := by
  intro p q r o x y z ho u
  dsimp only [CRate, rem, Tag.α, Tag.β, cCost]
  have a : Ev (max (max p r) q = max (max p q) r) := .of_forall (max_right_comm ..)
  have b : Ev (max (max q r) p = max (max p q) r) :=
    .of_forall ((max_comm _ _).trans (max_assoc ..).symm)
  fgrow [Freq.large, Freq.huge.pos, x.1, y.1, z.1, x.up, y.up, z.up, ho, u,
    mx p q, mx (max p q) r, a, b]

end Deals

/-! ## The final accounting

We now work modulo terms already won for both estimates. First we
do the abstract additive algebra; below we realize the wallet `W`
as a quotient. **Only outputs** live in the quotient! For instance if
the output of Q is zero there, we cannot therefore neglect a
low-pass of Q without checking it too.
-/

structure Desk [Freq] (F W : Type) [AddCommGroup F] [AddCommGroup W] where
  val : Leg → F
  q : Window → F → F → W
  c : F → F → F → W
  overlap (i k) :
    val ⟨i, .lo k⟩ + val ⟨i, .hi k⟩ = val ⟨i, .all⟩
  split (k x y) : q (.lo k) x y + q (.hi k) x y = q .all x y
  q_comm (w x y) : q w x y = q w y x
  q_add (w x y z) : q w x (y + z) = q w x y + q w x z
  c12 (x y z) : c x y z = c y x z
  c23 (x y z) : c x y z = c x z y
  c_add (x y z t) : c x y (z + t) = c x y z + c x y t
  winQ {i j w} : QDeal i j w → q w (val i) (val j) = 0
  winC {i j k} : CDeal i j k → c (val i) (val j) (val k) = 0

namespace Desk

variable [Freq] {F W : Type} [AddCommGroup F] [AddCommGroup W] (d : Desk F W)

abbrev piece (k : Piece) := d.val (stat k .all)

abbrev rest := d.val (rem .all)

abbrev feed (f : Flavor) := d.val (rem (.lo (.mu f)))

abbrev gated (i : Tag) (f : Flavor) := d.val ⟨i, .hi (.nu f)⟩

local notation "A" => d.piece Piece.a
local notation "Z" => d.piece Piece.z
local notation "H" => d.piece Piece.h
local notation "V" => d.piece Piece.v
local notation "W₀" => d.piece Piece.w
local notation "R" => d.rest
local notation "L" => d.feed Flavor.hard
local notation "Q" => d.q Window.all
local notation "C" => d.c

def block := A + Z + H + V + W₀

def total := R + d.block

def sq (x : F) := Q x x

def cube (x : F) := C x x x

/-- Potential insertion. -/
def insert (i : Tag) (f : Flavor) : W :=
  2 • Q (d.feed f) (d.gated i f) + 3 • C (d.feed f) (d.feed f) (d.gated i f)

/-- Statistical share of quadratic interactions between pieces. -/
def coreQ : W :=
  Q A A + 2 • Q A Z + 2 • Q (d.val (stat .z (.lo .z))) H +
    2 • d.q (.lo .out) A (H + V)

/-- The statistical share, including the independent source b. -/
def bill (b : W) : W :=
  b + (Q A A + 3 • C L A A) + 2 • Q A Z + d.cube A +
    2 • Q (d.val (stat .z (.lo .z))) H + 2 • d.q (.lo .out) A (H + V) +
    ∑ i : Piece, d.insert (.stat i) i.flavor

theorem sq_add (x y : F) :
    d.sq (x+y) = d.sq x + 2 • Q x y + d.sq y := by
  rw [sq, sq, sq, d.q_add, d.q_comm _ _ x, d.q_comm _ (x+y) y, d.q_add, d.q_add, d.q_comm _ y x]
  abel

-- Two reusable ways of dropping a cutoff.

theorem q_keep (k : Cut) (x y : F) (h : d.q (.hi k) x y = 0) :
    d.q (.lo k) x y = Q x y := by simpa only [h, add_zero] using d.split k x y

theorem q_overlap (i : Tag) (k : Cut) (x : F) :
    Q x (d.val ⟨i, .lo k⟩) + Q x (d.val ⟨i, .hi k⟩) = Q x (d.val ⟨i, .all⟩) := by
  rw [← d.q_add, d.overlap]

theorem sq_block : d.sq d.block = d.coreQ := by
  have hz := d.q_overlap (.stat .z) .z H
  have hz' : Q (d.val (stat .z (.lo .z))) H = Q H Z := by
    rw [d.q_comm]
    exact (add_zero _).symm.trans ((congrArg _ (d.winQ Deals.hz).symm).trans hz)
  rw [coreQ, hz', d.q_add,
      d.q_keep _ _ _ (d.winQ Deals.ah), d.q_keep _ _ _ (d.winQ Deals.av),
      show d.block = A + (H + (Z + (V + W₀))) by unfold block; abel]
  simp only [sq_add, q_add]
  simp only [sq, piece, d.winQ Deals.aw, d.winQ Deals.hh, d.winQ Deals.hv, d.winQ Deals.hw,
    d.winQ Deals.zz, d.winQ Deals.zv, d.winQ Deals.zw, d.winQ Deals.vv,
    d.winQ Deals.vw, d.winQ Deals.ww, add_zero, zero_add, smul_zero]
  abel

theorem insert_rest : d.sq R = d.insert .rem .soft := by
  let lo := d.feed .soft
  let hi := d.val (rem (.hi (.mu .soft)))
  have split : lo + hi = R := d.overlap _ _
  have ll : Q lo lo = 0 := d.winQ Deals.lowLow
  have hh : Q hi hi = 0 := d.winQ Deals.hiHi
  have c0 : C lo lo (d.gated .rem .soft) = 0 := d.winC (Deals.remC _ _ _)
  have k : Q lo (d.gated .rem .soft) = Q lo R :=
    (zero_add _).symm.trans ((congrArg (· + _) (d.winQ Deals.lowGap).symm).trans
      (d.q_overlap .rem (.nu .soft) lo))
  rw [insert, c0, smul_zero, add_zero, k, ← split, sq_add, sq, sq, q_add, ll, hh]
  simp only [add_zero, zero_add]

theorem insert_piece (i : Piece) :
    d.insert (.stat i) i.flavor =
      2 • Q R (d.piece i) + 3 • C (d.feed i.flavor) (d.feed i.flavor) (d.piece i) := by
  let w := d.feed i.flavor
  have feedQ : Q w (d.piece i) = Q R (d.piece i) := by
    rw [d.q_comm, d.q_comm _ R]
    exact (add_zero _).symm.trans
      ((congrArg _ (d.winQ (Deals.highR i)).symm).trans (d.q_overlap ..))
  let z := d.gated (.stat i) i.flavor
  let u := d.val (stat i (.lo (.nu i.flavor)))
  have h : u + z = d.piece i := d.overlap _ _
  have qu : Q w u = 0 := d.winQ (Deals.gateQ _ _)
  have cu : C w w u = 0 := d.winC (Deals.gateC _ _ _)
  rw [← feedQ, ← h, q_add, c_add, qu, cu, zero_add, zero_add]
  rfl

theorem insert_other (i : Piece) (h : i ≠ .a) :
    d.insert (.stat i) i.flavor = 2 • Q R (d.piece i) := by
  have e : C (d.feed i.flavor) (d.feed i.flavor) (d.piece i) = 0 :=
    d.winC (Deals.pieceC _ _ _ h _)
  rw [insert_piece, e, smul_zero, add_zero]

theorem insert_sum :
    ∑ i : Piece, d.insert (.stat i) i.flavor =
      2 • Q R d.block + 3 • C L L A := by
  rw [Piece.sum_eq, insert_piece,
    insert_other _ _ (by decide), insert_other _ _ (by decide),
    insert_other _ _ (by decide), insert_other _ _ (by decide)]
  simp only [Piece.flavor, block, q_add]
  abel

/-- Our finite sums. -/
inductive Bundle : F → Prop
  | atom (i : Leg) : Bundle (d.val i)
  | add {x y} : Bundle x → Bundle y → Bundle (x + y)

theorem c_add₂ (x y z t : F) : C x (y + z) t = C x y t + C x z t := by
  rw [c23, c_add, d.c23 x t y, d.c23 x t z]

theorem c_add₁ (x y z t : F) : C (x + y) z t = C x z t + C y z t := by
  rw [c12, c_add₂, d.c12 z x, d.c12 z y]

theorem cube_add (x y : F) :
    d.cube (x+y) = d.cube x + 3 • C x x y + 3 • C x y y + d.cube y := by
  simp only [cube, c_add, c_add₁, c_add₂]
  rw [d.c23 y y x, d.c12 y x, d.c12 y x, d.c23 x y x]
  abel

/-- Modulo trilinear errors, only two fields can be seen:
the leading statistical field and the hard low. -/
theorem two {x y} (hx : d.Bundle x) (hy : d.Bundle y) :
    C x y d.total = C x y (L + A) := by
  induction hx with
  | add _ _ hx hx' => rw [c_add₁, c_add₁, hx, hx']
  | atom i =>
    induction hy with
    | add _ _ hy hy' => rw [c_add₂, c_add₂, hy, hy']
    | atom j =>
      have s (k : Piece) (h : k ≠ .a) : C (d.val i) (d.val j) (d.piece k) = 0 :=
        d.winC (Deals.pieceC _ _ _ h _)
      have e : L + d.val (rem (.hi (.mu .hard))) = R := d.overlap _ _
      rw [total, ← e]
      simp only [block, c_add, d.winC (Deals.remHigh i j), s .z (by decide),
        s .h (by decide), s .v (by decide), s .w (by decide), add_zero]

theorem cube_total :
    d.cube d.total = 3 • C L L A + 3 • C L A A + d.cube A := by
  have tot : d.Bundle d.total := by
    rw [total, block]
    repeat' first | apply Bundle.atom | apply Bundle.add
  have both : d.Bundle (L + A) := .add (.atom _) (.atom _)
  have small : d.cube L = 0 := d.winC (Deals.remC _ _ _)
  rw [cube, d.two tot tot, c23, d.two tot both, c12, c23, d.two both both,
    ← cube, cube_add, small, zero_add]

theorem balance (b : W) :
    b + d.sq d.total + d.cube d.total - d.insert .rem .soft - d.bill b = 0 := by
  rw [cube_total, total, sq_add, insert_rest, sq_block, coreQ, bill, insert_sum]
  abel

end Desk

/-! ## The actual quotient and interpretation -/

namespace Ready

abbrev Wire (I : Type) := UIdx → Source I

variable [Freq] (f : Hy (Book I X))

def savings : AddSubgroup (Wire I) where
  carrier := {x | Win f (x inferInstance)}
  zero_mem' := Win.zero
  add_mem' := Win.add
  neg_mem' := Win.neg

def emit : Wire I →+ Wire I ⧸ savings f := QuotientAddGroup.mk' _

theorem emit_zero (x : Wire I) :
    emit f x = 0 ↔ Win f (x inferInstance) := QuotientAddGroup.eq_zero_iff _

variable [Engine] [Fintype I] [Later] [EnergyAPI] [Ticket] [GalAPI] [PassAPI] [RawAPI] [VertexAPI]
  {f} (hf : Ready f)

def desk : Desk (Wire I) (Wire I ⧸ savings f) where
  val i _ t := i.val f N t
  q w x y := emit f fun u t => w.op N (f.s.q N t (x u t) (y u t))
  c x y z := emit f fun u t => f.s.c N t (x u t) (y u t) (z u t)
  overlap i k := funext fun _ => funext fun _ => add_sub_cancel ..
  split k x y := by
    rw [← map_add]
    exact congrArg _ (funext fun _ => funext fun _ => add_sub_cancel ..)
  q_comm w x y :=
    congrArg _ (funext fun _ => funext fun _ => congrArg _ (f.s.q_comm ..))
  c12 _ _ _ := congrArg _ (funext fun _ => funext fun _ => f.s.c_swap₁₂ ..)
  c23 _ _ _ := congrArg _ (funext fun _ => funext fun _ => f.s.c_swap₂₃ ..)
  q_add w x y z := by
    rw [← map_add]
    refine congrArg _ (funext fun _ => funext fun _ => ?_)
    simp only [Pi.add_apply, map_add]
  c_add _ _ _ _ := by
    rw [← map_add]
    exact congrArg _ (funext fun _ => funext fun _ => map_add ..)
  winQ h := (emit_zero _ _).mpr (hf.q_win h)
  winC h := (emit_zero _ _).mpr (hf.c_win h)

theorem q_expand (w) (x y) : hf.desk.q w x y =
    emit f (fun u t => w.op N (f.s.q N t (x u t) (y u t))) := rfl

theorem c_expand (x y z) : hf.desk.c x y z =
    emit f (fun u t => f.s.c N t (x u t) (y u t) (z u t)) := rfl

theorem inserted (i : Tag) (g : Flavor) :
    hf.desk.insert i g =
      emit f (fun u t => f.s.ins N g t (f.r t) (hf.desk.val ⟨i, .all⟩ u t)) := by
  rw [Desk.insert, q_expand, c_expand, ← map_nsmul, ← map_nsmul, ← map_add]
  refine congrArg _ (funext fun _ => funext fun _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Sys.ins_apply, Sys.pot_apply,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) from rfl, show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl,
    Nat.cast_smul_eq_nsmul]
  rfl

theorem due :
    hf.desk.bill (emit f (fun _ t => f.s.src N t)) =
      emit f (fun _ t => f.s.due N t (f.r t) (f.v t)) := by
  simp only [Desk.bill, Desk.cube, inserted, q_expand, c_expand,
    ← map_nsmul, ← map_sum, ← map_add]
  refine congrArg _ (funext fun _ => funext fun _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Sys.due,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) from rfl, show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl,
    Nat.cast_smul_eq_nsmul, map_nsmul, combine_apply]
  rfl

include hf in
theorem residual : Win f (fun t => f.s.surplus N t (f.r t) (f.v t)) := by
  have h := hf.desk.balance (emit f (fun _ t => f.s.src N t))
  rw [due, inserted, Desk.sq, Desk.cube, q_expand, c_expand,
    ← map_add, ← map_add, ← map_sub, ← map_sub] at h
  simp only [Sys.surplus, combine_eq]
  exact (emit_zero _ _).mp h

end Ready

theorem provides_residual [Engine] [EnergyAPI] [Ticket] [GalAPI] [PassAPI] [RawAPI] [VertexAPI] :
    ResidualAPI where
  surplus_cheap := by
    intro I _ X _ _ s T r r' v v' hs hist active run amp
    exact Ready.residual (f := ⟨s, T, r, r', v, v'⟩) ⟨hs, hist, active, run, amp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Pricing.provides_residual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Pricing
