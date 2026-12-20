module

public import OAI.NumberTheory.BSD.C11.D.Joint.Duo
public import OAI.NumberTheory.BSD.C11.D.Joint.Align
public import OAI.NumberTheory.BSD.C11.D.Joint.Pass
import OAI.NumberTheory.BSD.C11.D.Joint.Proximal
import OAI.NumberTheory.BSD.C05.Energy.PD
import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {L : Type*} [RankLat L]
variable {P Q : Paint}

variable {ι : Type} [Fintype ι]

/-- Flow from H to D with cross Euler c. For a test X in H, charge
any regular flags of D and take a maximizer in H (if one exists).
The maximizer becomes regular for D, with degree bounded below
by the weighted sum of the degrees of the charges plus cross Euler. -/
def Flows (H : MatrixDegree P L) (D : MatrixDegree Q L)
    (c : P.Swatch → Q.Swatch → ℝ) : Prop :=
  ∀ (X : P.Swatch), 0 ≤ X →
    ∀ {ι : Type} [Fintype ι] {F : ι → ShaFiniteness.F L}, (∀ j, D.Regular (F j)) →
      ∀ {a}, 0 ≤ a →
        ∀ {G}, H.Maximizer (ask X F a) G →
          D.Regular G ∧ ∀ Y, 0 ≤ Y →
            c X Y + ∑ j, a j * (Y ⬝ₘ D.spread (F j)) ≤ Y ⬝ₘ D.spread G

section
variable {H : MatrixDegree P L} {D : MatrixDegree Q L}
  {c : P.Swatch → Q.Swatch → ℝ}

def DetectsPD (H : MatrixDegree P L) : Prop :=
  ∀ {X F}, P.PD X → (H.view X).Regular F → H.Regular F

namespace Flows

variable (h : Flows H D c) (hc : H.Closed) (hf : H.Finite) (hd : H.DetectsPD)
include hc hf hd

private theorem exists_maximizer {q : Request P L} (hq : 0 ≤ q) (hx : P.PD q.1) :
    ∃ F, H.Maximizer q F := by
  have m := (channel_closed_of_view (q := q) (hc.view hx)).maximizer_probe (hf.ok hq).finite
  exact ⟨_, (H.maximizer_channel hq (hd hx ((H.regular_channel hq).mp m.regular))).mp m⟩

include h
variable {Y : Q.Swatch} {a : ι → ℝ} {F : ι → ShaFiniteness.F L} {G : ShaFiniteness.F L}

private theorem reversePD {X} (hX : P.PD X) (hY : 0 ≤ Y)
    (hF : ∀ j, H.Regular (F j)) (ha : 0 ≤ a)
    (hG : D.Maximizer (ask Y F a) G) :
    H.Regular G ∧ c X Y + ∑ j, a j * (X ⬝ₘ H.spread (F j)) ≤ X ⬝ₘ H.spread G := by
  suffices hg : (H.view X).Regular G ∧
      c X Y + ∑ j, a j * (X ⬝ₘ H.spread (F j)) ≤ (H.view X).spread G from
    ⟨hd hX hg.1, hg.2.trans_eq (H.spread_view (hd hX hg.1).int hX.nonneg)⟩
  refine (hc.view hX).detect (hf hX.nonneg) fun R hr => ?_
  have ka : 0 ≤ (fun _ : Unit => R) := fun _ => hr.le
  obtain ⟨J,m⟩ := exists_maximizer hc hf hd
    (ask_nonneg (fun _ => G) hX.nonneg ka) hX
  obtain ⟨reg,j⟩ := h X hX.nonneg (fun _ => hG.regular) ka m
  have hj := j Y hY
  rw [Fintype.sum_unique] at hj
  have hp : c X Y + (∑ j, a j * (X ⬝ₘ H.spread (F j))) + R * size G ^ 2 ≤ pair G J := by
    refine le_trans ?_ (hG.eval_le_pair reg)
    rw [← hG.eval_eq, eval_ask, eval_ask, mul_add, add_add_add_comm, Finset.mul_sum]
    refine add_le_add hj ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm R, ← mul_add, pair_comm _ G, pair_comm _ J]
    have k := m.eval_le_pair (hF i)
    rw [eval_ask, Fintype.sum_unique] at k
    exact mul_le_mul_of_nonneg_left k (ha i)
  refine ⟨J,m.regular.view hX.nonneg, ?_⟩
  rw [H.spread_view m.regular.int hX.nonneg, dist_sq_eq, size_dil hr.le,
    pair_comm, pair_dil_left hr.le]
  have he := m.eval_eq
  rw [eval_ask, Fintype.sum_unique] at he
  cash only [mul_le_mul_of_nonneg_left hp hr.le, he]

open Filter Topology

theorem reverse (hc' : ∀ Y, Continuous (c · Y)) :
    Flows D H (Function.swap c) := by
  intro Y hY _ _ F hF a ha G hG
  have k := fun X hX => h.reversePD hc hf hd (X := X) hX hY hF ha hG
  refine ⟨(k _ P.pd_one).1, fun X hX => ?_⟩
  have ht : Tendsto (fun t : ℝ => X + t • 1) (𝓝[>] 0) (𝓝 X) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [id_eq, zero_smul, add_zero] using
      tendsto_id (x := 𝓝 (0 : ℝ)) |>.smul_const (1 : P.Swatch) |>.const_add X
  have cls : IsClosed {Z | c Z Y + ∑ i, a i * (Z ⬝ₘ H.spread (F i)) ≤ Z ⬝ₘ H.spread G} :=
    isClosed_le ((hc' Y).add (by fun_prop)) (by fun_prop)
  exact cls.mem_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun t ht => (k _ (P.pd_add_smul_one hX ht)).2)

end Flows

end

/-! ## Combining colors -/

/-- Properties of a degree used to combine it with another one. -/
structure Established (D : MatrixDegree P L) (e : P.Euler) : Prop where
  finite : D.Finite
  closed : D.Closed
  detects : D.DetectsPD
  usc {X} : 0 ≤ X → (D.view X).RegularUSC
  attains {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
    {X} (hX : 0 ≤ X) {a} (ha : 0 ≤ a) : D.Attains (bid X U a)
  mix {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
    (i : P.I) (x y : P.axis i → ℝ)
    {a b c : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j) :
    D.due e U i x y (P.probe i y) a b c ≤
      D.eval (bid (P.probe i y) U b) (D.opt (bid (P.probe i x) U a))

variable (D : MatrixDegree P L) (e : P.Euler)
    (E : (i : P.I) → MatrixDegree (P.well i) L)

/-- Single-color fragments, with the pairwise flows. -/
structure Cohesive : Prop where
  symm : ∀ X Y, e X Y = e Y X
  fragment (i) : D.Fragment i (E i)
  single (i) : (E i).Established (P.tapEuler i e)
  glue {F} : (∀ i, (E i).Regular F) → D.Regular F
  flow (i j) : i ≠ j → Flows (E i) (E j) (fun X Y => e (P.pour i X) (P.pour j Y))

variable {D e E}

namespace Fragment
variable {i : P.I} {M : MatrixDegree (P.well i) L} (h : D.Fragment i M)
include h

theorem part {X} (hX : 0 ≤ X) :
    (D.view (P.pour i X)).Part (M.view X) :=
  ⟨fun k => h.reg k, fun k => h.view_eq hX k⟩

variable {U : ι → L}

theorem eval_bid_pour {F} (hr : D.Regular F) (X a) :
    D.eval (bid (P.pour i X) U a) F = M.eval (bid X U a) F := by
  rw [eval_bid, eval_bid, h.pour_dot_spread hr]

theorem pay_bid_pour (hU : ∀ j, D.reg (U j)) (X Y a b) :
    D.pay e (bid (P.pour i X) U a) (bid (P.pour i Y) U b) =
      M.pay (P.tapEuler i e) (bid X U a) (bid Y U b) := by
  rw [pay_bid, pay_bid, Paint.tapEuler_apply]
  simp only [Paint.pour_dot, h.tap_d (hU _)]

theorem tax_bid_pour (hU : ∀ j, D.reg (U j)) (X c) :
    D.tax (bid (P.pour i X) U c) = M.tax (bid X U c) := by
  rw [tax, tax, h.pay_bid_pour hU, map_zero]

theorem due_pour (hU : ∀ j, D.reg (U j)) (x y Y a b c) :
    D.due e U i x y (P.pour i Y) a b c =
      M.due (P.tapEuler i e) U () x y Y a b c := by
  rw [due, due, ← P.pour_probe i x, ← P.pour_mix i x y, h.pay_bid_pour hU, h.tax_bid_pour hU]

end Fragment

namespace Cohesive
variable (h : D.Cohesive e E)
include h

theorem regular {i X} (hX : 0 ≤ X) {U : ι → L} (hU : ∀ j, D.reg (U j))
    {a} (ha : 0 ≤ a) {F} (m : (E i).Maximizer (bid X U a) F) : D.Regular F := by
  refine h.glue fun j => ?_
  rcases eq_or_ne i j with rfl | hn
  · exact m.regular
  · exact (h.flow i j hn X hX (F := fun k => ShaFiniteness.indic (U k))
      (fun k => (E j).regular_indic ((h.fragment j).reg (hU k))) ha m).1

theorem aligned {i X} (hX : 0 ≤ X) :
    D.Aligned ((E i).view X) (P.pour i X) where
  nonneg := P.pour_nonneg i hX
  part := (h.fragment i).part hX
  solves hU _ ha := by
    have m := (h.single i).attains (fun j => (h.fragment i).reg (hU j)) hX ha
    rw [← (E i).channel_bid _ hX ha]
    exact ⟨_,m.channel,h.regular hX hU ha m⟩

theorem call {i X} (hX : 0 ≤ X) :
    (D.view (P.pour i X)).CallPart ((E i).view X) :=
  (h.aligned hX).callPart ((h.single i).usc hX)

theorem finite : D.Finite := by
  intro X hX
  rw [← D.ok_bare hX]
  induction X, hX using P.test_induction with
  | add X Y _ _ hX hY =>
    rw [bare_add]
    exact hX.add hY
  | probe i x =>
    rw [D.ok_bare (P.probe_nonneg _ _), ← P.pour_probe]
    have hn := (P.well i).probe_nonneg () x
    exact ((h.fragment i).part hn).finite ((h.single i).finite hn)

variable {i : P.I} {U : ι → L} (hU : ∀ j, D.reg (U j)) {a : ι → ℝ} (ha : 0 ≤ a)
include hU ha

theorem maximizer {X} (hX : 0 ≤ X) :
    (E i).Maximizer (bid X U a) (D.opt (bid (P.pour i X) U a)) := by
  rw [(h.aligned hX).opt_eq hU ha, ← (E i).channel_bid _ hX ha]
  exact (h.single i).attains (fun j => (h.fragment i).reg (hU j)) hX ha

theorem paid (x) : D.PaidProbe e U i x a := by
  have hx := (P.well i).probe_nonneg () x
  have m := (h.aligned hx).attains hU ha
  have me := h.maximizer hU ha hx
  constructor
  · rw [← P.pour_probe]
    exact m
  · intro j hj y
    rw [← P.pour_probe i, ← P.pour_probe j, pay_bare_right, eval_bare,
      (h.fragment j).pour_dot_spread m.regular, bid_fst, bid, Request.ask_tally]
    simp only [(h.fragment j).pour_dot_spread (D.regular_indic (hU _))]
    exact (h.flow i j hj _ hx (F := fun k => ShaFiniteness.indic (U k))
      (fun k => (E j).regular_indic ((h.fragment j).reg (hU k))) ha me).2
      _ ((P.well j).probe_nonneg () y)
  · intro y b c hb hc
    rw [← P.pour_probe i x, ← P.pour_probe i y, (h.fragment i).due_pour hU,
      (h.fragment i).eval_bid_pour m.regular, me.eq_opt]
    exact (h.single i).mix (fun j => (h.fragment i).reg (hU j)) () x y ha hb hc

omit hU ha in
theorem checks : D.ProbeChecks e where
  finite := h.finite
  symm := h.symm
  pass hu _ x := pass_of_paid h.finite fun _ ka => h.paid hu ka x

end Cohesive

/-! ## Two colors -/

variable {α β : Type} [Fintype α] [Fintype β] {k k' : Set.Ioc (0:ℝ) 1}
  {H : MatrixDegree (Paint.mono α k) L} {M : MatrixDegree (Paint.mono β k') L}
  {u : (Paint.duo α β k k').Euler}

local notation "R" => Paint.duo α β k k'

def duoParts (H : MatrixDegree (Paint.mono α k) L) (M : MatrixDegree (Paint.mono β k') L)
    (i : (R).I) : MatrixDegree ((R).well i) L :=
  @Bool.rec (fun j => MatrixDegree ((R).well j) L) H M i

theorem cohesive_duo (sym : ∀ X Y, u X Y = u Y X)
    (hl : H.Established ((R).tapEuler false u))
    (hr : M.Established ((R).tapEuler true u))
    (h : H.Flows M (fun X Y => u ((R).pour false X) ((R).pour true Y))) :
    (H.duo M).Cohesive u (H.duoParts M) where
  symm := sym
  fragment i := by cases i; exact H.duo_left _; exact H.duo_right _
  single i := by cases i; exact hl; exact hr
  glue g := (H.regular_duo M _).mpr ⟨g false, g true⟩
  flow i j hj := by
    cases i <;> cases j
    · exact (hj rfl).elim
    · exact h
    · have rev := h.reverse hl.closed hl.finite hl.detects fun Y => by fun_prop
      change M.Flows H _
      convert rev using 1
      exact funext fun X => funext fun Y => sym _ _
    · exact (hj rfl).elim

end OAI.NumberTheory.BSD.Paints.MatrixDegree
