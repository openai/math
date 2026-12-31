module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Slack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Pearl
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Tight

/-!
# Single shuttle launch

Choose shuttle seat at width w, with a pearl F for this seat concentrated
at a shift v. We need two modes:
* w=v fixed, v > P.moment.
* v=P.moment positive and w=v+F.mass.

Quotient by this spot (translated by query z). Capacity at width a of
the target constraint, divided by quotient rank, is close to opposite
capacity for the tightened new chamber at width a+v. It pays for the
projected capacity drop from the source. In the second mode the kernel
misses the source and we have the stronger slack calculus for the difference.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]

open Ctx

structure Launch (M : Source s) (P : LProfile G) (v : ℝ) (n : ℕ) where
  F : LProfile G
  w : ℝ
  pearl : Pearl (M.seat w) v (Margin.eps n) F
  rect : P.Rect (tighten P n) F

namespace Launch

open CategoryTheory.Langlands

variable {M : Source s} {P : LProfile G} {v : ℝ} {n : ℕ}

variable (L : Launch M P v n)

abbrev u := M.seat L.w
abbrev weight := M.k.mult * L.F.mass

omit [T2Space G] in
lemma weight_pos : 0 < L.weight := mul_pos M.mu_pos L.pearl.pos

variable (T : Room R) (b : ℝ) (z : TimeGroup G)

abbrev K := spotKernel L.u L.F z
abbrev J := (L.pearl.rat z).quotBundle

-- b is the *raised* actual width at x.
variable (M) in
abbrev deck := T.pair (M.seat b).room
abbrev fromBundle := (Porch T (M.seat b) L.u).space
abbrev toBundle := (deck M T b).space.tensor (L.J z)
abbrev pi : Mor (L.fromBundle T b).gen (L.toBundle T b z).gen :=
  (deck M T b).space.gen ◁ₐ (L.K z).proj

omit [T2Space G] in
lemma ker : (L.pi T b z).ker = cyl (.inr ..) (L.K z) := by
  rw [cyl_inr]
  exact VTape.ker_proj_right ..

variable {T}

abbrev source (C : Chamber s T) : (L.fromBundle T b).Cut :=
  C.tandem (M.seat b) L.u 0 P.rev z

abbrev target (C : Chamber s T) : (L.toBundle T b z).Cut :=
  (tRight _).sub (C.opp (M.seat b) (tighten P n) z)

def price (C : Chamber s T) (a : ℝ) :=
  cap z (L.toBundle T b z) (L.target b z C) a

def fee (C : Chamber s T) (a : ℝ) :=
  cap z (L.fromBundle T b) (L.source b z C) a

variable [KernelAPI]

lemma carries (C : Chamber s T) :
    L.source b z C ≤ (L.pi T b z).pull (L.target b z C) := by
  have eq : (L.pi T b z).pull (L.target b z C) =
      (C.opp (M.seat b) (tighten P n) z).boxPlus (L.K z) :=
    VTape.pull_proj_cyl _ _
  rw [eq]
  exact C.carry _ _ L.rect z

lemma pays (C : Chamber s T) (a : ℝ) :
    L.fee b z C a - cap z (L.fromBundle T b)
      (C.tandem (M.seat b) L.u L.F P.rev z) a ≤ L.price b z C a := by
  have hh : L.source b z C ⊓ (L.pi T b z).ker =
      C.tandem (M.seat b) L.u L.F P.rev z := by
    rw [source, Chamber.tandem_base, ker, Chamber.tandem, tensor_cyl, inf_right_comm]
  rw [← hh]
  exact slack_pays z ((L.pearl.rat z).ses.left (deck M T b).space)
    (L.carries b z C) a

lemma defect (hw : L.w = L.F.mass + P.moment) :
    Defect (fun C : Chamber s T => fun a => L.price b z C a - L.fee b z C a) := by
  have ses := (L.pearl.rat z).ses.left (deck M T b).space
  let D := tail T (M.seat b) L.u P.rev
  have h (C : Chamber s T) : L.source b z C ≤ D := inf_le_right
  have hd : D ⊓ (L.pi T b z).ker = ⊥ := by
    rw [ker]
    let Claim (u : Slot s) :=
      tail T (M.seat b) u P.rev ⊓ cyl (.inr ..) (u.kernel (L.F.right z)) = ⊥
    change Claim (M.seat L.w)
    rw [hw]
    exact tail_deplete ..
  refine ⟨fun C a => slack_nonneg z ses (L.carries b z C) (tightens (h C) hd) a,
    fun C => slack_mono z ses (L.carries b z C) (tightens (h C) hd), ?_⟩
  intro C E a
  have hs : L.source b z (C.merge E) = L.source b z C ⊓ L.source b z E :=
    C.tandem_merge ..
  have ht : L.target b z (C.merge E) = L.target b z C ⊓ L.target b z E := by
    unfold target; rw [Chamber.opp_merge]
    exact (tRight_exact _).sub_inf ..
  rw [price, fee, ht, hs]
  exact slack_meet z ses (L.carries b z C) (L.carries b z E) (h C) (h E) hd a

lemma quote [ChargeTensorAPI] (C : Chamber s T) (a : ℝ) :
    |L.price b z C a / L.weight -
        cap z (deck M T b).space (C.opp (M.seat b) (tighten P n) z) (a+v)| ≤
      (deck M T b).space.rank * Margin.eps n := by
  rw [div_sub' L.weight_pos.ne', abs_div, abs_of_pos L.weight_pos,
    div_le_iff₀ L.weight_pos, mul_assoc _ _ L.weight]
  have h := projected_estimate z (deck M T b).space (L.J z)
    (C.opp (M.seat b) (tighten P n) z) a (a+v)
  rw [add_sub_cancel_left, show (L.J z).rank = L.weight from L.pearl.rank z] at h
  exact h.trans (mul_le_mul_of_nonneg_left (L.pearl.dev z) (rank_nn _))

variable [FocusSlopeAPI]

variable (M P n) in
lemma available (hs : s.OptimizerLaws) (hv : 0 < v) (r : ℝ) :
    ∃ L : Launch M P v n, L.w = v + r * L.F.mass := by
  obtain ⟨U,hU,c,hc,h⟩ := rect_tighten G n
  have he : 0 < Margin.eps n := by unfold Margin.eps; positivity
  obtain ⟨F,hf,hp⟩ := exists_pearl_aux hs M hv he r hU hc
  exact ⟨⟨F,_,hp,h F hf P⟩,rfl⟩

end Launch

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
