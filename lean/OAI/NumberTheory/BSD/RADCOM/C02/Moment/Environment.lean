module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Scale
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Stack
import OAI.NumberTheory.BSD.RADCOM.C02.PP.TileBasic

/-!
# Passing glue desks to environments

Preservation of generation. Part of the Glue (paired-desk realization) proof.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment

open Filter PP OAI.NumberTheory.HeckeWeil.G Layout
open scoped ENNReal Topology

/-! ## Unary transfer -/

namespace Desk

variable {X Y X' Y' : Plate} {D : Desk X Y} {D' : Desk X' Y'}
variable {f : X → X'} {g : Y → Y'}

private structure Sync (D : Desk X Y) (D' : Desk X' Y')
    (f : X → X') (g : Y → Y') : Prop where
  mono : Monotone f
  left : f X.o = X'.o
  right : g Y.o = Y'.o
  Q {J} : 0 < J → ∀ x y, D'.Q (f x) (g y) J = D.Q x y J

namespace Sync

variable (s : Sync D D' f g) {x : X}
include s

private lemma fair (h : D.Fair x) : D'.Fair (f x) := fun _ hJ => by
  rw [← s.right, s.Q hJ]
  exact h hJ

private lemma align {y : Y} (p : D.Align x y) : D'.Align (f x) (g y) := by
  refine ⟨s.fair p.left, ?_, fun _ hJ => (s.Q hJ _ _).trans (p.eq_one hJ)⟩
  intro J hJ
  rw [rev_Q, ← s.left, s.Q hJ]
  exact p.right hJ

private lemma gen [D.Laws] [D'.Laws] (hx : D.Gen x) : D'.Gen (f x) := by
  have hT : D'.T (f x) Y'.o =ᶠ[atTop] D.T x Y.o := by
    filter_upwards [eventually_gt_atTop 0] with J hJ
    unfold T R
    rw [← s.right, s.Q hJ]
  have hv : D'.v (f x) = D.v x := (hx.toGood.T_v.congr' hT.symm).limUnder_eq
  refine ⟨⟨s.fair hx.fair, ?_⟩, ?_⟩
  · obtain ⟨a,y,h,p⟩ := hx.lower
    exact ⟨_,_,s.mono h,s.align p⟩
  · obtain ⟨C,hC⟩ := hx.bounded
    use C
    filter_upwards [hT, hC] with J hT h
    simpa only [err, v_o, hv, hT] using h

end Desk.Sync

namespace Glue.Laws

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ}
variable {A B : Rows ι} {L M : Layout τ}
variable {D : Glue X Y} (h : D.Laws)
variable {J : ℝ} {x : X A L} {y : Y A L}

include h

private lemma sync_rel (f : Hom L M) :
    Desk.Sync (D.desk A L) (D.desk A M) (X.rel f) (Y.rel f) :=
  ⟨fun _ _ => X.rel_mono f, X.rel_o _ _, Y.rel_o _ _, fun hJ => h.Q_rel hJ _⟩

private lemma sync_iso (e : Iso A B) :
    Desk.Sync (D.desk A L) (D.desk B L) (X.push e.hom) (Y.push e.inv.tr) :=
  ⟨fun _ _ => X.push_mono _, X.push_o_eq _ _ e.hom_inv _,
    Y.push_o_eq _ _ e.tr.inv_hom _, fun hJ => h.Q_iso hJ e⟩

public lemma align_rel (f : Hom L M) (p : (D.desk A L).Align x y) :
    (D.desk _ _).Align (X.rel f x) (Y.rel f y) :=
  (h.sync_rel f).align p

public lemma align_iso (e : Iso A B) (p : (D.desk A L).Align x y) :
    (D.desk _ _).Align (X.push e.hom x) (Y.push e.inv.tr y) :=
  (h.sync_iso e).align p

public lemma align_gate (g : A.Gate B) (p : (D.desk A L).Align x y) :
    (D.desk _ _).Align (X.push (.gate g) x) (Y.push (.gate g) y) := by
  have k := h.align_iso (.gate g) p
  rw [Iso.gate_hom, Iso.gate_inv, Mat.tr_gate] at k
  exact k

/-! ## Direct sums -/

section Sum
variable {z : X B L} {w : Y B L} (hab : Bal A B)
include hab

private lemma fair_sum (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) :
    (D.desk _ _).Fair (X.sum x z) := by
  intro J hJ htop
  have k := h.Q_sum hJ hab x z (Y A L).o (Y B L).o
  rw [Y.sum_o, htop, ENNReal.mul_top (μ_ne _)] at k
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (μ_finite _) (hx hJ), ENNReal.mul_ne_top (μ_finite _) (hz hJ)⟩ k.symm

public lemma align_sum (p : (D.desk _ _).Align x y) (q : (D.desk _ _).Align z w) :
    (D.desk _ _).Align (X.sum x z) (Y.sum y w) := by
  refine ⟨h.fair_sum hab p.left q.left, h.rev.fair_sum hab p.right q.right, ?_⟩
  intro J hJ
  exact μ_eq_cancel (A.sum B) (by rw [h.Q_sum hJ hab, p.eq_one hJ, q.eq_one hJ, μ_sum, add_mul])

private lemma good_sum (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    (D.desk _ _).Good (X.sum x z) := by
  obtain ⟨_,_,a,p⟩ := hx.lower
  obtain ⟨_,_,b,q⟩ := hz.lower
  exact ⟨h.fair_sum hab hx.fair hz.fair, _,_, X.sum_mono a b, h.align_sum hab p q⟩

private lemma T_sum (hJ : 0 < J) (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) :
    mass (A.sum B) * (D.desk _ _).T (X.sum x z) (Y _ _).o J =
      mass A * (D.desk _ _).T x (Y _ _).o J + mass B * (D.desk _ _).T z (Y _ _).o J := by
  have k := congrArg ENNReal.toReal (h.Q_sum hJ hab x z (Y A L).o (Y B L).o)
  rw [Y.sum_o, ENNReal.toReal_add (ENNReal.mul_ne_top (μ_finite _) (hx hJ))
    (ENNReal.mul_ne_top (μ_finite _) (hz hJ))] at k
  simp only [ENNReal.toReal_mul, μ_real] at k
  unfold Desk.T Desk.R
  linear_combination J * k - J * mass_sum A B

private lemma v_sum (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    mass (A.sum B) * (D.desk _ _).v (X.sum x z) =
      mass A * (D.desk _ _).v x + mass B * (D.desk _ _).v z := by
  have := h.desk
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.good_sum hab hx hz).T_v.const_mul _)
    ((hx.T_v.const_mul _).add (hz.T_v.const_mul _)) ?_
  exact (eventually_gt_atTop 0).mono fun _ hJ => h.T_sum hab hJ hx.fair hz.fair

private lemma gen_sum (hx : (D.desk _ _).Gen x) (hz : (D.desk _ _).Gen z) :
    (D.desk _ _).Gen (X.sum x z) := by
  have := h.desk
  obtain ⟨C,k⟩ := hx.bounded
  obtain ⟨E,l⟩ := hz.bounded
  refine ⟨h.good_sum hab hx.toGood hz.toGood, (mass A*C + mass B*E) / mass (A.sum B), ?_⟩
  filter_upwards [k, l, eventually_gt_atTop 0] with J k l hJ
  rw [le_div_iff₀ (mass_pos _)]
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left k (mass_pos _).le)
    (mul_le_mul_of_nonneg_left l (mass_pos _).le))
  simp only [Desk.err, Desk.v_o, add_zero]
  linear_combination J * h.T_sum hab hJ hx.fair hz.fair - J * h.v_sum hab hx.toGood hz.toGood

end Sum

public lemma align_stack (I : Slots) (x : I → X A L) (y : I → Y A L)
    (p : ∀ j, (D.desk A L).Align (x j) (y j)) :
    (D.desk _ _).Align (X.stack I x) (Y.stack I y) := by
  induction I using slots_induction with
  | base I e =>
    rw [X.stack_base I _ e, Y.stack_base I _ e]
    exact h.align_gate _ (p _)
  | step I K e ih =>
    rw [X.stack_step I K _ e, Y.stack_step I K _ e]
    exact h.align_gate _ (h.align_sum (bal_array K A) (ih _ _ (fun _ => p _)) (p _))

/-! ## Products -/

section Ten
variable {z : X B M} {w : Y B M}

private lemma Q_prod (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) (hJ : 0 < J) :
    (D.desk _ _).Q (X.ten x z) (Y _ _).o J =
      (D.desk _ _).Q x (Y _ _).o J * (D.desk _ _).Q z (Y _ _).o J := by
  rw [← Y.ten_o]
  exact h.ten hJ (hx hJ) (hz hJ)

private lemma fair_ten (hx : (D.desk _ _).Fair x) (hz : (D.desk _ _).Fair z) :
    (D.desk _ _).Fair (X.ten x z) := by
  intro J hJ
  rw [h.Q_prod hx hz hJ]
  exact ENNReal.mul_ne_top (hx hJ) (hz hJ)

public lemma align_ten (p : (D.desk _ _).Align x y) (q : (D.desk _ _).Align z w) :
    (D.desk _ _).Align (X.ten x z) (Y.ten y w) := by
  have := h.desk
  refine ⟨h.fair_ten p.left q.left, h.rev.fair_ten p.right q.right, ?_⟩
  intro J hJ
  rw [h.ten hJ (p.left.finite p.right hJ) (q.left.finite q.right hJ),
    p.eq_one hJ, q.eq_one hJ, mul_one]

private lemma good_ten (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    (D.desk _ _).Good (X.ten x z) := by
  obtain ⟨_,_,a,p⟩ := hx.lower
  obtain ⟨_,_,b,q⟩ := hz.lower
  exact ⟨h.fair_ten hx.fair hz.fair, _,_, X.ten_mono a b, h.align_ten p q⟩

private lemma q_prod (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) (hJ : 0 < J) :
    (D.desk _ _).q (X.ten x z) (Y _ _).o J =
      (D.desk _ _).q x (Y _ _).o J + (D.desk _ _).q z (Y _ _).o J := by
  have := h.desk
  unfold Desk.q Desk.R
  rw [h.Q_prod hx.fair hz.fair hJ, ENNReal.toReal_mul, Real.log_mul, mul_add]
  · exact (hx.R_pos (Desk.good_o _) hJ).ne'
  · exact (hz.R_pos (Desk.good_o _) hJ).ne'

private lemma v_prod (hx : (D.desk _ _).Good x) (hz : (D.desk _ _).Good z) :
    (D.desk _ _).v (X.ten x z) = (D.desk _ _).v x + (D.desk _ _).v z := by
  have := h.desk
  exact tendsto_nhds_unique_of_eventuallyEq (h.good_ten hx hz).q_v
    (hx.q_v.add hz.q_v) ((eventually_gt_atTop 0).mono fun _ => h.q_prod hx hz)

private lemma gen_ten (hx : (D.desk _ _).Gen x) (hz : (D.desk _ _).Gen z) :
    (D.desk _ _).Gen (X.ten x z) := by
  have := h.desk
  obtain ⟨C,k⟩ := hx.qerr_bounded
  obtain ⟨E,l⟩ := hz.qerr_bounded
  refine (h.good_ten hx.toGood hz.toGood).gen (C := C+E) ?_
  filter_upwards [k, l, eventually_gt_atTop 0] with J k l hJ
  rw [h.q_prod hx.toGood hz.toGood hJ, h.v_prod hx.toGood hz.toGood,
    add_sub_add_comm, mul_add]
  exact add_le_add k l

end Ten

public lemma env : D.env.Laws := by
  have := h.desk
  exact {
    isRank := fun hJ => (h.scale hJ).isRank
    origin := fun hJ => h.origin hJ
    prod := fun hx hz hJ => h.Q_prod hx hz hJ
    anti := fun hx => Desk.Fair.T_anti hx (Desk.fair_o _)
    gen_o := fun _ _ => Desk.gen_o _
    gen_iso := fun e _ hx => (h.sync_iso e).gen hx
    gen_rel := fun g _ hx => (h.sync_rel g).gen hx
    gen_lift := fun hx t => Desk.Gen.lift hx t
    gen_sum := fun hab _ _ hx hz => h.gen_sum hab hx hz
    gen_ten := fun hx hz => h.gen_ten hx hz
    fair := fun hx => hx.toGood.fair
    lim := fun hx => hx.toGood.T_v
    tail := fun hx ha => hx.toGood.rawCall_int ha.toGood
  }

end Glue.Laws
end OAI.NumberTheory.BSD.RADCOM.Moment
