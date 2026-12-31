module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap.ThirdPacketGuides
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pages
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex

/-!
# Weyl subprincipal commutator, through second order

A step of the frame drift argument. We're studying evolution of the transported physical
reset operator; here we extract the first two coefficient equations
(`Ep.Gap.weylStep`).

First (`Packet.WeylAlgebra` namespace), a general result in stencil
symbol calculus. On phase space, take a "pad" (cell for asymptotic
estimates); work with pages there, i.e. symbols controlled with all
derivatives, modulo negligible (smaller than every power). Given
semiclassical evolution of a matrix symbol q,

    h∂t q = p⋆q - q⋆p + h u + e,

with p principal scalar, derive evolution of q's principal and Weyl
subprincipal symbols by taking coefficients 1 and 2 in h. See
`Evol` (resulting equations), `Room.transport` (main theorem).

Here p,q,u each plot as functions of h, ⋆ is the left stencil product,
and e may be small but non-negligible. So we

* **keep** e: it also plots (⋆ expansion to arbitrary depths);
* then test the equation on paths h = K^r (r ≤ 0).
  The ⋆ expansion through order two with remainder h³ times a
  fixed-power bound (independent of r in the power exponent) now
  suffices. Subtract the pointwise product and divide by h; the
  remaining argument only needs tracks (first-order path expansions)
  on pages. In particular, for the zeroth-order commutator, after
  division we can just use slope (p(h)-p(0))/h since p(0) commutes.

This gives exact left coefficient identities on pages; since e plots,
its two relevant coefficients inherit its bound. Finally apply
`evol_of_left`, the algebraic conversion to Weyl. We prove precisely
the commutator cancellations needed to this order, without a general
Weyl product or formal series.

See `P` (`(i/2) ∂x·∂ξ`) and `Path.corrected`: to go left → Weyl
we need only add P of the coefficient one order down. Even at
order two of p we do *not* need any further correction because this
order enters only through pointwise commutators, and p(0) is central.
`Center.second_transport` proves the needed cancellation identity
with p(0): applying P to the first order compensates the double left
contraction (the mixed contraction cancels by centrality).

Then (`Ep.Gap.Weyl`) use this result on the short pad, with p the YY
generator block and u its finite difference. By the `Glass` formulas
p has Weyl subprincipal representative `spinor`; the added
correction precisely removes a divergence term (`spin_rep`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive FastComplex

noncomputable section
open scoped Dominance Est Packet.Pad.Q Price

section
namespace Packet

namespace WeylAlgebra

open ER PS Pad
open Ep.Gap (Block)
open scoped Matrix.Norms.Elementwise

abbrev Index := Fin 4 ⊕ Fin 3
abbrev x (i : Fin 3) : Index := .inl i.succ
abbrev ξ (i : Fin 3) : Index := .inr i

variable {K : Scale} {R : Pad K Z4 Index}
local notation "A" => R.Q Block
local notation "D" => Q.D
local notation "Dt" => Q.D (Sum.inl 0)

/-- Cross derivative prefactor i/2. -/
def J : Arr R Block Block R 0 := Q.clm ((Complex.I / 2) • ContinuousLinearMap.id ℝ Block)

/-- First-order left-to-Weyl correction. -/
def P (a : A) := J (∑ i, D (x i) (D (ξ i) a))

def left (a b : A) := ∑ i, D (ξ i) a ⋅₀ D (x i) b

def right (a b : A) := ∑ i, D (x i) a ⋅₀ D (ξ i) b

def comm (a b : A) := a ⋅₀ b - b ⋅₀ a

/-- -i times the left contraction. -/
def left₁ (a b : A) := -(J (left a b) + J (left a b))

/-- -i/2 times the Poisson bracket. -/
def poisson (a b : A) := -J (left a b - right a b)

/-- -1/2 times the double left contraction. -/
def second (a b : A) := -J (∑ i, left₁ (D (ξ i) a) (D (x i) b))

def comm₁ (a b : A) := left₁ a b - left₁ b a
def comm₂ (a b : A) := second a b - second b a
def weyl (a b : A) := poisson a b - poisson b a

def Center (a : A) : Prop := ∀ b : A, a ⋅₀ b = b ⋅₀ a

/-! ## Left-to-Weyl algebra -/

section Algebra
variable (a b : R.Q Block)

lemma J_point : J a ⋅₀ b = J (a ⋅₀ b) := by
  leafwise
  change (Complex.I / 2) • (_ : Block) * (_ : Block) = _
  rw [smul_mul_assoc]
  rfl

lemma point_J : a ⋅₀ J b = J (a ⋅₀ b) := by
  leafwise
  change (_ : Block) * ((Complex.I / 2) • (_ : Block)) = _
  rw [mul_smul_comm]
  rfl

lemma D_J (i : Index) : D i (J a) = J (D i a) := Q.D_clm ..

lemma arr_sum {m : ℝ} (F : Arr R Block Block R m) (v : Fin 3 → A) :
    F (∑ i, v i) = ∑ i, F (v i) := by
  simp only [Fin.sum_univ_three, Arr.add]

lemma point_sum (v : Fin 3 → A) : a ⋅₀ (∑ i, v i) = ∑ i, a ⋅₀ v i := by
  simp only [Fin.sum_univ_three, Pairing.add_right]

lemma sum_point (v : Fin 3 → A) : (∑ i, v i) ⋅₀ a = ∑ i, v i ⋅₀ a := by
  simp only [Fin.sum_univ_three, Pairing.add_left]

lemma P_add : P (a + b) = P a + P b := by simp only [P, Arr.add, Finset.sum_add_distrib]
lemma P_neg : P (-a) = -P a := by simp only [P, Arr.neg, Finset.sum_neg_distrib]
lemma P_sub : P (a - b) = P a - P b := by simp only [sub_eq_add_neg, P_add, P_neg]

lemma P_sum (v : Fin 3 → A) : P (∑ i, v i) = ∑ i, P (v i) := by
  simp only [Fin.sum_univ_three, P_add]

lemma D_P (i : Index) : D i (P a) = P (D i a) := by
  simp only [P, D_J, arr_sum]
  congr! 2 with j
  rw [Q.D_comm i (x j), Q.D_comm i (ξ j)]

lemma P_J : P (J a) = J (P a) := by simp only [P, D_J, arr_sum]

lemma P_point :
    P (a ⋅₀ b) = P a ⋅₀ b + a ⋅₀ P b + J (left a b + right a b) := by
  simp only [P, left, right, Q.D_point, Arr.add, Finset.sum_add_distrib,
    J_point, point_J, sum_point, point_sum]
  abel

lemma comm_transport :
    comm₁ a b + P (comm a b) =
    weyl a b + comm (P a) b + comm a (P b) := by
  simp only [comm₁, left₁, weyl, poisson, comm, P_sub, P_point, Arr.add, Arr.sub]
  abel

def mixed (a b : A) := ∑ i, right (D (ξ i) a) (D (x i) b)

lemma P_left :
    P (left a b) =
      left (P a) b + left a (P b) +
      J ((∑ i, left (D (ξ i) a) (D (x i) b)) + mixed a b) := by
  simp only [left, mixed, P_sum, P_point, D_P, Arr.add, arr_sum, Finset.sum_add_distrib]

lemma P_left₁ :
    second a b + P (left₁ a b) =
    left₁ (P a) b + left₁ a (P b) -
      (J (J (mixed a b)) + J (J (mixed a b))) := by
  simp only [second, left₁, P_neg, P_add, P_J, P_left, Arr.add,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Arr.neg, ← arr_sum]
  abel

namespace Center
variable {a} (h : Center a)
include h

lemma comm_zero : comm a b = 0 := sub_eq_zero.mpr (h b)

lemma diff (i : Index) : Center (D i a) := by
  intro c
  have ht := congrArg (D i) (h c)
  rw [Q.D_point, Q.D_point, h (D i c), add_comm] at ht
  exact add_left_cancel ht

lemma cross : Center (P a) := by
  intro c
  simp only [P, J_point, point_J, sum_point, point_sum]
  congr! 2 with i
  exact ((h.diff _).diff _) _

lemma first_eq : comm₁ a b = weyl a b := by
  simpa only [h.comm_zero, h.cross.comm_zero, show P (0 : A) = 0 from
    by simp [P, Arr.zero], add_zero] using comm_transport a b

lemma mixed_eq : mixed a b = mixed b a := by
  unfold mixed right
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Q.D_comm (x i), Q.D_comm (ξ i)]
  exact ((h.diff _).diff _) _

lemma second_transport :
    comm₂ a b + P (comm₁ a b) = weyl (P a) b + weyl a (P b) := by
  rw [← h.cross.first_eq, ← h.first_eq]
  unfold comm₂ comm₁
  rw [P_sub, sub_add_sub_comm, P_left₁, P_left₁, h.mixed_eq]
  abel

end Center

lemma comm_add (c : A) : comm a (b + c) = comm a b + comm a c := by
  simp only [comm, Pairing.add_left, Pairing.add_right]; abel

lemma add_comm_left (c : A) : comm (a + c) b = comm a b + comm c b := by
  simp only [comm, Pairing.add_left, Pairing.add_right]; abel

lemma weyl_add (c : A) : weyl a (b + c) = weyl a b + weyl a c := by
  simp only [weyl, poisson, left, right, Arr.add, Pairing.add_left, Pairing.add_right,
    Finset.sum_add_distrib, Arr.sub]; abel

lemma add_weyl (c : A) : weyl (a + c) b = weyl a b + weyl c b := by
  simp only [weyl, poisson, left, right, Arr.add, Pairing.add_left, Pairing.add_right,
    Finset.sum_add_distrib, Arr.sub]; abel

end Algebra

/-- Evolution equations for two transported coefficients,
in the Weyl convention.

* `f` central principal, `a` Weyl subprincipal of generator;
  `b` needed only through commutators (central ambiguity)
* `s` principal, `t` Weyl subprincipal of transported symbol
* `u,v` forcing coefficients
* `e,d` error coefficients
-/
structure Evol (f a b s t u v e d : A) : Prop where
  principal : Dt s = comm a s + weyl f s + u + e
  sub : Dt t = comm b s + comm a t + (weyl a s + weyl f t) + v + d

theorem evol_of_left {f a b s t u v e d : A} (hf : Center f)
    (hs : Dt s = comm a s + comm₁ f s + u + e)
    (ht : Dt t = comm b s + comm a t + ((comm₁ a s + comm₁ f t) + comm₂ f s) + v + d) :
    Evol f (a + P f) (b + P a) s (t + P s) u (v + P u) e (d + P e) where
  principal := by rw [hs, hf.first_eq, add_comm_left, hf.cross.comm_zero, add_zero]
  sub := by
    rw [Arr.add, D_P, ht, hs]
    simp only [P_add, add_comm_left, hf.cross.comm_zero, add_weyl, weyl_add, comm_add]
    rw [hf.first_eq t, eq_sub_of_add_eq (comm_transport a s),
      eq_sub_of_add_eq (hf.second_transport s)]
    abel

/-! ## Tracks on divided arcs -/

/-- A symbol plotting in h on our pad. -/
structure Path (R : Pad K Z4 Index) where
  sym : ℋ (ℝ → Z4 → Block)
  cost : ℝ
  line : R.Line cost sym

namespace Path

variable (p : Path R)

def along (r : Ray) : A := Q.make R (p.sym (K.val ^ r.val))
def coeff (n : ℤ) : A := Q.make R (K.pcoeff .arc p.sym n)

def corrected (n : ℤ) : A := p.coeff (n+1) + P (p.coeff n)

def slope (r : Ray) : A := boost (-r.val) (p.along r - p.coeff 0)

@[est] lemma has_along (r : Ray) : (p.along r).Has (p.sym (K.val ^ r.val)) :=
  Q.has_make (p.line.ok _ (by dominance [r.property])).modt

@[est] lemma has_coeff (n : ℤ) : (p.coeff n).Has (K.pcoeff .arc p.sym n) :=
  Q.has_make (p.line.coeff n).modt

@[est] lemma bd_coeff (n : ℤ) : (p.coeff n).Bd p.cost :=
  (p.has_coeff n).bd (p.line.coeff n)

lemma has_zero : (p.coeff 0).Has (p.sym 0) := by
  refine (p.has_coeff 0).switch (p.line.ok _ (by dominance)).modt ?_
  intro z hz
  simp only [Scale.pcoeff_apply]
  exact (p.line.plot z hz).pcoeff_zero

@[est] lemma track : Track p.along (p.coeff 0) (p.coeff 1) :=
  p.line.track p.has_along p.has_zero (p.has_coeff 1)

lemma cubic (hr : R.Round) (r : Ray) :
    (p.along r - (p.coeff 0 + boost r.val (p.coeff 1 + boost r.val (p.coeff 2)))).Bd
      (p.cost + 3*r.val) := by
  have aux {a : A} {f} (ha : a.Has f) (m : ℝ) (hc : R.Cost m f) : a.Bd m :=
    ha.bd (hc.renew hr ha.modt)
  refine aux (by est) _ ?_
  intro z hz
  have ht := (p.line.plot z hz).taylor (fun t h => (p.line.ok t h).cost z hz) 2
    (t := (K.val ^ r.val)) (by dominance) r.property
  dsimp only [boost, push, Pi.smul_apply]
  simp only [Scale.pcoeff_apply, smul_add, smul_smul]
  norm_num [PlotKind.part, show PlotKind.arc.range 2 = {0, 1, 2} by decide,
    PlotKind.mono, zpow_ofNat, sq] at ht ⊢
  exact ht

lemma track_slope (hr : R.Round) :
    Track p.slope (p.coeff 1) (p.coeff 2) := by
  refine ⟨p.cost, fun r => ?_⟩
  have h := p.cubic hr r
  rw [← sub_sub] at h
  have k := (boost (-r.val)).bd h
  rw [Arr.sub, ← boost_add, neg_add_cancel, boost_zero] at k
  exact k.mono (by price)

lemma identify (hr : R.Round) {a b : A}
    (h : Track (fun r => boost (-r.val) (p.along r)) a b) :
    a = p.coeff 1 ∧ b = p.coeff 2 := by
  have ht := h.twist
  obtain ⟨hz, -⟩ := ht.eq p.track fun r => by rw [← boost_add, add_neg_cancel, boost_zero]
  exact h.eq (p.track_slope hr) fun r => by rw [slope, ← hz, sub_zero]

end Path

section Tracks
variable {a b : Ray → R.Q Block} {u v u' v' : R.Q Block}

private lemma track_shift {c : A} (ha : Track a u u') (h : u' = c) : Track a u c := h ▸ ha

@[est] lemma track_comm (ha : Track a u u') (hb : Track b v v') :
    Track (fun r => comm (a r) (b r)) (comm u v) (comm u' v + comm u v') := by
  unfold comm
  exact track_shift (by est) (by abel)

@[est] lemma track_left₁ (ha : Track a u u') (hb : Track b v v') :
    Track (fun r => left₁ (a r) (b r)) (left₁ u v) (left₁ u' v + left₁ u v') := by
  unfold left₁ left
  refine track_shift (by est) ?_
  simp only [Finset.sum_add_distrib, Arr.add]
  abel

lemma track_approx (ha : Track a u u') (hb : Track b v v') :
    Track (fun r => left₁ (a r) (b r) + boost r.val (second (a r) (b r)))
      (left₁ u v) (left₁ u' v + left₁ u v' + second u v) := by
  rw [← add_zero (left₁ u v)]
  unfold second
  est

end Tracks

/-! ## Stencil product -/

/-- Pad suited to the stencil: two derivative costs strictly clear the stencil,
and the pad contains boxes at the corresponding scales. -/
structure Room (R : Pad K Z4 Index) where
  d : ℝ
  l : ℝ
  k : ℝ
  cap : R.cap = Sum.elim (fun _ => l) (fun _ => k)
  l_ok : l < d
  k_ok : k < -d
  move {z y : ℋ Z4} : R.cell z → K.Bd (-l) (y.1 - z.1) → K.Bd (-k) (y.2 - z.2) → R.cell y

namespace Room

variable (r : Room R)

abbrev plan := Plan.mk K r.d

include r in
lemma round : R.Round := by
  intro z y hz hy
  rw [r.cap] at hy
  have hx : K.FineBox (fun _ => r.l) (y.1 - z.1) := fun i => hy (.inl i)
  have hk : K.FineBox (fun _ => r.k) (y.2 - z.2) := fun i => hy (.inr i)
  exact r.move hz hx.fine.bd hk.fine.bd

variable {f : ℋ (Z4 → Block)} {m c : ℝ}

lemma plan_iff (hc : c ≤ 0) :
    R.OK m f ↔ ∀ z, R.cell z → r.plan.S c f z r.l r.k m := by
  unfold Pad.OK Scale.ASym
  rw [show (fun [Cur] i => K.val ^ R.cap i) = (fun [Cur] => Sum.elim
    (fun _ => K.val ^ r.l) (fun _ => K.val ^ r.k)) by
      rw [r.cap]; funext _ i; cases i <;> rfl]
  refine ⟨fun h _ hz y hy => h y ?_, fun h z hz => (h z hz).sym⟩
  exact r.move hz (hy.fst.mono (neg_le_neg r.l_ok.le))
    (hy.snd.mono (show r.d + c ≤ -r.k by price [r.k_ok]))

lemma k_ok' (hc : c ≤ 0) : r.k < -(r.d + c) := by price [r.k_ok]

lemma margin : r.l + r.k < 0 := by price [r.l_ok, r.k_ok]

include r

lemma bound_P {a : A} (ha : a.Bd m) : (P a).Bd m := by
  unfold P
  have ht (i : Fin 3) : (D (x i) (D (ξ i) a)).Bd m :=
    ((Q.D _).bd ((Q.D _).bd ha)).mono (by rw [r.cap]; change m+r.k+r.l ≤ m; price [r.margin])
  exact (J.bd (Q.Bd.sum _ ht)).mono (by simp)

lemma bound_corrected (p : Path R) (n : ℤ) : (p.corrected n).Bd p.cost :=
  (p.bd_coeff _).add (r.bound_P (p.bd_coeff _))

def prod (p q : Path R) : Path R where
  sym h := r.plan.prod h (p.sym h) (q.sym h)
  cost := p.cost + q.cost
  line := {
    ok h hh := (r.plan_iff (le_refl 0)).mpr fun z hz =>
      ((r.plan_iff le_rfl).mp (p.line.ok h hh) z hz).prod
        ((r.plan_iff le_rfl).mp (q.line.ok h hh) z hz) hh
    plot z hz := by
      refine Scale.Plot.of_approx fun e => ?_
      obtain ⟨N, _, hN⟩ := Pad.late (p.cost + q.cost) e (neg_pos.mpr r.margin) 0
      refine ⟨fun h => approx h N (p.sym h) (q.sym h) z, ?_, fun h hh => ?_⟩
      · exact plot_approx p.line q.line (K.plot_id _) N hz
      have ha := (r.plan_iff le_rfl).mp (p.line.ok h hh) z hz
      have hb := (r.plan_iff le_rfl).mp (q.line.ok h hh) z hz
      exact (ha.expansion hb hh r.l_ok (r.k_ok' le_rfl) N).bd.mono (by price)
  }

omit r

lemma J_fn [Cur] (g : Z4 → Block) (z : Z4) :
    (J (R := R)).fn g z = (Complex.I/2) • g z := rfl

lemma has_congr {u : A} {f g : ℋ (Z4 → Block)} (h : u.Has f) (he : @f = @g) : u.Has g := he ▸ h

lemma has_approx {a b : A} {f g : ℋ (Z4 → Block)} (ha : a.Has f) (hb : b.Has g) (t : ℝ) :
    (a ⋅₀ b + boost t (left₁ a b + boost t (second a b))).Has
      (approx (K.val ^ t) 3 f g) := by
  unfold second left₁ left
  refine has_congr (by est) ?_
  funext _ z
  simp only [Q.point, boost, push, Pi.smul_apply, J_fn, Q.D,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  norm_num only [approx, Finset.sum_range_succ, Finset.sum_range_zero, contract,
    Nat.factorial]
  simp only [show ∀ i, x i = Sum.inl (sp i) from fun _ => rfl, ξ]
  module

variable (p q : Path R)

/-- Remainder after subtracting the pointwise product, divided by h on a ray. -/
def rem (t : Ray) : A :=
  boost (-t.val) ((r.prod p q).along t - p.along t ⋅₀ q.along t)

include r

lemma track_rem :
    Track (r.rem p q)
      (left₁ (p.coeff 0) (q.coeff 0))
      (left₁ (p.coeff 1) (q.coeff 0) + left₁ (p.coeff 0) (q.coeff 1) +
        second (p.coeff 0) (q.coeff 0)) := by
  refine (track_approx p.track q.track).error (p.cost + q.cost) fun t => ?_
  have hh : K.Bd t.val (K.val ^ t.val) := by dominance
  have ht := hh.mono t.property
  let a := p.along t
  let b := q.along t
  have h : ((r.prod p q).along t -
      (a ⋅₀ b + boost t.val (left₁ a b + boost t.val (second a b)))).Bd
      (p.cost + q.cost + (3 : ℕ) * (t.val + r.l + r.k)) := by
    refine (((r.prod p q).has_along t).sub
      (has_approx (p.has_along t) (q.has_along t) _)).bd ?_
    refine (r.plan_iff t.property).mpr fun z hz => ?_
    have ha := (r.plan_iff t.property).mp (p.line.ok _ ht) z hz
    have hb := (r.plan_iff t.property).mp (q.line.ok _ ht) z hz
    exact ha.expansion hb hh r.l_ok (r.k_ok' t.property) 3
  rw [← sub_sub] at h
  have hd := (boost (-t.val)).bd h
  rw [Arr.sub, ← boost_add, neg_add_cancel, boost_zero] at hd
  exact hd.mono (by push_cast; price [r.margin])

lemma track_star (hp : Center (p.coeff 0)) :
    Track (fun t => boost (-t.val) ((r.prod p q).along t - (r.prod q p).along t))
      (comm (p.coeff 1) (q.coeff 0) + comm₁ (p.coeff 0) (q.coeff 0))
      (comm (p.coeff 2) (q.coeff 0) + comm (p.coeff 1) (q.coeff 1) +
        ((comm₁ (p.coeff 1) (q.coeff 0) + comm₁ (p.coeff 0) (q.coeff 1)) +
          comm₂ (p.coeff 0) (q.coeff 0))) := by
  have h := (track_comm (p.track_slope r.round) q.track).add
    ((r.track_rem p q).sub (r.track_rem q p))
  have he (t : Ray) :
      boost (-t.val) ((r.prod p q).along t - (r.prod q p).along t) =
      comm (p.slope t) (q.along t) + (r.rem p q t - r.rem q p t) := by
    unfold rem comm Path.slope
    rw [Pairing.boost_left, Pairing.boost_right, ← Arr.sub, ← Arr.sub, ← Arr.add,
      Pairing.sub_left, Pairing.sub_right, hp (q.along t)]
    congr 1
    abel
  simp only [he]
  exact track_shift h (by unfold comm₁ comm₂; abel)

variable (u : Path R)

def residual : ℋ (ℝ → Z4 → Block) :=
  fun h z => h • pd (.inl 0) (q.sym h) z -
    (((r.prod p q).sym h z - (r.prod q p).sym h z) + h • u.sym h z)

/-- Zeroth and first coefficients evolve as claimed, with errors of
the **same** order as the undivided residual, assuming the principal
generator is central (in the algebra of pages). -/
theorem transport (hp : Center (p.coeff 0))
    (he : ∀ h : ℋ ℝ, K.Bd 0 h → R.Cost m (r.residual p q u h)) :
    ∃ e d : A, e.Bd m ∧ d.Bd m ∧
      Evol (p.coeff 0) (p.corrected 0) (p.corrected 1) (q.coeff 0) (q.corrected 0)
        (u.coeff 0) (u.corrected 0) e d := by
  have line : R.Line m (r.residual p q u) := by
    have h := (Line.param.smul (q.line.pd (.inl 0))).subMax
      (((r.prod p q).line.subMax (r.prod q p).line).addMax (Line.param.smul u.line))
    exact ⟨fun t ht => (he t ht).renew r.round (h.ok t ht).modt, h.plot⟩
  let err : Path R := ⟨_, _, line⟩
  refine ⟨_, _, err.bd_coeff 1, r.bound_corrected err 1, ?_⟩
  have eqn (t : Ray) :
      Dt (q.along t) -
        (boost (-t.val) ((r.prod p q).along t - (r.prod q p).along t) + u.along t) =
      boost (-t.val) (err.along t) := by
    have h : err.along t = boost t.val (Dt (q.along t)) -
        (((r.prod p q).along t - (r.prod q p).along t) + boost t.val (u.along t)) := by
      leafwise
      rfl
    have cancel (v : A) : boost (-t.val) (boost t.val v) = v := by
      rw [← boost_add, neg_add_cancel, boost_zero]
    conv => rhs; rw [h, Arr.sub, Arr.add, cancel, cancel]
  have ht := (q.track.arr Dt).sub ((r.track_star p q hp).add u.track)
  simp only [eqn] at ht
  obtain ⟨h₁, h₂⟩ := err.identify r.round ht
  exact evol_of_left hp (sub_eq_iff_eq_add'.mp h₁) (sub_eq_iff_eq_add'.mp h₂)

end Room
end WeylAlgebra
end Packet
end

namespace Ep.Gap

namespace Weyl
open Packet PS ER Packet.Pad
open Packet.WeylAlgebra hiding weyl comm poisson
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-! ## Pad geometry -/

def Wide : Prop :=
  ∀ ⦃w v : ℋ Z4⦄, short w →
    K.Bd (-2*l) (v.1 - w.1) → K.Bd (q - 2*l) (v.2 - w.2) → short v

variable (h : Wide)

def pad : Pad K Z4 Index where
  cap := cap
  cell := short
  thick := by
    refine ⟨max (2*l) (-q + 2*l), fun w v hw hv => h hw ?_ ?_⟩
    · change K.Bd _ ((v - w).1)
      dominance
    · change K.Bd _ ((v - w).2)
      dominance

local notation "R" => pad h
local notation "A" => Q R Block

variable [Ladder]

def room : Room R where
  d := 0.7*q
  l := 2*l
  k := -q + 2*l
  cap := rfl
  l_ok := by price
  k_ok := by price
  move hw hx hk := h hw (hx.mono (by price)) (hk.mono (by price))

/-! ## Generator in YY block -/

/-- To check on the short pad, it suffices to check at fitting patch centers. -/
def Fits (G : ℋ Glass) : Prop :=
  ∀ ⦃P : ℋ Z4 → Prop⦄, (∀ p : Patch qScope, p.ℓ = q → p.d = z → p.Fits G → P p.z) →
    ∀ w : ℋ Z4, short w → P (@w)

lemma keep {G : ℋ Glass} (g : Fits G)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Z4 → E)} {m : ℝ}
    (hf : ∀ p : Patch qScope, p.ℓ = q → p.d = z → p.Fits G → p.Sym m f) :
    (R).OK m f := by
  refine g fun p hq hz hg => ?_
  apply (hf p hq hz hg p.z p.box_self).cost
  intro i
  change K.g.Dom (K.val ^ p.cap i) (K.val ^ cap i)
  cases i <;> simp only [Patch.cap, cap, Sum.elim_inl, Sum.elim_inr, hq, hz] <;> dominance

def block : Matrix BIndex BIndex ℂ →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => a.submatrix BIndex.y BIndex.y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

def entryYY : Matrix BIndex BIndex ℝ →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => block (cx a)
    map_add' := fun _ _ => by ext; exact Complex.ofReal_add ..
    map_smul' := fun _ _ => by ext; exact Complex.ofReal_mul ..
  }

def principal : ℝ →L[ℝ] Block :=
  ((ContinuousLinearMap.toSpanSingleton ℂ (1 : Block)).restrictScalars ℝ).comp
    (-Complex.I • Complex.ofRealCLM)

section
omit [Epoch] [Ladder]

lemma block_one : block 1 = 1 := by
  ext i j : 2
  change (1 : Matrix BIndex BIndex ℂ) (BIndex.y i) (BIndex.y j) = _
  simp [Matrix.one_apply]

lemma entry_one : entryYY 1 = 1 := by
  change block (cx 1) = 1
  rw [show cx (1 : Matrix BIndex BIndex ℝ) = 1 by
    ext i j : 2; simp [cx, Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ)]]
  exact block_one

lemma principal_apply (s : ℝ) : principal s = (-Complex.I * (s : ℂ)) • 1 := rfl

lemma block_root (f : Z4 → ℝ) (w : Z4) :
    block (Packet.root _ f w) = principal (f w) := by
  rw [principal_apply, ← block_one]
  rfl

lemma block_negl {K' : Scale} {a b : ℋ (Matrix BIndex BIndex ℂ)}
    (hab : K'.Negl (a - b)) : K'.Negl (block a - block b) := by
  simp only [← map_sub]
  intro n
  exact .of_dom ((hab n).dom.clm block)

end

omit [Ladder] in
lemma has_congr {a : A} {f g : ℋ Symb} (ha : a.Has f)
    (he : ∀ w : ℋ Z4, short w → Ev (g w = f w)) : a.Has g := by
  obtain ⟨_, hm⟩ := ha.modt
  exact ha.switch (hm.congr he).modt (.symm (Like.of_eq he))

section Generator
variable {G : ℋ Glass} (g : Fits G)

def H : (R).Q ℝ := Q.make R G.ham

include g in
lemma has_H : (H h (G := G)).Has G.ham :=
  Q.has_make (keep h g (m := q) fun _ hq _ hg => hq ▸ hg.sym_ham).modt

def generator : WeylAlgebra.Path R where
  cost := q
  sym := gen G
  line := {
    ok t ht := by
      have hh : qScope.Small t := ht.mono (show 0 ≤ 0.82*q by price)
      exact (keep h g fun p hq _ hg => by
          simpa only [one_mul, hq] using qScope.regular_gen.sym hg hh).clm block
    plot := g fun p _ _ hg => by
      have hh : qScope.ArcSmall (fun t => t) :=
        ⟨K.plot_id _, fun t ht => ht.mono (show 0 ≤ 0.82*q by price)⟩
      exact (qScope.regular_gen.plot hg.arc hh).map block
  }

lemma root_eq :
    (generator h g).coeff 0 = Q.clm principal (H h (G := G)) := by
  refine (generator h g).has_zero.eq ((Q.clm principal).has (has_H h g)) ?_
  refine g fun p _ _ hg => ?_
  change K.Negl (block (qScope.gen G 0 p.z) - principal (G.ham p.z))
  simp only [← block_root]
  exact block_negl (hg.lead_gen.zero p.z p.box_self)

lemma sub_rep :
    ((generator h g).coeff 1).Has (fun w => entryYY (G.turnLeft w)) := by
  have ha := keep h g (m := z) fun _ _ hz hg => hz ▸ hg.sym_turnLeft
  refine ((generator h g).has_coeff 1).switch ((ha.clm entryYY).modt) ?_
  refine g fun p _ _ hg => ?_
  simp only [Scale.pcoeff_apply]
  change K.Negl (K.pcoeff .arc (fun a => block (qScope.gen G a p.z)) 1 -
    block (cx (G.turnLeft p.z)))
  simp only [Scale.pcoeff_map]
  exact block_negl (hg.lead_gen.one p.z p.box_self)

lemma spin_rep : ((generator h g).corrected 0).Has (spinor G) := by
  change ((generator h g).coeff 1 + P ((generator h g).coeff 0)).Has _
  rw [root_eq]
  simp only [P, Q.D_clm _ principal]
  refine has_congr h ((sub_rep h g).add (by est [has_H h g])) ?_
  refine g fun p _ _ hg => ?_
  evt [hg.reg] with hreg
  simp only [Room.J_fn, Q.clm, Q.D]
  erw [← map_sum principal]
  change _ = _ + (Complex.I / 2) • principal (G.div p.z)
  simp only [principal_apply, Glass.turnLeft, map_sub, map_smul, entry_one, spinor,
    ← hreg.turn_yy]
  change entryYY (G.turn p.z) = _
  rw [smul_smul, show ∀ d : ℝ, Complex.I / 2 * (-Complex.I * d) = (d : ℂ) / 2 by
    intro d; linear_combination -(d : ℂ) / 2 * Complex.I_sq]
  module

end Generator

/-! ## The scalar root realizes Hamiltonian transport -/

section
omit [Ladder]

local notation "core" => Q.clm principal
local notation "br" => WeylAlgebra.weyl
local notation "Dt" => Q.D (Sum.inl 0)

lemma central (a : Q R ℝ) : Center (core a) := by
  intro b
  leafwise
  change principal _ * _ = (_ : Block) * principal _
  simp [principal_apply]

lemma hamilton {a : Q R ℝ} {b : A} {f : ℋ (Z4 → ℝ)} {s : ℋ Symb}
    (ha : a.Has f) (hb : b.Has s) :
    (Dt b - br (core a) b).Has (along f s) := by
  rw [← (central h a).first_eq]
  simp only [comm₁, left₁, left, Q.D_clm _ principal]
  refine Room.has_congr (by est) ?_
  funext _ w
  simp only [Q.D, Room.J_fn, Q.clm, Q.point, along, Finset.sum_sub_distrib]
  have cancellation (t : ℝ) : Complex.I * (-Complex.I * t) = (t : ℂ) := by
    linear_combination -(t : ℂ) * Complex.I_sq
  have lhs (t : ℝ) (b : Block) : Complex.I • Join.m (principal t) b = t • b := by
    change _ • (principal t * b) = _
    rw [principal_apply, smul_mul_assoc, one_mul, smul_smul, cancellation, Complex.coe_smul]
  have rhs (t : ℝ) (b : Block) : Complex.I • Join.m b (principal t) = t • b := by
    change _ • (b * principal t) = _
    rw [principal_apply, mul_smul_comm, mul_one, smul_smul, cancellation, Complex.coe_smul]
  simp only [← add_smul, add_halves]
  simp only [Finset.smul_sum, x, ξ]
  rw [← neg_sub', sub_neg_eq_add]
  congr 2
  · exact Finset.sum_congr rfl (fun _ _ => lhs ..)
  · exact Finset.sum_congr rfl (fun _ _ => rhs ..)

lemma first_rep {a b : A} {s t : ℋ Symb} (ha : a.Has s) (hb : b.Has t) :
    (br a b).Has (firstW s t) := by
  unfold WeylAlgebra.weyl WeylAlgebra.poisson left right
  refine Room.has_congr (by est) ?_
  funext _ w
  simp only [Q.D, Room.J_fn, Q.point, firstW, ← Finset.sum_sub_distrib]
  change -((Complex.I/2) • poisson s t w) - -((Complex.I/2) • poisson t s w) =
    (-Complex.I/2) • (poisson s t w - poisson t s w)
  module

lemma comm_rep {a b : A} {s t : ℋ Symb} (ha : a.Has s) (hb : b.Has t) :
    (WeylAlgebra.comm a b).Has (fun w => comm (s w) (t w)) :=
  ((Q.point).has ha hb).sub ((Q.point).has hb ha)

lemma weyl_rep (p : WeylAlgebra.Path R) : (p.corrected 0).Has (weyl p.sym) := by
  change (p.coeff 1 + P (p.coeff 0)).Has _
  unfold P
  refine Room.has_congr (by est [p.has_zero]) ?_
  rfl

/-- Finite difference path. -/
def variation (p m : WeylAlgebra.Path R) : WeylAlgebra.Path R where
  cost := 40 + max p.cost m.cost
  sym t w := jump • (p.sym t w - m.sym t w)
  line :=
    (OK.const (show K.Bd 40 jump by unfold jump; dominance)).line.smul (p.line.subMax m.line)

lemma variation_coeff (p m : WeylAlgebra.Path R) (n : ℤ) :
    (variation h p m).coeff n = boost 40 (p.coeff n - m.coeff n) := by
  leafwise
  simp only [boost, push, variation, jump, Pi.smul_apply, Scale.pcoeff_apply, Scale.pcoeff_smul,
    Scale.pcoeff_sub]

lemma variation_corrected (p m : WeylAlgebra.Path R) (n : ℤ) :
    (variation h p m).corrected n = boost 40 (p.corrected n - m.corrected n) := by
  simp only [WeylAlgebra.Path.corrected, variation_coeff]
  have hb (a : A) : P (boost 40 a) = boost 40 (P a) := by
    unfold P
    simp only [Arr.boost, ← arr_sum]
  rw [hb, P_sub, ← Arr.add]
  congr 1
  abel

end

/-! ## Drift estimates -/

variable {G G' : ℋ Glass}

include h in
theorem estimate (g : Fits G) (g' : Fits G') {S : ℋ (ℝ → Symb)} (c : Current G G' S)
    {w : ℋ Z4} (hw : short w) :
    WeylEstimate G G' (S 0) (weyl S) w := by
  let s : WeylAlgebra.Path R :=
    ⟨S, 100, (fun t ht _ hv => c.sym hv t ht), (fun _ hv => c.plot hv)⟩
  let a := generator h g
  let u := variation h (generator h g') a
  have hz : Center (a.coeff 0) := (root_eq h g).symm ▸ central h _
  obtain ⟨e, d, he, hd, evol⟩ := (room h).transport (m := -2) a s u hz
    (fun t ht _ hv => c.evolve hv t ht)
  rw [root_eq] at evol

  -- Read coefficients of q=s, p=a and u on actual representatives.
  have hx : (s.coeff 0).Has (S 0) := s.has_zero
  have hy : (s.corrected 0).Has (weyl S) := weyl_rep h s
  have hf := has_H h g
  have ha := spin_rep h g
  have hu : (u.coeff 0).Has (Packet.root _ (jump • (G'.ham - G.ham))) := by
    rw [variation_coeff, root_eq, root_eq, ← Arr.sub, ← Arr.boost]
    exact (Q.clm principal).has ((boost 40).has ((has_H h g').sub hf))
  have hv : (u.corrected 0).Has (jump • (spinor G' - spinor G)) := by
    rw [variation_corrected]
    exact (boost 40).has ((spin_rep h g').sub ha)
  have readErr {v r : A} {f : ℋ Symb} (hf : v.Has f) (b : r.Bd (-2)) (hr : v = r) :
      K.Bd (-1.9) (f w) := by
    subst r
    exact ((hf.ok b).cost w hw).mono (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have bound : (s.corrected 0).Bd 110 :=
      ((room h).bound_corrected s 0).mono (show (100 : ℝ) ≤ 110 by norm_num)
    exact hy.ok bound w hw
  · have hr := readErr ((hamilton h hf hx).sub ((comm_rep h ha hx).add hu)) he
      (by rw [evol.principal]; abel)
    exact hr
  · let b := a.corrected 1
    have hb : b.Bd 0.1 := ((room h).bound_corrected a 1).mono (show q ≤ 0.1 by price)
    have hr := readErr
      ((hamilton h hf hy).sub ((((comm_rep h ha hy).add (comm_rep h b.has_get hx)).add
        (first_rep h ha hx)).add hv)) hd (by rw [evol.sub]; abel)
    exact ⟨b.get w, (b.has_get.ok hb).cost w hw, hr⟩

theorem step : WeylStep := by
  intro G G' S c w hw
  refine estimate (fun _ _ => c.wide) ?_ ?_ c hw <;> intro P hp v hv <;>
    obtain ⟨p, he, hq, hz, hg, hg'⟩ := c.patch hv <;> apply (congrArg P he).mp
  · exact hp p hq hz hg
  · exact hp p hq hz hg'

end Weyl

/-- Extract the first two coefficient equations of the current. -/
public theorem weylStep : Usually WeylStep := ladder.mono fun _ => Weyl.step

end Ep.Gap

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
