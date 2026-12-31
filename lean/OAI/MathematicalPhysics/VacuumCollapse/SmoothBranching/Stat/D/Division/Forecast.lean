module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.BillBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs

/-!
# Short observations through symbol operations

For V.D6: forecast a short observation of an operation from
short observations of its inputs. Our forecasts are arbitrary
finite sums of tones with bounded total amplitude. In the linear
case the symbols simply act on the amplitudes.

The application is to the quadratic primitive; one stage will involve
non-smooth angular behavior, treated below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J : Hy Type} {A B C : Hy ℝ}

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [Freq]

/-! ## Error estimates and ℓ¹ estimates -/

/-- Agreement up to an error, soft budget. -/
def Match (x y : Hy E) (A : Hy ℝ) : Prop := ‖x-y‖ ≲ₛ A

namespace Match
variable {x y z : Hy E}

theorem bound (h : Match x y A) : ‖x-y‖ ≲ₛ A := h

theorem mono (h : Match x y A) (le : A ≲ₛ B) : Match x y B :=
  h.bound.trans le

theorem refl : Match x x A := by simp only [Match, sub_self]; exact Pay.zero

theorem of_eq (e : Ev (x = y)) : Match x y A :=
  by unfold Match; fgrow [e.mono (fun e => show ‖x-y‖ = 0 by rw [e, sub_self, norm_zero])]

theorem symm (h : Match x y A) : Match y x A := by
  simpa only [Match,norm_sub_rev] using h

theorem trans (h : Match x y A) (d : Match y z A) : Match x z A := by
  simpa only [Match,sub_add_sub_cancel] using Pay.add h.bound d.bound

theorem zero : Match x 0 A ↔ ‖x‖ ≲ₛ A := by simp [Match]

theorem cost (h : Match x y A) (d : ‖y‖ ≲ₛ A) : ‖x‖ ≲ₛ A :=
  zero.mp (h.trans (zero.mpr d))

theorem add {x' y' : Hy E} (h : Match x y A) (d : Match x' y' A) :
    Match (x+x') (y+y') A := by
  unfold Match; conv => lhs; intro; rw [add_sub_add_comm]
  exact Pay.add h.bound d.bound

variable [NormedSpace ℂ E] [NormedSpace ℂ F]

theorem smul {c : Hy ℂ} (h : Match x y A) (hc : ‖c‖ ≲ₛ B) : Match (c • x) (c • y) (B*A) := by
  simp only [Match, ← smul_sub,norm_smul]
  exact hc.mul h.bound

theorem call (h : Match x y A) {L : Hy (E →L[ℂ] F)} (hl : ‖L‖ ≲ₛ B) :
    Match (L x) (L y) (B*A) := by
  simp only [Match, ← map_sub]
  exact Pay.app (L := L.restrictScalars ℝ) hl h.bound

end Match

/-- A finite sum has total size bounded. -/
def Funds (s : Family (Finset I)) (x : Family (I → E)) (A : Hy ℝ) : Prop :=
  ∑ i ∈ s, ‖x i‖ ≲ₛ A

namespace Funds

variable {s : Family (Finset I)} {x : Family (I → E)}

theorem bound (h : Funds s x A) : ∑ i ∈ s, ‖x i‖ ≲ₛ A := h

theorem mono (h : Funds s x A) (le : A ≲ₛ B) : Funds s x B :=
  h.bound.trans le

theorem sum (h : Funds s x A) : ‖∑ i ∈ s, x i‖ ≲ₛ A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le _ _))) h.bound

theorem grant [Testable I] (h : Funds s x A) {y : Family (I → F)}
    (g : ∀ i : Family I, Ev (i ∈ s) → ‖y i‖ ≲ₛ ‖x i‖ * B) : Funds s y (A*B) := by
  refine (GRel.hsum (f := fun i => ‖y i‖) (w := fun i => ‖x i‖ * B) g).trans ?_
  simp only [abs_mul,abs_norm,← Finset.sum_mul]
  exact h.bound.mul (.abs .rfl)

theorem match_sum [Testable I] (h : Funds s x A) {y z : Family (I → F)}
    (g : ∀ i : Family I, Ev (i ∈ s) → Match (y i) (z i) (‖x i‖ * B)) :
    Match (∑ i ∈ s, y i) (∑ i ∈ s, z i) (A*B) := by
  simp only [Match, ← Finset.sum_sub_distrib]
  exact (h.grant (y := fun i => y i - z i) g).sum

theorem prod (h : Funds s x A) {t : Family (Finset J)} {y : Family (J → F)}
    (g : Funds t y B) : Funds (s ×ˢ t) (fun i => ‖x i.1‖ * ‖y i.2‖) (A*B) := by
  simp only [Funds, Real.norm_eq_abs, abs_mul, abs_norm, Finset.sum_product,
    ← Finset.mul_sum, ← Finset.sum_mul]
  exact h.bound.mul g.bound

theorem hsum [Testable J] {t : Family (Finset J)} {x : Family (J → I → E)}
    (ht : ↑t.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ t) → Funds s (x j) A) :
    Funds s (∑ j ∈ t, x j) A := by
  simp only [Funds, Finset.sum_apply]
  refine .trans (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (.of_forall ?_)) (Budget.Bound.trans
      (GRel.hsum (f := fun j => ∑ i ∈ s, ‖x j i‖) (w := fun _ => A)
        (fun j hj => (h j hj).bound)) ?_)
  swap
  · simp only [Finset.sum_const, nsmul_eq_mul]
    fgrow [ht]
  · intro
    exact (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans_eq Finset.sum_comm

end Funds

end

/-! ## Tone tapes and models -/

variable {n : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

structure Tape (n : ℕ) (I : Type) where
  s : Finset I
  k : I → V n

namespace Tape

variable {X Y : Type} (t : Tape n X)

def join (u : Tape n Y) : Tape n (X × Y) :=
  ⟨t.s ×ˢ u.s, fun i => t.k i.1 + u.k i.2⟩

def phase (a : X → E) (d : V n) (i : X) : E :=
  cis (t.k i ⬝ᵥ d) • a i

def play (d : V n) : (X → E) →ₗ[ℂ] E :=
  ∑ i ∈ t.s, cis (t.k i ⬝ᵥ d) • LinearMap.proj i

theorem play_apply (a : X → E) (d : V n) :
    t.play d a = ∑ i ∈ t.s, t.phase a d i := by
  rw [play, LinearMap.sum_apply]; rfl

attribute [irreducible] play

@[simp] theorem norm_phase (a : X → E) (d : V n) (i : X) :
    ‖t.phase a d i‖ = ‖a i‖ := by simp [phase,norm_smul]

theorem play_phase (a : X → E) (d e : V n) :
    t.play d (t.phase a e) = t.play (e+d) a := by
  simp [play_apply,phase,dotProduct_add,cis_add,smul_smul,mul_comm]

theorem play_join (u : Tape n Y) (a : X → E) (b : Y → F) (d : V n)
    (L : E →L[ℂ] F →L[ℂ] G) :
    (t.join u).play d (fun i => L (a i.1) (b i.2)) = L (t.play d a) (u.play d b) := by
  simp only [play_apply,join,phase,add_dotProduct,cis_add,mul_smul, Finset.sum_product,
    map_sum, sum_apply,map_smul,smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]; simp only [smul_smul,mul_comm]

def reverse : Tape n X := ⟨t.s, fun i => -t.k i⟩

@[simp] theorem reverse_reverse : t.reverse.reverse = t := by simp [reverse]

end Tape

variable [Freq]
local notation "N" => Freq.N
variable {t : Family (Tape n I)} {a : Family (I → E)}

theorem Funds.phase (h : Funds t.s a A) (d : Hy (V n)) :
    Funds t.s (t.phase a d) A := by
  simpa [Funds]

theorem Funds.play (h : Funds t.s a A) (d : Hy (V n)) :
    ‖t.play d a‖ ≲ₛ A := by
  simp only [Tape.play_apply]
  exact (h.phase d).sum

/-- Short range of observations in chart coordinates. -/
def closeBy (d : Hy (V n)) : Prop :=
  ‖d‖ ≲ₛ N ^ (-0.9995 : ℝ)

/-- Tape membership: a frequency bound for the atoms.
We only need a very crude upper bound. -/
def Runs (t : Family (Tape n I)) : Prop :=
  ∀ i : Family I, Ev (i ∈ t.s) → ‖t.k i‖ ≲ₛ N ^ (1.0001 : ℝ)

theorem closeBy.add {d e : Hy (V n)} (h : closeBy d) (g : closeBy e) :
    closeBy (d+e) := Pay.add h g

theorem Runs.join {u : Family (Tape n J)} (h : Runs t) (g : Runs u) :
    Runs (t.join u) :=
  fun i hi => Pay.add (h i.1 (hi.mono fun a => (Finset.mem_product.mp a).1))
    (g i.2 (hi.mono fun a => (Finset.mem_product.mp a).2))

theorem Runs.reverse (h : Runs t) : Runs t.reverse := by
  simp only [Runs,Tape.reverse,norm_neg]; exact h

/-- A tape models the actual field, with relative error `R`.
No spectral condition on the field is implicit here. -/
structure Tracks (t : Family (Tape n I)) (f : Hy (V n → E))
    (a : Family (I → E)) (A R : Hy ℝ) : Prop where
  funds : Funds t.s a A
  hit (d : Hy (V n)) (hd : closeBy d) : Match (f d) (t.play d a) (A*R)

variable {R S : Hy ℝ}

namespace Tracks

variable {f g : Hy (V n → E)} {a' : Family (I → E)}

theorem mono (h : Tracks t f a A R) (le : A ≲ₛ B) (le' : R ≲ₛ S) :
    Tracks t f a B S :=
  ⟨h.funds.mono le, fun d hd => (h.hit d hd).mono (le.mul le')⟩

theorem congr (h : Tracks t f a A R) (e : Ev (f = g)) (e' : Ev (a = a')) :
    Tracks t g a' A R := by
  constructor

  · refine Budget.Bound.trans ?_ h.funds.bound
    fgrow [e'.mono (fun i => show ∑ j ∈ t.s, ‖a j‖ = ∑ j ∈ t.s, ‖a' j‖ by rw [i])]
  · intro d hd
    exact (.trans (.of_eq (e.mono (congrFun · d |>.symm))) ((h.hit d hd).trans
      (.of_eq (e'.mono (congrArg (t.play d))))))

theorem smul [Testable I] (h : Tracks t f a A R)
    {c : Hy ℂ} (hc : ‖c‖ ≲ₛ B) :
    Tracks t (c • f) (c • a) (A*B) R := by
  refine ⟨h.funds.grant (fun i _ => ?_), fun d hd => ?_⟩
  · simp only [Pi.smul_apply,norm_smul]; fgrow [hc]
  simp only [map_smul]
  exact ((h.hit d hd).smul hc).mono (by fgrow [])

theorem hsum [Testable J] {s : Family (Finset J)}
    {f : Family (J → V n → E)} {a : Family (J → I → E)}
    (hs : ↑s.card ≲ₛ 1) (h : ∀ j : Family J, Ev (j ∈ s) → Tracks t (f j) (a j) A R) :
    Tracks t (∑ j ∈ s, f j) (∑ j ∈ s, a j) A R := by
  refine ⟨.hsum hs (fun j hj => (h j hj).funds), fun d hd => ?_⟩
  simp only [Match,Finset.sum_apply,map_sum,← Finset.sum_sub_distrib]
  refine Budget.Bound.trans (GRel.norm_hsum_const (fun j hj => ((h j hj).hit d hd).bound)) ?_
  fgrow [hs]

theorem add (h : Tracks t f a A R) (k : Tracks t g a' A R) :
    Tracks t (f+g) (a+a') A R := by
  refine ⟨Budget.Bound.trans (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (.of_forall ?_)) (h.funds.bound.add k.funds.bound), fun d hd => ?_⟩
  · intro; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => norm_add_le _ _
  simp only [map_add]
  exact (h.hit d hd).add (k.hit d hd)

theorem local_cost (h : Tracks t f a A R) (hr : R ≲ₛ 1)
    (d : Hy (V n)) (hd : closeBy d) : ‖f d‖ ≲ₛ A :=
  ((h.hit d hd).mono (by fgrow [hr])).cost (h.funds.play d)

private theorem pay_call {L : Hy (E →L[ℂ] F)} (h : ‖L‖ ≲ₛ A)
    {x : Hy E} (g : ‖x‖ ≲ₛ B) : ‖L x‖ ≲ₛ A*B :=
  Pay.app (L := L.restrictScalars ℝ) h g

theorem product [Testable (fun [UIdx] => I × J)]
    {u : Family (Tape n J)} {g : Hy (V n → F)} {b : Family (J → F)}
    (h : Tracks t f a A R) (k : Tracks u g b B R) (hr : R ≲ₛ 1)
    {L : Hy (V n → E →L[ℂ] F →L[ℂ] G)}
    {M : Hy (E →L[ℂ] F →L[ℂ] G)}
    (hm : ‖M‖ ≲ₛ C) (he : ∀ d : Hy (V n), closeBy d → Match (L d) M (C*R)) :
    Tracks (t.join u) (fun d => L d (f d) (g d)) (fun i => M (a i.1) (b i.2)) (A*B*C) R := by
  refine ⟨(h.funds.prod k.funds).grant (fun i _ => ?_), fun d hd => ?_⟩
  · simp only [Real.norm_eq_abs, abs_mul,abs_norm]
    exact (pay_call (pay_call hm .rfl) .rfl).trans (by fgrow [])
  simp only [Tape.play_join]
  refine .trans (y := M (f d) (g d)) ?_ (.trans (y := M (t.play d a) (g d)) ?_ ?_)
  · simp only [Match, ← sub_apply]
    exact (pay_call (pay_call (he d hd).bound (h.local_cost hr d hd))
      (k.local_cost hr d hd)).trans (by fgrow [])
  · simp only [Match, ← sub_apply, ← map_sub]
    exact (pay_call (pay_call hm (h.hit d hd).bound) (k.local_cost hr d hd)).trans (by fgrow [])
  · exact ((k.hit d hd).call (pay_call hm (h.funds.play d))).mono (by fgrow [])

end Tracks

/-! ## Short transfer by cube atoms -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pay_vec {M : Hy (Matrix κ ι ℂ)} {x : Hy (ι → ℂ)}
    (hm : ‖M‖ ≲ₛ A) (hx : ‖x‖ ≲ₛ B) : ‖M *ᵥ x‖ ≲ₛ A*B :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (fun [_] => cmatVecL.le_opNorm₂ M x))) (by fgrow [hm,hx])

variable {p : Hy ℝ} {m : Hy (MSym n ι κ)}

/-- Symbol has cube atoms usable for short observations, with total
cost `loss * A`. The loss comes from limited frequency smoothness in
relation to the support radius. -/
structure Quick (m : Hy (MSym n ι κ)) (p A loss : Hy ℝ) : Prop where
  scale : Scale p
  lower : N ^ (0.9996 : ℝ) ≲ₛ p
  tame : Tame A
  good (x ξ : Hy (V n)) : GoodAt subpow p 1 A m x ξ
  radius : ∃ r : Hy ℝ, Ev (p ≤ r) ∧ r ≲ₛ N^10 ∧ (r/p)^n ≲ₛ loss ∧
    Ev (∀ x ξ, m (x,ξ) ≠ 0 → ‖ξ‖ ≤ r)

namespace Quick

variable {L : Hy ℝ}

local notation "D" => N ^ (12 : ℕ)
local notation "P" => N ^ (11.00045 : ℝ)

theorem spec (h : Quick m p A L) :
    ∃ r : Hy ℝ, Ev (∀ x ξ, m (x,ξ) ≠ 0 → ‖ξ‖ ≤ r) ∧ Tame r ∧ (r/p)^n ≲ₛ L ∧
      Ev (0 < p ∧ p ≤ r ∧ 4*r ≤ D ∧ 0 < P) ∧ D/p ≺ₛ P := by
  obtain ⟨r,i,j,l,s⟩ := h.radius
  refine ⟨r,s,by dgrow [h.scale.tame,h.scale.pos,i,j,Freq.tame,subpow_le_poly],l, ?_,
    by dgrow [freq_hints,h.lower]⟩
  simp only [ev_and]
  exact ⟨h.scale.pos,i,by dgrow [freq_hints,j], Freq.huge.pos.mono fun hp => Real.rpow_pos_of_pos hp _⟩

theorem loss (h : Quick m p A L) : 1 ≲ₛ L := by
  obtain ⟨r,i,j,l,_⟩ := h.radius
  simpa only [one_pow] using ((show 1 ≲ₛ r/p from by dgrow [h.scale.pos,i]).pow n).trans l

theorem compact (hm : CompactBand p 1 A m) (hp : Scale p)
    (hl : N ^ (0.9996 : ℝ) ≲ₛ p) (ha : Tame A) :
    Quick m p A 1 :=
  let ⟨r,hr,i,s⟩ := hm.ballSym.radius hp.pos
  ⟨hp,hl,ha,hm.good,_,i,hr.1.trans hp.upper, by simpa only [one_pow] using
    (show r/p ≲ₛ 1 from by dgrow [hr,hp.pos]).pow n, s⟩

theorem offset {k : Hy (Λ n)} (hk : Ev (k ∈ freqBall n P)) :
    closeBy ((D)⁻¹ • freq k) := by
  simp only [closeBy,norm_smul,Real.norm_eq_abs]
  dgrow [freq_hints, (hk.mono fun a => mem_freqBall.mp a)]

variable [SymbolAPI]

theorem fees (h : Quick m p A L) (x : Hy (V n)) :
    Funds (freqBall n P) (fun k => atom D m k x) (L*A) := by
  obtain ⟨r,s,_,l,g,_⟩ := h.spec
  have g' := g.mono (fun ⟨a,b,c,_⟩ => And.intro a (And.intro b c))
  have w := sum_atomWeight g' (freqBall n P)
  have w' : Funds (freqBall n P) (atomWeight p r D (n+1)) L := by
    have e : Ev ((∑ k ∈ freqBall n P, ‖atomWeight p r D (n+1) k‖) =
        ∑ k ∈ freqBall n P, atomWeight p r D (n+1) k) := by
      refine g'.mono fun ⟨a,b,c⟩ => Finset.sum_congr rfl fun k _ => ?_
      have r := a.trans_le b
      rw [Real.norm_eq_abs, abs_of_nonneg]
      unfold atomWeight; positivity
    unfold Funds
    dgrow [subpow.of_bound w,l,e]
  exact w'.grant (fun k _ =>
    ((atom_nice h.good s g' (.of_forall one_ne_zero) (n+1) k x).val).trans
      (by simp only [Real.norm_eq_abs]; fgrow []))

variable {v : Family (I → ι → ℂ)}

theorem predict [Testable I] (h : Quick m p A L) (run : Runs t) (hv : Funds t.s v B)
    (x : Hy (V n)) {y : Hy (V n → ι → ℂ)}
    (hr : Tame R)
    (hit : ∀ d : Hy (V n), closeBy d → Match (y d) (t.play d v) (B*R)) :
    Match (∑ k ∈ freqBall n P, atom D m k x *ᵥ y ((D)⁻¹ • freq k))
      (∑ i ∈ t.s, m (x,t.k i) *ᵥ v i) (L*A*(B*R)) := by
  refine Match.trans ((h.fees x).match_sum
    (z := fun k => atom D m k x *ᵥ t.play ((D)⁻¹ • freq k) v)
    (fun k hk => ?_)) ?_
  · simp only [Match,← Matrix.mulVec_sub]
    exact pay_vec .rfl (hit _ (offset hk)).bound
  unfold Match
  conv =>
    lhs; intro
    simp only [Tape.play_apply,Tape.phase,Matrix.mulVec_sum,Matrix.mulVec_smul,
      ← Matrix.smul_mulVec]
    rw [Finset.sum_comm]
  refine Match.bound (Match.mono (hv.match_sum (B := A*R) (fun i hi => ?_)) (by fgrow [h.loss]))
  obtain ⟨r,s,rt,_,g,j⟩ := h.spec
  have e := (atom_expand h.good s g h.scale.tame (.of_forall one_ne_zero) rt h.tame j
    (ξ := t.k i) (by dgrow [run i hi,freq_hints]) x).small (h.tame.mul hr)
  refine Match.symm ?_
  simp only [Match, ← Matrix.sum_mulVec, ← Matrix.sub_mulVec]
  have flip (a : V n) (k : Λ n) (c : ℝ) : cis (a ⬝ᵥ c • freq k) = osc k (c • a) := by
    rw [osc, dotProduct_smul, dotProduct_smul,dotProduct_comm]
  simp only [flip]

  exact (pay_vec e .rfl).trans (by fgrow [])

theorem compare [Testable I] [Testable J] {u : Family (Tape n J)} {w : Family (J → ι → ℂ)}
    (h : Quick m p A L) (rt : Runs t) (ru : Runs u) (hv : Funds t.s v B)
    (hw : Funds u.s w B) (hr : Tame R)
    (hit : ∀ d : Hy (V n), closeBy d → Match (t.play d v) (u.play d w) (B*R)) (x : Hy (V n)) :
    Match (∑ i ∈ t.s, m (x,t.k i) *ᵥ v i) (∑ j ∈ u.s, m (x,u.k j) *ᵥ w j)
      (L*A*(B*R)) :=
  (Match.trans (h.predict rt hv x hr (y := fun d => t.play d v) (fun _ _ => .refl)).symm
    (h.predict ru hw x hr (y := fun d => t.play d v) hit))

theorem observe [Testable I] (h : Quick m p A L)
    (per : Ev (∀ ξ, TPer (fun x => m (x,ξ))))
    (run : Runs t) (hv : Funds t.s v B) (hb : Tame B)
    (x : Hy (V n)) {f : Hy (V n → ι → ℂ)}
    (hf : Low (N^10) f) (hr : Tame R)
    (hit : ∀ d : Hy (V n), closeBy d → Match (f (x+d)) (t.play d v) (B*R)) :
    Match (act capFreq 0 m f x) (∑ i ∈ t.s, m (x,t.k i) *ᵥ v i) (L*A*(B*R)) := by
  refine Match.trans ?_ (h.predict run hv x hr (y := fun d => f (x+d)) hit)
  obtain ⟨r,s,rt,_,g,j⟩ := h.spec
  have e := act_left_expand h.good per s g h.scale .one rt h.tame j hf.reg (.inr
    (hf.safe_of (by simp only [capFreq]; dgrow [freq_hints])))
    (fun _ hk => by dgrow [hf.spect hk,freq_hints])
  exact ((e.norm_sub x).small (h.tame.mul (hb.mul hr))).trans (by fgrow [h.loss])

end Quick

theorem nice_match {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Hy (X → Y)}
    (hf : Nice subpow p A f) (hp : Ev (p ≠ 0)) (x y : Hy X) :
    Match (f x) (f y) (A*p*‖x-y‖) := by
  obtain ⟨c,hc,_,g⟩ := subpow.uniform (fun x => x ∈ Set.univ)
    (fun x => ‖fderiv ℝ f x‖) (fun _ => A*p) (fun x _ => ((hf x).fderiv hp).val)
  have e : Ev (‖f x - f y‖ ≤ c * |A*p| * ‖x-y‖) := by
    filter_upwards [g,hf.cd hp 1] with _ g h
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => h.differentiable (by simp) _) (fun x hx => (le_abs_self _).trans (g x hx))
      (Set.mem_univ _) (Set.mem_univ _)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) e).trans
    (by fgrow [subpow.bound_one.mpr hc])

structure Allowance (R : Hy ℝ) : Prop where
  tame : Tame R
  pays : N ^ (-0.9995 : ℝ) ≲ₛ R

variable {v : Family (I → ι → ℂ)}

namespace Tracks

theorem phase_hit {a : Family (I → E)} {f : Hy (V n → E)}
    (h : Tracks t f a A R) {d e : Hy (V n)} (hd : closeBy d) (he : closeBy e) :
    Match (f (d+e)) (t.play e (t.phase a d)) (A*R) := by
  simp only [Tape.play_phase]
  exact h.hit _ (hd.add he)

variable [Testable I]

theorem guide {g : Hy (V n → κ → ℂ)}
    (hv : Funds t.s v B) (hr : Allowance R)
    (x : Hy (V n)) (hm : ∀ ξ : Hy (V n), Nice subpow 1 A (fun y => m (y,ξ)))
    (hit : ∀ d : Hy (V n), closeBy d → Match (g d)
      (∑ i ∈ t.s, m (x+d,t.k i) *ᵥ t.phase v d i) (1*A*(B*R))) :
    Tracks t g (fun i => m (x,t.k i) *ᵥ v i) (B*A) R := by
  refine ⟨hv.grant (fun i _ => (pay_vec ((hm (t.k i)) x).val .rfl).trans (by fgrow [])),
    fun d hd => Match.trans ((hit d hd).mono (by fgrow [])) ?_⟩
  simp only [Tape.play_apply,Tape.phase,← Matrix.mulVec_smul]
  refine ((hv.phase d).match_sum (B := A*R) (fun i _ => ?_)).mono (by fgrow [])
  simp only [Tape.phase,Match, ← Matrix.sub_mulVec]
  have e := nice_match (hm (t.k i)) (.of_forall one_ne_zero) (x+d) x
  simp only [add_sub_cancel_left, mul_one] at e
  unfold closeBy at hd
  exact (pay_vec e.bound .rfl).trans (by fgrow [hd,hr.pays])

theorem action [SymbolAPI] {f : Hy (V n → ι → ℂ)} {x : Hy (V n)}
    (h : Tracks t (fun d => f (x+d)) v B R) (hb : Tame B)
    (hf : Low (N^10) f) (run : Runs t) (hr : Allowance R)
    (hm : CompactBand p 1 A m) (hp : Scale p) (hl : N ^ (0.9996 : ℝ) ≲ₛ p) (ha : Tame A) :
    Tracks t (fun d => act capFreq 0 m f (x+d)) (fun i => m (x,t.k i) *ᵥ v i) (B*A) R :=
  guide h.funds hr x (fun ξ y => (hm.good y ξ).nice_x) fun d hd =>
    (Quick.compact hm hp hl ha).observe hm.per run (h.funds.phase d) hb (x+d) hf hr.tame
      (fun _ he => by simpa only [add_assoc] using phase_hit h hd he)

end Tracks

def Tape.spatial {X : Type} (t : Tape (n+1) X) : Tape n X :=
  ⟨t.s, fun i => sp (t.k i)⟩

omit [Freq] in
theorem Tape.play_spatial {X : Type} (t : Tape (n+1) X) (d : V n) (v : X → E) :
    t.spatial.play d v = t.play (tx 0 d) v := by
  simp only [Tape.play_apply,Tape.phase,Tape.spatial,dotProduct,Fin.sum_univ_succ,
    tx_zero, tx_succ, mul_zero, zero_add]
  rfl

variable {t' : Family (Tape (n+1) I)}

theorem Runs.spatial (h : Runs t') : Runs t'.spatial :=
  fun i hi => .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le _))) (h i hi)

theorem Tracks.slice_hit {f : Hy (V (n+1) → ι → ℂ)} {x : Hy (V (n+1))}
    (h : Tracks t' (fun d => f (x+d)) v B R)
    {d : Hy (V (n+1))} (hd : closeBy d) {e : Hy (V n)} (he : closeBy e) :
    Match (f (tx ((x+d) 0) (sp (x+d)+e))) (t'.spatial.play e (t'.phase v d)) (B*R) := by
  have key (z : V (n+1)) (e : V n) : tx (z 0) (sp z + e) = z + tx 0 e := by
    simpa only [add_zero,tx_sp] using tx_add (z 0) 0 (sp z) e
  simp only [Tape.play_spatial,key,add_assoc]
  apply h.phase_hit hd
  simpa only [closeBy,norm_tx,norm_zero,max_eq_right (norm_nonneg _)]

theorem Tracks.spatial [Testable I] [PacketAPI] [SymbolAPI] {f : Hy (V (n+1) → ι → ℂ)}
    {x : Hy (V (n+1))} {m : Hy (ℝ → MSym n ι κ)}
    (h : Tracks t' (fun d => f (x+d)) v B R) (hb : Tame B)
    (hf : Low (N^10) f) (run : Runs t') (hr : Allowance R)
    (hm : ∀ s : Hy ℝ, TCompactBand p 1 A m s)
    (hp : Scale p) (hl : N ^ (0.9996 : ℝ) ≲ₛ p) (ha : Tame A) :
    Tracks t' (fun d =>
      act capFreq 0 (m ((x+d) 0)) (fun y => f (tx ((x+d) 0) y)) (sp (x+d)))
      (fun i => asJoint m (x,t'.k i) *ᵥ v i) (B*A) R :=

  guide h.funds hr x
    (fun _ _ => GoodAt.nice_x (p := p) (good_asJoint.mpr ((hm _).good _ _)))
    fun d hd =>
      (Quick.compact (hm _).slice hp hl ha).observe (hm _).slice.per run.spatial
        (h.funds.phase d) hb _ (hf.slice _) hr.tame (fun _ he => h.slice_hit hd he)

/-! ## Comparing two tapes -/

/-- Two tapes agree on short observations up to relative error. -/
structure Alike (t : Family (Tape n I)) (a : Family (I → E))
    (u : Family (Tape n J)) (b : Family (J → E)) (A R : Hy ℝ) : Prop where
  left : Funds t.s a A
  right : Funds u.s b A
  hit (d : Hy (V n)) (hd : closeBy d) : Match (t.play d a) (u.play d b) (A*R)

namespace Alike

variable [Testable I] [Testable J] {u : Family (Tape n J)}

theorem map {b : Family (J → E)} (h : Alike t a u b A R)
    {M : Hy (E →L[ℂ] F)} (hm : ‖M‖ ≲ₛ B) :
    Alike t (fun i => M (a i)) u (fun i => M (b i)) (A*B) R := by
  refine ⟨h.left.grant (fun _ _ => (Tracks.pay_call hm .rfl).trans (by fgrow [])),
    h.right.grant (fun _ _ => (Tracks.pay_call hm .rfl).trans (by fgrow [])),
    fun d hd => ?_⟩
  have e := (h.hit d hd).call hm
  simp only [Tape.play_apply,Tape.phase,map_sum,map_smul] at e ⊢
  exact e.mono (by fgrow [])

variable [SymbolAPI] {L : Hy ℝ}
variable (W : F →L[ℂ] E →L[ℂ] (ι → ℂ))
variable {b : Family (J → E)}

theorem compare (h : Alike t a u b A R) (z : Hy F)
    (rt : Runs t) (ru : Runs u) (hr : Tame R) (x : Hy (V n))
    (hm : Quick m p B L) :
    Match (∑ i ∈ t.s, m (x,t.k i) *ᵥ W z (a i)) (∑ i ∈ u.s, m (x,u.k i) *ᵥ W z (b i))
      (‖z‖ * (A * B * (L * R))) :=
  let g := h.map (M := W z) (Pay.map (W.restrictScalars ℝ) .rfl)
  (hm.compare rt ru g.left g.right hr g.hit x).mono (by fgrow [])

/-- If one pair of tapes agrees with another pair on short observations,
then we can switch pairs in the forecast using a bilinear symbol, provided
it suffices for short observations in each slot. -/
theorem switch {I' J' : Hy Type} [Testable I'] [Testable J']
    {t' : Family (Tape n I')} {u' : Family (Tape n J')}
    {a' : Family (I' → F)} {b' : Family (J' → F)}
    (h' : Alike t' a' u' b' C R) (h : Alike t a u b A R)
    (rt' : Runs t') (ru' : Runs u') (rt : Runs t) (ru : Runs u)
    (hr : Tame R)
    {m : Hy (V n → V n → Matrix κ ι ℂ)}
    (h₁ : ∀ ξ : Hy (V n), Quick (fun z => m ξ z.2) p B L)
    (h₂ : ∀ η : Hy (V n), Quick (fun z => m z.2 η) p B L) :
    Match (∑ i ∈ t'.s, ∑ j ∈ t.s, m (t'.k i) (t.k j) *ᵥ W (a' i) (a j))
      (∑ i ∈ u'.s, ∑ j ∈ u.s, m (u'.k i) (u.k j) *ᵥ W (b' i) (b j))
      (C*A*B*(L*R)) := by
  refine .trans (y := ∑ i ∈ t'.s, ∑ j ∈ u.s, m (t'.k i) (u.k j) *ᵥ W (a' i) (b j)) ?_ ?_
  · refine (h'.left.match_sum (B := A*B*(L*R)) fun i _ => ?_).mono (by fgrow [])
    exact compare (m := fun z => m (t'.k i) z.2) W h (a' i) rt ru hr 0 (h₁ (t'.k i))
  · conv => arg 1; intro; rw [Finset.sum_comm]
    conv => arg 2; intro; rw [Finset.sum_comm]
    refine (h.right.match_sum (B := C*B*(L*R)) fun j _ => ?_).mono (by fgrow [])
    exact compare (m := fun z => m z.2 (u.k j)) W.flip h' (b j) rt' ru' hr 0 (h₂ (u.k j))

end Alike

/-! ## A tape from the spatial spectrum -/

namespace Splice

section
omit [Freq]

abbrev Socket (ι : Type) := Λ 3 × ι

def tape (ι : Type) [Fintype ι] (r : ℝ) : Tape 3 (Socket ι) :=
  ⟨freqBall 3 r ×ˢ Finset.univ, fun i => freq i.1⟩

def sound (u : FSeq 3 ι) (x : V 3) (i : Socket ι) : ι → ℂ :=
  (osc i.1 x * u i) • unit i.2

theorem mem {r : ℝ} {i : Socket ι} : i ∈ (tape ι r).s ↔ ‖freq i.1‖ ≤ r := by
  simp [tape]

omit [Fintype ι] in
theorem unit_wave (i : Socket ι) (x : V 3) :
    vsynth (unit i) x = osc i.1 x • unit i.2 := by
  obtain ⟨k,i⟩ := i
  funext j
  rw [vsynth_apply,pr_unit,map_smul,Pi.smul_apply,synth_unit]
  simp [mul_comm]

theorem play (u : FSeq 3 ι) (r : ℝ) (x d : V 3) :
    (tape ι r).play d (sound u x) = vsynth (projOp ↑(tape ι r).s u) (x+d) := by
  rw [← sum_unit,map_sum,Finset.sum_apply,Tape.play_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,unit_wave]
  simp only [Tape.phase,sound,tape,osc,dotProduct_add,cis_add,smul_smul]
  congr 1; ac_rfl

theorem norm_unit (i : ι) : ‖unit i‖ = 1 := by
  classical
  simp [unit,Pi.norm_single]

@[simp] theorem norm_sound (u : FSeq 3 ι) (x : V 3) (i : Socket ι) :
    ‖sound u x i‖ = ‖u i‖ := by simp [sound,norm_smul,norm_unit]

end

def cap : Hy ℝ := N ^ (1.00000002 : ℝ)
def fare : Hy ℝ := N ^ (0.00000004 : ℝ)
def small : Hy ℝ := N ^ (-1.5 : ℝ)

theorem cap_pos : Ev (0 ≤ cap) := by dgrow [freq_hints] unfolding [cap]

theorem cheap {i : Hy (Socket ι)} (hi : Ev (i ∈ (tape ι cap).s)) :
    ‖freq i.1‖ ≲ₛ cap :=
  .of_le (.of_forall (norm_nonneg _)) (hi.mono mem.mp)

theorem run : Runs (tape ι cap) :=
  fun _ hi => (cheap hi).trans (by dgrow [freq_hints] unfolding [cap])

theorem funds {u : Hy (FSeq 3 ι)} (hu : OBall subpow 1 u small) (x : Hy (V 3)) :
    Funds (tape ι cap).s (sound u x) fare := by
  simp only [Funds,norm_sound]
  exact (Angular.port_l1 hu cap_pos (by dgrow [freq_hints] unfolding [cap])
    (fun _ => cheap)).trans (by dgrow [freq_hints] unfolding [bern,small,cap,fare])

theorem alike [PacketAPI] {t : Family (Tape 4 I)} {x : Hy (V 4)} {f : Hy (V 4 → ι → ℂ)}
    (h : Tracks t (fun d => f (x+d)) v 1 R) (hr : Tame R)
    (hf : Low p f) (hp : p ≺ₛ cap) {d : Hy (V 4)} (hd : closeBy d)
    (hs : OBall subpow 1 (vanalyze (fun z => f (tx ((x+d) 0) z))) small) :
    Alike (tape ι cap) (sound (vanalyze (fun z => f (tx ((x+d) 0) z))) (sp (x+d)))
      t.spatial (t.phase v d) fare R := by
  have le : 1 ≲ₛ fare := by dgrow [freq_hints] unfolding [fare]
  refine ⟨funds hs _, (h.funds.phase d).mono le, fun e he => ?_⟩
  simp only [play]
  refine Match.mono (.trans ?_ (h.slice_hit hd he)) (by fgrow [le])
  have g := hf.slice ((x+d) 0)

  have fuzz := g.reg.fuzz_proj (S := ↑(tape ι cap).s) fun k hk i => by
    simp only [Finset.mem_coe,mem]
    dgrow [g.spect hk,hp,freq_hints] unfolding [cap]
  simp only [realize_apply] at fuzz
  simp only [one_mul]
  exact (fuzz.norm_sub _).small hr

end Splice

/-! ## Testing an emitted column

An emitted normal form sends a pair of frequencies to an output near
their sum frequency. We shall also want to evaluate such a column at a
point. The symbol in the column is sampled at the *shifted* frequency.
Here we can simply replace by the sum frequency. We need only weak
frequency continuity: a price for changes by soft-bounded shifts.
-/

namespace Column

theorem vector {y z : Hy (κ → ℂ)} (h : ∀ i, Match (y i) (z i) A) :
    Match y z A := by
  have le (w : κ → ℂ) : ‖w‖ ≤ ∑ i, ‖w i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr fun i =>
      Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le _)))
    (sum_bound (fun i _ => h i))

open MeasureTheory in
theorem coeff {f : Hy (V n → κ → ℂ)} (hf : TReg f)
    (hx : ∀ x : Hy (V n), ‖f x‖ ≲ₛ A) (k : Hy (Λ n)) (i : κ) :
    ‖vanalyze f (k,i)‖ ≲ₛ A := by
  obtain ⟨c,hc,_,e⟩ := subpow.uniform (fun _ => True) (fun x => ‖f x‖) (fun _ => A) (fun x _ => hx x)
  have g : Ev (‖vanalyze f (k,i)‖ ≤ c*|A|) := by
    filter_upwards [hf.cont,e] with _ h e
    rw [vanalyze_apply]

    have H := integrable_tvol ((continuous_pi_iff.mp h) i)
    refine (norm_analyze_le H _).trans ((integral_mono H.norm (integrable_const (c*|A|)) ?_).trans ?_)
    · exact fun x => (norm_le_pi_norm _ _).trans ((le_abs_self _).trans (e x trivial))
    simp
  fgrow [subpow.bound_one.mpr hc,g]

omit [Freq] [Fintype κ] in
theorem formula {r : ℝ} {u : FSeq 3 κ} {k : Λ 3}
    {f : Λ 3 → V 3 → κ → ℂ} (h : ∀ l i,
      u (l+k,i) = if ‖freq l‖ ≤ r then vanalyze (f l) (l,i) else 0)
    (x : V 3) (i : κ) :
    vsynth u x i = osc k x * ∑ l ∈ freqBall 3 r, osc l x * vanalyze (f l) (l,i) := by
  classical
  rw [vsynth_apply, synth_sum ((freqBall 3 r).image (· + k)) ?_, Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [pr_apply,h,ite_eq_left (mem_freqBall.mp hl),osc_add]
    ac_rfl
  · intro a _ b _; exact add_right_cancel
  · intro l hl
    rw [pr_apply, ← sub_add_cancel l k, h, ite_eq_right]
    exact fun a => hl (Finset.mem_image.mpr ⟨_, mem_freqBall.mpr a,sub_add_cancel ..⟩)

omit [Freq] [Fintype κ] in
theorem reconstruction_eq (r : ℝ) (g : V 3 → κ → ℂ) (x : V 3) (i : κ) :
    ∑ l ∈ freqBall 3 r, osc l x * vanalyze g (l,i) =
      realize (projOp (portBox r)) g x i := by
  rw [realize_apply,vsynth_box_eq (R := r)]
  · exact Finset.sum_congr rfl fun l hl => by rw [projOp_mem _ (show (l,i) ∈ portBox r from mem_freqBall.mp hl)]
  · exact fun _ h => projOp_notMem _ h

variable [PacketAPI]

theorem reconstruct {r : Hy ℝ} {g : Hy (V 3 → κ → ℂ)}
    (hr : High r) (hg : Low 1 g) (ha : Tame A) (x : Hy (V 3)) (i : κ) :
    Match (∑ l ∈ freqBall 3 r, osc l x * vanalyze g (l,i)) (g x i) A := by
  have e := hg.reg.fuzz_proj (S := portBox r)
    (fun k hk _ => show Ev (‖freq k‖ ≤ r) from by fgrow [hg.spect hk,hr.pos,hr.large])
  simp only [Match,reconstruction_eq]
  conv_lhs => intro; rw [← Pi.sub_apply]
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _)))
    ((e.norm_sub x).small ha)

omit [PacketAPI] in
theorem weight (s : Hy (Finset (Λ 3))) : Funds s (sob (-4)).val 1 := by
  simp only [Funds,Real.norm_eq_abs, abs_of_pos ((sob _).pos _)]
  exact .trans (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => ((sob _).pos _).le))
    (.of_forall (sum_sob_le (by norm_num) _))) (.const _)

theorem sampled {r : Hy ℝ} {g : Hy (V 3 → κ → ℂ)}
    {f : Hy (Λ 3 → V 3 → κ → ℂ)}
    (hr : High r) (hg : Low 1 g) (hf : ∀ l : Hy (Λ 3), Low 1 (f l)) (ha : Tame A)
    (he : ∀ l : Hy (Λ 3), ‖freq l‖ ≲ₛ 1 → ∀ x : Hy (V 3), Match (f l x) (g x) A)
    (x : Hy (V 3)) (i : κ) :
    Match (∑ l ∈ freqBall 3 r, osc l x * vanalyze (f l) (l,i)) (g x i) A := by
  refine .trans ?_ (reconstruct hr hg ha x i)
  refine Match.mono ((weight _).match_sum (B := A) fun l hl => ?_) (by fgrow [])
  simp only [Match,← mul_sub,← Pi.sub_apply, ← map_sub,norm_mul,norm_osc,one_mul,sob_apply]
  have low := (hf l).sub hg
  have h₀ := (hl.mono fun h => mem_freqBall.mp h)
  have h₁ : Ev (1 ≤ brk (freq l)) := .of_forall (one_le_brk _)
  have h₂ := show Ev _ from Ev.of_forall (brk_le (freq l))
  by_cases e : Tiny ‖vanalyze (f l-g) (l,i)‖
  · exact e.small (by fgrow [hr.tame,ha,h₀,h₁,h₂])
  have le := low.spect (spect_vector.mpr ⟨i, .inl e⟩)
  exact (coeff low.reg (fun x => he l le x) l i).trans (by fgrow [h₁,h₂,le])

/-- Forecast one column, given by the Fourier coefficients of a symbol
sampled at the shifted frequency. -/
theorem forecast {r : Hy ℝ} {g : Hy (V 3 → κ → ℂ)}
    {f : Hy (Λ 3 → V 3 → κ → ℂ)}
    {u : Hy (FSeq 3 κ)} {k : Hy (Λ 3)}
    (hr : High r) (hg : Low 1 g) (hf : ∀ l : Hy (Λ 3), Low 1 (f l)) (ha : Tame A)
    (he : ∀ l : Hy (Λ 3), ‖freq l‖ ≲ₛ 1 → ∀ x : Hy (V 3), Match (f l x) (g x) A)
    (h : Ev (∀ l i,
      u (l+k,i) = if ‖freq l‖ ≤ r then vanalyze (f l) (l,i) else 0))
    (x : Hy (V 3)) :
    Match (vsynth u x) (osc k x • g x) A := by
  refine vector fun i => Match.trans
    (.of_eq (h.mono (fun h => formula h x i))) ?_
  simpa only [Match,Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,norm_osc,one_mul] using
    sampled hr hg hf ha he x i

end Column

/-! ## Short observations through a vertex with angular structure -/

namespace Splice

variable {σ : Type} [Fintype σ]
abbrev KernelAmp (ι κ σ : Type) := V 3 → V 3 → Matrix σ (ι × κ) ℂ

def dyad : (ι → ℂ) →L[ℂ] (κ → ℂ) →L[ℂ] ι × κ → ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (fire LinearMap.id)).toContinuousLinearMap

omit [Freq] in
theorem dyad_apply (x : ι → ℂ) (y : κ → ℂ) (i : ι × κ) : dyad x y i = x i.1 * y i.2 :=
  congrFun (fire_def LinearMap.id x y) i

omit [Freq] in
theorem dyad_unit (i : ι) (j : κ) : dyad (unit i) (unit j) = unit (i,j) :=
  fire_unit ..

omit [Freq] [Fintype σ] in
theorem dyad_column (i : ι) (j : κ) (m : Matrix σ (ι × κ) ℂ) :
    m *ᵥ dyad (unit i) (unit j) = m.col (i,j) := by
  classical
  rw [dyad_unit]; simp [unit]

attribute [irreducible] dyad

theorem pay_dyad {x : Hy (ι → ℂ)} {y : Hy (κ → ℂ)} :
    ‖dyad x y‖ ≲ₛ ‖x‖*‖y‖ :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (fun [_] => (dyad (ι := ι) (κ := κ)).le_opNorm₂ x y))) (by fgrow [])

def aperture : Hy ℝ := N ^ (-0.00001 : ℝ)
def saving : Hy ℝ := N ^ (-0.000008 : ℝ)
def tax : Hy ℝ := N ^ (0.0001 : ℝ)

theorem aperture_pos : Ev (0 < aperture) := by dgrow [freq_hints] unfolding [aperture]

def noise : Hy ℝ := N ^ (-0.000007 : ℝ)
def spread : Hy ℝ := N ^ (0.0002 : ℝ)
def residual (R : Hy ℝ) : Hy ℝ := noise + spread * |R|

section
omit [Freq]

def score {X Y : Type} (t : Tape 4 X) (u : Tape 4 Y)
    (a : X → ι → ℂ) (b : Y → κ → ℂ)
    (m : KernelAmp ι κ σ) (ij : X × Y) :=
  m (sp (t.k ij.1)) (sp (u.k ij.2)) *ᵥ dyad (a ij.1) (b ij.2)

theorem phase_score {X Y : Type} (t : Tape 4 X) (u : Tape 4 Y)
    (a : X → ι → ℂ) (b : Y → κ → ℂ)
    (m : KernelAmp ι κ σ) (d : V 4) :
    (t.join u).phase (score t u a b m) d =
      score t u (t.phase a d) (u.phase b d) m := by
  funext ij
  simp only [score,Tape.phase,Tape.join,map_smul,smul_apply,Matrix.mulVec_smul,
    smul_smul,add_dotProduct,cis_add,mul_comm]

omit [Fintype σ] in
theorem expand {T : FVertex ι κ σ} {r : ℝ}
    (h : InSupp (portBox r ×ˢ portBox r) T)
    (u : FSeq 3 ι) (v : FSeq 3 κ) (x : V 3) :
    vsynth (fire T u v) x =
      ∑ j ∈ (tape κ r).s, ∑ i ∈ (tape ι r).s, (u i * v j) • vsynth (T (unit (i,j))) x := by
  have e : ((tape ι r).s : Set (Port ι)) = portBox r := Set.ext fun _ => mem
  have e' : ((tape κ r).s : Set (Port κ)) = portBox r := Set.ext fun _ => mem

  rw [← fire_proj h, ← e, ← e', ← sum_unit, ← sum_unit]
  simp only [map_sum,LinearMap.sum_apply,Finset.sum_apply,map_smul,
    LinearMap.smul_apply,fire_unit,Pi.smul_apply,Finset.smul_sum,smul_smul,mul_comm]

end

/-- The conditions for forecasting the vertex action at a point.
`m` is a full amplitude symbol frozen at the reference center.
`n` is the same with a narrow tube omitted; this makes it usable
for short observations. The column condition applies also when
the observation point `x` and the vertex itself come from a small
displacement away from the center. -/
structure Test (x : Hy (V 3)) (T : Hy (FVertex ι κ σ))
    (m n : Hy (KernelAmp ι κ σ)) (p A : Hy ℝ) : Prop where
  reads : Ev (InSupp (portBox cap ×ˢ portBox cap) T)
  column (i : Hy (Socket ι)) (j : Hy (Socket κ)) :
    Match (vsynth (T (unit (i,j))) x)
      (osc (i.1+j.1) x • (m (freq i.1) (freq j.1)).col (i.2,j.2)) (A*saving)
  size (ξ η : Hy (V 3)) : ‖m ξ η‖ ≲ₛ A
  fast₁ (ξ : Hy (V 3)) : Quick (fun z => n ξ z.2) p A tax
  fast₂ (η : Hy (V 3)) : Quick (fun z => n z.2 η) p A tax
  tube : ∃ τ ρ : Bool, Ev (∀ ξ η, n ξ η = Angular.retain τ ρ aperture η (ξ+η) • m ξ η)

namespace Test

variable {x : Hy (V 3)} {T : Hy (FVertex ι κ σ)} {m₁ m₂ : Hy (KernelAmp ι κ σ)}
variable {u : Hy (FSeq 3 ι)} {w : Hy (FSeq 3 κ)}

theorem size' (h : Test x T m₁ m₂ p A) (ξ η : Hy (V 3)) : ‖m₂ ξ η‖ ≲ₛ A :=
  ((h.fast₁ ξ).good x η).val

theorem full (h : Test x T m₁ m₂ p A) (hu : OBall subpow 1 u small) (hw : OBall subpow 1 w small) :
    Match (vsynth (fire T u w) x)
      (∑ j ∈ (tape κ cap).s, ∑ i ∈ (tape ι cap).s,
        m₁ (freq i.1) (freq j.1) *ᵥ dyad (sound u x i) (sound w x j)) (A*noise) := by
  refine Match.trans (Match.of_eq (h.reads.mono fun g => expand g u w x)) ?_
  refine Match.mono ((funds hw x).match_sum (B := fare*A*saving) (fun j _ => ?_))
    (by dgrow [freq_hints] unfolding [fare,noise,saving])
  refine Match.mono ((funds hu x).match_sum (B := ‖sound w x j‖*A*saving) (fun i _ => ?_))
    (by fgrow [])
  refine Match.trans (((h.column i j).smul (c := u i*w j) .rfl).mono ?_) (Match.of_eq ?_)
  · simp only [norm_sound,norm_mul]
    fgrow []
  · simp only [sound,map_smul,smul_apply,Matrix.mulVec_smul,smul_smul,dyad_column,osc_add]
    exact .of_forall (by intro; congr 1; ac_rfl)

theorem funds_narrow (hu : OBall subpow 1 u small)
    (x : Hy (V 3)) (τ ρ : Bool) {η : Hy (V 3)} (hy : ‖η‖ ≲ₛ cap) :
    Funds (tape ι cap).s (fun i =>
      (1-Angular.retain τ ρ aperture η (freq i.1+η)) • sound u x i) saving := by
  simp only [Funds,norm_smul,norm_sound,Real.norm_eq_abs]
  refine (Angular.narrow_l1 _ _ hu cap_pos ?_ ?_ aperture_pos
    (fun _ hi => Pay.add (cheap hi) hy)).trans ?_
  all_goals dgrow [freq_hints] unfolding [bern,small,cap,saving,aperture]

theorem short (h : Test x T m₁ m₂ p A) (hu : OBall subpow 1 u small) (hw : OBall subpow 1 w small) :
    Match (vsynth (fire T u w) x)
      (∑ i ∈ (tape ι cap).s, ∑ j ∈ (tape κ cap).s,
        m₂ (freq i.1) (freq j.1) *ᵥ dyad (sound u x i) (sound w x j)) (A*noise) := by
  conv => arg 2; intro; rw [Finset.sum_comm]
  refine (h.full hu hw).trans (Match.mono ((funds hw x).match_sum (B := saving*A) (fun j hj => ?_))
    (by dgrow [freq_hints] unfolding [fare,noise,saving]))
  obtain ⟨τ,ρ,e⟩ := h.tube
  refine Match.mono ((funds_narrow hu x τ ρ (cheap hj)).match_sum
    (B := ‖sound w x j‖*A) (fun i _ => ?_)) (by fgrow [])
  simp only [Match,norm_smul,Real.norm_eq_abs, ← Matrix.sub_mulVec]
  let c : Hy ℝ := 1 - Angular.retain τ ρ aperture (freq j.1) (freq i.1+freq j.1)
  have e' : Ev (‖m₁ (freq i.1) (freq j.1) - m₂ (freq i.1) (freq j.1)‖ =
      |c| * ‖m₁ (freq i.1) (freq j.1)‖) :=
    e.mono fun g => by rw [g, ← Real.norm_eq_abs, ← norm_smul]; simp [c, sub_smul]
  unfold c at e'
  exact (pay_vec .rfl pay_dyad).trans (by dgrow [e',h.size (freq i.1) (freq j.1)])

end Test

def snap (f : V 4 → ι → ℂ) (s : ℝ) := vanalyze (fun y => f (tx s y))

structure Signal (x : Hy (V 4)) (t : Family (Tape 4 I)) (f : Hy (V 4 → ι → ℂ))
    (v : Family (I → ι → ℂ)) (R : Hy ℝ) : Prop where
  run : Runs t
  tracks : Tracks t (fun d => f (x+d)) v 1 R
  low : ∃ p : Hy ℝ, p ≺ₛ cap ∧ Low p f
  ball (s : Hy ℝ) : OBall subpow 1 (snap f s) small

/-- Transfer a short forecast through the vertex. -/
theorem forecast [PacketAPI] [SymbolAPI] [Testable I] [Testable J]
    [Testable (fun [UIdx] => I × J)] {x : Hy (V 4)}
    {t : Family (Tape 4 I)} {f : Hy (V 4 → ι → ℂ)}
    {u : Family (Tape 4 J)} {g : Hy (V 4 → κ → ℂ)} {w : Family (J → κ → ℂ)}
    (hf : Signal x t f v R) (hg : Signal x u g w R) (hr : Tame R)
    {T : Hy (ℝ → FVertex ι κ σ)} {m₁ m₂ : Hy (KernelAmp ι κ σ)}
    (test : ∀ d : Hy (V 4), closeBy d → Test (sp (x+d)) (T ((x+d) 0)) m₁ m₂ p A) :
    Tracks (t.join u)
      (fun d =>
        let s := (x+d) 0
        vsynth (fire (T s) (snap f s) (snap g s)) (sp (x+d)))
      (score t u v w m₂) A (residual R) := by
  refine ⟨Funds.mono ((hf.tracks.funds.prod hg.tracks.funds).grant (B := A) (fun i _ => ?_))
    (by fgrow []), fun d hd => ?_⟩
  · simp only [score,Real.norm_eq_abs,abs_mul,abs_norm]
    exact (pay_vec ((test 0 Pay.zero).size' _ _) pay_dyad).trans (by fgrow [])
  obtain ⟨_,lp,lf⟩ := hf.low
  obtain ⟨_,lq,lg⟩ := hg.low
  have H := test d hd
  have f' := alike hf.tracks hr lf lp hd (hf.ball _)
  have g' := alike hg.tracks hr lg lq hd (hg.ball _)
  have step := Alike.switch dyad f' g' run hf.run.spatial run hg.run.spatial hr H.fast₁ H.fast₂
  simp only [Tape.play_apply, phase_score]
  simp only [score, Tape.join, Finset.sum_product]
  refine ((H.short (hf.ball ((x+d) 0)) (hg.ball ((x+d) 0))).mono ?_).trans (step.mono ?_)
  all_goals dgrow [freq_hints] unfolding [fare,tax,residual,noise,spread]

end Splice

end

/-!
# Forecasting the normal form of a stage

The signal comparison above works for the normal form of
`Stage` when the scales are in a narrow power range around `N`.
We will use the resulting symbol (`rotor`) in the principal short
plane response of the quadratic primitive.

We record jet and stability properties as well.
-/
open scoped Ultra.Grow

open Ultra Render Micro EAlg Matrix Angular Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {b : Budget} {σ τ : Bool}

namespace Stage

def gain (s : Stage) := min s.q s.r
def wage (s : Stage) := 1 / s.gain

def axle (s : Stage) (ρ : Bool) (x : V 4) (η ζ : V 3) : Grid :=
  (s.trio ρ).core (x 0) (sp x) η ζ

def shaft (s : Stage) (ρ : Bool) (x : V 4) : Splice.KernelAmp SymIx SymIx SymIx :=
  fun ξ η => s.axle ρ x η (ξ+η)

/-- Short leading symbol with a narrow cone omitted. -/
def rotor (s : Stage) (τ ρ : Bool) (δ : ℝ) (x : V 4) :
    Splice.KernelAmp SymIx SymIx SymIx :=
  fun ξ η => retain τ ρ δ η (ξ+η) • s.shaft ρ x ξ η

end Stage

/-- A simultaneous spatial motion. It carries along linear combinations. -/
structure Motion (b : Budget) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Hy X) where
  map : Hy (X → V 3 →L[ℝ] V 3)
  jet : Jt b map x
  center : Ev (∀ w, map x w = w)

omit [FiniteDimensional ℝ X] in
def Motion.Drives {x : Hy X} (S : Motion b X x) (u : Hy (X → V 3)) : Prop :=
  Ev (∀ᶠ y in 𝓝 x, u y = S.map y (u x))

variable {x : Hy X}

omit [FiniteDimensional ℝ X] in
theorem Var.time {A : Hy ℝ} {f : Hy (X → V 4)} (h : Var b A f x) :
    Var b A (fun y => f y 0) x :=
  h.clm (ContinuousLinearMap.proj 0)

omit [FiniteDimensional ℝ X] in
theorem col_jet {I J : Type} [Fintype I] [Fintype J] {A : Hy ℝ}
    {f : Hy (X → Matrix I J ℂ)} (h : AllJetAt b A f x) (j : Hy J) :
    AllJetAt b A (fun z => (f z).col j) x := by
  have : ∃ k, Ev (j=k) := Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨k,e⟩ := this
  exact .pi fun i => ((h.apply i).apply k).congr (e.mono fun g =>
    Eventually.of_forall fun z => congrArg (f z i) g)

variable [Freq] {p q : Hy ℝ}
local notation "N" => Freq.N

/-- A scale in a narrow range around N. -/
structure Tight (p : Hy ℝ) : Prop where
  pos : Ev (0 < p)
  lower : N ^ (0.99999999 : ℝ) ≲ₛ p
  upper : p ≲ₛ N ^ (1.00000001 : ℝ)

namespace Tight

theorem high (hp : Tight p) : High p :=
  ⟨hp.pos, by dgrow [hp.lower,freq_hints], by dgrow [hp.upper,freq_hints]⟩

theorem cap (hp : Tight p) : p ≺ₛ Splice.cap := by
  dgrow [hp.upper,freq_hints] unfolding [Splice.cap]

theorem fast (hp : Tight p) : N ^ (0.9996 : ℝ) ≲ₛ p := by dgrow [hp.lower,freq_hints]

theorem min (hp : Tight p) (hq : Tight q) : Tight (min p q) := by
  constructor <;> dgrow [hp.pos,hp.lower,hp.upper,hq.pos,hq.lower,hq.upper]

theorem sqrt (hp : Tight p) : High (√p) := by
  constructor <;> dgrow [hp.pos,hp.lower,hp.upper,freq_hints]

theorem aperture (hp : Tight p) : (√p)⁻¹ ≲[b] Splice.aperture := by
  have : (√p)⁻¹ ≺ₛ Splice.aperture := by
    dgrow [hp.pos,hp.lower,freq_hints] unfolding [Splice.aperture]
  ugrow [this]

end Tight

namespace Stage

structure Snug (s : Hy Stage) : Prop where
  p : Tight s.p
  q : Tight s.q
  r : Tight s.r

variable {s : Hy Stage}

theorem Snug.gain (z : Snug s) : Tight s.gain := z.q.min z.r

namespace Sound

variable (h : Sound b σ τ s)
include h

theorem gain : High s.gain := by
  constructor <;> dgrow [h.hq.pos,h.hq.large,h.hq.upper,h.hr.pos,h.hr.large,h.hr.upper]
    unfolding [Stage.gain]

theorem wage : Tame s.wage := .div .one h.gain.tame

variable (ρ : Bool) [ModalAPI]
variable {y : Hy (X → V 4)} {ξ η ζ : Hy (X → V 3)}

theorem axle_jet (hy : Var b 1 y x)
    (hu : Var b ((√s.gain)⁻¹*s.q) η x) (hv : Var b ((√s.gain)⁻¹*s.r) ζ x) :
    AllJetAt b s.wage (fun z => s.axle ρ (y z) (η z) (ζ z)) x :=
  (h.good ρ).core_jet (h.estimates ρ).warm hy.time hy.sp hu hv .rfl
    (by ugrow [high_bound (b := b) h.gain])

theorem shaft_size (y : Hy (V 4)) (ξ η : Hy (V 3)) :
    ‖s.shaft ρ y ξ η‖ ≲[b] s.wage :=
  (h.axle_jet (x := y) ρ .id (.const η) (.const (ξ+η))).val

theorem rotor_jet (z : Snug s) (hy : Var b 1 y x)
    (hu : Var b (Splice.aperture*s.q) η x)
    (hv : Var b (Splice.aperture*s.r) (fun z => ξ z + η z) x) :
    AllJetAt b s.wage (fun z => s.rotor τ ρ Splice.aperture (y z) (ξ z) (η z)) x :=
  (h.good ρ).shortCore_jet hy.time hy.sp hu hv z.gain.aperture
    (by ugrow [show Splice.aperture ≺ₛ 1 from by dgrow [freq_hints] unfolding [Splice.aperture]])
    Splice.aperture_pos

theorem rotor_motion (z : Snug s) (hy : Var b 1 y x)
    (hu : Var b s.q η x) (hv : Var b s.r (fun z => ξ z + η z) x)
    {S : Motion b X x} (mu : S.Drives η) (mv : S.Drives (fun z => ξ z + η z)) :
    AllJetAt b s.wage (fun z => s.rotor τ ρ Splice.aperture (y z) (ξ z) (η z)) x :=
  (h.good ρ).shortCore_motion hy.time hy.sp hu hv S.jet S.center mu mv
    z.gain.aperture Splice.aperture_pos

end Sound

attribute [irreducible] rotor

def pace : Hy ℝ := N ^ (0.99998 : ℝ)

theorem pace_le (hp : Tight p) : pace ≲ₛ Splice.aperture*p := by
  dgrow [hp.lower,freq_hints] unfolding [pace,Splice.aperture]

theorem quick {ι κ : Type} [Fintype ι] [Fintype κ] {m : Hy (MSym 3 ι κ)}
    {A : Hy ℝ} (ha : Tame A)
    (good : ∀ x ξ : Hy (V 3), GoodAt subpow pace 1 A m x ξ)
    (radius : ∀ x ξ : Hy (V 3), Ev (m (x,ξ) ≠ 0) → Ev (‖ξ‖ ≤ Splice.cap)) :
    Quick m pace A Splice.tax :=
  ⟨by constructor <;> dgrow [freq_hints] unfolding [pace],
    by dgrow [freq_hints] unfolding [pace],ha,good, Splice.cap,
    by dgrow [freq_hints] unfolding [pace,Splice.cap],
    by dgrow [freq_hints] unfolding [Splice.cap],
    by dgrow [freq_hints] unfolding [pace,Splice.cap,Splice.tax],
    ev_forall.mpr fun x => ev_forall.mpr fun ξ => ev_imp.mpr (radius x ξ)⟩

namespace Sound

variable (h : Sound subpow σ τ s) (ρ : Bool) (z : Snug s) (y : Hy (V 4))
include h z

theorem radius {ξ η : Hy (V 3)} (he : Ev (s.rotor τ ρ Splice.aperture y ξ η ≠ 0)) :
    Ev (‖ξ‖ ≤ Splice.cap) ∧ Ev (‖η‖ ≤ Splice.cap) := by
  obtain ⟨hi,hj,_⟩ := h.support_core ρ (a := y 0) (z := sp y) (j := η) (k := ξ+η)
    (he.mono fun a b => a (by rw [rotor,shaft,axle,b,smul_zero]))
  simp only [add_sub_cancel_right] at hi
  constructor <;> fgrow [hi.1,hj.1,z.p.cap,z.q.cap,Splice.cap_pos]

theorem reads (a : Hy ℝ) :
    Ev (InSupp (portBox Splice.cap ×ˢ portBox Splice.cap) ((s.trio ρ).normal a)) := by
  suffices Ev (Box _ Set.univ ((s.trio ρ).normal a)) from this.mono Box.inp
  refine Ev.mp ?_ (.of_forall (Triad.box_normal (t := a)))
  refine ev_forall.mpr fun i => ev_forall.mpr fun j => ev_forall.mpr fun k =>
    ev_forall.mpr fun x => ev_imp.mpr fun v => ev_imp.mpr fun g => ?_
  obtain ⟨hi,hj,_⟩ := h.support ρ g
  have t : Ev (‖freq i.1‖ ≤ ‖freq k.1 - freq j.1‖ + √s.p) :=
    v.mono fun e => by
      rw [freq_sub, freq_sub, sub_right_comm, norm_sub_rev] at e
      exact (norm_le_norm_add_norm_sub' ..).trans (add_le_add le_rfl e)
  rw [ev_and,ev_and]
  exact ⟨show Ev (‖freq i.1‖ ≤ Splice.cap) from
      by fgrow [z.p.cap,hi.1,t,Splice.cap_pos,h.hp.large],
    show Ev (‖freq j.1‖ ≤ Splice.cap) from by fgrow [hj.1,z.q.cap,Splice.cap_pos],
    .of_forall trivial⟩

variable [ModalAPI]

omit z in
theorem axle_nice (η ζ : Hy (V 3)) (k : Hy (SymIx × SymIx)) :
    Nice subpow 1 s.wage (fun y => (s.axle ρ y η ζ).col k) := by
  intro x
  have e := h.axle_jet ρ (x := 0) (((Var.id.grow 1).const_add x)) (.const η) (.const ζ)

  simpa only [NiceAt,inv_one] using col_jet e k

omit z in
theorem axle_freq (η : Hy (V 3)) (k : Hy (SymIx × SymIx)) :
    Nice subpow (((√s.gain)⁻¹*s.r)⁻¹) s.wage (fun ζ => (s.axle ρ y η ζ).col k) := by
  intro x; simp only [NiceAt,inv_inv]
  exact col_jet (h.axle_jet ρ (.const y) (.const η) ((Var.id.grow _).const_add x)) k

theorem axle_shift (η ζ : Hy (V 3)) (k : Hy (SymIx × SymIx))
    {l : Hy (V 3)} (hl : ‖l‖ ≲ₛ 1) :
    Match ((s.axle ρ y η (l+ζ)).col k) ((s.axle ρ y η ζ).col k)
      (s.wage * Splice.saving) := by
  refine (nice_match (h.axle_freq ρ y η k)
    (by fgrow [h.gain.pos,h.hr.pos]) (l+ζ) ζ).mono ?_
  simp only [add_sub_cancel_right]
  dgrow [z.r.lower,z.gain.upper,h.gain.pos,freq_hints,hl] unfolding [Splice.saving]

variable [PacketAPI]

omit z in
theorem axle_low (η ζ : Hy (V 3)) (k : Hy (SymIx × SymIx)) :
    Low 1 (fun y => (s.axle ρ y η ζ).col k) :=
  (h.axle_nice ρ η ζ k).low .one h.wage.1
    ((h.regular ρ).mono fun g y l => congrArg (fun A : Grid => A.col k) (g.core_per η ζ y l))

theorem column (i j : Hy (Port SymIx)) :
    Match (vsynth ((s.trio ρ).normal (y 0) (unit (i,j))) (sp y))
      (osc (i.1+j.1) (sp y) • (s.shaft ρ y (freq i.1) (freq j.1)).col (i.2,j.2))
      (s.wage * Splice.saving) := by
  refine Match.trans (Column.forecast (k := i.1+j.1) z.p.sqrt
    (f := fun l x => (s.axle ρ (tx (y 0) x) (freq j.1) (freq l + freq (i.1+j.1))).col (i.2,j.2))
    ((h.axle_low ρ (freq j.1) (freq (i.1+j.1)) (i.2,j.2)).slice (y 0))
    (fun l => (h.axle_low ρ (freq j.1) (freq l + freq (i.1+j.1)) (i.2,j.2)).slice (y 0))
    (h.wage.mul (by dgrow [Freq.tame,freq_hints] unfolding [Splice.saving]))
    (fun l hl x => h.axle_shift ρ z (tx (y 0) x) (freq j.1) (freq (i.1+j.1)) (i.2,j.2) hl) ?_ _) (.of_eq ?_)
  swap
  · exact .of_forall (by simp only [freq_add,tx_sp,shaft]; intro; trivial)
  · apply Ev.of_forall
    intro _ l k
    change Micro.mat _ _ _ = _
    have e : l + (i.1+j.1) - i.1 - j.1 = l := by abel
    rw [Triad.mat_normal]
    simp only [e,freq_add,axle,vanalyze_apply,tx_zero,sp_tx]
    change (if ‖freq l‖ ≤ √s.p then (1:ℂ) else 0) * _ = _
    split
    · rw [one_mul]; rfl
    · rw [zero_mul]

/-- Forecast condition at each short displacement. -/
theorem test (d : Hy (V 4)) (hd : closeBy d) :
    Splice.Test (sp (y+d)) ((s.trio ρ).normal ((y+d) 0))
      (s.shaft ρ y) (s.rotor τ ρ Splice.aperture y) pace s.wage where
  reads := h.reads ρ z _
  column i j := by
    refine (h.column ρ z (y+d) i j).trans ?_
    have e := nice_match (h.axle_nice ρ (freq j.1) (freq i.1+freq j.1) (i.2,j.2))
      (.of_forall one_ne_zero) (y+d) y
    simp only [add_sub_cancel_left] at e
    refine (e.smul (B := 1) (by simp only [norm_osc]; exact .rfl)).mono ?_
    unfold closeBy at hd
    dgrow [hd,freq_hints] unfolding [Splice.saving]
  size ξ η := h.shaft_size ρ y ξ η
  fast₁ ξ := quick h.wage
    (fun _ η => h.rotor_jet ρ z (ξ := fun _ => ξ)
      (.const y) (((Var.id.snd.grow pace).const_add η).mono (pace_le z.q))
      ((((Var.id.snd.grow pace).const_add η).const_add ξ).mono (pace_le z.r)))
    (fun _ _ he => (h.radius ρ z y he).2)
  fast₂ η := quick h.wage
    (fun _ ξ => h.rotor_jet ρ z (ξ := fun u : PS 3 => ξ + pace • u.2) (.const y) (.const η)
      ((((Var.id.snd.grow pace).const_add ξ).add_const η).mono (pace_le z.r)))
    (fun _ _ he => (h.radius ρ z y he).1)
  tube := ⟨_,_,.of_forall fun _ _ => by rw [rotor]⟩

end Sound

end Stage

/-! ## Negligible nudges -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

structure MatchUp (u v : Hy E) : Prop where
  left : ‖u‖ ≲[poly] 1
  near : Tiny (dist u v)

namespace MatchUp

variable {u v w : Hy E}

theorem refl (hu : ‖u‖ ≲[poly] 1) : MatchUp u u :=
  ⟨hu,by simp only [dist_self]; exact Tiny.zero⟩

theorem trans' (h : MatchUp u v) (g : Tiny (dist v w)) : MatchUp u w :=
  ⟨h.left, (h.near.add g).of_bound (.of_le (.of_forall dist_nonneg)
    (.of_forall (dist_triangle ..)))⟩

theorem trans (h : MatchUp u v) (g : MatchUp v w) : MatchUp u w := h.trans' g.near

theorem prod {s t : Hy F} (h : MatchUp u v) (g : MatchUp s t) :
    MatchUp (u,s) (v,t) := by
  constructor
  · simp only [Prod.norm_def]
    exact h.left.max g.left
  · simp only [Prod.dist_eq]
    exact (h.near.add g.near).of_bound (.of_le (.of_forall (le_max_of_le_left dist_nonneg))
      (.of_forall (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))))

theorem shift {x y : Hy E} (hx : ‖x‖ ≲[poly] 1) (hy : Tiny (dist y x)) :
    ‖y‖ ≲[poly] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_add_norm_sub' ..)))
    (hx.add (by simpa only [← dist_eq_norm] using hy.bound))

theorem symm (h : MatchUp u v) : MatchUp v u :=
  let e : Tiny (dist v u) := by simpa only [dist_comm] using h.near
  ⟨shift h.left e,e⟩

theorem sub_tiny (h : MatchUp u v) : Tiny ‖u-v‖ := by simpa [dist_eq_norm] using h.near

theorem hsum {I : Hy Type} [Testable I] {s : Family (Finset I)} {f g : Family (I → E)}
    (hc : ↑s.card ≲[poly] 1) (h : ∀ i : Family I, Ev (i ∈ s) → MatchUp (f i) (g i)) :
    MatchUp (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · exact Budget.Bound.trans (GRel.norm_hsum_const (fun i hi => (h i hi).left)) (by fgrow [hc])
  simp only [dist_eq_norm,← Finset.sum_sub_distrib]
  exact tiny_norm_hsum hc (fun i hi => (h i hi).sub_tiny)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem image (h : MatchUp u v) {g : Hy (E → F)}
    (p : ∀ x : Hy E, Jt poly id x → Jt poly g x) :
    MatchUp (g u) (g v) :=
  ⟨(p u (.id h.left)).val,h.near.image_jet (fun x hx => p x (.id (shift h.left hx)))⟩

theorem linear (h : MatchUp u v) [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) :
    MatchUp (L u) (L v) := h.image (fun _ hh => lmJ L hh)

theorem add (h : MatchUp u v) {s t : Hy E} (g : MatchUp s t) :
    MatchUp (u+s) (v+t) :=
  (h.prod g).image (g := fun z => z.1+z.2) (fun _ e => e.fst.add e.snd)

theorem sub (h : MatchUp u v) {s t : Hy E} (g : MatchUp s t) :
    MatchUp (u-s) (v-t) :=
  (h.prod g).image (g := fun z => z.1-z.2) (fun _ e => e.fst.sub e.snd)

theorem smul {s t : Hy ℝ} (g : MatchUp s t) (h : MatchUp u v) :
    MatchUp (s • u) (t • v) :=
  (g.prod h).image (g := fun z => z.1 • z.2) (fun _ e => smulJ e.fst e.snd)

theorem mul {u v s t : Hy ℂ} (g : MatchUp s t) (h : MatchUp u v) :
    MatchUp (s*u) (t*v) :=
  (g.prod h).image (g := fun z => z.1*z.2) (fun _ e => mulJ e.fst e.snd)

theorem act {c d : Hy C2} {u v w y : Hy (Jets ℂ)} (hc : MatchUp c d)
    (hu : MatchUp u v) (hw : MatchUp w y) :
    MatchUp (act₂ c u w) (act₂ d v y) :=
  (hc.prod (hu.prod hw)).image (g := fun z => act₂ z.1 z.2.1 z.2.2)
    (fun _ e => by simpa only [one_mul] using! allJetAt_act₂ e.fst e.snd.fst e.snd.snd)

variable {I J : Type} [Fintype I] [Fintype J]

theorem mv {a c : Hy (Matrix I J ℂ)} {u v : Hy (J → ℂ)}
    (h : MatchUp a c) (g : MatchUp u v) :
    MatchUp (a *ᵥ u) (c *ᵥ v) :=
  (h.prod g).image (g := fun z => z.1 *ᵥ z.2) (fun _ e => mvJ e.fst e.snd)

theorem col {a c : Hy (Matrix I J ℂ)}
    (h : MatchUp a c) (j : Hy J) :
    MatchUp (a.col j) (c.col j) :=
  h.image (g := fun z => z.col j) (fun _ e => col_jet e j)

theorem apply {a c : Hy (I → E)}
    (h : MatchUp a c) (i : I) :
    MatchUp (a i) (c i) :=
  h.image (g := fun z => z i) (fun _ e => e.apply i)

theorem sum {f g : Hy (I → E)} (h : ∀ i, MatchUp (f i) (g i)) :
    MatchUp (∑ i, f i) (∑ i, g i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl Pay.zero
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem pi [FiniteDimensional ℝ E] {a c : Hy (I → E)} (h : ∀ i, MatchUp (a i) (c i)) :
    MatchUp a c := by
  classical
  simpa only [LinearMap.single_apply,Finset.univ_sum_single] using sum (fun i => (h i).linear (LinearMap.single ℝ (fun _ => E) i))

theorem conj {a c : Hy ℂ} (h : MatchUp a c) :
    MatchUp ((starRingEnd ℂ) a) ((starRingEnd ℂ) c) :=
  h.linear Complex.conjAe.toLinearMap

private theorem inv {a c : Hy ℂ} (h : MatchUp a c)
    (ha : Ev (1 ≤ ‖a‖)) (hc : Ev (1 ≤ ‖c‖)) :
    MatchUp a⁻¹ c⁻¹ := by
  constructor
  · simp only [norm_inv]; fgrow [ha]
  have e : Ev (dist a⁻¹ c⁻¹ = dist a c / (‖a‖*‖c‖)) := (ha.and hc).mono fun ⟨i,j⟩ => by
    rw [dist_eq_norm,inv_sub_inv (norm_pos_iff.mp (zero_lt_one.trans_le i))
      (norm_pos_iff.mp (zero_lt_one.trans_le j)),norm_div,norm_mul,norm_sub_rev, ← dist_eq_norm]
  fgrow [e,h.near,ha,hc]

theorem regularize {a c : Hy ℂ} (h : MatchUp a c) :
    MatchUp (Triad.regularize a) (Triad.regularize c) := by
  simp only [Triad.regularize,div_eq_mul_inv]
  refine h.conj.mul (inv ?_ (.of_forall ?_) (.of_forall ?_))
  · simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self]
    exact (.add (.refl (.const _)) (h.conj.mul h))
  · intro; rw [Complex.norm_real, Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (Complex.normSq_nonneg _)).trans (le_abs_self _)
  · intro; rw [Complex.norm_real, Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (Complex.normSq_nonneg _)).trans (le_abs_self _)

theorem tr {a c : Hy (Matrix I J ℂ)} (h : MatchUp a c) :
    MatchUp aᵀ cᵀ := h.linear (transposeLinearEquiv _ _ _ _).toLinearMap

end MatchUp

structure Slot.Aligned (u v : Hy Slot) : Prop where
  beam (a : Hy ℝ) (z : Hy (PS 3)) : MatchUp (u.J a z) (v.J a z)
  gen (a : Hy ℝ) (z : Hy (PS 3)) : MatchUp (u.g a z) (v.g a z)

namespace Stage

structure Aligned (s s' : Hy Stage) : Prop where
  u : Slot.Aligned s.u s'.u
  v : Slot.Aligned s.v s'.v
  scale : Ev (s.p = s'.p)
  top (x : Hy (V 4)) : MatchUp (s.t.top x) (s'.t.top x)
  pull (ρ : Bool) (a : Hy ℝ) (z : Hy (PS 3)) : MatchUp (s.pull ρ a z) (s'.pull ρ a z)
  clock (ρ : Bool) (a : Hy ℝ) (z : Hy (PS 3)) :
    MatchUp (s.t.clock s.r ρ a z) (s'.t.clock s'.r ρ a z)

namespace Aligned

variable {s s' : Hy Stage} (h : Aligned s s') (ρ : Bool)
include h

theorem strike (x : Hy (V 4)) (ξ η : Hy (V 3)) (i j : SymIx) :
    MatchUp (s.strike x ξ η i j) (s'.strike x ξ η i j) := by
  simp only [strike_eq,view]
  exact (h.top x).act ((h.u.beam _ _).col i) ((h.v.beam _ _).col j)

theorem gap (a : Hy ℝ) (x η ζ : Hy (V 3)) :
    MatchUp ((s.trio ρ).gap a x η ζ) ((s'.trio ρ).gap a x η ζ) :=
  ((h.u.gen a (x,ζ-η)).add (h.v.gen a (x,η))).sub (h.clock ρ a (x,ζ))

theorem core (a : Hy ℝ) (x η ζ : Hy (V 3)) :
    MatchUp ((s.trio ρ).core a x η ζ) ((s'.trio ρ).core a x η ζ) := by
  simp only [Triad.core]
  refine .pi fun k => .pi fun (i,j) =>
    (h.gap ρ a x η ζ).regularize.mul ?_
  change MatchUp ((s.panel ρ _ _ _ _).col (i,j) k) ((s'.panel ρ _ _ _ _).col (i,j) k)
  simp only [panel_col,view]
  exact ((h.pull ρ _ _).mv (h.strike _ _ _ i j)).apply k

theorem rotor (τ : Bool) (δ : Hy ℝ) (x : Hy (V 4)) (ξ η : Hy (V 3)) :
    MatchUp (s.rotor τ ρ δ x ξ η) (s'.rotor τ ρ δ x ξ η) := by
  simp only [Stage.rotor,shaft,axle]
  refine (MatchUp.refl ?_).smul (h.core ρ _ _ _ _)
  simp only [Real.norm_eq_abs]
  exact .abs (.of_le (.of_forall (retain_bounds ..).1) (.of_forall (retain_bounds ..).2))

end Aligned
end Stage

namespace Terrain.Near

variable {t u : Hy Terrain} (h : Near t u) (g : Region subpow t) (σ : Bool)
include h g

theorem match_top (x : Hy (V 4)) : MatchUp (t.top x) (u.top x) :=
  ⟨(g.top x).val.mono subpow_le_poly,h.top g x⟩

variable (hp : High p)
include hp

theorem match_clock (a : Hy ℝ) (z : Hy (PS 3)) :
    MatchUp (t.clock p σ a z) (u.clock p σ a z) := by
  simp only [clock]
  have f : MatchUp (t.gen p σ a z) (u.gen p σ a z) :=
    ⟨((g.gen σ (high_bound hp)).val a z.1 z.2).mono subpow_le_poly,h.gen σ g p a z⟩
  exact (.refl (by simp only [Real.norm_eq_abs]; exact .abs hp.tame.1) : MatchUp p p).smul
    (.mul (.refl (.const _)) (f.linear Complex.ofRealCLM.toLinearMap))

theorem match_pull (a : Hy ℝ) (z : Hy (PS 3)) :
    MatchUp (t.pull p σ a z) (u.pull p σ a z) :=
  let f : MatchUp (t.vectors p σ a z) (u.vectors p σ a z) :=
    ⟨((g.vectors σ (high_bound hp)).val a z.1 z.2).mono subpow_le_poly,h.vectors σ g p a z⟩
  (f.linear cm).tr

theorem slot_aligned {c : Hy ℝ} (hc : c ≲ₛ 1) :
    Slot.Aligned (t.slot p σ c) (u.slot p σ c) :=
  ⟨fun a z => ⟨((g.beam σ (high_bound hp) hc).val a z.1 z.2).mono subpow_le_poly,
      h.beam σ g p hc a z⟩, h.match_clock g σ hp⟩

theorem aligned (τ : Bool) {r : Hy ℝ} (hq : High q) (hr : High r) (le : Ev (q ≤ p)) :
    Stage.Aligned (t.bandPair p q r σ τ) (u.bandPair p q r σ τ) :=
  ⟨h.slot_aligned g σ hp (by fgrow []), h.slot_aligned g τ hq (by fgrow [le,hq.pos]),
    .of_forall rfl,h.match_top g,fun _ => h.match_pull g _ hr,fun _ => h.match_clock g _ hr⟩

end Terrain.Near

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division
