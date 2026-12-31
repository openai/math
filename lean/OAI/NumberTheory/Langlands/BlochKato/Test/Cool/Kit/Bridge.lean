module

public import OAI.NumberTheory.Langlands.Layout

/-!
# Transfer by bridges

Local arithmetic at a site, for a projected transfer. Forward and reverse
regimes use different relay bands and different first ray vertex choices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open Set

variable {P : Type} {i : Input P} (u : Kit i)

/-- `true`: forward. -/
def src (d : Bool) : Tag := if d then .L else .B

/-- Allowed destination tag. -/
def Dest : Bool → Tag → Prop
| true, r => r = .Z ∨ r = .B
| false, r => r = .L ∨ r = .D ∨ r = .X ∨ r = .Y

def via (d : Bool) : Bar := if d then .y else .z

def start (d : Bool) (r : Tag) := if d then .L else r
def stop (d : Bool) (r : Tag) := if d then r else .B

def bridge (d : Bool) (r : Tag) : Move Tag Bar :=
  .bridge d (!d) (start d r) .x (stop d r) (via d).tag (via d)

def post (d : Bool) (A : ℝ) (p : P) : Demand :=
  let credit := 2*A*u.r p
  let debit := -(loss u.e * credit)
  ⟨if d then debit else credit, -(u.e^5*u.r p), if d then credit else debit, 0⟩

variable {u} {d : Bool} {r : Tag}

lemma Dest.low (h : Dest d r) : side r = .low := by
  cases d
  · rcases h with rfl|rfl|rfl|rfl <;> rfl
  · rcases h with rfl|rfl <;> rfl

lemma Dest.ne (h : Dest d r) : src d ≠ r := by
  cases d
  · rcases h with rfl|rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl <;> decide

private lemma scale_tune {c k t : ℝ} (h : CanTune c k) (ht : 0 < t) (ht' : t ≤ 1) :
    CanTune c (k/t) := by
  rcases h with ⟨cp,le⟩|⟨cn,le⟩
  · exact Or.inl ⟨cp, (le_div_iff₀ ht).mpr
      (le_trans (mul_le_of_le_one_right cp.le ht') le)⟩
  · exact Or.inr ⟨cn, (div_le_iff₀ ht).mpr (le.trans (by nlinarith))⟩

namespace Good

variable (h : u.Good)
include h

lemma loss_pos : 0 < loss u.e := by
  have := h.ep
  unfold loss; positivity

lemma Fp : 0 < u.F := by linarith only [h.F]

private structure Coeff (u : Kit i) (p : P) (A β b c : ℝ) : Prop where
  bp : 0 < b
  cn : c < 0
  eq : β*b = (1+20*u.e)*(u.d₁ p*(2*A*u.r p))
  eq_axis : u.d₁ p * -(u.e^5*u.r p) = c
  max : b ≤ u.m p
  more : (1+u.e)*b ≤ u.m p
  axis : -c ≤ u.m p
  error : (1+1/u.e)*u.η^2*b ≤ -c

variable {p : P} {A β b c : ℝ}

private lemma coeff (hr : 0 < u.r p) (hA : A ∈ Ioc 0 (2/u.e))
    (hb : 0 < β) (force : 8/u.e ≤ u.F*β) :
    ∃ b c, Coeff u p A β b c := by
  have := h.ep
  have := h.d₁p p
  have := hA.1
  have := h.Fp
  let b := (1+20*u.e)*(u.d₁ p*(2*A*u.r p))/β
  let c := -(u.e^5*(u.r p*u.d₁ p))
  have bp : 0 < b := by unfold b; positivity
  have b₁ : b ≤ u.F*(u.r p*u.d₁ p) := by
    have f : (1+20*u.e)*2*A ≤ u.F*β := by
      calc
        _ ≤ 2*2*(2/u.e) := by
            gcongr
            · linarith only [h.eu]
            · exact hA.2
        _ ≤ _ := by convert force using 1; ring
    unfold b
    rw [div_le_iff₀ hb]
    linear_combination (u.r p*u.d₁ p) * f
  have cap : 2*u.F*(u.r p*u.d₁ p) ≤ u.m p := by
    refine le_trans ?_ (h.capacity p)
    rw [← mul_assoc]
    gcongr
    linarith
  have more : (1+u.e)*b ≤ u.m p := by
    rw [mul_assoc] at cap
    exact le_trans (mul_le_mul (by linarith only [h.eo]) b₁ bp.le (by norm_num)) cap
  have max := le_trans (le_mul_of_one_le_left bp.le (by linarith only [h.ep])) more
  refine ⟨b,c,bp, neg_lt_zero.mpr (by positivity), mul_div_cancel₀ _ hb.ne',
    by unfold c; ring, max, more, ?_, ?_⟩
  · unfold c
    rw [neg_neg]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) cap
    exact (pow_le_one₀ h.ep.le h.eo.le).trans (by linarith only [h.F])
  · unfold c
    rw [neg_neg]
    refine le_trans (mul_le_mul_of_nonneg_left b₁ (by positivity)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.η (by positivity)

private lemma widen {S τ : ℝ} (hp : 0 < S) (hv : τ ≤ 1+2*u.e) :
    let s := (1+20*u.e)*S
    u.e/2*s ≤ s*(1-7*u.e) - S*τ := by
  have e : τ ≤ (1+20*u.e)*(1-7*u.e-u.e/2) :=
    hv.trans (by nlinarith only [h.ep,h.eu])
  dsimp only
  linear_combination S * e

private lemma local_move (hp : p ∈ u.D) (dest : Dest d r)
    (hA : 0 < A) (f : Coeff u p A β b c)
    {x : ℝ} {U V R : Temp}
    (uval : u.g.Valid (start d r) d x U)
    (vval : u.g.Valid (stop d r) (!d) (x+2*u.q p) V)
    (rval : u.g.Valid (via d).tag true (x+u.q p) R) :
    ∃ s y M a b',
      BridgeAt (u.post d A p) (u.d₁ p) u.η β (u.s.S x) (u.s.S (x+u.q p))
        (u.s.S (x+2*u.q p)) U (u.bar .x p) V R (u.bar (via d) p) s y M a c b' u.e := by
  let y := u.s.S (x+u.q p)/2
  let s := if d then u.s.S x/2 else (1+20*u.e)*u.s.S x
  let M := if d then 1-u.e else 1-7*u.e
  have sx := h.S_big ((h.band_ok _).lo.trans uval.span.1)
  have q := (h.q_mem p hp).1
  have sl : u.s.S x/2 ≤ s := by
    unfold s; split
    · exact le_rfl
    · nlinarith only [sx,h.ep]
  have s1 : 1 ≤ s := le_trans (by linarith only [sx]) sl
  have sp := one_pos.trans_le s1
  have sy : s < y := by
    unfold s y; rw [Scale.S_add]
    have l := mul_le_mul_of_nonneg_left (h.S_big q) (u.s.S_pos x).le
    split
    · linarith only [sx,l]
    · have : 1+20*u.e ≤ 2 := by linarith only [h.eu]
      linarith only [sx,l,mul_le_mul_of_nonneg_right this (u.s.S_pos x).le]
  have yz : y < u.s.S (x+u.q p) := half_lt_self (u.s.S_pos _)
  have yv : y < u.s.S (x+2*u.q p) := yz.trans (h.hs.S_mono (by linarith only [q]))
  have mp : 0 < M := by unfold M; split <;> linarith only [h.eu]
  have tp : 0 < (u.bar (via d) p).τ := (h.τ_ok _).1
  have yp := sp.trans sy
  have sub : 0 < 1-s/y := sub_pos.mpr ((div_lt_one yp).mpr sy)
  have sub' : 1-s/y ≤ 1 := sub_le_self _ (div_pos sp yp).le
  have ru : u.Room p s U.W := h.room uval x (by linarith only [q]) sl
  have rv : u.Room p y V.W := h.room vval (x+u.q p) (by linarith only) le_rfl
  have rr : u.Room p s R.W := h.room rval x le_rfl sl
  have rb := h.axis_room (via d) p s1
  have ct : CanTune c (s * (u.bar .x p).W * (M - (u.bar .x p).τ)) := by
    refine Or.inr ⟨f.cn, neg_le_neg_iff.mp ?_⟩
    rw [← mul_neg, neg_sub]
    refine f.axis.trans (h.safe (h.axis_room _ _ s1) ?_)
    change u.e/2 ≤ 1+u.e-M
    unfold M; split <;> linarith only [h.ep]
  have an := neg_lt_zero.mpr (mul_pos (add_pos one_pos h.ep) f.bp)
  have debit : u.d₁ p * -(loss u.e * (2*A*u.r p)) = β * -((1+u.e)*b) := by
    unfold loss
    linear_combination (1+u.e)*f.eq
  cases d
  · have ms : min s (u.s.S x) = u.s.S x := min_eq_right
      (le_mul_of_one_le_left (u.s.S_pos x).le (by linarith only [h.ep]))
    have vt : V.τ = 1-4*u.e := plateau vval
    refine ⟨s,y,M,b,-((1+u.e)*b),sp,sy,yz,yv,mp,tp,
      Or.inl ⟨f.bp, ?_⟩, ct, Or.inr ⟨an, ?_⟩,
      scale_tune (Or.inr ⟨an, ?_⟩) sub sub', ?_, f.eq_axis.le, debit.le, h.ep,
      Or.inl ⟨f.bp.le, by rw [neg_mul], f.error⟩⟩
    · rw [ms]
      exact f.max.trans (h.safe' sp ru (h.widen (u.s.S_pos x)
        ((valid_τ uval).2.trans (h.τ_range _).2)))
    · apply neg_le_neg_iff.mp
      rw [neg_neg, ← mul_neg, neg_sub, vt]
      refine f.more.trans (h.safe rv ?_)
      change u.e/2 ≤ (1-4*u.e) - (1-6*u.e)
      linarith only [h.ep]
    · apply neg_le_neg_iff.mp
      rw [neg_neg, ← mul_neg, neg_sub]
      refine f.more.trans (h.relay_safe sp rr rb ?_)
      change u.e/2 ≤ (1-6*u.e) - (1-7*u.e)
      linarith only [h.ep]
    · rw [ms, f.eq, le_div_iff₀ sp]
      change u.d₁ p * (2*A*u.r p) * ((1+20*u.e)*u.s.S x) ≤ _
      exact le_of_eq (by ring)
  · have ms : min s (u.s.S x) = s := min_eq_left (half_lt_self (u.s.S_pos x)).le
    have ut : U.τ = 1 := plateau uval
    have vt : V.τ ≤ 1-4*u.e := by
      refine (valid_τ vval).2.trans ?_
      change u.τ r ≤ _
      rcases dest with z|z
      · rw [z,τ]; linarith only [h.ep]
      · rw [z,τ]
    refine ⟨s,y,M,-((1+u.e)*b),b,sp,sy,yz,yv,mp,tp,
      Or.inr ⟨an, ?_⟩, ct, Or.inl ⟨f.bp, ?_⟩,
      scale_tune (Or.inl ⟨f.bp, ?_⟩) sub sub', ?_, f.eq_axis.le, ?_, h.ep,
      Or.inr ⟨f.bp.le, by rw [neg_mul], f.error⟩⟩
    · apply neg_le_neg_iff.mp
      rw [neg_neg, ← mul_neg, neg_sub, ms, ut]
      refine f.more.trans (h.safe' sp ru ?_)
      change u.e/2*s ≤ s*1-s*(1-u.e)
      nlinarith only [h.ep,sp]
    · refine f.max.trans (h.safe rv ?_)
      change u.e/2 ≤ 1-2*u.e-V.τ
      linarith only [h.ep,vt]
    · refine f.max.trans (h.relay_safe sp rr rb ?_)
      change u.e/2 ≤ (1-u.e)-(1-2*u.e)
      linarith only [h.ep]
    · rw [ms, mul_div_cancel_right₀ _ sp.ne']
      exact debit.le
    · rw [f.eq]
      exact le_mul_of_one_le_left (mul_nonneg (h.d₁p p).le
        (mul_nonneg (by positivity) (h.r_nonneg p))) (by linarith only [h.ep])

lemma bridge_funded (dest : Dest d r) (hA : A ∈ Ioc 0 (2/u.e))
    (hp : p ∈ u.D) (hr : 0 < u.r p) :
    (bridge d r).Funded u.g p (u.post d A p) (u.d₁ p) := by
  obtain ⟨β,hb,proj,force⟩ := h.near p hr
  obtain ⟨b,c,f⟩ := h.coeff hr hA hb force
  refine ⟨h.hw, ?_, ?_, ?_, ?_, le_rfl, u.η,h.η_pos,β,hb,proj,?_⟩
  · cases d
    · exact dest.low
    · rfl
  · cases d
    · rfl
    · exact dest.low
  · cases d <;> rfl
  · cases d <;> decide
  · intro x U V R hu hv hR
    obtain ⟨s,y,M,a,b',ok⟩ := h.local_move hp dest hA.1 f hu hv hR
    exact ⟨plateau hR,s,y,M,a,c,b',u.e,ok⟩

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit
