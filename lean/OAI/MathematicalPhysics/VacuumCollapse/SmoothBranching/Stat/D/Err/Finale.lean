module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Listen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DSplice

/-!
# Final prices for the statistical pre-solution

Here are the mask estimates of V.D, and the end of the pre-solution
proof. We'll charge quantities throughout the construction with a
mask bill at a given frequency and price (standard exponents, `MC`).
Main tools:

* `MC.quad`, `MC.cubic` — charges for wired Q, T
* `MW.angle` — angular gain on wired quadratics
* `Stage.response` — solve in the mask bills,
  including the perturbative price
* insertion charge through the launch hypotheses

Within `Run`, see `A`, `fusion` for critical interactions,
`Z`, `V1`/`V1_hs`/`V3`, insertion `fire`, `H3`/`H1`, `W5` etc.
All lead up to the certificate `Run.ensemble` for each batch,
hence `makeProvider`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Render Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

section

variable [Freq] {α β γ a b c : ℝ} {r s t' : Prop}
variable {d : Hy Core} {P I : Hy Type} {m : Family (Mask I)} {x y z : Bool}
variable {p q : Hy ℝ}
variable {f f' : Family (P → I → Tensor)}

/-! ## Basic price arithmetic -/

namespace MC

theorem bill (h : MC m x r α f a) :
    MBill m x r (Npow α) f (Npow a) := h

theorem span (h : MC m x r α f a) : Span α :=
  Err.span h.bill.scale

theorem bundle (h : MC m x r α f a) (t : Family P) (i : Family I) :
    CBundle r (Npow α) (f t i) := h.bill.bundle t i

theorem of_bill (h : MBill m x r p f q) (hp : HasOrder p α) (hq : HasOrder q a) :
    MC m x r α f a :=
  (h.freq (widen_in hp h.scale)).adjust hq.mag

theorem out (h : MC m x r α f a) (hp : HasOrder p α) :
    MBill m x r p f (Npow a) :=
  h.bill.freq (widen_out hp h.span)

theorem show_at (h : MC m x r α f a) (hp : HasOrder p α) (hq : HasOrder q b) (le : a ≤ b) :
    MBill m x r p f q :=
  (h.out hp).trans ((Npow.order _).le hq le) hq.tame

theorem mono (h : MC m x r α f a) (le : a ≤ b) : MC m x r α f b :=
  h.bill.trans (Npow.le le) (Npow.tame _)

theorem wide (h : MC m x r α f a) (hβ : Span β) (le : α ≤ β) : MC m x False β f a :=
  h.bill.broaden hβ.scale (Npow.le le)

theorem loose (h : MC m x r α f a) : MC m x False α f a :=
  h.wide h.span le_rfl

theorem congr (h : MC m x r α f a) (e : Ev (f = f')) : MC m x r α f' a :=
  h.bill.congr e

theorem at_eq (h : MC m x r α f a) (e : Ev (∀ t i, f t i = f' t i)) : MC m x r α f' a :=
  h.congr (e.mono fun h => funext fun t => funext (h t))

theorem zero (h : Span α) : MC m x r α (fun _ : P => fun _ : I => 0) a :=
  MBill.zero h.scale (Npow.tame _)

theorem neg (h : MC m x r α f a) :
    MC m x r α (fun t i => -f t i) a :=
  h.bill.neg

theorem add (h : MC m x r α f a) (k : MC m x r α f' a) :
    MC m x r α (fun t i => f t i + f' t i) a :=
  h.bill.add k

theorem sub (h : MC m x r α f a) (k : MC m x r α f' a) :
    MC m x r α (fun t i => f t i - f' t i) a :=
  h.bill.sub k

theorem smul (h : MC m x r α f a) (c : ℝ) :
    MC m x r α (fun t i => c • f t i) a :=
  h.bill.rsmul₁ (.const c)

theorem plus (h : MC m x r α f a) (k : MC m x r α f' b) :
    MC m x r α (fun t i => f t i + f' t i) (max a b) :=
  (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))

theorem minus (h : MC m x r α f a) (k : MC m x r α f' b) :
    MC m x r α (fun t i => f t i - f' t i) (max a b) :=
  (h.mono (le_max_left ..)).sub (k.mono (le_max_right ..))

theorem sum {J : Hy Type} [Micro.Testable J] {S : Family (Finset J)}
    {F : Family (J → P → I → Tensor)} (hα : Span α) (hs : Few S)
    (h : ∀ j : Family J, Ev (j ∈ S) → MC m x r α (F j) a) :
    MC m x r α (fun t i => ∑ j ∈ S, F j t i) a :=
  (MBill.hsum hα.scale (Npow.tame _) hs h).congr (.of_forall (by
    intro; funext t i; simp only [Finset.sum_apply]))

theorem fsum {J : Type} [Fintype J] {F : Family (J → P → I → Tensor)} (hα : Span α)
    (h : ∀ j : J, MC m x r α (F j) a) :
    MC m x r α (fun t i => ∑ j, F j t i) a :=
  (MBill.sum (s := Finset.univ) hα.scale (Npow.tame _) (fun j _ => h j)).congr (.of_forall (by
    intro; funext t i; simp only [Finset.sum_apply]))

end MC

namespace MW

theorem span (h : MW d m x α f a) : Span α := h.wave.span

theorem mono (h : MW d m x α f a) (le : a ≤ b) : MW d m x α f b :=
  ⟨h.wave.mono (by fees [le]), h.eqn.mono le⟩

theorem at_eq (h : MW d m x α f a) (e : Ev (∀ t i, f t i = f' t i)) : MW d m x α f' a :=
  ⟨h.wave.at_eq e, h.eqn.at_eq (e.mono fun h t i => congrArg _ (h t i))⟩

theorem zero (h : Span α) : MW d m x α (fun _ : P => fun _ : I => 0) a :=
  ⟨.zero h, (MC.zero h).at_eq (.of_forall fun [_] _ _ => (map_zero _).symm)⟩

theorem neg (h : MW d m x α f a) : MW d m x α (fun t i => -f t i) a :=
  ⟨h.wave.neg, h.eqn.neg.at_eq (.of_forall fun [_] _ _ => (map_neg ..).symm)⟩

theorem add (h : MW d m x α f a) (k : MW d m x α f' a) :
    MW d m x α (fun t i => f t i + f' t i) a :=
  ⟨h.wave.add k.wave, (h.eqn.add k.eqn).at_eq (.of_forall fun [_] _ _ => (map_add ..).symm)⟩

theorem sum {J : Hy Type} [Micro.Testable J] {S : Family (Finset J)}
    {F : Family (J → P → I → Tensor)} (hα : Span α) (hs : Few S)
    (h : ∀ j : Family J, Ev (j ∈ S) → MW d m x α (F j) a) :
    MW d m x α (fun t i => ∑ j ∈ S, F j t i) a :=
  ⟨.sum hα hs (fun j hj => (h j hj).wave), (MC.sum hα hs (fun j hj => (h j hj).eqn)).at_eq
    (.of_forall fun [_] _ _ => (map_sum ..).symm)⟩

theorem fsum {J : Type} [Fintype J] {F : Family (J → P → I → Tensor)} (hα : Span α)
    (h : ∀ j : J, MW d m x α (F j) a) :
    MW d m x α (fun t i => ∑ j, F j t i) a :=
  ⟨.fsum hα (fun j => (h j).wave), (MC.fsum hα (fun j => (h j).eqn)).at_eq
    (.of_forall fun [_] _ _ => (map_sum ..).symm)⟩

theorem horizontal (h : MW d m x α f a) (hp : HasOrder p α) (hq : HasOrder q b)
    (le : a ≤ b) : WaveBill d m x p f q :=
  ⟨h.wave.show_at hp (hq.div hp) (by fees [le]), h.eqn.show_at hp hq le⟩

theorem report (h : MW d m x α f a) (hp : HasOrder p α) : WaveBill d m x p f (Npow a) :=
  h.horizontal hp (Npow.order _) le_rfl

end MW

theorem bern_order (hp : HasOrder p α) : HasOrder (bern p) (1.5 * α) :=
  (hp.rpow 1.5).congr (by fees)

/-- Cardinality timescale for crude wire costs. -/
def Count (I : Hy Type) [∀ [UIdx], Fintype I] (a : ℝ) : Prop :=
  Nat.cast (Fintype.card I) ≲ₛ Npow a

namespace Count

variable [∀ [UIdx], Fintype I]

theorem mono (h : Count I a) (le : a ≤ b) : Count I b := h.trans (Npow.le le)

theorem unit : Count Unit 0 := by
  unfold Count; simp only [Npow.zero]; exact .const _

theorem noise : Count NoiseSlot 12 := by
  have hp : HasOrder (N ^ 12) 12 := by
    simpa only [Nat.cast_ofNat, one_mul] using Freq.order.pow 12
  unfold Count
  exact Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) noise_card)
    (by fgrow [hp.mag])

theorem prod {J : Hy Type} [∀ [UIdx], Fintype J]
    (h : Count I a) (k : Count J b) : Count (I × J) (a + b) := by
  simp only [Count, Fintype.card_prod, Nat.cast_mul]
  exact (Budget.Bound.mul h k).trans (((Npow.order _).mul (Npow.order _)).mag.1)

end Count

variable [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI] [LPAPI] [ExchangeAPI] [MaskTheory]

-- Internal steps use common package hypotheses.

set_option linter.unusedSectionVars false

theorem MC.unit {F : Family (P → Tensor)}
    (hα : Span α) (hf : ∀ t : Family P, Strip r α (F t) a) :
    MC (mask true) true r α (fun t (_ : Unit) => F t) a :=
  MBill.unit hα.scale (Npow.tame _) hf

theorem MC.strip (h : MC m x r α f a) (t : Family P) (i : Family I) :
    Strip r α (f t i) a :=
  h.bill.slip t i

variable [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]

theorem MC.discount [∀ [UIdx], Fintype I] {a₀ : ℝ}
    (h : MC m x r α f a₀) (cost : Count I c)
    (small : ∀ (t : Family P) (i : Family I) (z : Hy (V 4)), ‖f t i z‖ ≲ₛ Npow a)
    (le : c + a + 1.5 * α ≤ b) :
    MC m x r α f b := by
  have g (t : Family P) (i : Family I) : Crest r α (f t i) a :=
    ⟨h.span.scale, Npow.tame _, h.bundle t i, small t i⟩
  exact MBill.crude h.span.scale (Npow.tame _) (fun t i => (g t i).strip)
    (((Budget.Bound.mul cost (.refl _)).mul (.refl _)).trans
      ((((Npow.order _).mul (Npow.order _)).mul
        (bern_order (Npow.order _))).le (Npow.order _) le))
    (Npow.tame _)

theorem MC.turn (h : MC m x r α f a) : MC m y r α f (a + 1.5 * α) :=
  .of_bill h.bill.move (Npow.order _) ((Npow.order _).mul (bern_order (Npow.order _)))

theorem MW.turn (h : MW d m x α f a) : MW d m y α f (a + 1.5 * α) :=
  ⟨h.wave.turn.mono (by fees), h.eqn.turn⟩

theorem MC.free (hα : Span α) (h : ∀ (t : Family P) (i : Family I),
    CReg (f t i) ∧ f t i ≋ 0) : MC m x r α f a :=
  (MC.zero hα).bill.fuzz (fun t i => (h t i).1) (fun t i => (h t i).2.symm)

theorem sq_order (hp : HasOrder p α) : HasOrder (p ^ 2) (2 * α) :=
  (hp.pow 2).congr (by rw [Nat.cast_ofNat, mul_comm])

theorem MC.left (h : MC m x r α f a) (hd : Background d) :
    MC m x r α (fun t i => L d (f t i)) (a + 2 * α) :=
  .of_bill (h.bill.lhs hd) (Npow.order _) ((Npow.order _).mul (sq_order (Npow.order _)))

variable {j : Hy ℕ}

theorem Dyad.cap (hj : Dyad j) : Span (level j) := by
  fees [hj.span] unfolding [level]

theorem MC.lp_free (h : MC m x r α f a) (hj : Dyad j) (high : α < rate j) :
    MC m x True (level j) (fun t i => lp j (f t i)) b :=
  .free hj.cap fun t i =>
    have k := h.bundle t i
    have small := (Npow.order _).lt hj.order high
    ⟨(k.cLP h.span.scale hj.scale).low.reg,
      k.cLP_fuzz h.span.scale hj.scale (fun e => small e.1)⟩

protected theorem MC.lp (h : MC m x r α f a) (hj : Dyad j) :
    MC m x True (rate j) (fun t i => lp j (f t i)) a :=
  .of_bill (h.bill.cLP hj.scale) hj.order (Npow.order _)

theorem MC.lp_cap (h : MC m x r 1 f a) (hj : Dyad j) :
    MC m x True (level j) (fun t i => Err.lp j (f t i)) a := by
  rcases le_or_gt (rate j) 1 with lo | hi
  · rw [level_full lo]; exact h.lp hj
  · exact h.lp_free hj hi

/-! ## Vertex fee -/

/-- To combine two tensors at frequencies `α β` (spatial bits `x y`),
producing frequency `γ` (spatial bit `z`): pay `1.5 * μ` if you can take
the Bernstein cost at **one** port and leave one input and one output
on the others. -/
def Cheap (x y z : Bool) (α β γ μ : ℝ) : Prop :=
  (y = z ∧ α ≤ μ) ∨ (x = z ∧ β ≤ μ) ∨ (x ≠ y ∧ γ ≤ μ)

variable {μ : ℝ}

namespace Cheap

theorem left : Cheap x y y α β γ α := .inl ⟨rfl, le_rfl⟩

theorem right : Cheap x y x α β γ β := .inr (.inl ⟨rfl, le_rfl⟩)

theorem top (ne : x ≠ y) : Cheap x y z α β γ γ := .inr (.inr ⟨ne, le_rfl⟩)

variable {l : Hy ℝ}

private theorem first (hp : HasOrder p α) (hq : HasOrder q β) (hl : HasOrder l γ)
    (ne : y ≠ z) (le : α ≤ μ) : CanPay subpow p q l x y z (Npow (1.5 * μ)) := by
  have h : x = y ∨ z = x := by cases x <;> cases y <;> cases z <;> simp_all
  rcases h with h | rfl
  · exact .inl ⟨h, ne, (bern_order (hp.min hq)).le (Npow.order _) (by fees [le])⟩
  · exact .inr (.inr ⟨rfl, Ne.symm ne,
      (bern_order (hl.min hp)).le (Npow.order _) (by fees [le])⟩)

theorem pay (h : Cheap x y z α β γ μ)
    (hp : HasOrder p α) (hq : HasOrder q β) (hl : HasOrder l γ) :
    CanPay subpow p q l (!x) (!y) z (Npow (1.5 * μ)) := by
  rcases h with ⟨rfl, le⟩ | ⟨rfl, le⟩ | ⟨ne, le⟩
  · exact first hp hq hl (by cases y <;> decide) le
  · exact CanPay.roll (CanPay.roll (first hq hl hp (by cases x <;> decide) le))
  · exact CanPay.roll (first hl hp hq (by simpa using ne) le)

end Cheap

variable {J K C : Hy Type}
variable [∀ [UIdx], Fintype C] [Modest C]
variable {n : Family (Mask J)} {o : Family (Mask K)}
variable {w : Family (Wire I J K C)}

/-- Wire respects the assigned orientations. -/
abbrev Routing (w : Family (Wire I J K C)) (m : Family (Mask I)) (n : Family (Mask J))
    (o : Family (Mask K)) (x y : Bool) :=
  Ev (w.Oriented m n o x y)

theorem Routing.splice {l : Hy ℝ} (hw : Routing w m n o x y)
    (pay : Cheap x y z α β γ μ)
    (hp : HasOrder p α) (hq : HasOrder q β) (hl : HasOrder l γ) :
    Splice p q l w m x n y o z (Npow (1.5 * μ)) :=
  ⟨card_poly _, hw, pay.pay hp hq hl, Npow.tame _⟩

theorem Routing.cost (hw : Routing w m n o x y) (pay : Cheap x y z α β γ μ) :
    Splice (Npow α) (Npow β) (Npow γ) w m x n y o z (Npow (1.5 * μ)) :=
  hw.splice pay (Npow.order _) (Npow.order _) (Npow.order _)

theorem Routing.left : Routing Wire.leftUnit (mask true) m m true x :=
  .of_forall (Wire.leftUnit_oriented ..)

theorem Routing.right : Routing Wire.rightUnit m (mask true) m x true :=
  .of_forall (Wire.rightUnit_oriented ..)

theorem Routing.zip : Routing Wire.zip m n (m.prod n) x y :=
  .of_forall (Wire.zip_oriented ..)

theorem Routing.assoc : Routing Wire.assoc (m.prod n) o (m.prod (n.prod o)) x y :=
  .of_forall (Wire.assoc_oriented ..)

/-! ## Quadratic and cubic -/

variable [∀ [UIdx], Nonempty J] [∀ [UIdx], Nonempty K] [∀ [UIdx], Nonempty C]
variable {g : Family (P → J → Tensor)}

theorem MC.quad
    (hf : MC m x r α f a) (hg : MC n y s β g b)
    (hd : Background d) (hw : Routing w m n o x y)
    (mix : Mix r α s β t' γ) (pay : Cheap x y z α β γ μ) :
    MC o z t' γ
      (fun t => w.run (fun i j => Q d (f t i) (g t j)))
      (1.5 * μ + a + b + 2 * max α β) :=
  .of_bill ((hw.cost pay).quad mix hd hf.bill hg.bill) (Npow.order _)
    ((((Npow.order _).mul (Npow.order _)).mul (Npow.order _)).mul
      (sq_order ((Npow.order _).max (Npow.order _))))

section

variable {J' K' C' : Hy Type}
variable [∀ [UIdx], Nonempty J'] [∀ [UIdx], Nonempty K'] [∀ [UIdx], Nonempty C']
variable [∀ [UIdx], Fintype C'] [Modest C']
variable {g' : Family (P → J' → Tensor)}
variable {n' : Family (Mask J')} {o' : Family (Mask K')} {w' : Family (Wire K J' K' C')}
variable {y' z' : Bool}
variable {r' s' : Prop} {β' γ' μ' : ℝ}

theorem MC.cubic
    (hf : MC m x r α f a) (hg : MC n y s β g b) (hg' : MC n' y' s' β' g' c)
    (hd : Background d) (hw : Routing w m n o x y) (hw' : Routing w' o n' o' z y')
    (mix : Mix r α s β r' γ) (mix' : Mix r' γ s' β' t' γ')
    (pay : Cheap x y z α β γ μ) (pay' : Cheap z y' z' γ β' γ' μ') :
    MC o' z' t' γ'
      (fun t => w'.run (fun k j' => w.run (fun i j => T d (f t i) (g t j) (g' t j')) k))
      (1.5 * μ' + (1.5 * μ + a + b) + c + 2 * max (max α β) β') :=
  .of_bill ((hw.cost pay).cubic (hw'.cost pay') mix mix' hd hf.bill hg.bill hg'.bill) (Npow.order _)
    ((((Npow.order _).mul (((Npow.order _).mul (Npow.order _)).mul (Npow.order _))).mul
      (Npow.order _)).mul (sq_order (((Npow.order _).max (Npow.order _)).max (Npow.order _))))

end

/-! ## Angular gain -/

/-- Charges for a source at one effective frequency `α`. The raw
charge is `a`, improved is `b`. -/
structure Lamp (d : Hy Core) (m : Family (Mask I)) (x : Bool) (α : ℝ)
    (src cut : Family (P → I → Tensor)) (a b : ℝ) : Prop where
  raw : MC m x True α src a
  cost : 0 < α → MC m x True α cut (b - α)
  back : 0 < α → MC m x True α (fun t i => src t i - L d (cut t i)) b

namespace Lamp

variable {v v' : Family (P → I → Tensor)} {a' b' : ℝ}

theorem mono (h : Lamp d m x α f v a b) (ha : a ≤ a') (hb : b ≤ b') :
    Lamp d m x α f v a' b' :=
  ⟨h.raw.mono ha, fun p => (h.cost p).mono (by fees [hb]), fun p => (h.back p).mono hb⟩

theorem at_eq (h : Lamp d m x α f v a b)
    (ef : Ev (∀ t i, f t i = f' t i)) (ev : Ev (∀ t i, v t i = v' t i)) :
    Lamp d m x α f' v' a b :=
  ⟨h.raw.at_eq ef, fun p => (h.cost p).at_eq ev, fun p =>
    (h.back p).at_eq ((ef.and ev).mono (fun e _ _ => by rw [e.1, e.2]))⟩

theorem plus (h : Lamp d m x α f v a b) (k : MC m x True α f' c) :
    Lamp d m x α (fun t i => f t i + f' t i) v (max a c) (max b c) :=
  ⟨h.raw.plus k, fun p => (h.cost p).mono (by fees), fun p =>
    ((h.back p).plus k).at_eq (.of_forall fun [_] _ _ => by abel)⟩

theorem settle {s : ℕ} (h : Lamp d (mask false) true α f v a b)
    (ha : a + surcharge s α - dExp * α ≤ c) (hb : b + surcharge s α + sExp * α ≤ c) :
    Settled s α f v (fun t i => f t i - L d (v t i)) c :=
  .inr ⟨_, h.raw, ha, fun p => ⟨_, h.cost p, h.back p, hb⟩⟩

end Lamp

theorem Zone.strong (h : Zone α) (hp : HasOrder p α) : Division.Strong p :=
  Err.strong hp (by fees [h])

/-- Quadratic vertex charge at Bernstein exponent `μ` between waves
of frequencies `α β`, prices `a b`. -/
def charge (μ α β a b : ℝ) : ℝ :=
  1.5 * μ + (a - α) + (b - β) + 2 * max α β

/-- Angular gain for a wired quadratic between two waves.
Price of the source at effective frequency; improved price of source
minus L applied to the short response. -/
theorem MW.angle {z₀ : Plan} {δ : ℝ} {e : Family (Engine NoiseSlot)}
    (hf : MW d m x α f a) (hg : MW d n y β g b)
    (hp : HasOrder p α) (hq : HasOrder q β) (hα : Zone α) (hβ : Zone β)
    (k : Stage z₀ δ e d)
    (hw : Routing w m n o x y) (hj : Dyad j) (pay : Cheap x y z α β (level j) μ) :
    Lamp d o z (level j)
      (fun t l => lp j (w.run (fun i i' => Q d (f t i) (g t i')) l))
      (fun t => w.run (fun i i' => e.divide d p q j (f t i) (g t i')))
      (charge μ α β a b)
      (charge μ α β a b - min α (min β (level j))) := by
  have hf' := hf.wave.out hp
  have hg' := hg.wave.out hq
  simp only [@Setup.divide _ _ _ _ k.toSetup]
  rcases le_or_gt (rate j) 1 with low | hi
  · rw [level_full low] at pay ⊢
    have split := (hw.splice pay hp hq hj.order).prices k.angle k.bg
      (hα.strong hp) (hβ.strong hq) hj.scale hf' hg'
    have price := (((Npow.order (1.5 * μ)).mul (Npow.order (a - α))).mul
      (Npow.order (b - β))).mul (sq_order (hp.max hq))
    have gain := hp.min (hq.min hj.order)
    have large (h : 0 < rate j) := hj.order.high h hj.span.2
    exact {
      raw := .of_bill split.raw hj.order price
      cost h := .of_bill (split.cost (large h)) hj.order
        ((price.div (hj.order.mul gain)).congr (by fees unfolding [charge]))
      back h := .of_bill (split.error (large h)
        (hf.eqn.show_at hp ((Npow.order (a - α)).mul hp) (by fees))
        (hg.eqn.show_at hq ((Npow.order (b - β)).mul hq) (by fees))) hj.order (price.div gain)
    }
  · -- Beyond the hard frequency everything in the split is tiny.
    have hit : level j = 1 := min_eq_right hi.le
    rw [hit] at pay
    have raw := hf.wave.quad hg.wave k.bg hw (Span.one.mix hα.2 hβ.2) pay
    let B := k.angle
    have large := hj.order.high (by fees [hi]) hj.span.2
    have sep := (hp.max hq).lt hj.order (by fees [hi, hα, hβ])
    let F : Family (P → I → J → Tensor) :=
      fun t i l => z₀.divider.b d p q (dyFreq j) (f t i) (g t l)
    have cut (c : ℝ) : MC o z True (level j) (fun t => w.run (F t)) c := by
      refine .free hj.cap fun t l => ?_
      have bundle : CBundle True (dyFreq j) (w.run (F t) l) :=
        .hsum (univ_poly C) (fun _ _ => B.bundle k.bg (hα.strong hp) (hβ.strong hq) large
          (hf'.bundle ..) (hg'.bundle ..))
      refine ⟨bundle.low.reg, ?_⟩
      have near : w.run (F t) l ≋ ∑ _ : C, (0 : Tensor) :=
        .hsum (univ_poly C) (fun _ _ => B.tiny k.bg (hα.strong hp) (hβ.strong hq) large
          (hf'.bundle ..) (hg'.bundle ..) sep)
      simpa only [Finset.sum_const_zero] using near
    have lhs_free (c : ℝ) := ((cut (c - 2 * level j)).left k.bg).mono (b := c) (by fees)
    exact ⟨raw.lp_free hj hi, fun _ => cut _,
      fun _ => (raw.lp_free hj hi).sub (lhs_free _)⟩

/-! ## Low metric slots

They enter the pricing of the perturbative equation, and a number of
cubic prices. Collect this as paying a bass part — a sum of low-frequency
pieces. The source terms here use `MC` with slot index `Unit` (no noise).
-/

variable {δ : ℝ} {l : Family (P → Tensor)}
variable {π₀ : Plan} {e : Family (Engine NoiseSlot)} {U : Family (P → Parts)}

/-- Low slots for `α`. -/
def Bass (δ α : ℝ) (l : Family (P → Tensor)) : Prop :=
  ∃ (S : Hy (Finset ℕ)) (u : Family (ℕ → P → Tensor)), Few S ∧
    Ev (∀ t, (∑ i ∈ S, u i t) = l t) ∧
    ∀ i : Hy ℕ, Ev (i ∈ S) → ∃ β, β < α ∧
      MC (mask true) true True β (fun t (_ : Unit) => u i t) (slotFee δ β)

theorem Run.bass (h : Run π₀ δ e d U) (hp : HasOrder p β) (lt : β < α) :
    Bass δ α (fun t => Parts.through N p (U t)) :=
  ⟨_, fun i t => (U t).1 i, Few.inside _, .of_forall (fun [_] _ => inside_sum ..),
    fun i (hi : Inside p i) => ⟨_, (hi.le hp).trans_lt lt,
      .unit hi.dyad.span (fun t => strip_slot (h.batch t) hi.dyad)⟩⟩

theorem Run.bass_w (h : Run π₀ δ e d U) :
    Bass δ 1 (fun t => Parts.w N (U t)) :=
  h.bass knee_order (by fees)

theorem Run.bass_cool (h : Run π₀ δ e d U) (hα : Zone α) :
    Bass δ α (fun t => cool N (U t)) :=
  h.bass (Npow.order 0.39) (by fees [hα])

theorem Bass.enter (h : Bass δ α l)
    (hγ : Span γ) (S : Family (P → I → Tensor → Tensor))
    (add : ∀ [UIdx] t k l l', S t k (l + l') = S t k l + S t k l')
    (pay : ∀ (β : ℝ) (v : Family (P → Tensor)), β < α →
      MC (mask true) true True β (fun t (_ : Unit) => v t) (slotFee δ β) →
        MC m x r γ (fun t k => S t k (v t)) a) :
    MC m x r γ (fun t k => S t k (l t)) a := by
  obtain ⟨s, u, hs, e, hv⟩ := h
  refine (MC.sum (F := fun i t k => S t k (u i t)) hγ hs
    (fun i hi => let ⟨β, hβ, hi⟩ := hv i hi; pay β _ hβ hi)).at_eq ?_
  filter_upwards [e] with _ e t k
  rw [← e]
  let M : Tensor →+ Tensor := (AddMonoidHom.mk' (S t k) (add t k))
  exact (map_sum M _ _).symm

theorem MC.perturb (hf : MC m x r α f a) (hl : Bass δ α l) (hd : Background d) :
    MC m x r α (fun t i => Q d (l t) (f t i)) (a + 2 * α - 1 - δ) := by
  refine hl.enter hf.span (fun t i v => Q d v (f t i))
    (fun _ _ _ _ => by rw [map_add]; rfl) ?_
  intro β v lt hv
  have p := hv.quad hf hd .left (hf.span.right lt) .left
  simp only [Wire.leftUnit_run] at p
  exact p.mono (by fees [lt, hv.span])

theorem MC.couple (hf : MC m x r α f a) (hg : MC n y s β g b)
    (hl : Bass δ α l) (hd : Background d) (hw : Routing w m n o x y)
    (mix : Mix r α s β t' γ) (pay : Cheap x y z α β γ μ) :
    MC o z t' γ
      (fun t => w.run (fun i j => T d (l t) (f t i) (g t j)))
      (1.5 * μ + a + b + 2 * max α β - 1 - δ) := by
  refine hl.enter (Err.span mix.scale)
    (fun t k v => w.run (fun i j => T d v (f t i) (g t j)) k)
    (fun _ _ _ _ => by simp only [Wire.run, map_add, LinearMap.add_apply, Finset.sum_add_distrib]) ?_
  intro τ v lt hv
  have p := hv.cubic hf hg hd .left hw (hf.span.right lt) mix .left pay
  simp only [Wire.leftUnit_run] at p
  exact p.mono (by fees [lt, hv.span])

theorem MC.double (hf : MC m x r α f a) (hl : Bass δ α l) (hd : Background d) :
    MC m x r α (fun t i => T d (l t) (l t) (f t i)) (a + 2 * α - 2 - 2 * δ) := by
  refine MC.at_eq ?_ (.of_forall fun [_] _ _ => (T_rotate ..).symm)
  refine hl.enter hf.span (fun t i v => T d (l t) (f t i) v) (fun _ _ _ _ => map_add ..) ?_
  intro β v lt hv
  have p := hf.couple hv hl hd .right (hf.span.left lt) .right
  simp only [Wire.rightUnit_run] at p
  exact p.mono (by fees [lt, hv.span])

/-- Recover a wave from its perturbed equation. -/
theorem MW.of_motion (hl : Bass δ α l) (hd : Background d) (hδ : Delta δ) (ha : Zone α)
    (wave : MC m x True α f (a - α))
    (motion : MC m x True α (fun t i => move d (l t) (f t i)) a) :
    MW d m x α f a :=
  ⟨wave,
    (motion.sub (((wave.perturb hl hd).smul 2).mono (by fees [ha, hδ]))).at_eq
      (.of_forall fun [_] _ _ => add_sub_cancel_right ..)⟩

/-! ## Solving

Solution in the perturbed equation, including price of the residual.
`pose` takes a source to be canceled.
-/

def pose {K : Type} (e : Engine K) (d : Core) (l f : Tensor) := -e.solve d l f

/-- Solve at normalized price of the source. -/
structure Response (e : Family (Engine NoiseSlot)) (d : Hy Core) (l : Family (P → Tensor))
    (m : Family (Mask I)) (x : Bool) (α : ℝ) (f : Family (P → I → Tensor)) (a : ℝ) : Prop where
  wave : MW d m x α (fun t i => pose e d (l t) (f t i)) a
  due : MC m x True α (fun t i => f t i + move d (l t) (pose e d (l t) (f t i))) (a - 100)

namespace Stage

variable (h : Stage π₀ δ e d)
include h

theorem step (hl : Bass δ α l) (ha : Zone α) (hf : MC m x True α f a) :
    MW d m x α (fun t i => π₀.solve d (f t i)) a ∧
    MC m x True α (fun t i => miss d (π₀.solve d) (l t) (f t i)) (a - δ) := by
  obtain ⟨sol, err⟩ := h.solver.cost h.mem (wave_range (by fees [ha])) masked.isReal hf.bill.rbill
  have price := (Npow.order a).div (Npow.order α)
  have v : MC m x True α (fun t i => π₀.solve d (f t i)) (a - α) :=
    .of_bill sol (Npow.order _) price
  have u : MC m x True α (fun t i => L d (π₀.solve d (f t i)) - f t i) (a - α) :=
    .of_bill err (Npow.order _) price
  refine ⟨⟨v, ?_⟩, ?_⟩
  · exact ((u.mono (by fees [ha])).add hf).at_eq (.of_forall fun [_] _ _ => sub_add_cancel ..)
  · exact ((u.neg.minus ((v.perturb hl h.bg).smul 2)).mono (by fees [ha, h.delta])).at_eq
      (.of_forall fun [_] _ _ => by rw [neg_sub, sub_sub]; rfl)

theorem iterate (hl : Bass δ α l) (ha : Zone α) (hf : MC m x True α f a) (n : ℕ) :
    MW d m x α (fun t i => repair d (π₀.solve d) (l t) n (f t i)) a ∧
    MC m x True α (fun t i => miss d (repair d (π₀.solve d) (l t) n) (l t) (f t i))
      (a - n * δ) := by
  induction n generalizing f a with
  | zero =>
    simp only [miss_apply, repair_zero, map_zero, sub_zero, Nat.cast_zero, zero_mul]
    exact ⟨.zero hf.span, hf⟩
  | succ n ih =>
    obtain ⟨sol, err⟩ := h.step hl ha hf
    obtain ⟨sol', err'⟩ := ih err
    constructor
    · simp only [repair_succ]
      exact sol.add (sol'.mono (by fees [h.delta]))
    · simp only [miss_repair_succ, Nat.cast_succ, add_mul, one_mul]
      exact err'.mono (by fees)

theorem response (hl : Bass δ α l) (ha : Zone α) (hf : MC m x True α f a) :
    Response e d l m x α f a := by
  obtain ⟨sol, err⟩ := h.iterate hl ha hf π₀.steps
  constructor
  · exact sol.neg.at_eq (.of_forall fun [_] _ _ => by rw [pose, h.solve])
  · exact (err.mono (by fees [h.enough])).at_eq
      (.of_forall fun [_] _ _ => by rw [pose, h.solve, map_neg]; rfl)

end Stage

/-! ## Launch prices

Seed defect from the launch hypothesis has plenty of powers
to allow the use of the crude discount. The equation price on
the launched field even saves a power compared to the one asked,
available for the jump estimate. -/

theorem surcharge_le (n : ℕ) (hα : Span α) :
    surcharge n α ≤ 1.5 * α := by
  cases n <;> simp only [surcharge] <;> fees [hα]

theorem White.met {n : ℕ} (h : White True α f a) (le : a + 1.5 * α + sExp * α ≤ b) :
    Met n α f b :=
  ⟨_, h, by fees [le, surcharge_le n h.span]⟩

theorem launch_price : HasOrder (noiseWeight N / N) (-2.5) :=
  ((Npow.order (-1.5)).div Freq.order).congr (by fees)

theorem opposite (h : x ≠ y) : (!x) = y := by
  cases x <;> cases y <;> first | rfl | exact (h rfl).elim

namespace Run

variable (h : Run π₀ δ e d U)
include h

theorem signal (ne : x ≠ y) :
    MC (mask x) y True 1 (fun t => e.A N d (U t)) (-2.5) := by
  rw [← opposite ne]
  exact .of_bill (h.openEst.cost .wave _) Freq.order launch_price

theorem mass (ne : x ≠ y) :
    MC (mask x) y True 1 (fun t => e.μ N d (U t)) (-2.5) := by
  rw [← opposite ne]
  exact .of_bill (h.openEst.cost .mass _) Freq.order launch_price

theorem seed (ne : x ≠ y) :
    MC (mask x) y True 1 (fun t => e.seedBill N d (U t)) (-100) := by
  have a := h.signal ne
  have model := (((a.left h.bg).plus ((a.perturb h.bass_w h.bg).smul 2)).plus
    ((a.double h.bass_w h.bg).smul 3)).plus (h.mass ne)
  exact model.discount Count.noise
    (fun t i z => (h.one.defect (h.visit t).small i).val z) (by fees)

theorem payA : Met 1 1 (fun t => e.seedBill N d (U t)) (target δ) :=
  White.met (h.seed (by decide)) (by fees [h.delta])

theorem motion (ne : x ≠ y) :
    MC (mask x) y True 1
      (fun t i => move d (Parts.w N (U t)) (e.A N d (U t) i)) (-2.5) := by
  refine ((((h.seed ne).minus (h.mass ne)).minus
    (((h.signal ne).double h.bass_w h.bg).smul 3)).mono (by fees [h.delta])).at_eq
    (.of_forall fun [_] t i => ?_)
  exact (congrArg (· - _) (add_sub_cancel_right ..)).trans (add_sub_cancel_right ..)

theorem launch_eqn (ne : x ≠ y) :
    MC (mask x) y True 1 (fun t i => L d (e.A N d (U t) i)) (-1.5 - δ) :=
  (((h.motion ne).minus (((h.signal ne).perturb h.bass_w h.bg).smul 2)).mono
    (by fees [h.delta])).at_eq (.of_forall fun [_] _ _ => add_sub_cancel_right ..)

theorem A (ne : x ≠ y) : MW d (mask x) y 1 (fun t => e.A N d (U t)) (-1.5) :=
  ⟨(h.signal ne).mono (by fees), (h.launch_eqn ne).mono (by fees [h.delta])⟩

theorem lead : Lead d 1 (fun t => e.A N d (U t)) (-1.5) :=
  h.A (by decide)

theorem jump (ne : x ≠ y) :
    MW d (mask x) y 1 (fun t i => e.A N d (U t) i - e.A N d 0 i) (-1.5 - δ) where
  wave := by
    rw [← opposite ne]
    refine (MC.of_bill (h.openEst.jump .wave x) Freq.order
      ((launch_price.mul (Npow.order (-δ))).congr (by fees))).at_eq
      (.of_forall fun [_] t i => ?_)
    simp only [Engine.A, map_zero]
    rfl
  eqn := ((h.launch_eqn ne).sub (h.zero.launch_eqn ne)).at_eq
    (.of_forall fun [_] _ _ => (map_sub ..).symm)

theorem shift (ne : x ≠ y) :
    MW d (mask x) y 1 (fun t i => e.A N d (U t) i - (e.troupe d).wave 0 i) (-1.5 - δ) := by
  simpa only [Engine.A, map_zero] using h.jump ne

end Run

/-! ## Critical interactions with A

Here is the promised fusion rule. For the second slot of an
interaction, `criticalRate` distinguishes the cases of full contraction
versus remaining noise prices; its affine function of the frequency
exponent in the latter case is sufficient over the whole zone. -/

theorem critical_test {s : ℕ} (hδ : Delta δ) (hα : Zone α) (lo : 0 ≤ β) (hi : β ≤ 1)
    (cost : a ≤ criticalRate s α) :
    charge α 1 α (-1.5) a + surcharge s β - dExp * β ≤ target δ ∧
    charge α 1 α (-1.5) a - min 1 (min α β) + surcharge s β + sExp * β ≤ target δ := by
  cases s <;> simp only [criticalRate] at cost <;> simp only [surcharge] <;>
    fees [hδ, hα, lo, hi, cost] unfolding [charge, soloRate, finalRate]

theorem Run.fusion (h : Run π₀ δ e d U) : Fusion d δ e U := by
  intro J I C _ _ _ _ _ _ _ _ _ w m n q α a f hw hq hα hf cost
  exact {
    subset := .of_forall fun [_] => Finset.empty_subset _
    rough := ⟨_, h.lead.wave.quad hf.wave h.bg hw (Span.one.mix le_rfl hα.2) .right⟩
    meet := fun mem => (ev_const.mp (mem.mono (fun hi => Finset.notMem_empty _ hi))).elim
    settle hj _ hi := by
      have lamp := h.lead.angle hf Freq.order hq .one hα h.toStage hw hj .right
      rw [level_full hi] at lamp
      have test := critical_test h.delta hα hj.span.1 hi cost
      exact lamp.settle test.1 test.2
  }

/-! ## The quadratic wave Z

Proper price `-1.5 - α` at effective frequency `α`; if noise
directions mixed, price `-2.5`. These are **normalized** wave
prices, with equation after offsetting the quadratic term.
The proof uses a common allowance for the two cases.

By contrast the cubic part of the pair source can be paid either
way without recourse to angular gain.
-/

theorem Cheap.pair (ne : x ≠ z ∨ y ≠ z) :
    Cheap (!x) (!y) z 1 1 α 1 := by
  rcases ne with h | h
  · rw [opposite h]
    exact .right
  · rw [opposite h]
    exact .left

theorem proper (ne : x ≠ y) : x ≠ z ∨ y ≠ z :=
  or_iff_not_imp_left.mpr fun h k => ne ((not_ne_iff.mp h).trans k.symm)

theorem level_le_one (j : Hy ℕ) : level j ≤ 1 := min_le_right ..

theorem Dyad.inactive (hj : Dyad j) (low : ¬ Active j) (hi : rate j ≤ 1) : rate j ≤ 0.46 := by
  rcases hj.split.resolve_left low with le|ge
  · exact le
  · fees [hi, ge]

/-- Fee allowance with noise directions x,y and spatial direction z. -/
structure PairFee (x y z : Bool) (α a : ℝ) : Prop where
  ne : x ≠ z ∨ y ≠ z
  crude : -2.5 ≤ a
  vertex : ∃ μ, Cheap (!x) (!y) z 1 1 α μ ∧
    charge μ 1 1 (-1.5) (-1.5) ≤ -1.5 ∧
    charge μ 1 1 (-1.5) (-1.5) - min 1 (min 1 α) ≤ a

theorem PairFee.basic (ne : x ≠ z ∨ y ≠ z) :
    PairFee x y z (level j) (-1.5 - level j) :=
  ⟨ne, by fees [level_le_one j], _, .pair ne,
    by fees [level_le_one j] unfolding [charge]⟩

theorem PairFee.mixed (ne : x ≠ y) : PairFee x y z (level j) (-2.5) :=
  ⟨proper ne, le_rfl, _, .top (by simpa using ne),
    by fees [level_le_one j] unfolding [charge]⟩

section

variable {K' : Type} (op : Engine K') (r₀ : ℝ) (d₀ : Core) (u₀ : Parts)

def Engine.zQuad (k : K' × K') :=
  Q d₀ (op.A r₀ d₀ u₀ k.1) (op.A r₀ d₀ u₀ k.2)

def Engine.zCube (k : K' × K') :=
  (3 : ℝ) • T d₀ (Parts.w r₀ u₀) (op.A r₀ d₀ u₀ k.1) (op.A r₀ d₀ u₀ k.2)

end

namespace Run

variable (h : Run π₀ δ e d U)
include h

theorem front (x : Bool) :
    MW d (mask x) (!x) 1 (fun t => e.A N d (U t)) (-1.5) :=
  h.A (by cases x <;> decide)

theorem pair_cube (ne : x ≠ z ∨ y ≠ z) :
    MC (mask2 x y) z False 1 (fun t => e.zCube N d (U t)) (-2.5) := by
  have v := (h.front x).wave.couple (h.front y).wave h.bass_w h.bg .zip
    (Span.one.mix le_rfl le_rfl) (.pair ne)
  simp only [Wire.zip_run] at v
  exact (v.smul 3).mono (by fees [h.delta])

theorem pair_raw (ne : x ≠ z ∨ y ≠ z) :
    MC (mask2 x y) z False 1 (fun t => e.pairLoad N d (U t)) (-1.5) := by
  have v := (h.front x).wave.quad (h.front y).wave h.bg .zip
    (Span.one.mix le_rfl le_rfl) (.pair ne)
  simp only [Wire.zip_run] at v
  exact (v.plus (h.pair_cube ne)).mono (by fees)

theorem pair_quad (hj : Dyad j) (price : PairFee x y z (level j) a) :
    Lamp d (mask2 x y) z (level j)
      (fun t k => lp j (e.zQuad N d (U t) k))
      (fun t k => -e.zShort N d (U t) j k) (-1.5) a := by
  obtain ⟨μ, fee, raw, back⟩ := price.vertex
  have v := (h.front x).angle (h.front y) Freq.order Freq.order .one .one h.toStage .zip hj fee
  simp only [Wire.zip_run] at v
  simp only [Engine.zShort, neg_neg]
  exact v.mono raw back

theorem pair_lamp (hj : Dyad j) (price : PairFee x y z (level j) a) :
    Lamp d (mask2 x y) z (level j)
      (fun t k => lp j (e.pairLoad N d (U t) k))
      (fun t k => -e.zShort N d (U t) j k) (-1.5) a :=
  (((h.pair_quad hj price).plus ((h.pair_cube price.ne).lp_cap hj)).mono
    (by fees) (by fees [price.crude])).at_eq
    (.of_forall fun [_] _ _ => (map_add ..).symm)
    (.of_forall fun [_] _ _ => rfl)

theorem short (hj : Active j) (price : PairFee x y z (level j) a) :
    MC (mask2 x y) z True (level j) (fun t => e.zShort N d (U t) j) (a - level j) :=
  ((h.pair_quad hj.dyad price).cost hj.loud.1).neg.at_eq
    (.of_forall fun [_] _ _ => neg_neg _)

theorem z_response (hj : Active j) (price : PairFee x y z (level j) a) :
    Response e d (fun t => cool N (U t)) (mask2 x y) z (level j)
      (fun t => e.zLoad N d (U t) j) a := by
  have bass := h.bass_cool hj.zone
  apply h.response bass hj.zone
  refine (((h.pair_lamp hj.dyad price).back hj.loud.1).add
    ((((h.short hj price).perturb bass h.bg).smul 2).mono (by fees [h.delta, hj.zone]))).at_eq
    (.of_forall fun [_] t k => ?_)
  rw [map_neg, sub_neg_eq_add, add_assoc]
  rfl

theorem long (hj : Active j) (price : PairFee x y z (level j) a) :
    MW d (mask2 x y) z (level j) (fun t => e.zLong N d (U t) j) a :=
  (h.z_response hj price).wave

theorem Z (hj : Active j) (price : PairFee x y z (level j) a) :
    MC (mask2 x y) z True (level j) (fun t => e.Z N d (U t) j) (a - level j) :=
  (h.short hj price).add (h.long hj price).wave

theorem z_bill (hj : Active j) (price : PairFee x y z (level j) a)
    (hp : HasOrder p a) :
    QuadraticBill d (fun t => e.master N d (U t)) j (mask2 x y) z p := by
  have src : MC (mask2 x y) z True (level j)
      (fun t k => L d (e.Z N d (U t) j k) + lp j (e.zQuad N d (U t) k)) a := by
    refine (((h.pair_quad hj.dyad price).back hj.loud.1).add
      (h.long hj price).eqn).at_eq (.of_forall fun [_] t k => ?_)
    rw [map_neg, sub_neg_eq_add, Engine.Z, map_add, add_assoc]
    exact add_comm ..
  exact ⟨(h.Z hj price).show_at hj.order (hp.div hj.order) le_rfl, src.show_at hj.order hp le_rfl⟩

theorem z_due (hj : Active j) :
    Met 2 (level j) (fun t => (e.zCurrent N d (U t)).due j) (target δ) := by
  have v := (h.z_response hj (PairFee.basic
    (x := false) (y := false) (z := true) (by decide))).due
  refine White.met (v.at_eq (.of_forall fun [_] t k => ?_)) (by fees [hj.zone, h.delta])
  change _ = lp j _ + move _ _ (e.Z N d (U t) j k)
  rw [Engine.Z, map_add, ← add_assoc]
  rfl

theorem payZ :
    Covered d 2 (fun t => e.zCurrent N d (U t)) (active N) (target δ) where
  subset := .of_forall fun [_] => active_subset _
  rough := ⟨_, h.pair_raw (x := false) (y := false) (z := true) (by decide)⟩
  meet hj := h.z_due hj
  settle hj lo hi := by
    have small := hj.inactive lo hi
    have v := h.pair_lamp hj (PairFee.basic (x := false) (y := false) (z := true) (by decide))
    rw [level_full hi] at v
    refine Lamp.settle (s := 2) v ?_ ?_ <;>
      simp only [surcharge] <;> fees [small, h.delta, hj.span]

theorem zHigh (ne : x ≠ z ∨ y ≠ z) :
    MC (mask2 x y) z False 1 (fun t => e.zHigh N d (U t)) (-3.5 + 2 * gap) :=
  .sum .one Few.upper fun j (hj : Upper j) =>
    ((h.short hj.active (.basic ne)).wide .one hj.active.zone.2).mono (by fees [hj.ge])

end Run

/-! ## The cubic wave V

First, the source at either degree gets proper-mask price
`-2.5 + 3 * gap`, enough also for reading out the low part. For
first degree we contract across cubic child pairs, and we also need an
irreducible estimate for the all-out mask that will exploit cancellation
of the mass.
-/

/-- Retain one free noise and contract two others. -/
def cubicWire {K' : Type} : Wire (K' × K') K' K' K' :=
  ⟨K', Unit, .refl _, .punitProd _, .prodPUnit _⟩

theorem Routing.cubicWire :
    Routing (cubicWire (K' := I)) (mask2 (!x) x) (mask (!x)) (mask (!x)) x x :=
  .of_forall ⟨_, mask false, x, rfl, rfl, rfl, fun _ => rfl⟩

theorem MC.cross12 [∀ [UIdx], Fintype I]
    {F : Family (P → I → I × I → Tensor)}
    (ha : Span α) (h : ∀ u : Bool, MC m x r α (fun t => (wire12₁ u).run (F t)) a) :
    MC m x r α (fun t => cross12₁ (F t)) a :=
  (MC.fsum ha h).at_eq (.of_forall fun [_] _ _ => by rw [cross12₁_eq, Finset.sum_apply])

variable {v : Bool}

/-- Orientation for a degree-two child. -/
theorem split_pair (ne : v ≠ z ∨ x ≠ z ∨ y ≠ z) :
    ∃ i, (x ≠ i ∨ y ≠ i) ∧
      Cheap (!v) i z 1 1 1 1 ∧ Cheap i (!v) z 1 1 1 1 := by
  rcases ne with ne | ne
  · rw [opposite ne]
    exact ⟨!x, .inl (by simp), .right, .left⟩
  · exact ⟨_, ne, .left, .right⟩

theorem Mix.one : Mix r 1 s 1 False 1 := Span.one.mix le_rfl le_rfl

namespace Run

variable (h : Run π₀ δ e d U)
include h

theorem p3 (ne : x ≠ z ∨ y ≠ z ∨ v ≠ z) :
    MC (mask3 x y v) z False 1 (fun t => e.p3 N d (U t)) (-2.5 + 3 * gap) := by
  obtain ⟨_, hi, ci, _⟩ := split_pair ne
  have kick := (h.front x).wave.quad (h.zHigh hi) h.bg .zip Mix.one ci
  obtain ⟨_, hj, _, cj⟩ := split_pair (or_comm.mp (or_assoc.mpr ne))
  have triple := (h.front x).wave.cubic (h.front y).wave (h.front v).wave
    h.bg .zip .assoc Mix.one Mix.one (.pair hj) cj
  simp only [Wire.zip_run, Wire.assoc_run] at kick triple
  exact (triple.plus (kick.smul 2)).mono (by fees)

theorem p1 (ne : y ≠ x) :
    MC (mask y) x False 1 (fun t => e.p1 N d (U t)) (-2.5 + 3 * gap) := by
  obtain rfl := opposite (Ne.symm ne)
  have a := (h.A ne).wave
  have kick : MC (mask (!x)) x False 1
      (fun t => cross12₁ (e.kick N d (U t))) (-2.5 + 3 * gap) := by
    apply MC.cross12 .one
    intro u
    exact (a.quad (h.zHigh (proper (by simp))) h.bg
      (.of_forall (wire12₁_oriented u x)) Mix.one .right).mono (by fees)
  have triple := a.cubic (h.front x).wave a h.bg .zip .cubicWire Mix.one Mix.one .right .right
  simp only [Wire.zip_run] at triple
  exact (((triple.smul 3).plus (kick.smul 2)).minus ((h.mass ne).loose)).mono (by fees)

end Run

theorem upper_eq : Ev (upper N = Divider.upper N) := by
  filter_upwards [ord_le (Npow.order 0.46) knee_order (by fees)] with _ h
  ext i
  simp only [Divider.upper, Finset.mem_filter, mem_upper, mem_active]
  exact ⟨fun ⟨⟨a,_,b⟩,c⟩ => ⟨a,c,b⟩, fun ⟨a,c,b⟩ => ⟨⟨a,h.trans c.le,b⟩,c⟩⟩

/-- The first-chaos source is exactly the quantity treated by the
mass cancellation theorem. -/
theorem Run.cubic_one (h : Run π₀ δ e d U) :
    Ev (∀ t, e.p1 N d (U t) = Mass.cubicOne d (π₀.divider.agg N d)
      (e.A N d (U t)) (e.μ N d (U t))) := by
  filter_upwards [upper_eq] with _ up t
  have high (i j) :
      e.zHigh N d (U t) (i,j) =
      -π₀.divider.agg N d (e.A N d (U t) i) (e.A N d (U t) j) := by
    simp only [Engine.zHigh, Engine.zShort, up, h.divide, Divider.agg_apply,
      Finset.sum_neg_distrib]
  funext k
  rw [Engine.p1, Mass.cubicOne, cross12₁, ← Finset.sum_add_distrib, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply congrArg (· - _)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Engine.triple, T_rotate, Engine.kick, Engine.kick, high, high,
    ← map_add, ← neg_add, map_neg, smul_neg]
  rfl

namespace Run

variable (h : Run π₀ δ e d U)
include h

theorem p1_hs [Mass.FirstTheory] :
    MC (mask true) true False 1 (fun t => e.p1 N d (U t)) (-1 - theta / 8) := by
  obtain ⟨s, hs, plane⟩ := h.matched
  have white := h.p1 (x := true) (y := false) (by decide)
  have cancel := Mass.FirstTheory.cancel (P := P)
    (A := fun t => e.A N d (U t)) (μ := fun t => e.μ N d (U t))
    (B := π₀.divider.agg N d)
    h.bg hs (h.angle.smooth h.bg) (h.angle.approximates h.bg)
    (card_poly _) ((h.signal (by decide)).out Freq.order)
    (fun t => plane _ (h.visit t).strong (h.visit t).gradient)
    (fun t i => ((white.congr (h.cubic_one.mono fun e => funext e)).out Freq.order).bundle t i)
  exact (MC.of_bill cancel Freq.order (Npow.order _)).congr
    (h.cubic_one.mono fun e => (funext e).symm)

theorem v_response (hf : MC m x False 1 f a) (hj : Active j) :
    Response e d (fun t => cool N (U t)) m x (level j) (fun t i => lp j (f t i)) a :=
  h.response (h.bass_cool hj.zone) hj.zone (hf.lp_cap hj.dyad)

theorem v_cover {s : ℕ} (hf : White False 1 f (-2.5 + 3 * gap)) :
    Covered d s (fun t =>
      ⟨f t, (fun j i => move d (cool N (U t)) (pose e d (cool N (U t)) (lp j (f t i)))),
        fun _ _ => 0⟩) (active N) (target δ) where
  subset := .of_forall fun [_] => active_subset _
  rough := ⟨_, hf⟩
  meet (hj : Active _) := White.met (h.v_response hf hj).due (by fees [hj.zone, h.delta])
  settle hj lo hi := .inl (White.met (hf.lp hj) (by fees [hj.inactive lo hi, h.delta]))

theorem V1 (hj : Active j) (ne : x ≠ y) :
    MW d (mask x) y (level j) (fun t => e.V1 N d (U t) j) (-2.5 + 3 * gap) :=
  (h.v_response (h.p1 ne) hj).wave

theorem V1_hs [Mass.FirstTheory] (hj : Active j) :
    MW d (mask true) true (level j) (fun t => e.V1 N d (U t) j) (-1 - theta / 8) :=
  (h.v_response h.p1_hs hj).wave

theorem V3 (hj : Active j) (ne : x ≠ z ∨ y ≠ z ∨ v ≠ z) :
    MW d (mask3 x y v) z (level j) (fun t => e.V3 N d (U t) j) (-2.5 + 3 * gap) :=
  (h.v_response (h.p3 ne) hj).wave

theorem payV1 : Covered d 1 (fun t => e.vCurrent1 N d (U t)) (active N) (target δ) :=
  h.v_cover (h.p1 (by decide))

theorem payV3 : Covered d 3 (fun t => e.vCurrent3 N d (U t)) (active N) (target δ) :=
  h.v_cover (h.p3 (x := false) (y := false) (v := false) (by decide))

end Run

end

/-! ## Insertion

For H, we can insert a lower piece at an arbitrary wire and
get a charge for its wave, equation and debt. Sum afterward.

For W the lower pieces themselves are the simple end of a wire.
-/

section

variable [Freq] {P : Hy Type} [∀ [UIdx], Nonempty P]
variable {α a b : ℝ} {x y z : Bool}

local notation "K" => NoiseSlot

/-- Wave at a price and debt charged one order lower. -/
structure NoteFee {I : Hy Type} (d : Hy Core) (m : Family (Mask I)) (x : Bool)
    (v bill : Family (P → I → Tensor)) (a : ℝ) : Prop where
  wave : MW d m x 1 v a
  cost : MC m x True 1 bill (a - 1)

variable [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI] [LPAPI] [ExchangeAPI] [MaskTheory]
variable {π₀ : Plan} {δ : ℝ} {e : Family (Engine NoiseSlot)} {d : Hy Core} {U : Family (P → Parts)}

-- Internal steps use common package hypotheses.

set_option linter.unusedSectionVars false

namespace NoteFee

variable {I : Hy Type} {m : Family (Mask I)} {v v' f f' : Family (P → I → Tensor)}

theorem mono (h : NoteFee d m x v f a) (le : a ≤ b) : NoteFee d m x v f b :=
  ⟨h.wave.mono le, h.cost.mono (by fees [le])⟩

theorem at_eq (h : NoteFee d m x v f a)
    (ev : Ev (∀ t i, v t i = v' t i)) (ef : Ev (∀ t i, f t i = f' t i)) :
    NoteFee d m x v' f' a :=
  ⟨h.wave.at_eq ev, h.cost.at_eq ef⟩

theorem lower {V F : Family (ℕ → P → I → Tensor)}
    (h : ∀ j : Hy ℕ, Lower j → NoteFee d m x (V j) (F j) a) :
    NoteFee d m x (fun t i => ∑ j ∈ lower N, V j t i) (fun t i => ∑ j ∈ lower N, F j t i) a :=
  ⟨.sum .one .lower (fun j hj => (h j hj).wave), .sum .one .lower (fun j hj => (h j hj).cost)⟩

theorem fsum {J : Type} [Fintype J] {V F : Family (J → P → I → Tensor)}
    (h : ∀ j : J, NoteFee d m x (V j) (F j) a) :
    NoteFee d m x (fun t i => ∑ j, V j t i) (fun t i => ∑ j, F j t i) a :=
  ⟨.fsum .one (fun j => (h j).wave), .fsum .one (fun j => (h j).cost)⟩

theorem met [∀ [UIdx], Nonempty I] {n : ℕ} (h : NoteFee d (mask false) true v f a) (hδ : Delta δ)
    (le : a ≤ -2.1) :
    Met n 1 f (target δ) :=
  White.met h.cost (by fees [le, hδ])

end NoteFee

/-! ### Differentiated bounds -/

variable {I C : Hy Type}
variable [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I] [Modest I]
variable [∀ [UIdx], Fintype C] [∀ [UIdx], Nonempty C] [Modest C]

theorem stable_slot (k : Family NoiseSlot) (u : Hy (V 4)) (a : ℝ) :
    Stable subpow (fun v : Family (NoiseSlot → Tensor) => ‖v k u‖ ≲ₛ Npow a) where
  zero := by simp only [Pi.zero_apply, norm_zero]; exact .zero
  congr h e := Budget.Bound.trans
    (.of_ev_eq (e.mono fun e => congrArg (fun v => ‖v k u‖) e.symm)) h
  add h h' := Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (h.add h')
  smul h v := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    fgrow [h, v]

theorem Run.defect_small (h : Run π₀ δ e d U) (t : Family P) {v : Hy Tensor}
    (hv : Crest False (1 - gap) v (-1 - δ)) (k : Family NoiseSlot) (u : Hy (V 4)) :
    ‖linDiff ((e.troupe d).defect d) (controls N (U t)) (v, 0) k u‖ ≲ₛ Npow (-500) := by
  refine (stable_slot k u _).linDiff (h.exact.mono fun e => e.poly_defect d) (fun c => ?_)
  have shift : Troupe.Small δ (controls N (U t) + c • (v, 0)) := by
    simpa only [Prod.smul_mk, smul_zero] using (h.visit t).shift hv c
  exact (h.one.defect shift k).val u

section
variable {I' C' K' : Type} [Fintype C']

/-- Wired derivative of a generic field. -/
def dIns (f : Seed → K' → Tensor) (u : Seed)
    (w : Wire K' (K' × K') I' C') (v : K' × K' → Tensor) :=
  w.run fun k j => linDiff f u (v j, 0) k

end

variable {o : Family (Mask I)} {m : Family (Mask (NoiseSlot × NoiseSlot))}
variable {w : Family (Wire NoiseSlot (NoiseSlot × NoiseSlot) I C)}
variable {v : Family (P → NoiseSlot × NoiseSlot → Tensor)}

theorem Run.initial_discount (h : Run π₀ δ e d U)
    (hI : Count I 40) (hC : Count C 12)
    (hv : ∀ (t : Family P) (k : Family (K × K)), Crest False (1-gap) (v t k) (-1-δ))
    {a : ℝ}
    (g : MC o z True 1
      (fun t => dIns ((e.troupe d).defect d) (controls N (U t)) w (v t)) a) :
    MC o z True 1
      (fun t => dIns ((e.troupe d).defect d) (controls N (U t)) w (v t)) (-100) := by
  refine g.discount (a := -488) hI (fun t i u => ?_) (by fees)
  simp only [dIns, Wire.run, Finset.sum_apply]
  refine Budget.Bound.trans (GRel.norm_hsum_const (fun _ _ => h.defect_small t (hv t _) _ _)) ?_
  simp only [Finset.card_univ]
  exact (Budget.Bound.mul hC (.refl _)).trans
    (((Npow.order _).mul (Npow.order _)).le (Npow.order _) (by fees))

/-- Vertex allowance at the insertion, with spatial orientations
`!x` (A-child), `y` (variation input), `z` (output).
Input at frequency `α`, cost `a`; output normalized price `b`. -/
structure Strike (x y z : Bool) (α a b : ℝ) : Prop where
  soft : a + 1.5 * α ≤ -1.1
  low : -4 ≤ b
  cost :
    (x ≠ z ∧ a - 0.5 + 1.5 * α ≤ b) ∨
    (x = z ∧ y = z ∧ a + 1 ≤ b)

def toll (x z : Bool) (α : ℝ) := if x = z then (1 : ℝ) else α

namespace Strike

theorem proper (s : Strike x y z α a b) : x ≠ z ∨ (!y) ≠ z := by
  rcases s.cost with h|⟨_,rfl,_⟩
  · exact .inl h.1
  · exact .inr (by simp)

theorem cheap (s : Strike x y z α a b) : Cheap (!x) y z 1 α 1 (toll x z α) := by
  rcases s.cost with ⟨ne,_⟩|⟨eq,rfl,_⟩
  · rw [toll, ite_eq_right ne, opposite ne]; exact .right
  · rw [toll, ite_eq_left eq]; exact .left

theorem price (s : Strike x y z α a b) : a - 0.5 + 1.5 * toll x z α ≤ b := by
  rcases s.cost with ⟨ne,g⟩|⟨eq,_,g⟩
  · rwa [toll, ite_eq_right ne]
  · rw [toll, ite_eq_left eq]; fees [g]

end Strike

theorem factor_order :
    HasOrder (Troupe.insertionFactor N (Npow α) x z) (1.5 * toll x z α) := by
  by_cases hx : x = z
  · simp only [Troupe.insertionFactor, toll, ite_eq_left hx]
    exact bern_order Freq.order
  · simp only [Troupe.insertionFactor, toll, ite_eq_right hx]
    exact bern_order (Npow.order _)

namespace Run

variable (h : Run π₀ δ e d U)
include h

theorem d_field (hw : Routing w (mask x) m o (!x) y)
    (ha : α ≤ 1 - gap) (hv : MC m y True α v a) (s : Strike x y z α a b)
    (r : PartRole) :
    MC o z True 1 (fun t => dIns ((e.troupe d).field r) (controls N (U t)) w (v t)) (b - 1) := by
  have price := h.openEst.insertion r (card_poly _) (card_poly _) (card_poly _)
    hw s.proper hv.loose.bill ((Npow.order _).le knee_order ha)
  refine ((MC.of_bill price Freq.order
    (((Npow.order (-1.5)).mul (Npow.order _)).mul factor_order)).mono
    (by fees [s.price])).at_eq ?_
  filter_upwards [h.exact] with _ g t i
  simp only [dIns, g.diff_slot]

end Run

theorem MC.rebate {d' : ℝ} {f g defect : Family (P → I → Tensor)}
    (hg : MC o z True 1 g b) (hf : MC o z True 1 f a)
    (e : Ev (∀ t i, f t i = defect t i - g t i))
    (le : d' ≤ b)
    (step : MC o z True 1 defect (max a b) → MC o z True 1 defect d') :
    MC o z True 1 f b :=
  (((step ((hf.plus hg).at_eq (e.mono fun e t i =>
    (congrArg (· + _) (e t i)).trans (sub_add_cancel ..)))).mono le).sub hg).at_eq
    (e.mono fun e t i => (e t i).symm)

namespace Run

variable (h : Run π₀ δ e d U)
include h

/-- Insert a variation at any routed wire, paying for the wave,
equation and debt. Key bookkeeping: the insertion factor is like
paying Bernstein at a vertex. The output normalized price thus
also covers the coupling to cancel (`carry`); but the equation plus
twice that coupling can be paid for one order less! Use `force_eq`.
We first get a rough price and then, to discount the defect term,
use the individual differentiated bound with many powers to spare;
count spatial and cable/label prices crudely here. -/
theorem fire
    (hI : Count I 40) (hC : Count C 12)
    (hw : Routing w (mask x) m o (!x) y)
    (ha : α ≤ 1 - gap) (hv : MC m y True α v a) (s : Strike x y z α a b) :
    NoteFee d o z
      (fun t => e.pulse N d (U t) w (v t))
      (fun t => e.force N d (U t) w (v t)) b := by
  have pulse : MC o z True 1 (fun t => e.pulse N d (U t) w (v t)) (b-1) :=
    h.d_field hw ha hv s .wave
  have mass := h.d_field hw ha hv s .mass
  have mix : Mix True 1 True α True 1 := Span.one.left (by fees [ha])
  have signal := (h.front x).wave
  have carry : MC o z True 1 (fun t i => (2 : ℝ) • e.carry N d (U t) w (v t) i) b :=
    ((signal.quad hv h.bg hw mix s.cheap).smul 2).mono (by fees [s.price, ha])
  have rough : MC o z True 1 (fun t => e.force N d (U t) w (v t)) (b+1) :=
    (((pulse.left h.bg).plus ((pulse.perturb h.bass_w h.bg).smul 2)).plus carry).mono
      (by fees [h.delta])
  have extra := mass.add
    (((pulse.double h.bass_w h.bg).smul 3).mono (by fees [h.delta]))
  have both := extra.add
    (((signal.couple hv h.bass_w h.bg hw mix s.cheap).smul 6).mono
      (by fees [h.delta, ha, s.price]))
  have debt : MC o z True 1 (fun t => e.force N d (U t) w (v t)) (b-1) := by
    refine both.rebate rough ?_ (by fees [s.low])
      (h.initial_discount hI hC (v := v) (w := w) (fun t i =>
        ((hv.strip t i).crest.wide knee_span ha).mono (by fees [s.soft, h.delta])))
    filter_upwards [h.exact] with _ g t i
    exact (e.force_eq N d (U t) g w (v t) i).trans (by rw [sub_sub, sub_sub, add_assoc]; rfl)
  exact ⟨.of_motion h.bass_w h.bg h.delta .one pulse
    (((debt.mono (by fees)).sub carry).at_eq (.of_forall fun [_] _ _ => add_sub_cancel_right ..)),
    debt⟩

variable {i j : Bool}

theorem fire_lower (hI : Count I 40) (hC : Count C 12)
    (hw : Routing w (mask x) (mask2 i j) o (!x) y)
    (pay : ∀ k : Hy ℕ, Lower k →
      ∃ a, PairFee i j y (level k) a ∧ Strike x y z (level k) (a - level k) b) :
    NoteFee d o z
      (fun t => e.pulse N d (U t) w (e.r N d (U t)))
      (fun t => e.force N d (U t) w (e.r N d (U t))) b :=
  (NoteFee.lower (fun k hk =>
    let ⟨_, price, strike⟩ := pay k hk
    h.fire hI hC hw hk.le (h.Z hk.active price) strike)).at_eq
      (h.exact.mono fun g _ _ => (e.pulse_sum _ _ _ g ..).symm)
      (h.exact.mono fun g _ _ => (e.force_sum _ _ _ g ..).symm)

/-- Third-chaos price, for either choice of orientation. -/
theorem h_third (y : Bool)
    (pay : ∀ k : Hy ℕ, Lower k →
      ∃ a, PairFee i j y (level k) a ∧ Strike x y z (level k) (a - level k) b) :
    NoteFee d (mask3 x i j) z (fun t => e.H3 N d (U t)) (fun t => e.hBill3 N d (U t)) b :=
  (h.fire_lower ((Count.noise.prod (Count.noise.prod Count.noise)).mono (by fees))
    (Count.unit.mono (by fees)) .zip pay).at_eq
    (h.exact.mono fun g t _ => congrFun (e.H3_eq _ _ _ g).symm _)
    (h.exact.mono fun g t _ => congrFun (e.hBill3_eq _ _ _ g).symm _)

theorem H3 (i j : Bool) (ne : x ≠ z) :
    NoteFee d (mask3 x i j) z (fun t => e.H3 N d (U t)) (fun t => e.hBill3 N d (U t))
      (-1.5 - 0.73) :=
  h.h_third (!i) (fun _ k => ⟨_, .basic (.inl (by simp)), by fees [k.active.zone], by fees,
    .inl ⟨ne, by fees [k.active.zone]⟩⟩)

theorem H3_mix (x z : Bool) (ne : i ≠ j) :
    NoteFee d (mask3 x i j) z (fun t => e.H3 N d (U t)) (fun t => e.hBill3 N d (U t))
      (-1.5 - 0.46) := by
  by_cases hx : x = z
  · exact h.h_third z (fun _ k => ⟨_, .mixed ne, by fees [k.active.zone], by fees,
      .inr ⟨hx, rfl, by fees [k.active.zone]⟩⟩)
  · exact (h.H3 i j hx).mono (by fees)

theorem H1 (ne : x ≠ z) :
    NoteFee d (mask x) z (fun t => e.H1 N d (U t)) (fun t => e.hBill1 N d (U t))
      (-2.5 - gap / 2) := by
  have route (u : Bool) :
      Routing (wire12₁ («K» := K) u) (mask x)
        (mask2 (wire12₁bit u z) (!(wire12₁bit u z))) (mask x) (!x) z := by
    rw [opposite ne, ← opposite (Ne.symm ne)]
    exact .of_forall (wire12₁_oriented ..)
  exact (NoteFee.fsum (fun u =>
    h.fire_lower (Count.noise.mono (by fees)) Count.noise (route u)
      (fun _ k => ⟨_, .mixed (by simp), by fees [k.active.zone], by fees,
        .inl ⟨ne, by fees [k.le]⟩⟩))).at_eq
    (h.exact.mono fun g _ _ => (e.H1_eq _ _ _ g _).symm)
    (h.exact.mono fun g _ _ => (e.hBill1_eq _ _ _ g _).symm)

theorem H1_solo :
    Solo d 1 (fun t => e.H1 N d (U t)) (-2.5 - gap/2) (-1 - gap/2) :=
  ⟨(h.H1 (by decide)).wave, (h.H1 (z := false) (by decide)).wave.turn.mono (by fees)⟩

end Run

/-! ## Post-insertion return

Source price from pairing lower Z against H, with contractions;
we'll pay a vertex cost at the lower frequency.
-/

namespace Run

variable (h : Run π₀ δ e d U)
include h

/-- Return with the H1 field on the left. -/
theorem return1
    (hw : Routing w (mask false) (mask2 x y) (mask false) true true)
    (ne : x ≠ true ∨ y ≠ true) :
    White True 1 (fun t => w.run (e.return1 N d (U t))) (-1.5 - 1.19) :=
  (MC.sum .one .lower (fun _ (k : Lower _) =>
    (h.H1_solo.white.wave.quad (h.Z k.active (.basic ne)) h.bg hw
      (Span.one.left (by fees [k.le])) .right).mono (b := -1.5 - 1.19)
      (by fees [k.active.zone]))).at_eq (.of_forall fun [_] t i => by
        simp only [Wire.run, Engine.return1, Engine.r, map_sum]
        exact Finset.sum_comm)

/-- Return with H3 on the right, using the worse of its masks. -/
theorem return3
    {u v' : Bool} {wr : Family (Wire (NoiseSlot × NoiseSlot)
      (NoiseSlot × NoiseSlot × NoiseSlot) I C)}
    (hw : Routing wr (mask2 x y) (mask3 z u v') (mask false) true true)
    (ne : x ≠ true ∨ y ≠ true)
    (ok : z ≠ true ∨ u ≠ v') :
    White True 1 (fun t => wr.run (e.return3 N d (U t))) (-1.5 - 1.19) := by
  have field : MW d (mask3 z u v') true 1 (fun t => e.H3 N d (U t)) (-1.5 - 0.46) :=
    ok.elim (fun g => (h.H3 u v' g).wave.mono (by fees)) (fun g => (h.H3_mix z true g).wave)
  refine (MC.sum (F := fun j t => wr.run fun a b => Q d (e.Z N d (U t) j a) (e.H3 N d (U t) b))
    .one .lower (fun _ (k : Lower _) =>
    ((h.Z k.active (.basic ne)).quad field.wave h.bg hw
      (Span.one.right (by fees [k.le])) .left).mono (b := -1.5 - 1.19)
      (by fees [k.active.zone]))).at_eq (.of_forall fun [_] t i => ?_)
  simp only [Wire.run, Engine.return3, Engine.r, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

theorem w_note {F : Family (P → I → Tensor)} (hf : White True 1 F a) :
    NoteFee d (mask false) true
      (fun t i => pose e d (Parts.w N (U t)) (F t i))
      (fun t i => move d (Parts.w N (U t)) (pose e d (Parts.w N (U t)) (F t i)) + F t i) a :=
  let sol := h.response h.bass_w .one hf
  ⟨sol.wave, (sol.due.mono (by fees)).at_eq (.of_forall fun [_] _ _ => add_comm ..)⟩

theorem W5 :
    NoteFee d (mask false) true
      (fun t => e.W5 N d (U t)) (fun t => e.wBill5 N d (U t)) (-1.5 - 1.19) := by
  refine h.w_note (F := fun t k => e.wLoad5 N d (U t) k) ?_
  simp only [Engine.wLoad5, cross23₅_eq]
  exact (h.return3 (x := false) (y := false) (z := false) (u := false) (v' := false)
    .assoc (by decide) (by decide)).smul 2

theorem W3 :
    NoteFee d (mask false) true
      (fun t => e.W3 N d (U t)) (fun t => e.wBill3 N d (U t)) (-1.5 - 1.19) := by
  refine h.w_note (F := fun t k => e.wLoad3 N d (U t) k) ?_
  simp only [Engine.wLoad3, cross12₃_eq, cross23₃_eq, Finset.sum_apply]
  refine MC.smul (MC.add (h.return1 (x := false) (y := false) .zip (by decide))
    (MC.fsum .one (fun u => ?_))) 2
  exact h.return3 (x := wire23₃bit u) (y := !(wire23₃bit u))
    (z := false) (u := false) (v' := false) (.of_forall (wire23₃_oriented u))
    (proper (by simp)) (by decide)

theorem W1 :
    NoteFee d (mask false) true
      (fun t => e.W1 N d (U t)) (fun t => e.wBill1 N d (U t)) (-1.5 - 1.19) := by
  refine h.w_note (F := fun t k => e.wLoad1 N d (U t) k) ?_
  simp only [Engine.wLoad1, cross23₁_eq, Finset.sum_apply]
  refine MC.smul (MC.add (MC.cross12 .one (fun u => ?_)) (MC.fsum .one (fun u => ?_))) 2
  · exact h.return1 (x := wire12₁bit u true) (y := !(wire12₁bit u true))
      (.of_forall (wire12₁_oriented u true)) (proper (by simp))
  · exact h.return3 (x := false) (y := false)
      (.of_forall (wire23₁_oriented u)) (by decide) (wire23₁bits_ok u)

/-! ## Finale -/

variable [Mass.FirstTheory]

theorem concert : Concert d δ e U where
  A := h.lead
  jump := h.jump (by decide)
  Z k := h.Z k (.basic (x := false) (y := false) (by decide))
  zLong k _ _ ne := h.long k.active (.basic ne)
  H3 i j := (h.H3 i j (by decide)).wave
  H1 := h.H1_solo
  V3 k _ _ := h.V3 k (.inl (by decide))
  V3_turn k := h.V3 k (by decide)
  V1 k := ⟨h.V1 k (by decide), h.V1_hs k⟩
  W1 := h.W1.wave
  W3 := h.W3.wave
  W5 := h.W5.wave
  payA := h.payA
  payZ := h.payZ
  payH3 := (h.H3 false false (x := false) (z := true) (by decide)).met h.delta (by fees)
  payH1 := (h.H1 (by decide)).met h.delta (by fees)
  payV1 := h.payV1
  payV3 := h.payV3
  payW1 := h.W1.met h.delta (by fees)
  payW3 := h.W3.met h.delta (by fees)
  payW5 := h.W5.met h.delta (by fees)
  fusion := h.fusion

theorem horizontal :
    Horizontal d δ ((e.troupe d).wave 0) (fun t => e.master N d (U t)) where
  A _ _ ne := (h.A ne).report Freq.order
  shift _ _ ne := (h.shift ne).report Freq.order
  Z _ k _ _ _ ne := h.z_bill k (.basic ne) ((Npow.order _).div (Active.order k))
  Z_mix _ k _ _ _ ne := h.z_bill k (.mixed ne) (Npow.order _)
  H3 _ _ _ _ ne := (h.H3 _ _ ne).wave.report Freq.order
  H3_mix _ _ _ _ ne := (h.H3_mix _ _ ne).wave.report Freq.order
  H1 _ _ ne := (h.H1 ne).wave.report Freq.order
  H1_hs := h.H1_solo.last.report Freq.order
  V3 _ k _ _ _ _ ne := (h.V3 k ne).report (Active.order k)
  V1 _ k _ _ ne := (h.V1 k ne).report (Active.order k)
  V1_hs _ k := (h.V1_hs k).report (Active.order k)
  W1 := h.W1.wave.report Freq.order
  W3 := h.W3.wave.report Freq.order
  W5 := h.W5.wave.report Freq.order

theorem ensemble : Ensemble d δ e U where
  concert := h.concert
  horizontal := h.horizontal
  motion _ _ ne := (h.motion ne).show_at Freq.order launch_price le_rfl

end Run

end

theorem makeProvider [PacketAPI] [SliceFeeAPI] [BridgeAPI] [LPAPI] [ExchangeAPI]
    [MaskTheory] [WickTheory] [Mass.FirstTheory] :
    Provider where
  quiet := of_setup fun h => h.quiet fun k => k.ensemble

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Err.makeProvider

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
