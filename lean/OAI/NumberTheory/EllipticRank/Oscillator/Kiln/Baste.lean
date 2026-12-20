module
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Skim
public import OAI.NumberTheory.RankCircuits.Leaf.Salt
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Stitch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Chill Skim Radio HChannel Arena.Pt

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

private theorem duo {P R T B : Type} [Finite T] [Nonempty T] [Finite R] [Nonempty R] [Finite B]
    {f g : R → T} (ind : Indep f g) (a : Uniform f) (b : Uniform g)
    (K : Channel P) (p : P) (x : T → B) (q : Prob B) :
    (law (fun r => (Booking.ink f K (p,r), x (g r)))).tv ((K.k p).prod q) ≤
      Nat.card K.Out / (Nat.card T : ℝ) + (law x).tv q := by
  have h : Indep (fun r => Booking.ink f K (p,r)) (fun r => x (g r)) :=
    ind.of (fun _ _ e => congrArg (K.k p).sample e) (fun _ _ => congrArg x)
  rw [show law _ = _ from h,b.map x]
  exact (Prob.tv_prod ..).trans (add_le_add (Booking.cost a K p) le_rfl)

section
variable {P R T : Type} [Finite T] [Nonempty T] [Finite R] [Nonempty R] [Finite P] [Nonempty P]
    {f g : R → T} (a : Uniform f) (b : Uniform g)
    {n h L m : ℕ} [NeZero n] {σ r ε : ℝ} (u : Setup n h L m σ r ε)
    (x : P → ZMod n) (K : Channel P)
include a b u

private theorem saltModel (ind : Indep f g) :
    let X z := (Booking.ink f K z, mid h m (x z.1) + shard n T σ r (g z.2))
    let Y z := ((Booking.ink f K z, mark h (x z.1)), shard n T σ r (g z.2))
    Booking.Models X
      (K.prod ⟨_,fun p => gibbs (cost σ (x p))⟩)
      (Nat.card K.Out / (Nat.card T : ℝ) +
        (((n:ℝ) / Nat.card T + tailCut n r) + (ε + tailCut n r))) ∧
    2*(2*H (fun z => (X z,Y z))-H X-H Y) ≤ 4 * Real.log ((L:ℝ)*L) := by
  intro X Y
  constructor
  · unfold X
    refine ⟨_,⟨Factors.refl _,Factors.refl _⟩,(unif _).avg_le (fun p => ?_)⟩
    exact (duo ind a b K p (fun t => mid h m (x p) + shard n T σ r t) _).trans
      (add_le_add le_rfl (shard_tv u _ (x p)))
  suffices 2*(H (fun z => (X z,Y z))-H X+(H (fun z => (X z,Y z))-H Y)) ≤
      4 * Real.log ((L:ℝ)*L) by linarith only [this]
  exact leak u _ (Booking.ink f K) (fun z => x z.1) (fun z => g z.2)

end

variable {n : ℕˢ} [NeZero n]

@[internal] private def sliver (n : ℕˢ) [NeZero n] (σ : ℝˢ) : Coin ⟶ᵢ HZMod n :=
  ★[R:=radius,ok:=NeZero.ne n](letI : NeZero n := ⟨ok⟩; shard n _ σ R)

@[internal] private def chopped (h : ℕˢ) (σ : ℝˢ) (x : Packet E ⟶ᵢ HZMod n) :
    Draw E (HZMod n) :=
  ★[m:=Chill.mesh σ, s:=sliver n σ](fun z => mid h m (x z.1) + s z.2.2.1)

variable {h : ℕˢ} {σ : ℝˢ} (x : Packet E ⟶ᵢ HZMod n) (K : PipeKey E)

private theorem model (r : Regime n h σ) :
    let X := joint (pen leftPen K) (chopped h σ x)
    let Y := joint (joint (pen leftPen K) (pinpoint (prefixTag h x))) (junk (sliver n σ))
    Models X (prod K (salt x σ)) (fee K + toll n) ∧
    2*(2*hH (joint X Y)-hH X-hH Y) ≤ leakage := by
  have u := codeOK r; have v := NeZero.ne n
  have a := leftPen_uniform; have b := rightPen_uniform
  standardize with a b u v
  have : NeZero n := ⟨v⟩
  have q := saltModel a b u x K (Indep.fst_snd.of (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e))
  exact q

private theorem crust_same (r : Regime n h σ) :
    hSame (prefixTag h x) (crust x h) := by
  have u := codeOK r; have v := NeZero.ne n
  standardize with u v
  have : NeZero n := ⟨v⟩
  have e := same_mark (n:=n) (h_pos u)
  exact ⟨fun _ _ a => e.1 a,fun _ _ a => e.2 a⟩

variable {x K}

theorem baste [Oven V] (c : Console E V)
    (bn : Briefly n) (bh : Briefly h) (bσ : Briefly σ) (bx : Briefly x)
    (r : Regime n h σ)
    {B : Obj.{0}} {y : Packet E ⟶ᵢ B} (a : WideArrow y)
    (ind : hIndep x y) (t : Tuneful K) (k : Keyed y K) :
    ((c.leaf (prod K (salt x σ))).d (c.leaf K + c.beam (crust x h))).val ≺ U^519 := by
  have b := t.name
  have br : Briefly radius := by unfold radius; brief
  let X := joint (pen leftPen K) (chopped h σ x)
  let Z := joint (pen leftPen K) (pinpoint (prefixTag h x))
  let Y := joint Z (junk (sliver n σ))
  have w : WideArrow X := by brief

  have wz : WideArrow Z := by brief
  have wy : WideArrow Y := by brief
  have t' := t.prod (salt_tuneful bn r.1 bx bσ)

  apply fuzzy_chain (Y:=c.sample X)
  · rw [d_comm]
    have m := c.model_cost w t' (model x K r).1
    unfold feeAt at m
    rtrop [t'.gentle,toll_bound r,t.gentle.fee]

  apply fuzzy_chain (Y:=c.sample Y)
  · have e : 2*(2*hH (joint X Y)-hH X-hH Y) ≤ U := (model x K r).2.trans leak_bound
    have m := mul_le_mul_of_nonneg_left e (show 0 ≤ W by trop)
    rtrop [c.sample_joint w wy]

  have z : c.sample Z = c.leaf K + c.beam (crust x h) := by
    rw [← c.beam_same (crust_same x r)]
    exact c.sample_pair_pinpoint (ind.symm.of (.refl _) (by
      standardize; exact fun _ _ e => congrArg _ e))
      a (by brief) (by brief) (k.scope _)
  rw [← z]
  refine fuzzy_near (skim c wz ?_ (by brief))
  unfold Z
  standardize; intro _ _ e
  obtain ⟨p,q⟩ := Prod.mk.inj e
  simp only [Booking.ink,p,q]
