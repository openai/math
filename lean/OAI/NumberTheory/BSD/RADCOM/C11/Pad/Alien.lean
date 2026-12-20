module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.ShadowPair
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Unzip
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Split
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Segment
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleAppend
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Cellwise spectators

An "alien" is any neutral form on the generic object
of the spectator, of rank one.
Tensoring by it preserves slope; on cuts it preserves
regularity, degree, segment slopes and optimizers.

Suppose two bundles have compatible stable decompositions,
differing on parts by tensoring with (possibly different) aliens.
Then shadowing holds on split cuts, by assembly.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Finset

@[expose] public section

structure Alien (W : Coh) (S : W.G.Ob) (P : W.C.Ob) : Prop where
  form : W.Form P S
  neutral : W.Neutral P
  rank : S.rk = 1

def ShadowStack (W : Coh) {γ : Type*} [Finite γ] (s : W.G.Stack γ)
    (S : W.G.Ob) (A B : W.C.Ob) : Prop :=
  ∃ a p : γ → W.C.Ob, W.Stable s a A ∧ (∀ i, W.Alien S (p i)) ∧
    W.Stable (s.tensorLeft S) (fun i => p i * a i) B

end

variable {W : Coh} [W.Metric] [W.TensorCompat] [W.Strict]

namespace Alien
variable {S T : W.G.Ob} {P Q A : W.C.Ob}

theorem mul (h : W.Alien S P) (k : W.Alien T Q) :
    W.Alien (S*T) (P*Q) where
  form := h.form.mul k.form
  neutral := h.neutral.mul k.neutral
  rank := by rw [Ob.rk_mul, h.rank, k.rank, one_mul]

theorem ten {I : Type*} (s : Finset I) {X : I → W.G.Ob} {p : I → W.C.Ob}
    (h : ∀ i, W.Alien (X i) (p i)) :
    W.Alien (s.ten X) (s.ten p) := by
  unfold Finset.ten
  induction s.toList with
  | nil => exact ⟨W.form_one, W.neutral_one, Ob.rk_one⟩
  | cons i _ ih => exact (h i).mul ih

variable (h : W.Alien S P) {x y z : W.G.Cut}
include h

omit [W.Metric] [W.TensorCompat] [W.Strict] in
theorem r : W.r P = 1 := by rw [← W.rk_eta, h.form.eta, h.rank]

omit [W.TensorCompat] [W.Strict] in
theorem slope : W.slope P = 1 := by
  rw [h.neutral.slope_eq, h.r]
  simp [SLaw.scale]

theorem slope_mul (ha : W.Bundle A) :
    W.slope (P*A) = W.slope A := by
  rw [W.slope_mul h.form.bundle ha, h.slope, one_mul]

omit [W.Metric] [W.TensorCompat] in
theorem cut (hx : W.Reg A x) : W.ShadowCut S A (P*A) x where
  left := hx
  right := h.form.eta ▸ h.form.bundle.reg_full.mul hx
  deg := by rw [← h.form.eta, hx.deg_full_mul h.form.bundle, h.r, one_mul,
    h.neutral.eq, zero_mul, add_zero]

omit [W.Metric] [W.TensorCompat] in
theorem score (hx : W.Reg A x) (t) :
    (W.D (P*A)).score t (S.full * x) = (W.D A).score t x := by
  rw [Deg.score, Deg.score, D_deg, D_deg, (h.cut hx).deg,
    Cut.len_mul le_rfl hx.le, Ob.len_full, h.rank, one_mul]

variable (hs : (W.D A).Segment x y)
include hs

omit [W.TensorCompat] in
theorem segment : (W.D (P*A)).Segment (S.full * x) (S.full * y) :=
  (h.cut hs.left).right.segment (h.cut hs.right).right (mul_le_mul' le_rfl hs.le)

theorem seg : (W.D (P*A)).seg (S.full * x) (S.full * y) = (W.D A).seg x y := by
  have b := h.form.bundle
  have e := b.reg_bot.seg_mul b.reg_full hs.left hs.right bot_le hs.le
  rw [b.fullOn.seg, show (W.D P).slope = 1 from h.slope, one_mul, h.form.eta] at e
  simpa using e

theorem H (t) : ((W.D (P*A)).onSeg (S.full * x) (S.full * y)).H t =
    ((W.D A).onSeg x y).H t := by
  have e := (h.segment hs).call t
  rw [h.seg hs, hs.call, h.score hs.left] at e
  exact sub_left_inj.mp e.symm

theorem opt {t} (hz : ((W.D A).onSeg x y).Opt t z) :
    ((W.D (P*A)).onSeg (S.full * x) (S.full * y)).Opt t (S.full * z) :=
  ⟨⟨(h.cut hz.1.1).right, mul_le_mul' le_rfl hz.1.2.1, mul_le_mul' le_rfl hz.1.2.2⟩,
    (h.score hz.1.1 t).trans (hz.2.trans (h.H hs t).symm)⟩

end Alien

namespace ShadowStack
variable {γ : Type*} {S : W.G.Ob} {A B : W.C.Ob}

section
variable [Fintype γ] {s : W.G.Stack γ} {a p : γ → W.C.Ob}
variable (h : W.Stable s a A) (hp : ∀ i, W.Alien S (p i))
variable (k : W.Stable (s.tensorLeft S) (fun i => p i * a i) B)
variable {x y : γ → W.G.Cut}
include h hp k

omit [W.Metric] [W.TensorCompat] in
theorem cut_box (hx : ∀ i, W.Reg (a i) (x i)) :
    W.ShadowCut S A B (s.box x) := by
  have c := fun i => (hp i).cut (hx i)
  have hx' := fun i => (c i).right
  refine ⟨h.reg_box hx, ?_, ?_⟩
  · rw [← s.tensorLeft_box S (h.parts_le hx) le_rfl]
    exact k.reg_box hx'
  · rw [← s.tensorLeft_box S (h.parts_le hx) le_rfl, k.deg_box hx', h.deg_box hx]
    exact sum_congr rfl fun i _ => (c i).deg

theorem pair_box (hs : ∀ i, (W.D (a i)).Segment (x i) (y i)) :
    W.ShadowPair S A B (s.box x) (s.box y) := by
  have hs' := fun i => (hp i).segment (hs i)
  have ex := s.tensorLeft_box S (h.parts_le fun i => (hs i).left) le_rfl
  have ey := s.tensorLeft_box S (h.parts_le fun i => (hs i).right) le_rfl
  constructor
  · rw [← ex, ← ey, k.seg_box hs', h.seg_box hs]
    exact sum_congr rfl fun i _ => (hp i).seg (hs i)
  · intro t
    have hz := fun i => (hs i).closedLaw.lo_opt t
    refine ⟨_, h.opt_box hs hz, ?_⟩
    rw [← ex, ← ey, ← s.tensorLeft_box S (h.parts_le fun i => (hz i).1.1) le_rfl]
    exact k.opt_box hs' fun i => (hp i).opt (hs i) (hz i)

end

section
variable [Finite γ] {s : W.G.Stack γ}

public theorem shadow {R : W.G.Cut → Prop} (hv : W.ShadowStack s S A B)
    (hr : ∀ {x}, R x → W.Reg A x) (hs : ∀ {x}, R x → s.Split x) :
    W.Shadowing S A B R := by
  let := Fintype.ofFinite γ
  obtain ⟨a,p,h,hp,k⟩ := hv
  apply Shadowing.build
  · intro x hx
    rw [← (hs hx : s.box _ = _)]
    exact cut_box h hp k (h.reg_pr (hr hx))
  · intro x y hx hy le
    rw [← (hs hx : s.box _ = _), ← (hs hy : s.box _ = _)]
    exact pair_box h hp k fun i =>
      (h.reg_pr (hr hx) i).segment (h.reg_pr (hr hy) i) (Arr.map_mono _ le)

public theorem slope (hv : W.ShadowStack s S A B) :
    W.slope B = W.slope A := by
  let := Fintype.ofFinite γ
  obtain ⟨a,p,h,hp,k⟩ := hv
  rw [k.slope, h.slope]
  exact sum_congr rfl fun i _ => (hp i).slope_mul (h.part i).bundle

omit [W.Metric] [W.TensorCompat]

public theorem tensor {P} (hp : W.Alien S P) {a} (h : W.Stable s a A) :
    W.ShadowStack s S A (P*A) :=
  ⟨a, _, h, fun _ => hp, h.tensorLeft hp.form⟩

public theorem amp (hv : W.ShadowStack s S A B)
    {X : W.G.Ob} (q : X.Col) (e : s.total = X) :
    W.ShadowStack (q.collect s e) S (W.amp q A) (W.amp (q.tensorLeft S) B) := by
  obtain ⟨a,p,h,hp,k⟩ := hv
  exact ⟨_, p, h.collect q e, hp,
    k.collect_tensorLeft h.part (fun i => (hp i).form) q e⟩

end

public theorem tensors {I : Type} [Fintype I] {κ : I → Type*} [∀ i, Finite (κ i)]
    {s : ∀ i, W.G.Stack (κ i)} {S : I → W.G.Ob} {A B : I → W.C.Ob}
    (hv : ∀ i, W.ShadowStack (s i) (S i) (A i) (B i)) :
    W.ShadowStack (Stack.tensors s) (univ.ten S) (univ.ten A)
      (W.transport (univ.ten B) (Ob.unzipTen univ S (fun i => (s i).total))) := by
  choose a p h hp k using hv
  exact ⟨_, fun j => univ.ten (fun i => p i (j i)), W.stable_tensors h,
    fun j => Alien.ten _ (fun i => hp i (j i)),
    stable_tensors_unzip (fun i j => (hp i j).form) (fun i => (h i).part) k⟩

end ShadowStack
end OAI.NumberTheory.BSD.RADCOM.Coh
