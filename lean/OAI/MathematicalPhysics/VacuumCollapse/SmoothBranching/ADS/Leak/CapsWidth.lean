module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Bandwidth in the transported cone frame

Following ADS, Y setup “Filters adapted to the reflected cone.”
Our working criterion for narrowness has two independent axes.

* At cost `p` per derivative, control ordinary regularity. Here we
  use either all derivatives (full bandwidth), or the conormal
  derivatives (our ordinary budget on general, e.g. elliptic, slots).
* At the *angular* cost `l`, control differentiation with cone
  generators `Z`. Importantly, costs control derivatives of **all**
  standard orders with a uniform order of growth in the base scale.

Thus we're using the Fréchet bandwidths of the manuscript. We don't
need multiple equivalent cone-adapted Fourier cutoffs: when actually
filtering we'll use a resolvent of a sum of squares on this module.

Main definitions at scene scale:

* `Bw l p x`, `FullBw l p x` as above. They include `Axes l p`: each
  width has at most polynomial magnitude and reciprocal at most
  subpower. For joint use these predicates are defined in one family
  `Band i l p x` where `i` is `.T` or `.F` respectively.
* The bootstrapped widths are `bootL t`, `bootP t`.

See also the API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Micro

section

variable {I : Type}

/-! ## Families -/

section

variable [Period]

/-- Hermitian angular generators. -/
def zOp (i : ZIdx) : COp I I := momOp (Z i)

def zFamily (l : ℝ) (i : ZIdx) : COp I I := (l : ℂ)⁻¹ • zOp i

/-- Ordinary generators depend on the lane. -/
abbrev RegKey : Lane → Type
  | .F => Fin 4
  | .T => Omega

def regV : (i : Lane) → RegKey i → ESU → V 4
  | .F => fun j _ => Pi.single (j : Fin 4) 1
  | .T => omegaV

def regFamily (i : Lane) (p : ℝ) (a : RegKey i) : COp I I :=
  (p : ℂ)⁻¹ • momOp (regV i a)

/-- Both families (for mixed words). -/
def mixFamily (i : Lane) (l p : ℝ) : ZIdx ⊕ RegKey i → COp I I :=
  Sum.elim (zFamily l) (regFamily i p)

end

variable [Request] [Design]

/-! ## Widths -/

section
variable [Moment] [Years.Tempo] [Years.Horizon]

def bootL (t : ℝ) : ℝ :=
  Years.N ^ 3 * Real.exp (Years.iota * Years.slow t)

def bootP (t : ℝ) : ℝ :=
  Years.P t * Years.N ^ (-0.2 * Years.b)

theorem bootL_pos (t : ℝ) : 0 < bootL t :=
  mul_pos (pow_pos Years.N_pos _) (Real.exp_pos _)

theorem bootP_pos (t : ℝ) : 0 < bootP t :=
  mul_pos (Years.P_pos t) (Real.rpow_pos_of_pos Years.N_pos _)

end

/-! ## Predicates -/

variable [Scene]

structure Axes (l p : Hy ℝ) : Prop where
  l_lo : 1 ≲[faint] l
  l_hi : l ≲[coarse] 1
  p_lo : 1 ≲[faint] p
  p_hi : p ≲[coarse] 1

/-- Bandwidths. For ordinary regularity the full lane uses the
Hermitian frame generators, the temporal lane `omegaOp`. -/
structure Band (i : Lane) (l p : Hy ℝ) (x : Hy (CField I)) : Prop where
  axes : Axes l p
  dom : i.dom x
  bound : ∃ A : Hy ℝ, A ≲[coarse] 1 ∧
    Width faint A (zFamily l) x ∧ Width faint A (regFamily i p) x

abbrev Bw (l p : Hy ℝ) (x : Hy (CField I)) := Band .T l p x
abbrev FullBw (l p : Hy ℝ) (x : Hy (CField I)) := Band .F l p x

variable {l p : Hy ℝ} {x : Hy (CField I)}

theorem Band.conorm (hx : Bw l p x) : Conorm x := hx.dom

theorem Band.full (hx : FullBw l p x) : Full x := hx.dom

end

variable [Request] [Design] [Scene]

namespace Axes

variable {l p l' p' : Hy ℝ}

theorem l_ne (h : Axes l p) : Ev (l ≠ 0) :=
  h.l_lo.nz (.of_forall one_ne_zero)

theorem p_ne (h : Axes l p) : Ev (p ≠ 0) :=
  h.p_lo.nz (.of_forall one_ne_zero)

theorem congr (h : Axes l p) (hl : l ≐[faint] l') (hp : p ≐[faint] p') :
    Axes l' p' :=
  have hf : faint ≤ coarse := Budget.subpow_le_poly ..
  ⟨h.l_lo.trans hl.1, (hl.2.mono hf).trans h.l_hi, h.p_lo.trans hp.1, (hp.2.mono hf).trans h.p_hi⟩

theorem one : Axes 1 1 := ⟨.rfl, .rfl, .rfl, .rfl⟩

end Axes

/-! ## Linear properties -/

namespace Band

variable {I : Type} {i : Lane} {x y : Hy (CField I)} {l p : Hy ℝ}

theorem oball (hx : Band i l p x) : OBall coarse 1 x 1 :=
  let ⟨_, hA, hz, _⟩ := hx.bound
  (hz.ball.mono (Budget.subpow_le_poly ..)).trans hA

theorem fits (hx : Band i l p x) : Ev (Fits 1 x) := hx.oball.fits

theorem z_width (hx : Band i l p x) :
    ∃ A : Hy ℝ, A ≲[coarse] 1 ∧ Width faint A (zFamily l) x :=
  let ⟨A,hA,hz,_⟩ := hx.bound; ⟨A,hA,hz⟩

theorem reg_width (hx : Band i l p x) :
    ∃ A : Hy ℝ, A ≲[coarse] 1 ∧ Width faint A (regFamily i p) x :=
  let ⟨A,hA,_,hr⟩ := hx.bound; ⟨A,hA,hr⟩

theorem of_width (ha : Axes l p) (hx : i.dom x)
    (hz : ∃ A : Hy ℝ, A ≲[coarse] 1 ∧ Width faint A (zFamily l) x)
    (hr : ∃ A : Hy ℝ, A ≲[coarse] 1 ∧ Width faint A (regFamily i p) x) :
    Band i l p x := by
  obtain ⟨A,hA,hz⟩ := hz
  obtain ⟨B,hB,hr⟩ := hr
  rcases faint.total A B with h | h
  · exact ⟨ha, hx, _, hB, hz.trans h, hr⟩
  · exact ⟨ha, hx, _, hA, hz, hr.trans h⟩

theorem congr (hx : Band i l p x) (h : Ev (x = y)) : Band i l p y := by
  obtain ⟨ha, hx, A,hA,hz,hr⟩ := hx
  refine ⟨ha, ?_, _, hA, hz.congr h, hr.congr h⟩
  cases i <;> intro t <;> filter_upwards [hx t, h] with _ h₁ h₂ <;> rwa [← h₂]

theorem zero (ha : Axes l p) : Band (I := I) i l p 0 := by
  refine ⟨ha, ?_, _, .rfl, .zero, .zero⟩
  cases i
  · exact fun _ => .of_forall .zero
  · exact fun _ => .of_forall (by intro; simp only [map_zero]; exact .zero)

theorem add (hx : Band i l p x) (hy : Band i l p y) : Band i l p (x + y) := by
  obtain ⟨ha,hx,A,hA,hxz,hxr⟩ := hx
  obtain ⟨_,hy,B,hB,hyz,hyr⟩ := hy
  refine ⟨ha, ?_, ?_⟩
  · cases i <;> intro t <;> filter_upwards [hx t, hy t] with _ h₁ h₂
    · exact h₁.add h₂
    · simp only [map_add]
      exact h₁.add h₂
  · rcases faint.total A B with h | h
    · exact ⟨_, hB, (hxz.trans h).add hyz, (hxr.trans h).add hyr⟩
    · exact ⟨_, hA, hxz.add (hyz.trans h), hxr.add (hyr.trans h)⟩

theorem smul (hx : Band i l p x) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) :
    Band i l p (c • x) := by
  obtain ⟨ha,hx,A,hA,hz,hr⟩ := hx
  refine ⟨ha, ?_, _, hc.mul_left hA, hz.smul .rfl, hr.smul .rfl⟩
  cases i <;> intro t <;> filter_upwards [hx t] with _ h
  · exact h.smul ..
  · simp only [map_smul]
    exact h.smul ..

theorem smul_const (hx : Band i l p x) (c : ℂ) : Band i l p (c • x) :=
  hx.smul (.const _)

theorem neg (hx : Band i l p x) : Band i l p (-x) := by
  simpa only [neg_smul, one_smul] using hx.smul_const (-1)

theorem sub (hx : Band i l p x) (hy : Band i l p y) : Band i l p (x - y) := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

theorem sum {α : Type*} {s : Finset α} {f : Hy (α → CField I)}
    (ha : Axes l p) (hf : ∀ a ∈ s, Band i l p (f a)) :
    Band i l p (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero ha
  | @insert a s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf a (Finset.mem_insert_self ..)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

variable {l' p' : Hy ℝ}

theorem widen (hx : Band i l p x) (ha : Axes l' p')
    (hl : l ≲[faint] l') (hp : p ≲[faint] p') :
    Band i l' p' x :=
  let ⟨A,hA,hz,hr⟩ := hx.bound
  ⟨ha, hx.dom, A, hA, hz.widen hx.axes.l_ne hl, hr.widen hx.axes.p_ne hp⟩

theorem change (hx : Band i l p x)
    (hl : l ≐[faint] l') (hp : p ≐[faint] p') : Band i l' p' x :=
  hx.widen (hx.axes.congr hl hp) hl.1 hp.1

end Band

/-!
## Bandwidth API

Basic regularity, mixed-word estimates, and closure.
The Fréchet notions `Bw`, `FullBw` are amplitude-independent. But to
get precision costs on any derivative it suffices to bound the input
amplitude in L² (up to a negligible floor).

Users can stay with `Bw` even if using only one bandwidth scale: `Bw p p`
is ordinary conormal bandwidth and `FullBw p p` is full Sobolev bandwidth
(always including that amplitudes are at most polynomial).
-/

/-- Contract: bandwidth properties. -/
class BandAPI : Prop where
  /-- Precise cost for mixed words given a bound for the input amplitude. -/
  mix {I : Type} [Fintype I] {i : Lane} {l p A : Hy ℝ} {x : Hy (CField I)}
    (hx : Band i l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) :
    Width faint A (mixFamily i l p) x

  /-- Precise costs in the Sobolev scale of the given lane. -/
  sob {I : Type} [Fintype I] {i : Lane} {l p A : Hy ℝ} {x : Hy (CField I)}
    (hx : Band i l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) (n : ℕ) :
    OBall faint (i.wt n) x (p ^ n * A)

  /-- Full implies conormal. -/
  bw {I : Type} [Fintype I] {l p : Hy ℝ} {x : Hy (CField I)}
    (hx : FullBw l p x) : Bw l p x

  /-- One-scale bandwidth criterion. -/
  of_reg {I : Type} [Fintype I] {i : Lane} {p A : Hy ℝ} {x : Hy (CField I)}
    (hp : Axes p p) (hx : i.dom x) (hw : Width faint A (regFamily i p) x)
    (hA : A ≲[coarse] 1) : Band i p p x

  /-- One-scale full bandwidth criterion. -/
  of_sob {I : Type} [Fintype I] {p A : Hy ℝ} {x : Hy (CField I)}
    (hp : Axes p p) (hw : ∀ n : ℕ, OBall faint (full n) x (p ^ n * A))
    (hA : A ≲[coarse] 1) : FullBw p p x

  /-- Closure under smooth vector fields preserving lane regularity.
  No `1/p` normalization is needed as growth is still polynomial. -/
  mom {I : Type} [Fintype I] {i : Lane} {l p : Hy ℝ} {x : Hy (CField I)}
    (hx : Band i l p x) {v : Hy (ESU → V 4)} (hv : Coeff faint 1 v)
    (ht : i = .T → Ev (IsTangent v)) :
    Band i l p (momOp v x)

  bar {I : Type} [Fintype I] {i : Lane} {l p : Hy ℝ} {x : Hy (CField I)}
    (hx : Band i l p x) : Band i l p (barOp x)

  mirror {I : Type} [Fintype I] {i : Lane} {l p : Hy ℝ} {x : Hy (CField I)}
    (hx : Band i l p x) : Band i l p (mirrorOp x)

  /-- Closure under rough operators, even of positive order. -/
  rough {I J : Type} [Fintype I] [Fintype J] {i j : Lane}
    {l p C : Hy ℝ} {k : ℝ} {x : Hy (CField I)} {X : Hy (COp I J)}
    (hx : Band i l p x) (hX : Rough faint C k i j X) (hC : C ≲[coarse] 1) :
    Band j l p (X x)

namespace Band

export BandAPI (mix sob bw of_reg of_sob mom bar mirror rough)

variable {I J : Type} {i j : Lane} {l p A : Hy ℝ} {x : Hy (CField I)}

/-- Upgrade with a full bandwidth estimate. -/
theorem with_full (hx : Bw l p x) (h : FullBw p p x) : FullBw l p x :=
  .of_width hx.axes h.full hx.z_width h.reg_width

variable [BandAPI] [Fintype I]

theorem z_amp (hx : Band i l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) :
    Width faint A (zFamily l) x :=
  (hx.mix hb hA).reindex Sum.inl

theorem reg_amp (hx : Band i l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) :
    Width faint A (regFamily i p) x :=
  (hx.mix hb hA).reindex Sum.inr

theorem z_word (hx : Band i l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A)
    (w : List ZIdx) :
    OBall faint 1 (wordsOp (w.map zOp) x) (l ^ w.length * A) :=
  (hx.z_amp hb hA).word hx.axes.l_ne w

theorem omega_word (hx : Bw l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A)
    (w : List Omega) :
    OBall faint 1 (wordsOp (w.map omegaOp) x) (p ^ w.length * A) :=
  (hx.reg_amp hb hA).word hx.axes.p_ne w

theorem temp_ball (hx : Bw l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) (n : ℕ) :
    OBall faint (temp n) x (p ^ n * A) :=
  hx.sob hb hA n

theorem full_ball (hx : FullBw l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) (n : ℕ) :
    OBall faint (RM.full n) x (p ^ n * A) :=
  hx.sob hb hA n

omit [BandAPI] in
private theorem widen_pow (hp : 1 ≲[faint] p) {n k : ℕ} (h : n ≤ k) :
    p ^ n ≲[faint] p ^ k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [pow_add]
  have ht := Budget.Bound.mul (Budget.Bound.refl (b := faint) (p ^ n)) (hp.pow j)
  simpa only [one_pow, mul_one] using ht

theorem motif_amp (hx : Bw l p x) (hb : OBall faint 1 x A) (hA : 1 ≲[coarse] A) (k : ℕ) :
    MotifOver k faint (p ^ k * A) x :=
  ⟨hx.conorm, fun w hw =>
    (hx.omega_word hb hA w).trans ((widen_pow hx.axes.p_lo hw).mul .rfl)⟩

/-- One-scale criterion in terms of crude costs for a finite alphabet. -/
theorem of_motif (hp : Axes p p) (hw : ∀ k : ℕ, MotifOver k faint (p ^ k * A) x)
    (hA : A ≲[coarse] 1) : Bw p p x :=
  .of_reg hp (hw 0).conorm (.of_word fun w => (hw w.length).bound w le_rfl) hA

omit [BandAPI] [Fintype I] in
theorem motif (hx : Bw l p x) (k : ℕ) : MotifOver k coarse 1 x := by
  obtain ⟨C,hC,hr⟩ := hx.reg_width
  refine ⟨hx.conorm, fun w _ => ?_⟩
  have hp := hx.axes.p_hi.pow w.length
  simp only [one_pow] at hp
  exact ((hr.word hx.axes.p_ne w).mono (Budget.subpow_le_poly ..)).trans (hp.mul_left hC)

theorem rough₁ [Fintype J] {k : ℝ} {X : Hy (COp I J)} (hx : Band i l p x)
    (hX : Rough faint 1 k i j X) :
    Band j l p (X x) :=
  hx.rough hX .rfl

end Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
