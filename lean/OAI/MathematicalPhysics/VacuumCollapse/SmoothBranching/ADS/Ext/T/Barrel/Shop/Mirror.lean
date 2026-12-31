module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.SoftSize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The chamber certificate: matching jets up to tiny errors

Almost all estimates in this proof are tested on a finite jet at a point.
A Mirror compares the jet of an internal field to a symbolic approximation.
It gives two chances to drop tiny errors, on different sides of the transfer:
a real error, already jet-estimated, absorbs the lack of exact agreement at
a splice; the symbolic error may not have its own lift and we estimate it
by analyticity on one of two widths.

Here we also arrange for Mirrors to transport easily under coordinate
changes (only well-behaved ones, not the high-frequency transformations
used inside the local solver).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Carry the whole toolkit telescope for these internal theorems

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Filter Topology
open scoped Matrix ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Block]
variable [TransferTheory] [ArcTheory]

abbrev KM := KMat 4 4
abbrev RM := Mat 4 4
abbrev Flask := KV 4 → KM
abbrev Wine := V 4 → RM

abbrev depth := s 215
abbrev tint : ℝ := s 430

theorem fixed {ι : Type} {i : Hy ι} {u : Set ι} (hu : u.Finite) (h : Ev (i ∈ u)) :
    ∃ j ∈ u, Ev (i = j) := by
  induction u, hu using Set.Finite.induction_on with
  | empty => obtain ⟨k, hk⟩ := h.exists; cases hk
  | @insert j u _ _ ih =>
    rcases ev_or.mp h with e | e
    · exact ⟨_, .inl rfl, e⟩
    obtain ⟨a, r, s⟩ := ih e
    exact ⟨_, .inr r, s⟩

section
variable {p q w : ℝ} {X : KV 4} {x : Hy (V 4)} {n : ℕ}

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {F G : KV 4 → A}

/-- A symbol paying price p on a whole strip. -/
structure Strip (p w : ℝ) (F : KV 4 → A) (X : KV 4) : Prop where
  hol : Hol F (disc w X)
  value : ∀ Y ∈ disc w X, Price p (F Y)

theorem Strip.zero : Strip p w (fun _ => (0 : A)) X :=
  ⟨.const _, fun _ _ => .zero⟩

theorem Strip.sub (h : Strip p w F X) (k : Strip p w G X) : Strip p w (F - G) X :=
  ⟨h.hol.sub k.hol, fun _ r => (h.value _ r).sub (k.value _ r)⟩

/-- A symbol paying price p on a finite jet. -/
structure Paid (p : ℝ) (n : ℕ) (F : KV 4 → A) (X : KV 4) : Prop where
  hol : HolAt F X
  jet : ∀ m ≤ n, ∀ v, Price 0 v → Price p (iterZ m F X v)

theorem Strip.paid (h : Strip p w F X) (hw : 0 ≤ w) (hq : q ≤ p - n * w) :
    Paid q n F X :=
  ⟨⟨_, h.hol⟩, fun m hm _ hv =>
    (h.hol.price_iterZ_disc' h.value mem_disc_self m hv).mono (by zprice [hw, hq, hm])⟩

namespace Paid

theorem mono {m : ℕ} (h : Paid p n F X) (hq : q ≤ p) (hm : m ≤ n) : Paid q m F X :=
  ⟨h.hol, fun _ l _ v => (h.jet _ (l.trans hm) _ v).mono hq⟩

theorem congr (h : Paid p n F X) (e : F =ᶠ[nhdsZ X] G) : Paid p n G X :=
  ⟨h.hol.congr e, fun _ hm _ hv => iterZ_congr e _ _ ▸ h.jet _ hm _ hv⟩

theorem add (h : Paid p n F X) (k : Paid p n G X) : Paid p n (F + G) X :=
  ⟨h.hol.add k.hol, fun _ hm _ hv => by
    rw [Pi.add_def, h.hol.iterZ_add k.hol]
    exact (h.jet _ hm _ hv).add (k.jet _ hm _ hv)⟩

theorem zero : Paid p n (0 : KV 4 → A) X :=
  Strip.zero (p := p) |>.paid (le_refl 0) (by simp)

theorem one (h : Paid p n F X) (hn : 1 ≤ n) {v} (hv : Price 0 v) :
    Price p (difZ F X v) := by
  simpa only [iterZ_succ, iterZ_zero] using h.jet _ hn (fun _ => v) (fun _ => hv)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Reps A E] [RepsCart A E]

theorem cash {f : Hy (V 4 → E)} (h : Paid p n F X)
    (m : DrawsAt F f X) (hx : Reads X x) :
    JetAt thin n (stepR p) f x := by
  apply JetAt.of_iter (m.jet hx n).cd
  intro i hi
  obtain ⟨U, ha, m, t⟩ := m
  obtain ⟨j, hj, e⟩ := fixed (Set.finite_Iic n) hi
  refine .trans (.of_abs_le ?_) ((m.price_iter_iff t ha hx).mpr (h.jet j hj))
  filter_upwards [e] with _ he
  rw [he]

end Paid
end

variable {F G : Flask} {f g : Hy Wine}

/-- Droppable symbolic error; two widths correspond to two solves or cutoff levels. -/
def Haze (F : Flask) (X : KV 4) : Prop :=
  ∃ H L, Strip (s 510) (s 480) H X ∧ Strip (s 700) (s 582) L X ∧
    F =ᶠ[nhdsZ X] H + L

namespace Haze

theorem first (h : Strip (s 510) (s 480) F X) : Haze F X :=
  ⟨F, 0, h, .zero, by rw [add_zero]⟩

theorem zero : Haze 0 X := first .zero

theorem congr (h : Haze F X) (e : G =ᶠ[nhdsZ X] F) : Haze G X :=
  let ⟨_, _, a, b, c⟩ := h
  ⟨_, _, a, b, e.trans c⟩

theorem sub (h : Haze F X) (k : Haze G X) : Haze (F - G) X := by
  obtain ⟨_, _, a, b, c⟩ := h
  obtain ⟨_, _, r, s, t⟩ := k
  refine ⟨_, _, a.sub r, b.sub s, ?_⟩
  rw [sub_add_sub_comm]
  exact c.sub t

theorem paid (h : Haze F X) : Paid tint depth F X :=
  let ⟨_, _, a, b, c⟩ := h
  (.congr (.add (a.paid (by positivity) (by zprice []))
    (b.paid (by positivity) (by zprice []))) c.symm)

end Haze

def Mirror (X : KV 4) (x : Hy (V 4)) (G : Flask) (g : Hy Wine) : Prop :=
  ∃ F, ∃ f : Hy Wine, DrawsAt F f X ∧ Haze (F - G) X ∧
    JetAt thin depth (stepR tint) (fun y => g y - f y) x

namespace Mirror

theorem draws (h : DrawsAt F f X) : Mirror X x F f :=
  ⟨F, f, h, by rw [sub_self]; exact .zero, by simp only [sub_self]; exact .zero⟩

theorem congr (h : Mirror X x F f) (e : G =ᶠ[nhdsZ X] F) (r : Ev (g =ᶠ[𝓝 x] f)) :
    Mirror X x G g :=
  let ⟨_, _, d, k, l⟩ := h
  ⟨_, _, d, k.congr ((EventuallyEq.refl ..).sub e),
    l.congr (r.mono fun h => h.sub (EventuallyEq.refl ..))⟩

theorem point {y : Hy (V 4)} (h : Mirror X x F f) (e : Ev (x = y)) : Mirror X y F f :=
  let ⟨_, _, a, b, c⟩ := h
  ⟨_, _, a, b, c.congr_point e⟩

theorem sub (h : Mirror X x F f) (k : Mirror X x G g) : Mirror X x (F - G) (f - g) := by
  obtain ⟨A, a, h, k₁, l⟩ := h
  obtain ⟨B, b, h', k₂, l'⟩ := k
  refine ⟨A - B, a - b, h.sub h', ?_, ?_⟩
  · rw [sub_sub_sub_comm]
    exact k₁.sub k₂
  · exact (l.sub l').congr (.of_forall
      (Eventually.of_forall fun _ => sub_sub_sub_comm ..))

/-- Cash an ordinary jet estimate using its symbolic counterpart. -/
theorem cash (h : Mirror X x G g) (hx : Reads X x) (hp : Paid p n G X)
    (l : p ≤ tint) (m : n ≤ depth) : JetAt thin n (stepR p) g x := by
  obtain ⟨F, f, d, a, b⟩ := h
  have hf : Paid p n F X := sub_add_cancel F G ▸ (a.paid.mono l m).add hp
  exact (((b.of_le (.of_forall m)).mono (stepR_thin_iff.mpr l)).add (hf.cash d hx)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

theorem radial (h : Mirror X x G g) (hx : Reads X x) (hg : HolAt G X)
    {v : KV 4} {w : Hy (V 4)} (hv : Reads v w) (vp : Price 0 v)
    (hp : Price p (difZ G X v)) (l : p ≤ tint) :
    ‖fderiv ℝ g x w‖ ≲[thin] stepR p := by
  obtain ⟨F, f, d, a, b⟩ := h
  have m : 1 ≤ depth := s_pos (by decide)
  have hf : Price p (difZ F X v) := by
    rw [← sub_add_cancel F G, Pi.add_def,
      (((a.paid.hol.hasDifZ v).add (hg.hasDifZ v))).difZ]
    exact ((a.paid.one m vp).mono l).add hp
  have hb := ((b.of_le (.of_forall m)).mono (stepR_thin_iff.mpr l))
  have hfw := (d.reads_difZ hx hv).price_norm_iff.mp hf
  have hbw := ((hb.fderiv (k := 0)).clm_apply_const (hv.price_norm_iff.mp vp)).val
  simp only [stepR_zero, one_mul] at hbw
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hbw.add hfw)
  filter_upwards [hb.cd, (d.jet hx 1).cd] with i db df
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
  rw [← add_apply,
    ← fderiv_add (db.differentiableAt (by simp)) (df.differentiableAt (by simp))]
  rw [show (fun y => g y - f y) + f = g from sub_add_cancel (g : Wine) f]
  rfl

end Mirror

/-! ## Stable changes of coordinates -/

section

variable {R : Type} [Field R]
abbrev Sq (R : Type) := Matrix (Fin 4) (Fin 4) R

def pull (j : Sq R) : Sq R →ₗ[R] Sq R where
  toFun t := jᵀ * t * j
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl

theorem pull_eq (j t : Sq R) : pull j t = jᵀ * t * j := rfl

theorem pull_mul (i j t : Sq R) : pull (i * j) t = pull j (pull i t) := by
  simp only [pull_eq, Matrix.transpose_mul, mul_assoc]

theorem pull_one (t : Sq R) : pull 1 t = t := by simp [pull_eq]

end

theorem pullP {J t : KM} (h : Price 0 J) (hp : Price p t) : Price p (pull J t) := by
  have a : Price 0 Jᵀ := fun i j => h j i
  simpa [pull_eq] using (a.mul hp).mul h

theorem pullH {S : Set (KV 4)} (h : Hol G S) (k : Hol F S) :
    Hol (fun X => pull (G X) (F X)) S :=
  ((h.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap).mul k).mul h

private def mulMap : RM →L[ℝ] RM →L[ℝ] RM :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mul ℝ RM))

theorem pullJet (h : JetAt thin n 1 g x) (k : JetAt thin n (stepR p) f x) :
    JetAt thin n (stepR p) (fun y => pull (g y) (f y)) x := by
  have t := h.map (LinearMap.toContinuousLinearMap
    (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  simpa only [one_mul, mul_one] using!
    (t.bilinear mulMap k (.const n)).bilinear mulMap h (.const n)

/-- Stable substitution with matrix field (usually the Jacobian). -/
structure Stable (X : KV 4) (Φ : KV 4 → KV 4) (J : Flask) (φ : Hy (V 4 → V 4))
    (j : Hy Wine) : Prop where
  hol : Hol Φ (disc 0 X)
  maps : Set.MapsTo Φ (disc 0 X) (disc 0 (Φ X))
  clean : Strip 0 0 J X
  map : DrawsAt Φ φ X
  mat : DrawsAt J j X

variable {Φ : KV 4 → KV 4} {J : Flask} {φ : Hy (V 4 → V 4)} {j : Hy Wine}

namespace Stable
variable (st : Stable X Φ J φ j)
include st

theorem strip : Strip 0 0 (fun Y => Φ Y - Φ X) X :=
  ⟨st.hol.sub (.const _), fun _ y => (mem_disc.mp (st.maps y)).price⟩

theorem sends (hw : 0 ≤ w) : Set.MapsTo Φ (disc w X) (disc w (Φ X)) := by
  intro y hy
  simpa only [mem_disc, zero_add, sub_zero, sub_self] using
    st.strip.hol.high_sub_disc st.strip.value (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)

theorem jet (hx : Reads X x) (h : JetAt thin n (stepR p) f (φ x)) :
    JetAt thin n (stepR p) (fun y => pull (j y) (f (φ y))) x := by
  refine pullJet ?_ (h.comp_centered ?_ (.const _))
  · simpa only [stepR_zero] using
      (st.clean.paid (q := 0) (n := n) le_rfl (by simp)).cash st.mat hx
  · simpa only [stepR_zero] using
      (st.strip.paid (q := 0) (n := n) le_rfl (by simp)).cash
        (st.map.sub (.const (st.map.reads hx))) hx

theorem stretch (hw : 0 ≤ w) (h : Strip p w F (Φ X)) :
    Strip p w (fun Y => pull (J Y) (F (Φ Y))) X :=
  ⟨pullH (st.clean.hol.mono (disc_anti hw))
    (h.hol.comp (st.hol.mono (disc_anti hw)) (st.sends hw)),
   fun _ y => pullP (st.clean.value _ (disc_anti hw y)) (h.value _ (st.sends hw y))⟩

theorem haze (h : Haze F (Φ X)) : Haze (fun Y => pull (J Y) (F (Φ Y))) X := by
  obtain ⟨_, _, a, b, c⟩ := h
  refine ⟨_, _, st.stretch (by positivity) a, st.stretch (by positivity) b, ?_⟩
  filter_upwards [st.map.tendsto.eventually c] with _ e
  rw [e, Pi.add_apply, map_add]; rfl

theorem mirror (hx : Reads X x) (h : Mirror (Φ X) (φ x) G g) :
    Mirror X x (fun Y => pull (J Y) (G (Φ Y))) (fun y => pull (j y) (g (φ y))) := by
  obtain ⟨F, f, d, a, b⟩ := h
  refine ⟨fun Y => pull (J Y) (F (Φ Y)), fun y => pull (j y) (f (φ y)), ?_, ?_, ?_⟩
  · exact (st.mat.transpose.matrix_mul (d.comp st.map)).matrix_mul st.mat
  · simpa only [Pi.sub_def, map_sub] using st.haze a
  · simpa only [map_sub] using st.jet hx b

end Stable

end

/-! ## Working domains

Yard is a Cartesian window somewhat larger than the one where we need
the Moon estimates. Deck is a polar window somewhat larger than the one
where we need the ring expansion. -/

open AxK
variable [AxK.Theory] [KerrK.Theory] [Atlas.Geometry] [ElemTheory]

def Span (a b : ℝ) (z : K) : Prop := ∃ r ∈ Set.Icc a b, Shadows z r

def Yard (X : KV 4) := Span 2.67 3.33 (srad X)

structure Deck (q : KV 4) : Prop where
  r : Span 2.98 3.02 (q 2)
  y : Span (-0.02) 0.02 (q 3)

def Focus (q : KV 4) := Shadows (bot2 q) (vec2 3 0)

variable {a b : ℝ} {z u : K}

theorem shift_sh (h : Shadows z a) (d : High 0 (u - z)) : Shadows u a := by
  simpa using d.shadows.add h

namespace Span

theorem price (h : Span a b z) : Price 0 z := let ⟨_, _, k⟩ := h; k.price

theorem exactP (h : Span a b z) (ha : 0 < a) : ExactPrice 0 z :=
  let ⟨_, ⟨l, _⟩, k⟩ := h
  k.exactPrice (ha.trans_le l).ne'

theorem shift (h : Span a b z) (d : High 0 (u - z)) : Span a b u :=
  let ⟨_, r, k⟩ := h
  ⟨_, r, shift_sh k d⟩

end Span

variable {X Y q q' : KV 4}

namespace Yard

theorem ball (h : Yard X) (d : Y ∈ disc 0 X) : Yard Y :=
  let ⟨_, a, p⟩ := mem_disc.mp d
  Span.shift h ⟨_, a, price_srad_sub p⟩

theorem exactP (h : Yard X) : ExactPrice 0 (srad X) := Span.exactP h (by norm_num)

theorem lower (h : Yard X) : 2.1 ≤ srad X := by
  obtain ⟨_, ⟨l, _⟩, sh⟩ := h
  norm_num
  exact (((Shadows.ofNat 21).div (.ofNat 10) (by norm_num)).lt sh
    (lt_of_lt_of_le (by norm_num) l)).le

theorem two (h : Yard X) : 2 < srad X := lt_of_lt_of_le (by norm_num) h.lower

theorem rotated (h : Yard X) (z) : Yard (rot z X) := by
  unfold Yard
  rwa [srad_rot]

end Yard

namespace Deck

theorem ball (h : Deck q) (d : q' ∈ disc 0 q) : Deck q' :=
  ⟨h.r.shift ((mem_disc.mp d).apply 2), h.y.shift ((mem_disc.mp d).apply 3)⟩

theorem exactP (h : Deck q) : ExactPrice 0 (q 2) := h.r.exactP (by norm_num)

theorem dom (h : Deck q) : q ∈ polarDom := by
  obtain ⟨⟨_, ⟨l, _⟩, a⟩, ⟨_, ⟨r, s⟩, b⟩⟩ := h
  exact ⟨a.pos (by linarith), b.abs.lt ((Shadows.real _).div (.ofNat _) (by norm_num))
    (by rw [abs_lt]; constructor <;> linarith [Real.two_le_pi])⟩

theorem yard (h : Deck q) : Yard (polar q) := by
  unfold Yard
  rw [srad_polar h.dom]
  exact let ⟨_, a, b⟩ := h.r; ⟨_, Set.Icc_subset_Icc (by norm_num) (by norm_num) a, b⟩

theorem exactDet (h : Deck q) : ExactPrice 0 (polarJac q).det := by
  have hc : ExactPrice 0 (q 3).cos :=
    let ⟨_, ⟨a, b⟩, c⟩ := h.y
    c.cos.exactPrice (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.two_le_pi])).ne'
  rw [det_polarJac]
  zprice [hc, h.exactP]

theorem unit (h : Deck q) : IsUnit (polarJac q).det :=
  isUnit_iff_ne_zero.mpr h.exactDet.ne_zero

end Deck

theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem proj (q : KV 4) (i : Fin 4) :
    DrawsAt (fun X => X i) (fun x => x i) q :=
  DrawsAt.id.apply i

theorem drawPol (q : KV 4) : DrawsAt polar Ax.polar q :=
  .pi (four (proj q 0)
    ((proj q 2).mul ((proj q 3).cos.mul (proj q 1).cos))
    ((proj q 2).mul ((proj q 3).cos.mul (proj q 1).sin))
    ((proj q 2).mul (proj q 3).sin))

theorem Deck.straight (h : Deck q) : Strip 0 0 (fun X => polar X - polar q) q := by
  refine ⟨(hol_polar q).sub (.const _), fun y hy => ?_⟩
  have p := (price_srad_iff.mp (h.ball hy).yard.exactP.price).sub
    (price_srad_iff.mp h.yard.exactP.price)
  exact four ((mem_disc.mp hy).price 0) (p 0) (p 1) (p 2)

theorem drawJac (q : KV 4) : DrawsAt polarJac Ax.polarJac q := by
  refine .matrix (fun i j => ?_)
  have r : Reads (Pi.single j 1 : KV 4) (Pi.single j (1 : ℝ)) := by
    intro l
    by_cases l = j <;> simp_all
    · exact .one
    · exact .zero
  simpa [Ax.fderiv_polar, difZ_polar] using
    ((drawPol q).difZ_apply (.const r)).apply i

theorem polAt (q : KV 4) : HolAt polar q := ⟨_, hol_polar q⟩

namespace Deck

theorem priceJ (h : Deck q) : Price 0 (polarJac q) := by
  intro i j
  have hv : Price 0 (Pi.single j 1 : KV 4) := by
    intro l
    by_cases a : l = j <;> simp [a, Price.one, Price.zero]
  have d := (h.straight.paid (q := 0) le_rfl (by simp)).one le_rfl hv
  rw [(((polAt q).hasDifZ _).sub (.const _)).difZ, difZ_polar, sub_zero] at d
  simpa using d i

theorem stable (h : Deck q) : Stable q polar polarJac Ax.polar Ax.polarJac := by
  refine ⟨hol_polar q, fun y d => ?_, ⟨hol_polarJac q, fun _ r => (h.ball r).priceJ⟩,
    drawPol q, drawJac q⟩
  simpa [mem_disc] using h.straight.hol.high_sub_disc h.straight.value
    d mem_disc_self (mem_disc.mp d)

theorem priceInv (h : Deck q) : Price 0 (polarJac q)⁻¹ := by
  simpa using h.priceJ.matrix_invZ h.exactDet.low

theorem invHol (h : Deck q) : Hol (fun z => (polarJac z)⁻¹) (disc 0 q) :=
  (hol_polarJac q).matrix_invZ (fun _ d => (h.ball d).exactDet)

end Deck

namespace Focus

theorem deck (h : Focus q) : Deck q :=
  ⟨⟨3, by constructor <;> norm_num, Shadows.apply h 0⟩,
   ⟨0, by constructor <;> norm_num, Shadows.apply h 1⟩⟩

theorem ball (h : Focus q) (d : q' ∈ disc 0 q) : Focus q' := by
  refine Shadows.pi ?_
  intro i
  fin_cases i
  · exact shift_sh (Shadows.apply h 0) ((mem_disc.mp d).apply 2)
  · exact shift_sh (Shadows.apply h 1) ((mem_disc.mp d).apply 3)

end Focus

/-- Set both fiber coordinates to zero. -/
def floorQ (q : KV 4) : KV 4 := vec4 0 0 (q 2) (q 3)

theorem Deck.floor (h : Deck q) : Deck (floorQ q) := ⟨h.r, h.y⟩

theorem jacShiftZ (z : K) (q : KV 4) : polarJac (shiftZ z q) = rotM z * polarJac q := by
  suffices ∀ v, polarJac (shiftZ z q) *ᵥ v = rotM z *ᵥ (polarJac q *ᵥ v) from
    Matrix.ext_of_mulVec_single (fun i => by rw [this, Matrix.mulVec_mulVec])
  intro v
  have e : HasDifZ (shiftZ z) q v v := by
    have m : shiftZ z = fun x => x + vec4 0 z 0 0 := by
      funext x
      exact ext4 (add_zero _).symm rfl (add_zero _).symm (add_zero _).symm
    rw [m]
    simpa using HasDifZ.id (x := q) (v := v) |>.add (.const (vec4 0 z 0 0))
  have l := (e.comp (polAt _)).difZ
  have r := (((polAt q).hasDifZ v).linear ((rotM z).toLin')).difZ
  simp only [Matrix.toLin'_apply, difZ_polar, rotM_mulVec, polar_shiftZ] at l r
  rw [rotM_mulVec, ← l, r]

theorem orth (z : K) : (rotM z)ᵀ * rotM z = 1 := by
  rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]

theorem toricPull {F : Flask} (h : ToricAt F X) (z : K) :
    pull (rotM z) (F (rot z X)) = F X := by
  rw [pull_eq, h.axial, mul_assoc, mul_assoc, orth, mul_one, ← mul_assoc, orth, one_mul]

def cross (F : Flask) (q : KV 4) := pull (polarJac q) (F (polar q))

theorem cross_floor {F : Flask} (ht : ∀ X, Yard X → ToricAt F X) (h : Deck q) :
    cross F q = cross F (floorQ q) := by
  let q' := shiftZ (q 1) (floorQ q)
  have e : q = shiftT (q 0) q' := ext4 (by simp [shiftT, q', AxK.shiftZ, floorQ])
    (zero_add _).symm rfl rfl
  have k : Deck q' := ⟨h.r, h.y⟩
  conv => lhs; rw [e]
  unfold cross
  rw [polar_shiftT, (ht _ k.yard).time, show polarJac (shiftT (q 0) q') = polarJac q' from rfl]
  unfold q'
  rw [polar_shiftZ, jacShiftZ, pull_mul, toricPull (ht _ h.floor.yard)]

/-! ## Kerr reference -/

abbrev base : Flask := KerrK.bl Atlas.spin

theorem spinP : Price sVal Atlas.spin := by
  unfold Atlas.spin
  zprice [Price.mon sVal]

theorem spin_in : Atlas.spin ∈ disc 0 0 := by zprice [spinP]

namespace Yard

theorem small (d : z ∈ disc 0 0) : |z| ≤ 1 / 2 :=
  ((shift_sh .zero (mem_disc.mp d)).abs.lt
    (Shadows.one.div (.ofNat _) (by norm_num)) (by norm_num)).le

theorem outer (h : Yard X) (d : z ∈ disc 0 0) : (z, X) ∈ KerrK.outer :=
  ⟨(small d).trans_lt (by norm_num), (KerrK.rplus_le _).trans_lt h.two⟩

theorem toric (h : Yard X) : ToricAt base X := KerrK.toric_bl (h.outer spin_in)

private theorem stripRef_aux {F : K → Flask}
    (h : Hol (Function.uncurry F) (disc 0 (z, X)))
    (p : ∀ Y ∈ disc 0 X, Price 0 (F z Y)) : Strip 0 0 (F z) X :=
  ⟨h.comp ((Hol.const z).pair .id) (fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩), p⟩

theorem stripRef (h : Yard X) (d : z ∈ disc 0 0) : Strip 0 0 (KerrK.bl z) X :=
  stripRef_aux (KerrK.hol_bl (small d) h.lower)
    (fun _ hy => KerrK.price_bl (small d) (h.ball hy).lower)

theorem strip (h : Yard X) : Strip 0 0 base X := h.stripRef spin_in

private theorem fix_aux {F : K → Flask} {f : Hy (ℝ → Wine)} {r : Hy ℝ}
    (h : DrawsAt (Function.uncurry F) (Function.uncurry f) (z, X)) (hr : Reads z r) :
    DrawsAt (F z) (f r) X :=
  h.comp ((DrawsAt.const hr).pair .id)

theorem ref (h : Yard X) (d : z ∈ disc 0 0) {r : Hy ℝ} (hr : Reads z r) :
    DrawsAt (KerrK.bl z) (Kerr.bl r) X := by
  refine fix_aux (f := Kerr.bl) (KerrK.model_bl.drawsAt KerrK.tame_bl ⟨0, ?_⟩) hr
  rw [disc_prod, disc_eq d]
  exact fun _ m => (h.ball m.2).outer m.1

private theorem diff_aux {F : K → Flask} (h : Hol (Function.uncurry F) (disc 0 (0, X)))
    (p : ∀ z ∈ disc 0 0, ∀ Y ∈ disc 0 X, Price 0 (F z Y)) :
    ∀ Y ∈ disc 0 X, Price sVal ((F Atlas.spin - F 0) Y) := by
  intro Y hy
  have m : Price sVal ((Atlas.spin, Y) - (0, Y)) :=
    ⟨by simpa using spinP, by simp⟩
  have r := h.price_sub_disc (p := 0)
    (by rw [disc_prod]; exact fun _ a => p _ a.1 _ a.2)
    (by rw [disc_prod]; exact ⟨spin_in, hy⟩)
    (by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩) m
  rw [sub_zero, zero_add] at r
  exact r

theorem diff (h : Yard X) : Strip sVal 0 (base - KerrK.bl 0) X :=
  ⟨(h.strip.sub (h.stripRef mem_disc_self)).hol,
   diff_aux (KerrK.hol_bl (by norm_num) h.lower)
     (fun _ d => (h.stripRef d).value)⟩

theorem draw (h : Yard X) : DrawsAt base (Kerr.bl holeSpin) X :=
  h.ref spin_in Atlas.spin_reads

end Yard

/-! ## Center geometry -/

def gap (q : KV 4) : K := |q 2 - 3| + |q 3|

variable [Ridge] {j : Center} {p : ℝ}

def spot (j : Center) := Atlas.mer (loc j) 0

def miss (X : KV 4) (j : Center) := |srad X - spot j| + |X 3|

def Remote (p : ℝ) (X : KV 4) := ∀ j, Low p (miss X j)

/-- Meridian coordinate in ring units. -/
def pin (j : Center) (q : KV 4) := pinpoint j (Atlas.unmer (bot2 q))

theorem price_gap : Price p (gap q) ↔ Price p (q 2 - 3) ∧ Price p (q 3) := by
  unfold gap
  zprice +sign []

theorem price_miss : Price p (miss X j) ↔ Price p (srad X - spot j) ∧ Price p (X 3) := by
  unfold miss
  zprice +sign []

theorem Remote.rot (h : Remote p X) (z : K) : Remote p (AxK.rot z X) := by
  intro j
  rw [miss, srad_rot]
  exact h j

open Ell

theorem mer_p {x y : KV 2} (hx : x ∈ Mer.thin) (hy : y ∈ Mer.thin)
    (h : Price p (x - y)) : Price p (Atlas.mer x - Atlas.mer y) := by
  by_cases d : x ∈ disc 0 y
  · simpa using (Atlas.mer_hol.mono (Atlas.Geometry.thin_open hy)).price_sub_disc
      (fun _ hm => (Atlas.mer_sh (Atlas.Geometry.thin_open hy hm)).price)
      d mem_disc_self h
  zprice [d, h, (Atlas.mer_sh hx).price, (Atlas.mer_sh hy).price]

theorem spot_p (j : Center) : Price DVal (spot j - Atlas.rad) := by
  have e := (mer_p (loc_sh j) (show (0 : KV 2) ∈ Mer.thin from Shadows.zero)
    (p := DVal) (by simpa using loc_price j)) 0
  rwa [Atlas.mer_zero] at e

theorem spot3 (j : Center) : Price sVal (spot j - 3) := by
  have e : Price sVal (Atlas.rad - 3) := by
    rw [Atlas.rad, add_sub_cancel_left]
    zprice [Price.real ridgeR]
  rw [← sub_add_sub_cancel (spot j) Atlas.rad]
  zprice [e, spot_p j]

theorem Focus.gap (h : Focus q) (hp : Price 0 (pin j q)) :
    Price rVal (q 2 - spot j) ∧ Price rVal (q 3) := by
  unfold pin pinpoint at hp
  have d : Price rVal (Atlas.unmer (bot2 q) - loc j) := by zprice [hp]
  have e := mer_p (Atlas.unmer_sh h) (loc_sh j) d
  rw [Atlas.mer_unmer h] at e
  refine ⟨e 0, ?_⟩
  have f : Price rVal (q 3 - 0 / Atlas.rad) := e 1
  simpa using f

theorem Focus.small (h : Focus q) (hp : Price 0 (pin j q)) : Price sVal (Shop.gap q) := by
  rw [price_gap]
  obtain ⟨a, b⟩ := h.gap hp
  rw [← sub_add_sub_cancel (q 2) (spot j)]
  zprice [a, b, spot3 j]

theorem Focus.tight (h : Focus q) (hp : Price 0 (pin j q)) :
    Price rVal (miss (polar q) j) := by
  obtain ⟨a, b⟩ := h.gap hp
  rw [price_miss, srad_polar h.deck.dom]
  have c : Price rVal (q 3).sin := b.of_abs_le (by simpa using K.abs_sin_sub_sin_le (q 3) 0)
  refine ⟨a, ?_⟩
  change Price _ (q 2 * (q 3).sin)
  zprice [c, h.deck.exactP]

private theorem high_of_sin (hu : |u| < K.pi / 2) (h : High p u.sin) : High p u := by
  have r := Reads.rep u
  have s : ExactPrice 0 K.pi := (Shadows.real _).exactPrice Real.pi_pos.ne'
  have le : (2 / K.pi)*|u| ≤ |u.sin| := by
    refine (((Reads.ofNat 2).div (.real _) s.ne_zero).mul r.abs).le r.sin.abs ?_
    exact (r.abs.ev_lt ((Reads.real _).div (.ofNat 2) (by norm_num)) hu).mono
      (fun h => Real.mul_abs_le_abs_sin h.le)
  zprice +sign [h, s, le, (Shadows.real _).pos Real.pi_pos]

theorem Deck.remote (h : Deck q) (hp : p < sVal) (l : Low p (gap q)) :
    Remote p (polar q) := by
  intro j d
  rw [miss, srad_polar h.dom] at d
  change High p (|q 2 - spot j| + |q 2 * (q 3).sin|) at d
  have u := high_of_sin h.dom.2 (p := p) (by zprice +sign [d, h.exactP])
  apply l
  rw [gap, ← sub_add_sub_cancel (q 2) (spot j)]
  zprice +sign [d, spot3 j, hp, u]

/-! ## Polar boxes -/

def split (a b : ℝ) (i : Fin 4) := if i < 2 then a else b
def tray (a b : ℝ) (q : KV 4) := box (split a b) q

theorem tray_anti {a' b'} (ha : a ≤ a') (hb : b ≤ b') : tray a' b' q ⊆ tray a b q :=
  box_anti (four ha ha hb hb)

theorem disc_tray (ha : a ≤ p) (hb : b ≤ p) : disc p q ⊆ tray a b q :=
  disc_subset_box (four ha ha hb hb)

theorem tray_disc (ha : p ≤ a) (hb : p ≤ b) : tray a b q ⊆ disc p q := by
  rw [← box_const]
  exact box_anti (four ha ha hb hb)

theorem bot_tray (d : q' ∈ tray a b q) : bot2 q' ∈ disc b (bot2 q) := by
  refine high_pi_iff.mpr ?_
  intro i
  fin_cases i
  · exact d 2
  · exact d 3

theorem floor_tray (d : q' ∈ tray a b q) : floorQ q' ∈ disc b (floorQ q) :=
  high_pi_iff.mpr (four (by simp [floorQ]) (by simp [floorQ]) (d 2) (d 3))

theorem floor_hol {S} : Hol floorQ S :=
  hol_pi_iff.mpr (four (.const 0) (.const 0) (Hol.id.apply 2) (Hol.id.apply 3))

/-- Atlas Jacobian back from polar components to chart
(arguments of the ring metric). Depends only on base variables. -/
def stem (q : KV 4) := (Atlas.polarJac (Atlas.unpolar q))⁻¹

theorem stem_same (e : bot2 q = bot2 q') : stem q = stem q' := by
  simp only [stem, Atlas.polarJac, Atlas.unpolar, bot2_stack2, e]

namespace Focus
open Atlas.Geometry

theorem domain (h : Focus q) : Atlas.unpolar q ∈ Atlas.domain := Atlas.unpolar_maps h

theorem chart (h : Focus q) : Atlas.chart (Atlas.unpolar q) = polar q := by
  rw [Atlas.chart, Atlas.polar_unpolar h]

theorem tube (h : Focus q) : polar q ∈ Mer.tube := h.chart ▸ chart_maps h.domain

theorem jacAt (h : Focus q) : Mer.jacAt (polar q) = Atlas.chartJac (Atlas.unpolar q) :=
  (congrArg Mer.jacAt h.chart).symm.trans (jacAt_chart h.domain)

theorem exact (h : Focus q) : ExactPrice 0 (Mer.jacAt (polar q)).det :=
  h.jacAt ▸ chartJac_det_exact h.domain

theorem stem_eq (h : Focus q) :
    stem q = (Mer.jacAt (polar q))⁻¹ * polarJac q := by
  rw [h.jacAt, Atlas.chartJac, Atlas.polar_unpolar h, Matrix.mul_inv_rev, mul_assoc,
    Matrix.nonsing_inv_mul _ h.deck.unit, mul_one]
  rfl

theorem stemP (h : Focus q) : Price 0 (stem q) := by
  rw [h.stem_eq, h.jacAt]
  simpa using ((chartJac_limited h.domain).price.matrix_invZ
    (chartJac_det_exact h.domain).low).mul h.deck.priceJ

theorem stemHol (h : Focus q) : Hol stem (disc 0 q) :=
  ((((jacAt_hol h.tube).comp (hol_polar q) h.deck.stable.maps).matrix_invZ
    (fun _ d => (h.ball d).exact)).mul (hol_polarJac q)).congr
    (fun _ d => (h.ball d).stem_eq.symm)

theorem stemLift : LiftsOn stem {q | Focus q} := by
  obtain ⟨J, m⟩ := jacAt_lifts
  refine ⟨fun x => (J (Ax.polar x))⁻¹ * Ax.polarJac x, fun q (h : Focus q) x hx => ?_⟩
  rw [h.stem_eq]
  exact (((DrawsAt.const (a := q) (m h.tube ((drawPol q).reads hx))).matrix_inv
    h.exact.ne_zero).reads hx).matMul ((drawJac q).reads hx)

theorem pinHol (h : Focus q) (j : Center) : Hol (pin j) (disc 0 q) :=
  (pinpoint_hol j).comp (Atlas.unmer_hol.comp (hol_bot2 Hol.id) (fun _ d => h.ball d))
    (fun _ _ => trivial)

theorem pinLift (j) : LiftsOn (pin j) {q | Focus q} :=
  (pinpoint_lifts j).comp ((show LiftsOn Atlas.unmer _ from ⟨_, Atlas.unmer_model⟩).comp
    (lifts_bot2 LiftsOn.id) (fun _ h => h)) (fun _ _ => trivial)

theorem pin_disc (h : Focus q) (hb : 0 ≤ b)
    (d : q' ∈ tray a b q) (j : Center) :
    pin j q' ∈ disc (b - rVal) (pin j q) := by
  apply pinpoint_disc
  obtain ⟨X, m, e⟩ := (mer_disc hb (Atlas.unmer_sh h)).surjOn
    (by rw [Atlas.mer_unmer h]; exact bot_tray d)
  rw [← e, Atlas.unmer_mer (thin_open (Atlas.unmer_sh h) (disc_anti hb m))]
  exact m

theorem project (h : Focus q) (j : Center) :
    pinpoint j (Mer.project (polar q)) = pin j q := by
  rw [(congrArg Mer.project h.chart).symm.trans (project_chart h.domain),
    Atlas.unpolar, bot2_stack2]
  rfl

end Focus

theorem Deck.focus (h : Deck q) (m : polar q ∈ Mer.tube) : Focus q := by
  obtain ⟨p, hp, e⟩ := Atlas.Geometry.chart_surj m
  have k : Focus (Atlas.polar p) := Atlas.polar_maps hp
  have d : bot2 q = bot2 (Atlas.polar p) :=
    ext2 ((srad_polar h.dom).symm.trans ((congrArg srad e.symm).trans (srad_polar k.deck.dom)))
      ((latitude_polar h.dom).symm.trans
        ((congrArg latitude e.symm).trans (latitude_polar k.deck.dom)))
  unfold Focus
  rw [d]
  exact k

/-! ## Moon tests

The Moon estimates only need to mirror one sample at the point of
interest. This may be from a different venue than the neighbors;
at distant times we can also rotate the sample. -/

abbrev tall : ℝ := 2 * hVal
abbrev quiet : ℝ := rVal + s 285
abbrev quick : ℝ := -s 300 - (s 285 : ℝ)

def radial (X : KV 4) := ktx 0 (ksp X)

theorem Yard.rad (h : Yard X) : Price 0 (radial X) :=
  let p := price_srad_iff.mp h.exactP.price
  four Price.zero (p 0) (p 1) (p 2)

structure Sample (X : KV 4) (F : Flask) : Prop where
  hol : HolAt F X
  value : Price tall (F X)
  bill (v) : Price 0 v → Price quick (difZ F X v)
  cheap : Price (tall - quiet) (difZ F X (radial X))
  far {p : ℝ} : 0 ≤ p → p < rVal → Remote p X →
    ∃ G, Strip tall p G X ∧ F =ᶠ[nhdsZ X] G

def Looks (x : Hy (V 4)) (g : Hy Wine) : Prop :=
  ∃ (t : Hy ℝ) (X : KV 4) (y : Hy (V 4)) (F : Flask),
    Reads X y ∧ Yard X ∧ Ev (x = Ax.shiftT t y) ∧ Sample X F ∧
    Mirror X y (base + F) (g ∘ Ax.shiftT t)

variable {F G : Flask}

theorem rotStable {r : Hy ℝ} (hr : Reads z r) (X : KV 4) :
    Stable X (rot z) (fun _ => rotM z) (Ax.rot r) (fun _ => Ax.rotM r) := by
  have a := DrawsAt.const (a := X) (model_rotM trivial hr)
  refine ⟨(hol_rot_const z).mono (Set.subset_univ _), ?_,
    ⟨.const _, fun _ _ => price_rotM _⟩, ?_, a⟩
  · rintro Y ⟨p, d, m⟩
    refine ⟨_, d, ?_⟩
    rw [← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub, rotM_mulVec]
    exact price_rot _ m
  · simpa only [rotM_mulVec, Ax.rotM_mulVec] using a.mulVec .id

namespace Sample

theorem rotated (h : Sample (rot z X) F) :
    Sample X (fun Y => pull (rotM z) (F (rot z Y))) := by
  have a := rotStable (Reads.rep z) X
  have d (v) : difZ (fun Y => pull (rotM z) (F (rot z Y))) X v =
      pull (rotM z) (difZ F (rot z X) (rot z v)) := by
    have m : HasDifZ (rot z) X v (rot z v) := by
      simpa only [Matrix.toLin'_apply, rotM_mulVec] using
        HasDifZ.id (x := X) (v := v) |>.linear (rotM z).toLin'
    exact ((m.comp h.hol).linear _).difZ
  refine ⟨(h.hol.comp ⟨_, a.hol⟩).linear _, pullP (price_rotM z) h.value, ?_, ?_, ?_⟩
  · intro v pv
    rw [d]
    exact pullP (price_rotM z) (h.bill _ (price_rot _ pv))
  · rw [d, show rot z (radial X) = radial (rot z X) from ext4 rfl rfl rfl rfl]
    exact pullP (price_rotM z) h.cheap
  · intro p hp hp' hr
    obtain ⟨_, k, e⟩ := h.far hp hp' (hr.rot z)
    refine ⟨_, a.stretch hp k, ?_⟩
    filter_upwards [a.map.tendsto.eventually e] with _ e
    rw [e]

theorem add (h : Sample X F) (k : Sample X G) : Sample X (F + G) := by
  refine ⟨h.hol.add k.hol, h.value.add k.value, ?_, ?_, ?_⟩
  · intro v pv
    rw [Pi.add_def, h.hol.difZ_add k.hol]
    exact (h.bill v pv).add (k.bill v pv)
  · rw [Pi.add_def, h.hol.difZ_add k.hol]
    exact h.cheap.add k.cheap
  · intro p a b c
    obtain ⟨_, f, e⟩ := h.far a b c
    obtain ⟨_, g, d⟩ := k.far a b c
    exact ⟨_, ⟨f.hol.add g.hol, fun _ y => (f.value _ y).add (g.value _ y)⟩, e.add d⟩

theorem small (h : Sample X F) : Paid tall 0 F X := by
  refine ⟨h.hol, ?_⟩
  rintro (_|m) _ v _
  · simpa using h.value
  · omega

theorem first (h : Sample X F) : Paid quick 1 F X := by
  refine ⟨h.hol, ?_⟩
  rintro (_|_|m) _ v hv
  · exact (h.small.jet 0 le_rfl v hv).mono (by zprice [])
  · simpa only [iterZ_succ, iterZ_zero] using h.bill _ (hv 0)
  · omega

theorem remote {n : ℕ} (h : Sample X F)
    (hp : 0 ≤ p) (hp' : p < rVal) (hr : Remote p X) :
    Paid (tall - n * p) n F X :=
  let ⟨_, g, e⟩ := h.far hp hp' hr
  (g.paid hp le_rfl).congr e.symm

end Sample

/-- The soft part (difference from BL) across the yard. -/
structure Nectar where
  soft : Flask
  toric : ∀ X, Yard X → ToricAt soft X
  lifts : LiftsOn soft {X | Yard X}
  clear : ∀ X, Yard X → Strip tall quiet soft X
  far {X : KV 4} {p : ℝ} : Yard X → 0 ≤ p → p < rVal → Remote p X → Hol soft (disc p X)

namespace Nectar
variable (n : Nectar)

theorem sample (h : Yard X) : Sample X n.soft := by
  have c := n.clear X h
  have d : Paid (tall - quiet) 1 n.soft X := c.paid (by zprice []) (by simp)
  refine ⟨d.hol, c.value X mem_disc_self, fun _ v => (d.one le_rfl v).mono (by zprice []),
    d.one le_rfl h.rad, fun hp => ?_⟩
  refine fun hp' hr => ⟨_, ⟨n.far h hp hp' hr, fun _ m =>
    (n.clear _ (h.ball (disc_anti hp m))).value _ mem_disc_self⟩, EventuallyEq.refl ..⟩

/-- Transverse analyticity of the soft polar perturbation. Later we
take p = valuation of gap plus h (i.e., min of the two valuations). -/
theorem crossHol (h : Deck q) (hp : 0 ≤ p) (hr : p < sVal → Low p (gap q)) :
    Hol (cross n.soft) (tray 0 (p + s 315) q) := by
  have w : 0 ≤ p + s 315 := by zprice [hp]
  have c : Hol (cross n.soft) (disc (p + s 315) (floorQ q)) := by
    have s := h.floor.stable
    refine pullH (s.clean.hol.mono (disc_anti w))
      (Hol.comp ?_ (s.hol.mono (disc_anti w)) (s.sends w))
    by_cases t : p < sVal
    · have r := h.floor.remote t (hr t)
      exact (n.far h.floor.yard hp (by zprice [t]) r).mono (disc_anti (by zprice []))
    · exact (n.clear _ h.floor.yard).hol.mono (disc_anti (by zprice [t]))
  exact (c.comp floor_hol (fun _ d => floor_tray d)).congr
    (fun _ d => (cross_floor n.toric (h.ball (tray_disc le_rfl w d))).symm)

end Nectar
end

/-!
## Pricing the Moon tests

Away from boxes of high gradients we exploit ordinary transverse
analyticity. Even in the innermost boxes, radial derivatives don't pay
for the oscillation. These estimates are local to a single matched germ;
in particular there's no need for periodicity of the final metric.
-/

open Ultra ZoomCalc Filter Topology
open scoped Matrix ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Block]
variable [TransferTheory] [ArcTheory]
variable [AxK.Theory] [KerrK.Theory] [Atlas.Geometry] [ElemTheory]
variable [Ridge]
open AxK

open Sky.Photon (Band R)
open RSky

namespace Test
variable [Kerr.BLTheory]

section
variable [UIdx]

abbrev G : ℝ := s 300
abbrev factor : ℝ := d ^ (-G)

def centerK (j : Center) := (spot j - 3) / sZ
def center (j : Center) : ℝ := rep (centerK j)

/-- All estimates to be tested at a single point. -/
structure Stamp (g : Wine) (x : V 4) : Prop where
  bound : Bounds photonWidth factor center g x
  close : ‖g x - Kerr.bl 0 x‖ ≤ d ^ (s 190 : ℝ)
  bounded : jnorm 1 g x ≤ d ^ (-(s 410 : ℝ))
  far : 0.089 ≤ R photonWidth x → jnorm 2 (g - Kerr.bl 0) x ≤ d ^ (s 190 : ℝ)
  away : 1 / (s 210 : ℝ) ≤ |Ax.srad x - 3| + |x 3| →
    jnorm depth (g - Kerr.bl holeSpin) x ≤ h ^ 2 * d ^ (-(s 340 : ℝ))

theorem shiftT (t) : Ax.shiftT t = fun x => x + vec4 t 0 0 0 := by
  funext x
  exact ext4 rfl (add_zero _).symm (add_zero _).symm (add_zero _).symm

theorem jshift {n t y r} {g : Wine}
    (h : jnorm n (g ∘ Ax.shiftT t) y ≤ r) : jnorm n g (Ax.shiftT t y) ≤ r := by
  simpa only [jnorm_le_iff, shiftT, Function.comp_def, iteratedFDeriv_comp_add_right] using h

theorem Stamp.shift {t y} {g : Wine} (a : Stamp (g ∘ Ax.shiftT t) y) :
    Stamp g (Ax.shiftT t y) := by
  have e z : g ∘ Ax.shiftT t - Kerr.bl z = (g - Kerr.bl z) ∘ Ax.shiftT t := by
    funext u
    simp only [Pi.sub_apply, Function.comp_apply, (Kerr.toric_bl z u).time t]
  refine ⟨?_, ?_, jshift a.bounded, fun k => jshift (e _ ▸ a.far k),
    fun k => jshift (e _ ▸ a.away k)⟩
  · have d (f : Wine) : fderiv ℝ (f ∘ Ax.shiftT t) y = fderiv ℝ f (Ax.shiftT t y) := by
      rw [shiftT]
      exact fderiv_comp_add_right _
    have h := a.bound
    dsimp only [Bounds] at h
    rw [e, d] at h
    exact h
  · rw [(Kerr.toric_bl 0 y).time t]
    exact a.close

end

variable {X : KV 4} {x : Hy (V 4)} {j : Center}

theorem centerP (j) : Price G (centerK j - K.real 0.005) := by
  have e : centerK j - K.real 0.005 = (spot j - Atlas.rad) / sZ := by
    rw [centerK, Atlas.rad, show ridgeR = 0.005 by norm_num [ridgeR]]
    field_simp [(mon_pos sVal).ne']
    ring
  rw [e]
  zprice [spot_p j]

theorem powF [UIdx] (a : ℝ) : factor ^ a = d ^ (-G * a) := (Real.rpow_mul d_pos.le _ _).symm

theorem size {p : ℝ} {z : K} {a : Hy ℝ} (r : Reads z a) (h : High p z) :
    Ev (a ≤ d ^ p) := by
  refine (r.ev_lt (mon_reads p) ?_).mono (fun h => h.le)
  zprice +sign [h, mon_pos p]

theorem sizeF {p : ℝ} {z : K} {a : Hy ℝ} (r : Reads z a) (h : High (-G * p) z) :
    Ev (a ≤ factor ^ p) := by
  simp only [powF]
  exact size r h

theorem centers : Ev (∀ j, |center j - 0.005| ≤ factor ^ (-0.95 : ℝ)) := by
  exact eventually_all.mpr (fun j =>
    sizeF ((Reads.rep _).sub (Reads.real _)).abs (by zprice [centerP j]))

def distK (X : KV 4) := (srad X - 3) / sZ

theorem distRead (r : Reads X x) : Reads (distK X) (R photonWidth x) :=
  ((model_srad trivial r).sub (.ofNat _)).div sZ_reads (mon_pos _).ne'

theorem horizontal {a : ℝ} (h : High (sVal + a) (miss X j)) :
    High a (distK X - centerK j) := by
  rw [distK, centerK, ← sub_div, sub_sub_sub_cancel_right]
  unfold miss at h
  zprice +sign [h]

theorem vertical (r : Reads X x) {a : ℝ} (h : High (sVal + -G * a) (miss X j)) :
    Ev (|x 3| ≤ photonWidth * factor ^ a) := by
  unfold miss at h
  exact (sizeF (p := a) ((r 3).abs.div sZ_reads (mon_pos _).ne')
    (by zprice +sign [h])).mono fun h => (div_le_iff₀' photonWidth_pos).mp h

theorem outside (r : Reads X x) (n : ¬ Ev (nearby photonWidth factor x)) :
    Remote (sVal + -G * -0.8) X := by
  intro j h
  exact n ((sizeF ((distRead r).sub (.real _)).abs (by
    rw [← sub_add_sub_cancel _ (centerK j)]
    zprice [horizontal h, centerP j])).and (vertical r h))

theorem outside' (r : Reads X x) (n : ¬ Ev (mite photonWidth factor center x)) :
    Remote (sVal + -G * -1.4) X := by
  intro j h
  have e : Ev (|R photonWidth x - center j| ≤ factor ^ (-1.4 : ℝ)) :=
    sizeF ((distRead r).sub (.rep _)).abs (by zprice [horizontal h])
  exact n ((e.mono fun h => ⟨_, h⟩).and (vertical r h))

theorem distant (r : Reads X x) (h : Ev (0.089 ≤ R photonWidth x)) : Remote sVal X := by
  intro j d
  have e : High 0 (distK X - centerK j) := horizontal (by rwa [add_zero])
  have f := shift_sh (shift_sh (Shadows.real 0.005)
    (u := centerK j) (by zprice [centerP j])) e
  exact ((Reads.real _).le (distRead r) h).not_gt (f.lt (.real _) (by norm_num))

theorem away (r : Reads X x)
    (h : Ev (1 / (s 210 : ℝ) ≤ |Ax.srad x - 3| + |x 3|)) : Remote 0 X := by
  intro j d
  have e : High 0 (|srad X - 3| + |X 3|) := by
    rw [← sub_add_sub_cancel _ (spot j)]
    unfold miss at d
    zprice +sign [d, spot3 j]
  exact ((Reads.real _).le (((model_srad trivial r).sub (.ofNat _)).abs.add (r 3).abs) h).not_gt
    (e.shadows.lt (.real _) (one_div_pos.mpr (Nat.cast_pos.mpr (s_pos (by decide)))))

theorem power {p q : ℝ} {a : Hy ℝ} (h : a ≲[thin] stepR p) (l : q < p) : Ev (a ≤ d ^ q) := by
  have k : a ≺[thin] stepR q := fun g => stepR_thin_strict_iff.mpr l (g.trans h)
  filter_upwards [k.strict.lt] with _ r
  rw [abs_of_pos (stepR_pos _), stepR_eq, Block.zoom_eps] at r
  exact (le_abs_self _).trans r.le

theorem width [UIdx] : photonWidth = d ^ sVal := (Real.rpow_sub d_pos _ _).symm

theorem tiny [UIdx] (a : ℝ) : photonWidth / factor ^ a = d ^ (sVal - -G * a) := by
  rw [width, powF, ← Real.rpow_sub d_pos]

theorem small [UIdx] (a : ℝ) : photonWidth * factor ^ a = d ^ (sVal + -G * a) := by
  rw [width, powF, Real.rpow_add d_pos]

theorem spin_eq [UIdx] : √3 * photonWidth / 2 = holeSpin := rfl

theorem unitBound {g : Wine} {x : V 4} {z : ℝ} (h : jnorm 1 g x ≤ z) (i) :
    ‖fderiv ℝ g x (Pi.single i 1)‖ ≤ z :=
  ((fderiv ℝ g x).le_opNorm _).trans (by
    simpa [Pi.norm_single] using! (fderiv_le_jnorm le_rfl).trans h)

variable {F : Flask} {g : Hy Wine}

theorem bound (r : Reads X x) (y : Yard X) (s : Sample X F)
    (m : Mirror X x F (g - Kerr.bl holeSpin)) :
    Ev (Bounds photonWidth factor center g x) := by
  simp only [Bounds, spin_eq, tiny, small, ev_and, ev_imp, ev_const]
  have hd : 1 ≤ depth := s_pos (by decide)
  have earn {p q : ℝ} (hp : Paid p 1 F X) (l : p ≤ tint) (l' : q < p) :
      Ev (∀ i, ‖(fderiv ℝ (g - Kerr.bl holeSpin) x) (Pi.single i 1)‖ ≤ d ^ q) :=
    (power (m.cash r hp l hd).bound l').mono unitBound
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · exact power (m.cash r s.small (by zprice []) (Nat.zero_le _)).val (by zprice [])
  · exact fun h => earn (s.remote (by zprice []) (by zprice []) (outside r h))
      (by zprice []) (by zprice [])
  · exact fun _ h => earn (s.remote (by zprice []) (by zprice []) (outside' r h))
      (by zprice []) (by zprice [])
  · simp only [powF]
    exact earn s.first (by zprice []) (by zprice [])
  · have w : Reads (radial X) (tx 0 (sp x)) := four Reads.zero (r 1) (r 2) (r 3)
    exact power (m.radial r s.hol w y.rad s.cheap (by zprice [])) (by zprice [])

/-- Also subtract a different BL background. -/
theorem compare (r : Reads X x) (y : Yard X)
    (m : Mirror X x (base + F) g) {p : ℝ} {n : ℕ}
    (k : Paid p n F X) (l : p ≤ sVal) (u : n ≤ depth) (v : (s 190 : ℝ) < p) :
    Ev (jnorm n (g - Kerr.bl 0) x ≤ d ^ (s 190 : ℝ)) := by
  have a : Paid p n (base + F - KerrK.bl 0) X := by
    rw [add_sub_right_comm]
    exact (y.diff.paid le_rfl (by simpa using l)).add k
  exact power ((m.sub (.draws (y.ref mem_disc_self Reads.zero))).cash r a (by zprice [l]) u).bound v

theorem AwayCost [UIdx] :
    h ^ 2 * d ^ (-(s 340 : ℝ)) = d ^ (tall - s 340) := by
  rw [h, sq, ← Real.rpow_add d_pos, ← Real.rpow_add d_pos, tall, two_mul, sub_eq_add_neg]
  rfl

theorem moderate (r : Reads X x) (y : Yard X) (k : Sample X F)
    (m : Mirror X x (base + F) g) : Ev (Stamp g x) := by
  have err := m.sub (.draws y.draw)
  rw [add_sub_cancel_left] at err
  have close := compare r y m (k.small.mono (q := sVal) (by zprice []) le_rfl)
    le_rfl (Nat.zero_le _) (by zprice [])
  have paid : Paid quick 1 (base + F) X :=
    (y.strip.paid le_rfl (by zprice [])).add k.first
  have b := power (q := -(s 410 : ℝ))
    (m.cash r paid (by zprice []) (s_pos (by decide))).bound (by zprice [])
  have far : Ev (0.089 ≤ R photonWidth x → jnorm 2 (g - Kerr.bl 0) x ≤ d ^ (s 190 : ℝ)) :=
    ev_imp.mpr fun t => compare r y m
      (k.remote (by zprice []) (by zprice []) (distant r t))
      (by zprice []) (by zprice []) (by zprice [])
  have a : Ev (1 / (s 210 : ℝ) ≤ |Ax.srad x - 3| + |x 3| →
      jnorm depth (g - Kerr.bl holeSpin) x ≤ h ^ 2 * d ^ (-(s 340 : ℝ))) := by
    simp only [AwayCost, ev_imp]
    intro t
    exact power (err.cash r (k.remote le_rfl (by zprice []) (away r t))
      (by zprice []) le_rfl).bound (by zprice [])
  filter_upwards [bound r y k err, close, b, far, a] with _ u c b f a
  exact ⟨u, (norm_le_jnorm 0 (g - Kerr.bl 0) x).trans c, b, f, a⟩

theorem stamp (h : Looks x g) : Ev (Stamp g x) := by
  obtain ⟨_, _, _, _, r, y, e, k, m⟩ := h
  filter_upwards [moderate r y k m, e] with _ h e
  exact e.symm ▸ h.shift

def Work (x : V 4) := Ax.srad x ∈ Set.Icc 2.74 3.26

theorem workBand {x : V 4} (h : x ∈ Band) : Work x := by
  obtain ⟨a, b⟩ := abs_le.mp (show |Ax.srad x - 3| ≤ 0.1 from h)
  constructor <;> linarith

theorem wax (l : Ev (Loaded g))
    (a : ∀ x : Hy (V 4), Ev (Work x) → Looks x g) : Ev (Wax g) := by
  have all : Ev (∀ x, Work x → Stamp g x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun h => stamp (a x h)
  filter_upwards [all, centers, l] with _ w c t
  exact ⟨t,
    ⟨_, c, fun _ h => (w _ (workBand h)).bound⟩,
    fun _ h => (w _ (workBand h)).close,
    ⟨_, fun _ h => (w _ (workBand h)).bounded⟩,
    fun _ h k _ => (w _ (workBand h)).far k,
    fun _ h k => (w _ ⟨h, k⟩).away⟩

theorem lower (a : ∀ x : Hy (V 4), Ev (Ax.srad x ∈ Set.Icc 2.677 2.75) → Looks x g) :
    Ev (∀ x, 2.677 ≤ Ax.srad x → Ax.srad x ≤ 2.75 →
      jnorm depth (g - Kerr.bl holeSpin) x ≤ h ^ 2 * d ^ (-(s 340 : ℝ))) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun l => ev_imp.mpr fun u => ?_
  filter_upwards [stamp (a x (l.and u)), u] with _ k y
  have p : (4 : ℝ) ≤ s 210 := by zprice []
  exact k.away ((one_div_le_one_div_of_le (by norm_num) p).trans
    (by linarith [neg_le_abs (Ax.srad x - 3), abs_nonneg (x 3)]))

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop
