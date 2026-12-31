module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileGeometry

/-!
# Beams in scaled coordinates

We work with coordinates (t, θ, Y) on the slab. These will be
physical ray coordinates with transverse variables divided by w,
or alternatively frequencies conjugate to those variables.

* For convenient manipulations of smooth integrals we use compact
  support in Y (radius r/(3w)); denoted by `Boxed`.
* `Sharp`: In addition we ask for rapid decay in Y and size bounds
  through derivatives (these will suffice for `Speck`). The fields
  are thus concentrated on |Y| of subpower size.
* For some arguments we'll want finite-order seminorms; see `Bud`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Size.Extensions SmoothBranching.Extensions
open scoped Extensions.Matrix Toll.Tactic FilterAll RealArith
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open _root_.Filter Topology

variable [Setup]

def radius [UIdx] := r / 3 / w
def WithinBox [UIdx] (z : V 4) := ‖transverse z‖ ≤ radius
def NearAxis (z : Hy (V 4)) := Size 0 (transverse z)
def OnBox (z : Hy (V 4)) := Ev (z ∈ slab ∧ WithinBox z)

def pay (i : Fin 4) : ℝ := if i < 2 then q else 0
def speed [UIdx] (i : Fin 4) := w ^ (-pay i)

lemma speed_pos [UIdx] (i : Fin 4) : 0 < speed i := wppos _
lemma speed_ne : Ev (∀ i, speed i ≠ 0) := .of_forall fun i => (speed_pos i).ne'

omit [Setup] in
lemma pay_nn (i : Fin 4) : 0 ≤ pay i := by unfold pay; split <;> norm_num [q]

abbrev Side := Fin 2
def sideIx (i : Side) : Fin 4 := i.succ.succ

omit [Setup] in
lemma pay_side (i : Side) : pay (sideIx i) = 0 := by fin_cases i <;> rfl

lemma speed_side [UIdx] (i : Side) : speed (sideIx i) = 1 := by
  rw [speed, pay_side, neg_zero, Real.rpow_zero]

lemma radius_size : Size (-1) radius := by
  simp only [radius, div_eq_mul_inv]
  toll [Size.const (r * 3⁻¹), show Size (-1) w⁻¹ from
    by simpa only [← wp_inv, Real.rpow_one] using Size.wp (-1)]

lemma OnBox.y {z : Hy (V 4)} (hz : OnBox z) : Size (-1) (transverse z) :=
  radius_size.smaller (.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => (¡hz).2))

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth, supported in the box. -/
structure Boxed [UIdx] (f : Fld E) : Prop where
  cd : ContDiff ℝ ∞ f
  off {z} : ¬WithinBox z → f z = 0

namespace Boxed

variable [UIdx] {f g : Fld E}

lemma germ (hf : Boxed f) {z : V 4} (hz : ¬WithinBox z) :
    f =ᶠ[𝓝 z] 0 :=
  ((isClosed_le transverseL.continuous.norm
    continuous_const).isOpen_compl.eventually_mem hz).mono fun _ h => hf.off h

lemma pd (hf : Boxed f) (i : Fin 4) : Boxed (pd i f) :=
  ⟨hf.cd.pd i (by simp), fun hz => ((hf.germ hz).pd_eq).trans pd_zero⟩

lemma add (hf : Boxed f) (hg : Boxed g) : Boxed (f + g) :=
  ⟨hf.cd.add hg.cd, fun h => by rw [Pi.add_apply, hf.off h, hg.off h, add_zero]⟩

lemma sub (hf : Boxed f) (hg : Boxed g) : Boxed (f - g) :=
  ⟨hf.cd.sub hg.cd, fun h => by rw [Pi.sub_apply, hf.off h, hg.off h, sub_zero]⟩

lemma map (hf : Boxed f) (L : E →L[ℝ] F) : Boxed (fun z => L (f z)) :=
  ⟨L.contDiff.comp hf.cd, fun h => by rw [hf.off h, map_zero]⟩

lemma bi {f : Fld E} {g : Fld F} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : ContDiff ℝ ∞ f) (hg : Boxed g) :
    Boxed (fun z => L (f z) (g z)) :=
  ⟨(L.contDiff.comp hf).clm_apply hg.cd, fun h => by rw [hg.off h, map_zero]⟩

end Boxed

def Stamp (z : Hy (V 4)) (v : ℝ) (f : HF E) :=
  TiltAt loss (w^v) speed f z

variable {f g : HF E} {u : HF F} {v c : ℝ} {z : Hy (V 4)}

namespace Stamp

lemma val (h : Stamp z v f) : Size v (f z) := TiltAt.val h

lemma tilt (h : Stamp z v f) : TiltAt loss (w^v) speed f z := h

lemma mono (h : Stamp z v f) (hle : c ≤ v) : Stamp z c f :=
  h.tilt.mono (wp_bound hle)

lemma zero : Stamp z v (0 : HF E) := TiltAt.zero speed_ne

lemma add (h : Stamp z v f) (g' : Stamp z v g) : Stamp z v (f + g) :=
  h.tilt.add g'

lemma map (h : Stamp z v f) (L : E →L[ℝ] F) : Stamp z v (fun x => L (f x)) :=
  h.tilt.map L

lemma bi (h : Stamp z v f) (hu : Stamp z c u) (L : E →L[ℝ] F →L[ℝ] G) :
    Stamp z (v+c) (fun x => L (f x) (u x)) := by
  simp only [Stamp, wp_add]
  exact h.tilt.bilinear L hu

open Toll

def basket (z : Hy (V 4)) : Basket Site where
  test v f := Stamp z v (fun x => f (inferInstance,x))
  mono h hf := Stamp.mono hf h
  zero _ := Stamp.zero
  add hf hg := Stamp.add hf hg
  map h hf := Stamp.map hf h.tubeCL

@[toll_rule]
theorem rule [FiniteDimensional ℝ E] :
    SyntaxFor (Stamp (E := E) z) (basket z) (fiber E)
      (fun f d => @f d.1 d.2) := fun _ _ => Iff.rfl

@[toll_rule]
lemma times : Times (basket z) (basket z) (basket z) :=
  fun h hf hu => Stamp.bi hf hu h.toContinuousBilinearMap

lemma pd (h : Stamp z v f) (i : Fin 4) : Stamp z (v-pay i) (pd i f) := by
  simp only [Stamp, sub_eq_add_neg, wp_add]
  exact h.tilt.pd _

lemma const {p : Hy E} (hp : Size v p) : Stamp z v (fun _ => p) :=
  TiltAt.const speed_ne hp

lemma germ (h : Stamp z v f) (e : Ev (g =ᶠ[𝓝 z] f)) : Stamp z v g :=
  h.tilt.congr e

end Stamp

/-- A smooth multiplier. We allow polynomial losses off the core. -/
structure Coat (v : ℝ) (f : HF E) : Prop where
  cd : Ev (ContDiff ℝ ∞ f)
  core {z : Hy (V 4)} : OnBox z → NearAxis z → Stamp z v f
  mild {z : Hy (V 4)} : OnBox z → Mild (Stamp z) f

namespace Coat

lemma mono (hf : Coat v f) (hle : c ≤ v) : Coat c f :=
  ⟨hf.cd, fun hz hn => (hf.core hz hn).mono hle, hf.mild⟩

lemma uniform (hc : Ev (ContDiff ℝ ∞ f))
    (h : ∀ z : Hy (V 4), OnBox z → Stamp z v f) : Coat v f :=
  ⟨hc, fun hz _ => h _ hz, fun hz => ⟨_, h _ hz⟩⟩

lemma const {p : Hy E} (hp : Size v p) : Coat v (fun _ => p) :=
  uniform (.of_forall contDiff_const) fun _ _ => Stamp.const hp

lemma zero : Coat v (0 : HF E) := const Size.zero

lemma add (hf : Coat v f) (hg : Coat v g) : Coat v (f + g) := by
  refine ⟨filter_all _ => (¡hf.cd).add ¡hg.cd,
    fun hz hn => (hf.core hz hn).add (hg.core hz hn), fun hz => ?_⟩
  obtain ⟨x,hx⟩ := hf.mild hz
  obtain ⟨y,hy⟩ := hg.mild hz
  exact ⟨_, (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))⟩

lemma map (hf : Coat v f) (L : E →L[ℝ] F) : Coat v (fun x => L (f x)) :=
  ⟨filter_all _ => L.contDiff.comp ¡hf.cd,
   fun hz hn => (hf.core hz hn).map L, fun hz => by
     obtain ⟨_, h⟩ := hf.mild hz
     exact ⟨_, h.map L⟩⟩

lemma bi (hf : Coat v f) (hu : Coat c u) (L : E →L[ℝ] F →L[ℝ] G) :
    Coat (v+c) (fun x => L (f x) (u x)) :=
  ⟨filter_all _ => (L.contDiff.comp ¡hf.cd).clm_apply ¡hu.cd,
   fun hz hn => (hf.core hz hn).bi (hu.core hz hn) L, fun hz => by
     obtain ⟨_, h⟩ := hf.mild hz
     obtain ⟨_, k⟩ := hu.mild hz
     exact ⟨_, h.bi k L⟩⟩

open Toll

def basket : Basket Site where
  test v f := Coat v (fun x => f (inferInstance,x))
  mono h hf := Coat.mono hf h
  zero _ := Coat.zero
  add hf hg := Coat.add hf hg
  map h hf := Coat.map hf h.tubeCL

@[toll_rule]
theorem rule [FiniteDimensional ℝ E] :
    SyntaxFor (Coat (E := E)) basket (fiber E)
      (fun f d => @f d.1 d.2) := fun _ _ => Iff.rfl

@[toll_rule]
lemma times : Times basket basket basket :=
  fun h hf hu => Coat.bi hf hu h.toContinuousBilinearMap

lemma pd (hf : Coat v f) (i : Fin 4) : Coat (v-pay i) (pd i f) :=
  ⟨filter_all _ => (¡hf.cd).pd _ (by simp),
   fun hz hn => (hf.core hz hn).pd _, fun hz => by
     obtain ⟨_, h⟩ := hf.mild hz
     exact ⟨_, h.pd i⟩⟩

end Coat

/-- The scaled profiles. See also `Bud` for finite orders. -/
structure Sharp (v : ℝ) (f : HF E) : Prop where
  box : Ev (Boxed f)
  bounds {z : Hy (V 4)} : Ev (z ∈ slab) → Stamp z v f
  tail {z : Hy (V 4)} : Ev (z ∈ slab) → ¬NearAxis z → Ghost (Stamp z) f

namespace Sharp

lemma mk' (hb : Ev (Boxed f))
    (h : ∀ z : Hy (V 4), OnBox z → NearAxis z → Stamp z v f)
    (ht : ∀ z : Hy (V 4), OnBox z → ¬NearAxis z → Ghost (Stamp z) f) :
    Sharp v f := by
  have off {z : Hy (V 4)} (hz : ¬Ev (WithinBox z)) (c) : Stamp z c f :=
    Stamp.zero.germ (filter_all _ => (¡hb).germ ¡(ev_not.mpr hz))
  refine ⟨hb, fun {z} hz => ?_, fun {z} hz hn => ?_⟩
  · by_cases hw : Ev (WithinBox z)
    · by_cases hn : NearAxis z
      · exact h _ (hz.and hw) hn
      · exact ht _ (hz.and hw) hn _
    · exact off hw _
  · by_cases hw : Ev (WithinBox z)
    · exact ht _ (hz.and hw) hn
    · exact off hw

lemma cd (hf : Sharp v f) : Ev (ContDiff ℝ ∞ f) := filter_all _ => (¡hf.box).cd

lemma val (hf : Sharp v f) (hz : Ev (z ∈ slab)) : Size v (f z) := (hf.bounds hz).val

lemma tiny (hf : Sharp v f) (hz : Ev (z ∈ slab)) (hn : ¬NearAxis z) :
    Tiny (f z) :=
  fun _ => (hf.tail hz hn _).val

lemma coat (hf : Sharp v f) : Coat v f :=
  Coat.uniform hf.cd fun _ hz => hf.bounds (ev_and.mp hz).1

lemma mono (hf : Sharp v f) (hle : c ≤ v) : Sharp c f :=
  ⟨hf.box, fun hz => (hf.bounds hz).mono hle, hf.tail⟩

lemma congr (hf : Sharp v f) (e : Ev (f = g)) : Sharp v g :=
  ⟨filter_all _ => ¡e ▸ ¡hf.box,
   fun hz => (hf.bounds hz).germ (filter_all _ => (¡e).symm.eventuallyEq),
   fun hz hn _ => (hf.tail hz hn _).germ (filter_all _ => (¡e).symm.eventuallyEq)⟩

lemma zero : Sharp v (0 : HF E) :=
  ⟨.of_forall ⟨contDiff_const, fun _ => rfl⟩, fun _ => .zero, fun _ _ _ => .zero⟩

lemma add (hf : Sharp v f) (hg : Sharp v g) : Sharp v (f + g) :=
  ⟨filter_all _ => (¡hf.box).add ¡hg.box, fun hz => (hf.bounds hz).add (hg.bounds hz),
    fun hz hn _ => (hf.tail hz hn _).add (hg.tail hz hn _)⟩

lemma map (hf : Sharp v f) (L : E →L[ℝ] F) : Sharp v (fun x => L (f x)) :=
  ⟨filter_all _ => (¡hf.box).map L, fun hz => (hf.bounds hz).map L,
    fun hz hn _ => (hf.tail hz hn _).map L⟩

lemma bi (L : E →L[ℝ] F →L[ℝ] G) (hf : Coat v f) (hu : Sharp c u) :
    Sharp (v+c) (fun x => L (f x) (u x)) := by
  refine mk' (filter_all _ => Boxed.bi L ¡hf.cd ¡hu.box) ?_ ?_
  · intro _ hz hn
    exact (hf.core hz hn).bi (hu.bounds (ev_and.mp hz).1) L
  · intro _ hz hn d
    obtain ⟨a, h⟩ := hf.mild hz
    exact (h.bi (hu.tail (ev_and.mp hz).1 hn (d-a)) L).mono (by rarith)

open Toll

def basket : Basket Site where
  test v f := Sharp v (fun x => f (inferInstance,x))
  mono h hf := Sharp.mono hf h
  zero _ := Sharp.zero
  add hf hg := Sharp.add hf hg
  map h hf := Sharp.map hf h.tubeCL

@[toll_rule]
theorem rule [FiniteDimensional ℝ E] :
    SyntaxFor (Sharp (E := E)) basket (fiber E)
      (fun f d => @f d.1 d.2) := fun _ _ => Iff.rfl

@[toll_rule]
lemma times : Times Coat.basket basket basket :=
  fun h hf hu => bi h.toContinuousBilinearMap hf hu

lemma pd (hf : Sharp v f) (i : Fin 4) : Sharp (v-pay i) (pd i f) :=
  ⟨filter_all _ => (¡hf.box).pd _, fun hz => (hf.bounds hz).pd i, fun hz hn a =>
    ((hf.tail hz hn (a+pay i)).pd i).mono (by rarith)⟩

lemma promote [Ready] (hf : Sharp v f)
    (h : ∀ z : Hy (V 4), Ev (z ∈ slab) → Size c (f z)) :
    Sharp c f := by
  refine ⟨hf.box, fun hz => ?_, hf.tail⟩
  exact polish (v-c) hz (.of_forall (speed_pos 0)) (thick_topTime (pay_nn 0)) fun y hy _ =>
    ⟨h y hy, by
      simpa only [← wp_add, add_sub_cancel] using (hf.bounds hy).tilt⟩

end Sharp

/-! ## Finite orders -/

/-- Through n derivatives. Only asks for bounds within box.
For n = 0: values. -/
def Bud : ℕ → ℝ → HF E → Prop
  | 0, v, f =>
      Ev (ContDiff ℝ ∞ f) ∧
      ∀ z : Hy (V 4), OnBox z → Size v (f z) ∧ (¬NearAxis z → Tiny (f z))
  | n+1, v, f =>
      Bud n v f ∧ ∀ i : Fin 4, Bud n (v-pay i) (pd i f)

namespace Bud

variable {n : ℕ}

lemma lower (hf : Bud (n+1) v f) : Bud n v f := hf.1

lemma base (hf : Bud n v f) : Bud 0 v f := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih hf.lower

lemma cd (hf : Bud n v f) : Ev (ContDiff ℝ ∞ f) := hf.base.1

lemma mono (hf : Bud n v f) (hle : c ≤ v) : Bud n c f := by
  induction n generalizing v c f with
  | zero => exact ⟨hf.cd, fun _ hz => ⟨(hf.2 _ hz).1.mono hle, (hf.2 _ hz).2⟩⟩
  | succ n ih =>
    exact ⟨ih hf.lower hle, fun i => ih (hf.2 i) (by rarith [hle])⟩

lemma congr (hf : Bud n v f) (e : Ev (f = g)) : Bud n v g := by
  induction n generalizing v f g with
  | zero =>
    refine ⟨filter_all _ => (show ContDiff ℝ ∞ g from ¡e ▸ ¡hf.cd), fun z hz => ?_⟩
    obtain ⟨h,ht⟩ := hf.2 z hz
    have ee : Ev (f z = g z) := filter_all _ => congrFun ¡e _
    exact ⟨h.congr ee, fun hn _ => (ht hn _).congr ee⟩
  | succ n ih =>
    exact ⟨ih hf.lower e, fun i => ih (hf.2 i) (filter_all _ => congrArg (pd i) ¡e)⟩

lemma add (hf : Bud n v f) (hg : Bud n v g) : Bud n v (f+g) := by
  induction n generalizing v f g with
  | zero =>
    refine ⟨filter_all _ => (¡hf.cd).add ¡hg.cd, fun z hz => ?_⟩
    obtain ⟨h,ht⟩ := hf.2 z hz
    obtain ⟨k,kt⟩ := hg.2 z hz
    exact ⟨h.add k, fun hn _ => (ht hn _).add (kt hn _)⟩
  | succ n ih =>
    exact ⟨ih hf.lower hg.lower, fun i =>
      (ih (hf.2 i) (hg.2 i)).congr (filter_all _ => funext fun x =>
        (pd_add ((¡hf.cd).differentiable (by simp) x)
          ((¡hg.cd).differentiable (by simp) x)).symm)⟩

lemma bi (L : E →L[ℝ] F →L[ℝ] G) (hf : Coat v f) (hu : Bud n c u) :
    Bud n (v+c) (fun x => L (f x) (u x)) := by
  induction n generalizing v c f u with
  | zero =>
    refine ⟨filter_all _ => (L.contDiff.comp ¡hf.cd).clm_apply ¡hu.cd, fun z hz => ?_⟩
    obtain ⟨h,ht⟩ := hu.2 z hz
    have off (hn : ¬NearAxis z) : Tiny (L (f z) (u z)) := by
      obtain ⟨d,H⟩ := hf.mild hz
      exact fun a => (H.val.bilin L (ht hn (a-d))).mono (by rarith)
    refine ⟨?_, off⟩
    by_cases hn : NearAxis z
    · exact (hf.core hz hn).val.bilin L h
    · exact off hn _
  | succ n ih =>
    refine ⟨ih hf hu.lower, fun i => ?_⟩
    refine congr (((ih (hf.pd i) hu.lower).mono (by rarith)).add
      ((ih hf (hu.2 i)).mono (by rarith))) ?_
    exact filter_all _ => funext fun x =>
      (pd_bilinear L ((¡hf.cd).differentiable (by simp) x)
        ((¡hu.cd).differentiable (by simp) x)).symm

lemma neg (hf : Bud n v f) : Bud n v (-f) := by
  refine ((bi (ContinuousLinearMap.lsmul ℝ ℝ)
    (Coat.const (Size.const (-1))) hf).mono (by rarith)).congr ?_
  exact .of_forall (funext fun x => neg_one_smul ℝ (f x))

lemma sub (hf : Bud n v f) (hg : Bud n v g) : Bud n v (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma tiltAux (hz : OnBox z) (h : ∀ n, Bud n v f)
    (hc : v = c ∨ ¬NearAxis z) (l : Word) :
    ‖pds l f z‖ ≲[loss] w^c * (l.map speed).prod := by
  induction l using List.reverseRecOn generalizing f v c with
  | nil =>
    simp only [pds_nil, List.map_nil, List.prod_nil, mul_one]
    obtain ⟨a,b⟩ := (h 0).2 z hz
    rcases hc with rfl|hn
    · exact a
    · exact b hn _
  | append_singleton l i ih =>
    have := ih (c := c-pay i) (fun n => (h (n+1)).2 i)
      (hc.imp_left fun e => by rw [e])
    simpa only [pds_append, pds_cons, pds_nil, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      speed, sub_eq_add_neg, wp_add, mul_assoc, mul_comm, mul_left_comm] using this

private lemma stamp (hz : OnBox z) (h : ∀ n, Bud n v f)
    (hc : v = c ∨ ¬NearAxis z) : Stamp z c f :=
  ⟨speed_ne, fun _ => filter_all _ =>
    (¡(h 0).cd).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    tiltAux hz h hc⟩

end Bud

lemma sharp_of (hb : Ev (Boxed f)) (h : ∀ n, Bud n v f) : Sharp v f :=
  Sharp.mk' hb (fun _ hz _ => Bud.stamp hz h (.inl rfl))
    (fun _ hz hn _ => Bud.stamp hz h (.inr hn))

lemma Sharp.bud (hf : Sharp v f) (n : ℕ) : Bud n v f := by
  induction n generalizing f v with
  | zero =>
    exact ⟨hf.cd, fun _ hz => ⟨hf.val (ev_and.mp hz).1, hf.tiny (ev_and.mp hz).1⟩⟩
  | succ n ih => exact ⟨ih hf, fun i => ih (hf.pd i)⟩

/-! ## Multipliers: transverse coordinates and cutoff -/

lemma Stamp.y (hy : Size c (transverse z)) (hc : c ≤ 0) :
    Stamp z c transverse := by
  apply TiltAt.of_centered _ hy
  apply TiltAt.pi speed_ne
  intro i
  exact (TiltAt.coord speed_ne (sideIx i)).mono (by
    simp only [speed_side, inv_one]
    simpa only [Real.rpow_zero] using wp_bound hc)

lemma coat_y : Coat 0 transverse :=
  ⟨.of_forall transverseL.contDiff,
   fun _ hn => Stamp.y hn le_rfl,
   fun hz => ⟨-1, Stamp.y hz.y (by norm_num)⟩⟩

/-- Cutoff used after transforming (also going into the chart). -/
def veil [UIdx] (z : V 4) := rim (r/6) (r/3) (w • transverse z)

lemma veil_eq [UIdx] {x y : V 4} (e : transverse y = w • transverse x) :
    veil x = rayCut (r/6) (r/3) y := by rw [veil, ← e]; rfl

lemma edge_pos : 0 < r/6 := div_pos Setup.r_pos (by norm_num)
lemma edge_lt : r/6 < r/3 := by linarith [Setup.r_pos]

lemma box_iff [UIdx] {x : V 4} :
    WithinBox x ↔ ‖w • transverse x‖ ≤ r/3 := by
  rw [norm_smul, Real.norm_of_nonneg wpos.le]
  exact le_div_iff₀' wpos

lemma veil_box [UIdx] : Boxed veil := by
  refine ⟨rim_cd.comp ((contDiff_const (c := w)).smul transverseL.contDiff), fun {x} hx => ?_⟩
  rw [veil_eq (y := w • x) rfl]
  exact rayCut_zero edge_pos.le edge_lt
    (fun h => hx (box_iff.mpr ((show ‖transverse (w • x)‖ < _ from h).le)))

lemma NearAxis.scaled (hz : NearAxis z) : Size 1 (w • transverse z) := by
  unfold NearAxis at hz
  toll [hz, Size.width]

lemma NearAxis.inner (hz : NearAxis z) : Ev (‖w • transverse z‖ < r/6) :=
  filter_all _ => (¡(hz.scaled.test (show (1:ℝ)/2 < 1 by norm_num))).trans_lt
    ¡(wp_lt (by norm_num) edge_pos)

lemma NearAxis.one (hz : NearAxis z) : Ev (veil z = 1) := by
  filter_upwards [hz.inner] with i h
  rw [veil_eq (y := w • z) rfl]
  exact rayCut_one edge_pos.le edge_lt h.le

lemma stamp_veil (hz : OnBox z) : Stamp z 0 veil := by
  have t : Stamp z 0 (fun x => w • transverse x) := by
    toll [Stamp.y hz.y (by norm_num), Stamp.const (z := z) Size.width]
  simp only [Stamp, Real.rpow_zero] at t ⊢
  exact t.post (.of_compact (isCompact_closedBall (0 : V 2) (r/3))
    (fun _ _ => rim_cd.contDiffAt)
    (filter_all _ => Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact box_iff.mp (¡hz).2)))

lemma coat_veil : Coat 0 veil :=
  Coat.uniform (.of_forall veil_box.cd) fun _ => stamp_veil

lemma value_veil (hz : Ev (z ∈ slab)) : Size 0 (veil z) := by
  by_cases hx : Ev (WithinBox z)
  · exact (stamp_veil (hz.and hx)).val
  · exact Size.zero.congr (filter_all _ => (veil_box.off ¡(ev_not.mpr hx)).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast
