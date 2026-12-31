module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Porch.Rulings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Tools on the domain for repairing pencils

A `Work` setting has a `Stage` and the hypotheses for
repair. This file develops some tools independent of the
working metric and old pencil, including

* `Work.Drape`: analytic width + time periodicity on
  the working domain `Work.D`;
* `Work.Artisan`: transformations of these coordinates;
* `Work.radial_solve`: contraction solution of a perturbation
  of radial transport;
* `Work.roll`: globalization/storage;
* `Work.gate`: cutoff in time to the pulse windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Repair

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Working aperture for recovery of the pencil

The inputs are those of `Stage.Repair`, at sufficiently large
height with good low geometry. We'll work at disc width `ρ` on
a slightly enlarged domain `D` (still inside the domain of
the incoming pencil score).
-/

open ZoomCalc AxK Set
open Cal (Jac)
open scoped FastAdd FastOrder Matrix

variable [Zoom]

abbrev ρ : ℝ := σG/2

structure Work extends Stage where
  g : KV 4 → Sq 4 K
  good : toStage.Good
  tall : HG * 10000 ≤ (k : ℝ)
  likely : toStage.Likely
  cloth : toStage.Cloth g
  score : ScoreP toStage.booth seed.g seed.pen e
    (Price (Check.penPrice false 1 k)) (Price (Check.penPrice false 1 k))

namespace Work
open scoped ZoomCalc.KGrow KArith
section

variable (s : Work)

abbrev p : ℝ := Check.penPrice false 1 s.k

omit [Zoom] in
lemma width₀ : 0 ≤ ρ := by unfold ρ; eprice []
omit [Zoom] in
lemma width₁ : ρ < 0.0001 := by unfold ρ; eprice []

lemma heavy : 3000 ≤ s.p := by
  unfold p Check.penPrice
  rw [Bool.cond_false]
  eprice [s.tall]

lemma near : s.p ≤ 1.8*s.k := by
  unfold p Check.penPrice
  rw [Bool.cond_false]
  eprice [s.tall]

lemma target : 0.27*s.k/HG ≤ s.p-1 := by
  unfold p Check.penPrice
  rw [Bool.cond_false]
  eprice [s.tall]

lemma ret_mem : s.ret ∈ Icc 0 1 :=
  ⟨by unfold Stage.ret; karith [s.good.e_mem.1, s.good.slide_pos],
   by unfold Stage.ret; karith [s.good.e_mem.2, s.good.slide_le]⟩

abbrev b := s.seed.toBooth

lemma ticks : s.b.Good := s.good.ticks

lemma breeze : Porch.Breeze s.b.toTicks :=
  ⟨s.ticks, s.likely.tiny, s.likely.slack⟩

lemma cheap : s.b.Frugal 0 := s.good.frugal

lemma m : ExactPrice 0 s.b.m := by
  kgrow [s.ticks.m_pos, s.ticks.m_le, s.cheap.m]

lemma pitch : ExactPrice 0 s.b.pitch := by
  kgrow [s.ticks.pitch_pos, s.ticks.pitch_le, s.cheap.pitch]

lemma slack : ExactPrice 0 s.b.slack := by
  kgrow [s.ticks.slack_pos, s.ticks.slack_le, s.cheap.slack]

lemma gap : ExactPrice 0 s.b.gap := by
  kgrow [s.ticks.gap_pos, s.ticks.gap_le, s.cheap.gap]

lemma halo : ExactPrice 0 s.b.halo := by
  kgrow [s.ticks.halo_pos, s.ticks.halo_le, s.cheap.halo]

lemma slip : ExactPrice 0 s.slide := by
  kgrow [s.good.slide_price, s.good.slide_pos, s.good.slide_le]

def lo (u : K) := s.b.m * (3 + (8 + u/2)*s.b.gap)
def hi (u : K) := K.pi/2 + (2-u)*s.b.halo
def mid := s.e + s.slide/8

lemma cuts {u} (h : u ∈ Icc (0:K) 1) :
    s.lo u ∈ Icc (3*s.b.m) (3.1*s.b.m) ∧
    s.hi u ∈ Icc (K.pi/2) 1.6 := by
  unfold lo hi
  exact ⟨⟨by
    have p : 0 ≤ 8+u/2 := by karith [h.1]
    karith [p * s.ticks.gap_pos * s.ticks.m_pos],
    by
      have p : (8+u/2)*s.b.gap ≤ 0.1 := by
        karith [h.2*s.ticks.gap_pos, s.ticks.gap_le]
      karith [p*s.ticks.m_pos]⟩,
    by karith [h.2*s.ticks.halo_pos, s.ticks.halo_pos],
    by karith [h.1*s.ticks.halo_pos, s.ticks.halo_le, Porch.piU]⟩

lemma old : -(1:K)/8 ≤ s.e := by karith [s.good.e_mem.1]
lemma halves : s.mid - s.e = s.slide/8 ∧ s.ret - s.mid = s.slide/8 := by
  unfold mid Stage.ret; exact ⟨by karith, by karith⟩

/-- A price-zero margin. -/
structure Margin (u : K) : Prop where
  pos : 0 < u
  exact : ExactPrice 0 u

lemma margin {u v} (h : v-u = s.slide/8) :
    Margin (s.lo v - s.lo u) ∧ Margin (s.hi u - s.hi v) := by
  rw [show s.lo v - s.lo u = s.b.m*(v-u)/2*s.b.gap by unfold lo; karith,
      show s.hi u - s.hi v = (v-u)*s.b.halo by unfold hi; karith, h]
  exact ⟨⟨by karith [s.ticks.m_pos*s.good.slide_pos*s.ticks.gap_pos],
          by kgrow [s.m, s.gap, s.slip]⟩,
    by karith [s.good.slide_pos*s.ticks.halo_pos], by kgrow [s.slip, s.halo]⟩

def D := {x | Haze 0 (s.lo s.mid) (srad x) ∧ Haze 0 (srad x) (s.hi s.mid)}

variable {x y : KV 4}

lemma dom (hx : x ∈ s.D) : x ∈ s.b.Dom s.e := by
  obtain ⟨a, b⟩ := s.margin s.halves.1
  refine ⟨?_, (hx.2.lt (sub_pos.mp b.pos) b.exact.low).le⟩
  apply neg_le_neg_iff.mp
  exact (hx.1.neg.lt (neg_lt_neg (sub_pos.mp a.pos))
    (by rw [neg_sub_neg]; exact a.exact.low)).le

lemma targetD (hx : x ∈ s.b.Dom s.ret) : x ∈ s.D :=
  let w := s.margin s.halves.2
  ⟨.inl ((sub_pos.mp w.1.pos).le.trans hx.1),
   .inl (hx.2.trans (sub_pos.mp w.2.pos).le)⟩

lemma wide (hx : x ∈ s.D) : x ∈ s.b.Dom (-1/8) :=
  ⟨le_trans (by karith [s.old * s.ticks.m_pos * s.ticks.gap_pos]) (s.dom hx).1,
    (s.dom hx).2.trans (by karith [s.old*s.ticks.halo_pos])⟩

lemma wall (w : srad x = K.pi/2) : x ∈ s.b.Dom s.ret :=
  ⟨(s.cuts s.ret_mem).1.2.trans (by karith [s.ticks.m_le, Porch.piL, w]),
   w.symm ▸ (s.cuts s.ret_mem).2.1⟩

lemma bank (hx : x ∈ s.D) : Porch.Bank s.b.toTicks x :=
  s.breeze.bank (by karith) (s.wide hx)

lemma radius (hx : x ∈ s.D) : ExactPrice 0 (srad x) := by
  kgrow [s.ticks.m_pos, s.m, (s.bank hx).lower, (s.bank hx).upper]

lemma radial (hx : x ∈ s.D) (hy : High 0 (srad y - srad x)) : y ∈ s.D :=
  ⟨hx.1.trans (.inr hy.sub_symm), Haze.trans (.inr hy) hx.2⟩

lemma radial_eq (hx : x ∈ s.D) (hy : srad y = srad x) : y ∈ s.D :=
  s.radial hx (by rw [hy, sub_self]; exact .zero)

def halfwidth (u : K) := (1.5 - u/2)*s.b.pitch

lemma gap_width {u v} (h : v-u = s.slide/8) :
    Margin (s.halfwidth u - s.halfwidth v) := by
  rw [show s.halfwidth u - s.halfwidth v = (v-u)*s.b.pitch/2 by unfold halfwidth; karith, h]
  exact ⟨by karith [s.good.slide_pos*s.ticks.pitch_pos], by kgrow [s.pitch, s.slip]⟩

lemma close {t w} (hc : s.b.Close s.ret t) (hi : High 0 (w-t)) :
    s.b.Close s.mid w := by
  obtain ⟨j, hj, h⟩ := hc
  refine ⟨j, hj, (abs_sub_le w t _).trans ?_⟩
  apply (add_le_add_right h _).trans
  change |w-t| + s.halfwidth s.ret ≤ s.halfwidth s.mid
  rw [← le_sub_iff_add_le]
  have m := s.gap_width s.halves.2
  kgrow [hi, m.exact, m.pos]

lemma close_e {t} (hc : s.b.Close s.mid t) : s.b.Close s.e t :=
  let ⟨j, hj, h⟩ := hc
  ⟨j, hj, h.trans (sub_pos.mp (s.gap_width s.halves.1).pos).le⟩

lemma close_wide {t} (hc : s.b.Close s.e t) : s.b.Close (-1/8) t :=
  let ⟨j, hj, h⟩ := hc
  ⟨j, hj, h.trans (by karith [s.old*s.ticks.pitch_pos])⟩

abbrev Shift := Slides s.b.trueSpace

lemma shift_sp {t} (ht : s.Shift t) (x : KV 4) : ksp (x+t) = ksp x := by
  obtain ⟨i, -, rfl⟩ := s.b.slides_trueSpace.mp ht
  funext j
  apply add_eq_left.mpr
  fin_cases j <;> rfl

lemma shift_rad {t} (ht : s.Shift t) (x) : srad (x+t) = srad x := by
  rw [srad, s.shift_sp ht]; rfl

lemma shift_dr {t} (ht : s.Shift t) (x) : dr (x+t) = dr x := by
  rw [dr, s.shift_rad ht, s.shift_sp ht]; rfl

lemma shift_z {t} (ht : s.Shift t) (x) : z (x+t) = z x := by
  rw [z, s.shift_rad ht]; rfl

lemma shift_set {t} (ht : s.Shift t) (x u) : setZ u (x+t) = setZ u x + t := by
  rw [setZ, s.shift_z ht, s.shift_dr ht, add_right_comm]; rfl

lemma shift_D {t} (ht : s.Shift t) (hx : x ∈ s.D) : x+t ∈ s.D :=
  s.radial_eq hx (s.shift_rad ht x)

/-! ## Regularity pad -/

abbrev mesh := Mesh.disc ρ s.D

variable [SpoolTheory]

lemma thick (hx : x ∈ s.D) : disc 0 x ⊆ s.D :=
  fun _ h => s.radial hx (by
    have k := z_high_sub (mem_disc.mp h).sub_symm
    rwa [z, z, sub_sub_sub_cancel_left] at k)

lemma sat (hx : x ∈ s.D) : disc ρ x ⊆ s.D :=
  fun _ h => s.thick hx ((mem_disc.mp h).mono width₀)

lemma cozy : s.mesh.Cozy := Mesh.cozy_disc (fun _ => s.sat)

lemma germ (hx : x ∈ s.D) : s.D ∈ nhdsZ x :=
  Filter.mem_of_superset (disc_mem_nhdsZ ρ) (s.sat hx)

lemma belt : Belt 0 0 s.D where
  rate := ⟨le_rfl, le_rfl⟩
  cozy := by rw [Mesh.cord_self]; exact Mesh.cozy_disc (fun _ => s.thick)
  exact_srad := s.radius
  lower hx := by rw [mon_zero, z]; karith [Porch.piL, (s.bank hx).upper]
  fill {x y t} hx hy ht := by
    have step {a b} (ha : a ∈ s.D) (hb : b ∈ s.D) (h : t ∈ Icc (z a) (z b)) :
        setZ t x ∈ s.D := by
      unfold z at h
      have f := z_setZ (s.bank hx).rad (lt_of_le_of_lt h.2 (sub_lt_self _ (s.bank hb).rad))
      unfold z at f
      exact ⟨hb.1.trans (.inl (by karith [h.2, f])),
        Haze.trans (.inl (by karith [h.1, f])) ha.2⟩
    exact (mem_uIcc.mp ht).elim (step hx hy) (step hy hx)

lemma anchor : 0 ∈ z '' s.D :=
  let ⟨x, _, w⟩ := anchor_zero zero_lt_one
  ⟨x, s.targetD (s.wall (sub_eq_zero.mp w).symm), w⟩

lemma shore (hx : x ∈ s.D) : atWall x ∈ s.D :=
  s.belt.setZ_mem hx s.anchor

lemma shore_rad (hx : x ∈ s.D) : srad (atWall x) = K.pi/2 :=
  (sub_eq_zero.mp (s.belt.z_set hx s.anchor)).symm

end

/-!
# Coherent, time-periodic functions on the working aperture

We combine regularity with temporal periodicity by working in
the class `Drape`. It will also be our space for contractions.
-/

section

variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A]
variable {f g : KV 4 → A} {s : Work} {p q : ℝ} {x : KV 4}

lemma unit_price (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  by_cases e : j = i
  · subst j; rw [Pi.single_eq_same]; exact .one
  · rw [Pi.single_eq_of_ne e]; exact .zero

structure Drape (s : Work) (p : ℝ) (f : KV 4 → A) : Prop where
  fng : Fringe s.mesh.pad p f
  per {t x} : s.Shift t → x ∈ s.D → f (x+t) = f x

namespace Drape

lemma price (h : s.Drape p f) (hx : x ∈ s.D) : Price p (f x) :=
  h.fng.price hx

lemma disc [SpoolTheory] (h : s.Drape p f) (hx : x ∈ s.D) :
    Hol f (disc ρ x) :=
  h.fng.hol s.cozy hx

lemma hol [SpoolTheory] (h : s.Drape p f) (hx : x ∈ s.D) : HolAt f x :=
  h.fng.holAt s.cozy hx

lemma congr (h : s.Drape p f) (e : EqOn f g s.D) : s.Drape p g :=
  ⟨h.fng.congr e, fun ht hx => by rw [← e hx, ← e (s.shift_D ht hx), h.per ht hx]⟩

lemma reprice (h : s.Drape p f) (k : ∀ {x}, x ∈ s.D → Price q (f x)) : s.Drape q f :=
  ⟨h.fng.reprice fun _ => k, h.per⟩

lemma mono (h : s.Drape p f) (k : q ≤ p) : s.Drape q f :=
  ⟨h.fng.mono k, h.per⟩

lemma store (h : Stored p q s.b.spacePer f) (k : q ≤ ρ) : s.Drape p f :=
  ⟨h.fringe_disc.restrict (Mesh.pad_mono (Mesh.disc_mono k (subset_univ _))),
    fun ht _ => h.tile (s.b.space_true.trans ht) _⟩

lemma const {a : A} (h : Price p a) : s.Drape p (fun _ => a) :=
  ⟨.const h, fun _ _ => rfl⟩

lemma zero [AddCommGroup A] [PriceGroup A] : s.Drape p (fun _ => (0:A)) :=
  .const .zero

variable {ι : Type} {u : KV 4 → ι → A}

lemma apply (h : s.Drape p u) (i) : s.Drape p (fun x => u x i) :=
  ⟨h.fng.apply i, fun ht hx => congrFun (h.per ht hx) _⟩

lemma pi (h : ∀ i, s.Drape p (fun x => u x i)) : s.Drape p u :=
  ⟨.pi fun i => (h i).fng, fun ht hx => funext fun i => (h i).per ht hx⟩

variable {a b : KV 4 → K}

section
variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

lemma add (h : s.Drape p f) (k : s.Drape p g) : s.Drape p (fun x => f x + g x) :=
  ⟨h.fng.add k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

lemma sub (h : s.Drape p f) (k : s.Drape p g) : s.Drape p (fun x => f x - g x) :=
  ⟨h.fng.sub k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

lemma neg (h : s.Drape p f) : s.Drape p (fun x => -f x) :=
  ⟨h.fng.neg, fun ht hx => by rw [h.per ht hx]⟩

lemma smul (h : s.Drape p a) (k : s.Drape q f) :
    s.Drape (p+q) (fun x => a x • f x) :=
  ⟨h.fng.smul k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

end

lemma mul (h : s.Drape p a) (k : s.Drape q b) :
    s.Drape (p+q) (fun x => a x * b x) :=
  ⟨h.fng.mul k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

variable {l m n : ℕ} {v w : KV 4 → KV m}
variable {M : KV 4 → KMat l m} {N : KV 4 → KMat m n}

lemma dot (h : s.Drape p v) (k : s.Drape q w) :
    s.Drape (p+q) (fun x => v x ⬝ᵥ w x) :=
  ⟨h.fng.dot k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

lemma matMul (h : s.Drape p M) (k : s.Drape q N) :
    s.Drape (p+q) (fun x => M x * N x) :=
  ⟨h.fng.matMul k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

lemma mulVec (h : s.Drape p M) (k : s.Drape q v) :
    s.Drape (p+q) (fun x => M x *ᵥ v x) :=
  ⟨h.fng.mulVec k.fng, fun ht hx => by rw [h.per ht hx, k.per ht hx]⟩

lemma transpose (h : s.Drape p M) : s.Drape p (fun x => (M x)ᵀ) :=
  ⟨h.fng.transpose, fun ht hx => by rw [h.per ht hx]⟩

lemma matrix (h : ∀ i j, s.Drape p (fun x => M x i j)) : s.Drape p M :=
  ⟨.matrix fun i j => (h i j).fng, fun ht hx => Matrix.ext fun i j => (h i j).per ht hx⟩

lemma ksp {u : KV 4 → KV (m+1)} (h : s.Drape p u) : s.Drape p (fun x => ksp (u x)) :=
  .pi fun i => h.apply i.succ

lemma ktx (h : s.Drape p a) (k : s.Drape p v) :
    s.Drape p (fun x => ktx (a x) (v x)) :=
  .pi (Fin.cases h k.apply)

lemma inv [ArcTheory] (h : s.Drape 0 a) (l : ∀ {x}, x ∈ s.D → Low 0 (a x)) :
    s.Drape 0 (fun x => (a x)⁻¹) :=
  ⟨(h.fng.inv fun _ => l).mono (by rw [neg_zero]), fun ht hx => by rw [h.per ht hx]⟩

lemma sqrt [ElemTheory] (h : s.Drape 0 a) (l : ∀ {x}, x ∈ s.D → Low 0 (a x)) :
    s.Drape 0 (fun x => (a x).sqrt) :=
  ⟨(h.fng.sqrt fun _ => l).mono (by rw [zero_div]), fun ht hx => by rw [h.per ht hx]⟩

lemma taper [ArcTheory] [ElemTheory] (h : s.Drape 0 a) :
    s.Drape 0 (fun x => (a x).smoothTransition) :=
  ⟨h.fng.smoothTransition, fun ht hx => by rw [h.per ht hx]⟩

variable [SpoolTheory] [ArcTheory]
variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

lemma diff (h : s.Drape p f) {v : KV 4 → KV 4} (k : s.Drape q v) :
    s.Drape (p+q-ρ) (fun x => difZ f x (v x)) where
  fng := h.fng.diff_var s.cozy k.fng
  per {t x} ht hx := by
    rw [k.per ht hx]
    refine HasDifZ.difZ (((h.hol hx).hasDifZ (v x)).congr_line ?_)
    refine Filter.eventually_of_mem ((limZ_line x (v x)).tendsto (s.germ hx)) ?_
    intro u hu
    rw [add_right_comm x t, h.per ht hu]

lemma col (h : s.Drape p f) (i) :
    s.Drape (p-ρ) (fun x => difZ f x (Pi.single i 1)) := by
  simpa using h.diff (.const (unit_price i))

end Drape

section
variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

lemma completeD (s : Work) (p : ℝ) : CompleteZ {f : KV 4 → A | s.Drape p f} := by
  refine .of_closed ?_
  intro w f (hw : ∀ n, s.Drape p (w n)) cf
  exact ⟨Fringe.limit fun q =>
    let ⟨n, h⟩ := (cf q).exists
    ⟨_, (hw n).fng, fun x _ => h x⟩,
    fun {t x} ht hx => eq_of_price fun q =>
      let ⟨n, h⟩ := (cf q).exists
      have j : Price q (w n x - f (x+t)) := (hw n).per ht hx ▸ h (x+t)
      j.sub_symm.sub_trans (h x)⟩

lemma stitch (s : Work) (p : ℝ) (φ : (KV 4 → A) → KV 4 → A)
    (maps : ∀ {f}, s.Drape p f → s.Drape p (φ f))
    (gain : ∀ {f g}, s.Drape p f → s.Drape p g → ∀ q,
      s.Drape q (fun x => f x - g x) →
      ∀ {x}, x ∈ s.D → Price (q+1/2) (φ f x - φ g x)) :
    ∃ f, s.Drape p f ∧ EqOn f (φ f) s.D := by
  classical
  let ψ f x := if x ∈ s.D then φ f x else 0
  let U := {f : KV 4 → A | s.Drape p f} ∩ {f | Price p f}
  suffices a : BasinZ ψ U from
    ⟨_, a.mem.1, fun x hx => (congrFun a.fixed x).symm.trans (ite_eq_left hx)⟩

  refine ⟨⟨0, Drape.zero, show Price p (0 : KV 4 → A) from .zero⟩, (s.completeD p).inter (.price p),
    fun _ a _ b => ⟨p, Price.sub a.2 b.2⟩, ?_, 1/2, by eprice [], ?_⟩
  · intro f hf
    have h := maps hf.1
    refine ⟨h.congr (fun _ hx => (ite_eq_left hx).symm), fun x => ?_⟩
    by_cases hx : x ∈ s.D
    · dsimp only [ψ]; rw [ite_eq_left hx]; exact h.price hx
    · dsimp only [ψ]; rw [ite_eq_right hx]; exact .zero
  · intro f hf g hg q h x
    change Price _ (ψ f x - ψ g x)
    dsimp only [ψ]
    by_cases hx : x ∈ s.D
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact gain hf.1 hg.1 q ((Drape.sub hf.1 hg.1).reprice fun {_} _ => h _) hx
    · rw [ite_eq_right hx, ite_eq_right hx, sub_self]; exact .zero

end
end

/-!
# Analytic coordinate maps on the aperture

`Artisan` maps are like `Drape`, but with equivariant time
coordinate and preserving our regularity width. In particular
they pull back `Drape` functions. They are perturbable,
and approximate invertibility upgrades to exact invertibility.
-/

section

variable {s : Work} {x y : KV 4} {p q : ℝ} {f g : KV 4 → KV 4}

structure Artisan (s : Work) (f : KV 4 → KV 4) : Prop where
  off : s.Drape 0 (fun x => f x - x)
  maps : MapsTo f s.D s.D
  mild {x v} : x ∈ s.D → Price 0 v → Price 0 (difZ f x v)

namespace Artisan

lemma id : s.Artisan (fun x => x) where
  off := Drape.zero.congr fun _ _ => (sub_self _).symm
  maps _ hx := hx
  mild _ hv := by rw [difZ_id]; exact hv

lemma shift (h : s.Artisan f) {t} (ht : s.Shift t) (hx : x ∈ s.D) :
    f (x+t) = f x+t := by
  have a := h.off.per ht hx
  rwa [add_comm x, ← sub_sub, sub_left_inj, sub_eq_iff_eq_add, add_comm t x] at a

lemma sub (h : s.Artisan f) (k : s.Artisan g) :
    s.Drape 0 (fun x => f x - g x) :=
  (h.off.sub k.off).congr fun _ _ => sub_sub_sub_cancel_right ..

variable [SpoolTheory]

lemma hood (h : s.Artisan f) (hx : x ∈ s.D) : Hol f (disc ρ x) :=
  ((h.off.disc hx).add .id).congr fun _ _ => sub_add_cancel ..

lemma hol (h : s.Artisan f) (hx : x ∈ s.D) : HolAt f x :=
  ⟨ρ, h.hood hx⟩

lemma congr (h : s.Artisan f) (e : EqOn f g s.D) : s.Artisan g where
  off := h.off.congr fun _ hx => by dsimp only; rw [e hx]
  maps _ hx := (e hx) ▸ h.maps hx
  mild hx hv := by
    rw [← difZ_congr (Filter.eventually_of_mem (s.germ hx) fun _ h => e h)]
    exact h.mild hx hv

end Artisan

variable [SpoolTheory] [ArcTheory]

namespace Artisan

lemma lip (h : s.Artisan f) (hx : x ∈ s.D) (w : ρ < p) (hy : Price p (y-x)) :
    Price p (f y - f x) :=
  ((h.hood hx).price_sub_of_difZ (fun _ hz _ => h.mild (s.sat hx hz))
    (mem_disc.mpr (hy.high w)) mem_disc_self hy).mono (by rw [zero_add])

lemma mapsDisc (h : s.Artisan f) (hx : x ∈ s.D) :
    MapsTo f (disc ρ x) (disc ρ (f x)) :=
  fun _ hy => mem_disc.mpr <| ((h.hood hx).high_sub_of_difZ
    (fun _ hz _ => h.mild (s.sat hx hz)) hy mem_disc_self (mem_disc.mp hy)).mono (by rw [zero_add])

lemma map (h : s.Artisan f) : s.mesh.pad.Map s.mesh.pad f where
  lift := (h.off.fng.lift.add .id).congr fun _ _ => sub_add_cancel ..
  path hp := ⟨⟨h.hood hp.zero hp.plot.1 hp.plot.2, (h.mapsDisc hp.zero).comp hp.plot.2⟩,
    h.maps.comp hp.maps⟩

end Artisan

variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A]

lemma Drape.pull {a : KV 4 → A} (h : s.Drape p a) (k : s.Artisan f) :
    s.Drape p (fun x => a (f x)) :=
  ⟨h.fng.comp k.map, fun ht hx => by rw [k.shift ht hx, h.per ht (k.maps hx)]⟩

namespace Artisan

lemma comp (h : s.Artisan f) (k : s.Artisan g) : s.Artisan (fun x => f (g x)) where
  off := ((h.off.pull k).add k.off).congr fun _ _ => sub_add_sub_cancel ..
  maps := h.maps.comp k.maps
  mild hx hv := by
    rw [(h.hol (k.maps hx)).difZ_comp (k.hol hx)]
    exact h.mild (k.maps hx) (k.mild hx hv)

lemma add (h : s.Artisan f) (d : s.Drape p g) (w : ρ < p) :
    s.Artisan (fun x => f x + g x) where
  off := (h.off.add (d.mono (width₀.trans w.le))).congr fun _ _ => sub_add_eq_add_sub ..
  maps x hx := s.sat (h.maps hx) (mem_disc.mpr (by
    show High _ (_ + _ - _)
    rw [add_sub_cancel_left]
    exact (d.price hx).high w))
  mild hx hv := by
    rw [(h.hol hx).difZ_add (d.hol hx)]
    exact (h.mild hx hv).add (((d.diff (.const hv)).price hx).mono (by eprice [w]))

lemma perturb (h : s.Artisan f) (d : s.Drape p (fun x => g x - f x)) (w : ρ < p) :
    s.Artisan g :=
  (h.add d w).congr fun _ _ => add_sub_cancel ..

end Artisan

namespace Artisan

lemma right (h : s.Artisan f) (k : s.Artisan g)
    (w : 1 ≤ p) (d : ∀ {x}, x ∈ s.D → Price p (f (g x) - x)) :
    ∃ u, s.Artisan u ∧ s.Drape p (fun x => u x - g x) ∧
      ∀ {x}, x ∈ s.D → f (u x) = x := by
  let r x := x - f (g x)
  have dr : s.Drape p r := (id.sub (h.comp k)).reprice fun hx => (d hx).sub_symm
  have wp : ρ < p := by eprice [width₁, w]
  have tiny {x v : KV 4} (hv : Price p v) : x+v ∈ disc ρ x :=
    mem_disc.mpr (by rw [add_sub_cancel_left]; exact hv.high wp)
  obtain ⟨a, da, step⟩ := s.stitch p (fun b x => r (x+b x))
    (fun db => dr.pull (id.add db wp))
    (fun {_ _} db dc q e {x} hx =>
      ((dr.disc hx).price_sub_disc (fun _ hy => dr.price (s.sat hx hy))
        (tiny (db.price hx)) (tiny (dc.price hx)) (q:=q)
        (by rw [add_sub_add_left_eq_sub]; exact e.price hx)).mono (by eprice [w, width₁]))
  have ar := k.comp (id.add da wp)
  exact ⟨_, ar, (ar.sub k).reprice fun hx =>
    k.lip hx wp (by rw [add_sub_cancel_left]; exact da.price hx),
    fun hx => add_right_cancel (eq_sub_iff_add_eq'.mp (step hx))⟩

lemma recover (h : s.Artisan f) (k : s.Artisan g)
    (w : 1 ≤ p)
    (d : ∀ {x}, x ∈ s.D → Price p (f (g x) - x))
    (e : ∀ {x}, x ∈ s.D → Price p (g (f x) - x)) :
    ∃ u, s.Artisan u ∧ s.Drape p (fun x => u x - g x) ∧
      (∀ {x}, x ∈ s.D → f (u x) = x) ∧ ∀ {x}, x ∈ s.D → u (f x) = x := by
  obtain ⟨u, hu, near, right⟩ := h.right k w d
  obtain ⟨v, hv, -, back⟩ := hu.right h w
    (fun hx => (near.price (h.maps hx)).sub_trans (e hx))
  refine ⟨u, hu, near, right, fun hx => ?_⟩
  rw [← back hx, right (hv.maps hx)]

end Artisan

end

/-!
# Radial integration in the working aperture

The regularity rate is uniform, not conormal; we use radial
integration from the wall, even a little across it, in this
regularity.
-/

section

section
variable (s : Work)

lemma dr_dir (x) : ksp (dr x) = sdir x := ksp_ktx ..

variable [SpoolTheory]

lemma coarsen : s.mesh.pad ≤ (Mesh.cord 0 0 s.D).pad := by
  rw [Mesh.cord_self]
  exact Mesh.pad_mono (Mesh.disc_mono width₀ Subset.rfl)

lemma radiusD : s.Drape 0 srad :=
  ⟨s.belt.fringe_srad.restrict s.coarsen, fun ht _ => s.shift_rad ht _⟩

lemma drD : s.Drape 0 dr :=
  ⟨s.belt.fringe_dr.restrict s.coarsen, fun ht _ => s.shift_dr ht _⟩

lemma dirD : s.Drape 0 sdir :=
  s.drD.ksp.congr fun x _ => dr_dir x

lemma dir_wall {x} (hx : x ∈ s.D) : sdir (atWall x) = sdir x := by
  rw [← dr_dir, atWall, s.belt.dr_set hx s.anchor, dr_dir]

variable [ArcTheory]

lemma sweep_art {t} (ht : t ∈ Icc 0 1) : s.Artisan (sweep 0 t) := by
  have wt : Price 0 t := by kgrow [ht.1, ht.2]
  have o : Fringe (Mesh.cord 0 0 s.D).pad 0 (fun x => sweep 0 t x - x) :=
    let a := s.belt.fringe_z
    let b := Fringe.mul (.const wt) a
    (((a.sub (b.mono (by eprice []))).smul s.belt.fringe_dr).mono
      (by eprice [])).congr fun x _ => by
        rw [sweep, setZ, mixZ, sub_zero, zero_add, add_sub_cancel_left]

  refine ⟨⟨o.restrict s.coarsen, ?_⟩,
    fun {x} hx => (s.belt.map_sweep s.anchor).maps (x:=(x, t)) ⟨hx, ht⟩, ?_⟩
  · intro u x hu _
    rw [sweep, s.shift_z hu, s.shift_set hu, add_sub_add_right_eq_sub]; rfl
  · intro x v hx hv
    let a y := sweep 0 t y - y
    rw [show sweep 0 t = fun y => a y + y from funext fun _ => (sub_add_cancel ..).symm,
      (show HolAt a x from o.holAt s.belt.cozy hx).difZ_add .id, difZ_id]
    have p : Price (0-0) (difZ a x v) := (o.diff s.belt.cozy hv).price hx
    rw [sub_zero] at p
    exact p.add hv

lemma wall_art : s.Artisan atWall :=
  (s.sweep_art (left_mem_Icc.mpr zero_le_one)).congr fun x _ => sweep_zero 0 x

lemma sweep_map :
    (s.mesh.pad.prod (.loose (Icc 0 1))).Map s.mesh.pad (fun b => sweep 0 b.2 b.1) where
  lift := (s.belt.map_sweep s.anchor).lift
  path {f} h := ((s.sweep_art h.snd.zero).map.path h.fst).congr
    fun a ha => congrArg (fun t => sweep 0 t (f a).1) (h.plot.2 a ha).symm

end

section

variable [SpoolTheory]
  {s : Work} {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]

lemma wall_ray (f : KV 4 → A) {x} (hx : x ∈ s.D) :
    HasDifZ (fun y => f (atWall y)) x (-dr x) 0 := by
  have d : HasDifZ (fun _ => f (atWall x)) x (-dr x) 0 := .const _
  refine d.congr_line (Filter.eventually_of_mem (disc_mem_nhdsZ 0) (fun t ht => ?_))
  have hz : z x + t ∈ z '' s.D := s.belt.disc_image hx (mem_disc.mpr (by
    simpa only [add_sub_cancel_left, sub_zero] using mem_disc.mp ht))
  rw [← setZ_line, atWall, s.belt.setZ_set hx hz]

end

variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A]
variable {f g : KV 4 → A} {s : Work} {p q : ℝ} {x : KV 4}
variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

variable [SpoolTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]

lemma Drape.rake (h : s.Drape p f) : s.Drape p (draw 0 f) where
  fng := (Fringe.draw_of_sweep s.belt s.anchor (.of_le s.coarsen)
    (fun _ hx => (s.belt.fringe_z.price hx).sub .zero)
    (g:=fun _ => f) (fun _ _ => h.fng.lift)
    (h.fng.comp s.sweep_map)).mono (by rw [add_zero])
  per ht hx := by
    rw [draw, s.shift_z ht]
    apply integralZ_congr
    rw [boxZ_set_k]
    intro u hu
    dsimp only; rw [s.shift_set ht]
    exact h.per ht (s.belt.setZ_mem hx (s.belt.seg s.anchor (mem_image_of_mem z hx) hu))

/-- Solve a contractive PDE by perturbation of radial transport.
Fixed regularity rate, allowing derivatives in the perturbation.
Initial data specified in wall coordinates. The source is allowed
to have a strictly better price, gained in the difference from
unperturbed radial transport. -/
lemma radial_solve (s : Work) (w : p ≤ q) (f : KV 4 → A) (N : (KV 4 → A) → KV 4 → A)
    (hf : s.Drape p (fun x => f (atWall x)))
    (hn : ∀ {u}, s.Drape p u → s.Drape q (N u))
    (gain : ∀ {u v}, s.Drape p u → s.Drape p v → ∀ {d},
      s.Drape d (fun x => u x - v x) → s.Drape (d+1/2) (fun x => N u x - N v x)) :
    ∃ u, s.Drape p u ∧ s.Drape q (fun x => u x - f (atWall x)) ∧
      (∀ x, srad x = K.pi/2 → u x = f x) ∧
      ∀ x ∈ s.D, HasDifZ u x (-dr x) (N u x) := by
  have sub (a b : KV 4 → A) x :
      draw 0 (fun y => a y - b y) x = draw 0 a x - draw 0 b x :=
    integralZ_sub _ (fun t => a (setZ t x)) (fun t => b (setZ t x))
  obtain ⟨u, du, step⟩ := s.stitch p (fun u x => f (atWall x) + draw 0 (N u) x)
    (fun d => hf.add ((hn d).rake.mono w)) (fun {_ _} hu hv _ δ {_} hx => by
      rw [add_sub_add_left_eq_sub, ← sub]
      exact (gain hu hv δ).rake.price hx)

  refine ⟨u, du, (hn du).rake.congr fun _ hx => (sub_eq_iff_eq_add'.mpr (step hx)).symm,
    ?_, ?_⟩
  · intro x r
    have hx := s.targetD (s.wall r)
    have a : atWall x = x := by
      rw [atWall, ← (show z x = 0 from sub_eq_zero.mpr r.symm), setZ_self]
    have d : draw 0 (N u) x = 0 := by
      rw [← a]
      exact s.belt.draw_at s.anchor hx (hn du).fng.lift
    rw [step hx]
    dsimp only
    rw [a, d, add_zero]
  · intro x hx
    have d := (wall_ray f hx).add (s.belt.hasDifZ_draw s.anchor hx (hn du).fng.lift)
    rw [zero_add] at d
    exact d.congr (Filter.eventually_of_mem (s.germ hx) (fun _ hy => (step hy).symm))

end

/-!
# Storing a field from the aperture
-/

section

variable (s : Work) {x y : KV 4}

def fade (gap t : K) := K.smoothTransition (t * (2/gap))

lemma fade_zero {g t : K} (h : Margin g) (w : t ≤ 0) : fade g t = 0 :=
  K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg w (div_nonneg (by karith) h.pos.le))

lemma fade_one {g u t : K} (h : Margin g) (w : g ≤ u) (e : High 0 (t-u)) :
    fade g t = 1 := by
  have v : -(t-u) < g/2 := by kgrow [e, h.exact, h.pos]
  refine K.smoothTransition.one_of_one_le ?_
  rw [← mul_div_assoc, le_div_iff₀ h.pos]
  karith [w, v]

def visor (x : KV 4) :=
  fade (s.lo s.ret - s.lo s.mid) (srad x - s.lo s.mid) *
  fade (s.hi s.mid - s.hi s.ret) (s.hi s.mid - srad x)

lemma visor_zero (h : x ∉ s.D) : s.visor x = 0 := by
  obtain ⟨a, b⟩ := s.margin s.halves.2
  rw [visor]
  rcases le_total (srad x) (s.lo s.mid) with l | l
  · rw [fade_zero a (sub_nonpos.mpr l), zero_mul]
  · have u := le_of_not_ge fun u => h ⟨.inl l, .inl u⟩
    rw [fade_zero b (sub_nonpos.mpr u), mul_zero]

variable [SpoolTheory]

lemma visor_one (h : x ∈ s.b.Dom s.ret) (v : y ∈ disc 0 x) : s.visor y = 1 := by
  obtain ⟨a, b⟩ := s.margin s.halves.2
  have e := z_high_sub (mem_disc.mp v)
  rw [z, z, sub_sub_sub_cancel_left] at e
  have l : s.lo s.ret - s.lo s.mid ≤ srad x - s.lo s.mid := sub_le_sub_right h.1 _
  have u : s.hi s.mid - s.hi s.ret ≤ s.hi s.mid - srad x := sub_le_sub_left h.2 _
  rw [visor, fade_one a l, fade_one b u, mul_one]
  · rwa [sub_sub_sub_cancel_left]
  · rw [sub_sub_sub_cancel_right]; exact e.sub_symm

abbrev allPad := (Mesh.disc ρ (univ : Set (KV 4))).pad

lemma steady : allPad.Still s.D :=
  (Mesh.cozy_disc_univ.sat fun _ _ hx => s.sat hx).still

omit [SpoolTheory] in
lemma scoped_pad : allPad.cut s.D ≤ s.mesh.pad :=
  fun _ h => ⟨h.plot, fun _ a => (h.maps a).2⟩

variable [ArcTheory] [ElemTheory]

lemma hem_visor : Hem allPad s.D 0 s.visor := by
  have m : s.mid ∈ Icc (0:K) 1 := by
    exact ⟨by karith [s.good.e_mem.1, s.halves.1, s.good.slide_pos],
      by karith [s.ret_mem.2, s.halves.2, s.good.slide_pos]⟩
  obtain ⟨⟨l, r⟩, u, v⟩ := s.cuts m
  have l' : Price 0 (s.lo s.mid) := by kgrow [l, r, s.m]
  have u' : Price 0 (s.hi s.mid) := by kgrow [u, v, Porch.piL]
  have d {g} (h : Margin g) {t} (w : s.Drape 0 t) : s.Drape 0 (fun x => fade g (t x)) :=
    ((w.mul (.const (show Price 0 (2/g) by kgrow [h.exact]))).mono (by eprice [])).taper
  obtain ⟨a, b⟩ := s.margin s.halves.2
  have D : s.Drape 0 s.visor :=
    ((d a (s.radiusD.sub (.const l'))).mul (d b ((Drape.const u').sub s.radiusD))).mono
      (by eprice [])
  exact .of_cut_lift (D.fng.restrict s.scoped_pad) s.steady (fun _ _ => s.visor_zero)
    ((((lifts_srad .id).sub (.const _)).mul (.const _)).smoothTransition.mul
      (((LiftsOn.const _).sub (lifts_srad .id)).mul (.const _)).smoothTransition)

omit [SpoolTheory] [ArcTheory] [ElemTheory] in
lemma fold_id (hx : x ∈ s.D) : foldSpace x = x :=
  foldSpace_small (Fin.cases (fun h => (h rfl).elim) (fun i _ =>
    (abs_coord_srad x i).trans (by karith [(s.bank hx).upper])))

variable {A : Type}

def roll [SMul K A] (f : KV 4 → A) (x : KV 4) :=
  s.visor (foldSpace x) • f (foldSpace x)

omit [ArcTheory] [ElemTheory] in
lemma roll_eq [MulAction K A] (f : KV 4 → A)
    (hx : x ∈ s.b.Dom s.ret) (hy : y ∈ disc 0 x) :
    s.roll f y = f y := by
  rw [roll, s.fold_id (s.thick (s.targetD hx) hy), s.visor_one hx hy, one_smul]

variable {s} {A₀ : Type} [Reps A A₀] [Prices A] [Arcs A]
variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

lemma Drape.roll {p} {f : KV 4 → A} (h : s.Drape p f) :
    Stored p ρ s.b.spacePer (s.roll f) := by
  have a := s.hem_visor.smul_cut (h.fng.restrict s.scoped_pad) s.steady
  rw [zero_add] at a
  refine (a.toFringe.toStored ?_).wrap s.b.wrap_space width₀
  intro t ht x
  dsimp only
  rw [show s.visor (x+t) = s.visor x by rw [visor, s.shift_rad ht]; rfl]
  by_cases hx : x ∈ s.D
  · rw [h.per ht hx]
  · rw [s.visor_zero hx, zero_smul, zero_smul]

end

/-!
# Periodic gate and wall direction
-/

section

variable (s : Work)

lemma phase_shift {a b j : K} (h : IntK j) (e : b = a + 2*K.pi*j) :
    K.cos b = K.cos a ∧ K.sin b = K.sin a := by
  have w : KC.phase (2*K.pi*j) = 1 := h.wave_eq_one
  have u : KC.phase b = KC.phase a := by rw [e, KC.phase_add, w, mul_one]
  simp only [← KC.phase_re, ← KC.phase_im, u, and_self]

lemma clock [ElemTheory] {w n : K} (p : Price 0 w) (h : IntK n)
    (e : w*s.b.period = 2*K.pi*n) (c : K) :
    s.Drape 0 (fun x => K.cos (w * (x 0-c))) ∧
    s.Drape 0 (fun x => K.sin (w * (x 0-c))) := by
  have a : s.mesh.pad.Map (Mesh.disc 0 univ).pad (fun x => w*(x 0-c)) := by
    refine ⟨(LiftsOn.const w).mul ((LiftsOn.id.apply 0).sub (.const c)), fun {f} h =>
      ⟨⟨(Arc.const w).mul ((h.plot.1.apply 0).sub (.const c)), fun {t} ht => ?_⟩, fun _ _ => trivial⟩⟩
    show High 0 (w*(f t 0-c)-w*(f 0 0-c))
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact (p.mul_high ((mem_disc.mp (h.plot.2 ht)).apply 0)).mono (by rw [zero_add]; exact width₀)

  have b {t} (ht : s.Shift t) (x : KV 4) :
      K.cos (w * ((x+t) 0-c)) = K.cos (w * (x 0-c)) ∧
      K.sin (w * ((x+t) 0-c)) = K.sin (w * (x 0-c)) := by
    obtain ⟨j, hj, rfl⟩ := s.b.slides_trueSpace.mp ht
    apply phase_shift (h.mul hj)
    change w * (x 0 + j*s.b.period-c) = _
    karith [e*j]
  exact ⟨⟨fringe_cos.comp a, fun ht _ => (b ht _).1⟩,
    fringe_sin.comp a, fun ht _ => (b ht _).2⟩

/-! ## A gate on pulse windows -/

def freq := 2/s.b.lam
def θ (u) := s.freq*s.halfwidth u
def point (u) := K.cos (s.θ u)

/-- Periodic cutoff to the working window. -/
def gate (x : KV 4) :=
  K.smoothTransition ((K.cos (s.freq*(x 0-s.b.start)) - s.point s.e) *
    (s.point s.mid - s.point s.e)⁻¹)

lemma lam : 0 < s.b.lam := by karith [s.ticks.lam_mem.1]

lemma beat : s.freq*s.b.step = 2*K.pi := by
  have h : s.b.step = s.b.lam * K.pi := by
    rw [Ticks.step, s.ticks.period_eq]
    exact (div_eq_iff (by karith [s.ticks.beats_ge])).mpr (by karith)
  rw [h, freq, ← mul_assoc, div_mul_cancel₀ _ s.lam.ne']

lemma freq_range : s.freq ∈ Icc 1 3 :=
  ⟨(le_div_iff₀ s.lam).mpr (by karith [s.ticks.lam_mem.2]),
   (div_le_iff₀ s.lam).mpr (by karith [s.ticks.lam_mem.1])⟩

lemma freq_pos : 0 < s.freq := by karith [s.freq_range.1]
lemma freq_price : ExactPrice 0 s.freq := by kgrow [s.freq_range.1, s.freq_range.2]

lemma θ_e : s.θ s.e ≤ 0.01 := by
  unfold θ halfwidth
  have h : 1.5 - s.e / 2 ≤ 1.5 := by karith [s.good.e_mem.1]
  karith [h*s.ticks.pitch_pos*s.freq_pos, s.ticks.pitch_le*s.freq_pos, s.freq_range.2]

lemma θ_mid : 0 < s.θ s.mid :=
  mul_pos s.freq_pos (mul_pos (by karith [s.ret_mem.2, s.halves.2, s.good.slide_pos]) s.ticks.pitch_pos)

lemma θ_gap : Margin (s.θ s.e - s.θ s.mid) := by
  rw [θ, θ, ← mul_sub]
  have a := s.gap_width s.halves.1
  exact ⟨mul_pos s.freq_pos a.pos, by kgrow [s.freq_price, a.exact]⟩

/-- Cosine difference, with a lower bound that needs no price
information on the smaller angle. -/
lemma cos_gap {a b : K} (h : 0 ≤ a) (k : a ≤ b) (m : a+b ≤ 3.2) :
    0.1*(b-a)^2 ≤ a.cos - b.cos := by
  rcases k.eq_or_lt with rfl|j
  · karith
  let u := (b+a)/2
  let v := (b-a)/2
  have x : u-v=a := by dsimp [u, v]; karith
  have y : u+v=b := by dsimp [u, v]; karith
  have s : 0.57*u ≤ u.sin := (Porch.sine (by karith [x, y, h, j]) (by karith [m, x, y])).1
  have t : 0.57*v ≤ v.sin := (Porch.sine (by karith [x, y, j]) (by karith [x, y, m, h])).1

  have l : 0.57*v ≤ u.sin := by karith [x, h, s]
  have p : 0 ≤ v := by karith [x, y, j]
  have q : 0 ≤ v.sin := by karith [p, t]
  rw [← x, ← y, sub_eq_add_neg u v, K.cos_add, K.cos_neg, K.sin_neg, K.cos_add]
  karith [l*q, t*p, p*p]

lemma cos_comparison {a b : K} (h : 0 ≤ a) (k : a ≤ b) (m : a+b ≤ 3.2) :
    b.cos ≤ a.cos := by karith [cos_gap h k m, sq_nonneg (b-a)]

lemma point_gap : Margin (s.point s.mid - s.point s.e) := by
  have k := sub_pos.mp s.θ_gap.pos
  have h := cos_gap s.θ_mid.le k.le (by karith [s.θ_e, k])
  exact ⟨lt_of_lt_of_le (mul_pos (by karith) (pow_pos s.θ_gap.pos _)) h, by
    unfold point
    kgrow [h, s.θ_gap.exact, Price.cos (s.θ s.e), Price.cos (s.θ s.mid)]⟩

lemma gateD [ElemTheory] [ArcTheory] : s.Drape 0 s.gate := by
  have n : IntK s.b.beats :=
    ((show s.b.beats/2+s.b.beats/2=s.b.beats by karith) ▸
      s.ticks.beats_int.add s.ticks.beats_int)
  have p : s.b.period = s.b.step * s.b.beats :=
    (div_mul_cancel₀ _ (by karith [s.ticks.beats_ge])).symm
  have a := (s.clock s.freq_price.price n (by rw [p, ← mul_assoc, s.beat]) s.b.start).1
  have b : Price 0 (s.point s.mid - s.point s.e)⁻¹ := by kgrow [s.point_gap.exact]
  exact (((a.sub (.const (.cos _))).mul (.const b)).mono (by rw [zero_add])).taper

lemma gate_bounds (x) : s.gate x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

lemma cos_center {j} (h : IntK j) (t) :
    K.cos (s.freq*(t-s.b.start)) = K.cos (s.freq*|t-s.b.center j|) := by
  have a : s.freq*(t-s.b.start) = s.freq*(t-s.b.center j)+2*K.pi*j := by
    rw [Ticks.center]
    karith [s.beat*j]
  rw [(phase_shift h a).1]
  rcases le_total 0 (t-s.b.center j) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, K.cos_neg]

lemma gate_one {x : KV 4} (hc : s.b.Close s.mid (x 0)) : s.gate x = 1 := by
  obtain ⟨j, h, a⟩ := hc
  rw [gate, s.cos_center h]
  refine K.smoothTransition.one_of_one_le ?_
  rw [← div_eq_mul_inv, le_div_iff₀ s.point_gap.pos, one_mul]
  have w : s.freq*|x 0-s.b.center j| ≤ s.θ s.mid :=
    mul_le_mul_of_nonneg_left a s.freq_pos.le
  exact sub_le_sub_right (cos_comparison (mul_nonneg s.freq_pos.le (abs_nonneg _)) w
    (by karith [w, s.θ_gap.pos, s.θ_e])) _

lemma gate_zero {x : KV 4} (hc : ¬s.b.Close s.e (x 0)) : s.gate x = 0 := by
  have step : 0 < s.b.step :=
    pos_of_mul_pos_right (s.beat.symm ▸ (show 0 < 2*K.pi by karith [Porch.piL])) s.freq_pos.le
  obtain ⟨j, h, u⟩ := IntK.exists_nearest ((x 0-s.b.start)/s.b.step)
  rw [div_sub' step.ne', mul_comm s.b.step, abs_div, abs_of_pos step, div_le_iff₀ step,
      sub_sub] at u
  have w : s.freq*|x 0-s.b.center j| ≤ K.pi := by
    rw [Ticks.center]
    karith [u*s.freq_pos, s.beat]
  have l : s.θ s.e ≤ s.freq*|x 0-s.b.center j| :=
    mul_le_mul_of_nonneg_left (le_of_not_ge fun a => hc ⟨j, h, a⟩) s.freq_pos.le
  rw [gate, s.cos_center h]
  exact K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (cos_comparison (by karith [s.θ_gap.pos, s.θ_mid]) l
      (by karith [w, Porch.piU, s.θ_e]))) (inv_nonneg.mpr s.point_gap.pos.le))

/-! ## Spin -/

lemma yWallD [SpoolTheory] [AxK.Theory] [ElemTheory] :
    s.Drape 0 s.b.yWall := by
  let w := -s.b.yaw / s.b.lam
  let h := s.ticks.yaw_int.neg
  have a : Price 0 w := by
    have p : Price 0 s.b.yaw := s.cheap.data 9
    unfold w
    kgrow [p, s.ticks.lam_mem.1]
  have ne : 2*K.pi ≠ 0 := by karith [Porch.piL]
  obtain ⟨c, d⟩ := s.clock a h (by
    rw [mul_neg, mul_div_cancel₀ _ ne]
    unfold w; karith) 0
  have v : s.Drape 0 (fun x => rot (w*(x 0-0)) (dr x)) := by
    refine .pi fun i => ?_
    fin_cases i
    · exact s.drD.apply 0
    · exact ((c.mul (s.drD.apply 1)).sub (d.mul (s.drD.apply 2))).mono (by rw [zero_add])
    · exact ((d.mul (s.drD.apply 1)).add (c.mul (s.drD.apply 2))).mono (by rw [zero_add])
    · exact s.drD.apply 3
  refine v.ksp.congr fun x _ => ?_
  dsimp only
  rw [← dr_rot, dr_dir, Ticks.yWall, sub_zero,
      show w*x 0 = -s.b.yaw*x 0/s.b.lam by unfold w; karith]

end
end Work

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Repair
