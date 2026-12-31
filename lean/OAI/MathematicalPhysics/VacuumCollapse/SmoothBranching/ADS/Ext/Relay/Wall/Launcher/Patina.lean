module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Infinitesimal width bookkeeping for the wall launcher

Here we begin the verification of sharp motion and holomorphy.
First, a tool for the many explicit formulas, e.g. encoding affine
time, even through masks. On a probe set of interest, we may jointly
track holomorphy and the small displacement price. Then we apply this
to the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.FPrice
open ZoomCalc Ops Set DSL
open scoped Grease

variable [Zoom]

/-! ## Elementary tool -/

section

/-- Test shape with fee to beat. -/
structure Sweep (X : Type) where
  U : Set X
  x : X
  self : x ∈ U
  t : ℝ
  val : 0 ≤ t

variable {X : Type} [Arcs X] {s : Sweep X}

/-- The field is holomorphic on this shape and varies with price
strictly above the fee. -/
structure Keeps {A : Type} [Sub A] [Prices A] [Arcs A]
    (s : Sweep X) (f : X → A) : Prop where
  hol : Hol f s.U
  cost {y} : y ∈ s.U → High s.t (f y - f s.x)

namespace Keeps

section
variable {A B : Type} [Sub A] [Sub B] [Prices A] [Prices B] [Arcs A] [Arcs B]

theorem maps {f : X → A} (h : Keeps s f) :
    MapsTo f s.U (disc s.t (f s.x)) := fun _ => h.cost

theorem maps_zero {f : X → A} (h : Keeps s f) :
    MapsTo f s.U (disc 0 (f s.x)) := fun _ i => (h.cost i).mono s.val

theorem congr {f g : X → A} (h : Keeps s f) (k : EqOn f g s.U) : Keeps s g :=
  ⟨h.hol.congr k, fun i => by rw [←k i, ←k s.self]; exact h.cost i⟩

theorem pair {f : X → A} {g : X → B} (h : Keeps s f) (k : Keeps s g) :
    Keeps s (fun x => (f x,g x)) :=
  ⟨h.hol.pair k.hol, fun i => high_prod_iff.mpr ⟨h.cost i,k.cost i⟩⟩

theorem fst {f : X → A × B} (h : Keeps s f) : Keeps s (fun x => (f x).1) :=
  ⟨h.hol.fst, fun i => (h.cost i).fst⟩

theorem snd {f : X → A × B} (h : Keeps s f) : Keeps s (fun x => (f x).2) :=
  ⟨h.hol.snd, fun i => (h.cost i).snd⟩

variable {ι : Type} [Finite ι]

theorem pi {f : X → ι → A} (h : ∀ j, Keeps s (fun x => f x j)) : Keeps s f :=
  ⟨hol_pi_iff.mpr (fun j => (h j).hol), fun i => high_pi_iff.mpr (fun j => (h j).cost i)⟩

omit [Finite ι] in
theorem app {f : X → ι → A} (h : Keeps s f) (j) : Keeps s (fun x => f x j) :=
  ⟨h.hol.apply j, fun i => (h.cost i).apply j⟩

end

variable {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
variable {f g : X → A} {u v : X → K}

theorem const (a : A) : Keeps s (fun _ => a) :=
  ⟨.const _, by simp⟩

theorem add (h : Keeps s f) (k : Keeps s g) : Keeps s (fun x => f x + g x) :=
  ⟨h.hol.add k.hol, fun i => by rw [add_sub_add_comm]; exact (h.cost i).add (k.cost i)⟩

theorem neg (h : Keeps s f) : Keeps s (fun x => -f x) :=
  ⟨h.hol.neg, fun i => by rw [neg_sub_neg]; exact (h.cost i).sub_symm⟩

theorem sub (h : Keeps s f) (k : Keeps s g) : Keeps s (fun x => f x - g x) :=
  (h.add k.neg).congr (fun _ _ => (sub_eq_add_neg ..).symm)

theorem iff {x} (h : Keeps s f) (i : x ∈ s.U) : Price 0 (f x) ↔ Price 0 (f s.x) := by
  have p := (h.cost i).price.mono s.val
  exact ⟨fun e => by simpa using p.sub_symm.add e,fun e => by simpa using p.add e⟩

theorem scale (h : Keeps s f) {k : K} (hk : Price 0 k) : Keeps s (fun x => k • f x) :=
  ⟨(.const k : Hol _ _).smul h.hol, fun i => by rw [←smul_sub]; simpa using hk.smul_high (h.cost i)⟩

theorem left (h : Keeps s u) {k : K} (hk : Price 0 k) : Keeps s (fun x => k * u x) :=
  h.scale hk

theorem divc (h : Keeps s u) {k : K} (hk : Low 0 k) : Keeps s (fun x => u x / k) :=
  (h.left (by simpa using hk.inv : Price 0 k⁻¹)).congr fun _ _ =>
    (mul_comm ..).trans (div_eq_mul_inv ..).symm

theorem smul (h : Keeps s u) (k : Keeps s f)
    (a : Price 0 (u s.x)) (b : Price 0 (f s.x)) : Keeps s (fun x => u x • f x) := by
  refine ⟨h.hol.smul k.hol, ?_⟩
  intro x i
  apply High.sub_trans (b:=u x • f s.x)
  · rw [←smul_sub]
    simpa using ((h.iff i).mpr a).smul_high (k.cost i)
  · rw [←sub_smul]
    simpa using (h.cost i).smul_price b

theorem mul (h : Keeps s u) (k : Keeps s v)
    (a : Price 0 (u s.x)) (b : Price 0 (v s.x)) : Keeps s (fun x => u x * v x) :=
  h.smul k a b

variable [ArcTheory]

theorem post {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {g : A → B} (h : Keeps s f) (k : Hol g (disc 0 (f s.x)))
    (b : ∀ z ∈ disc 0 (f s.x), Price 0 (g z)) : Keeps s (fun x => g (f x)) :=
  ⟨k.comp h.hol h.maps_zero, fun i => by
    simpa using k.high_sub_disc b (h.maps_zero i) mem_disc_self (h.cost i)⟩

theorem inv (h : Keeps s u) (a : ExactPrice 0 (u s.x)) :
    Keeps s (fun x => (u x)⁻¹) := by
  have b : ∀ z ∈ disc 0 (u s.x), ExactPrice 0 z := by
    intro z i
    simpa using a.add (mem_disc.mp i)
  exact h.post (Hol.id.inv b) fun z i => by simpa using (b z i).low.inv

theorem div (h : Keeps s u) (k : Keeps s v) (a : Price 0 (u s.x))
    (b : ExactPrice 0 (v s.x)) : Keeps s (fun x => u x / v x) :=
  (h.mul (k.inv b) a (by simpa using b.low.inv)).congr fun _ _ => (div_eq_mul_inv ..).symm

variable [ElemTheory]

theorem sin (h : Keeps s u) : Keeps s (fun x => sin (u x)) :=
  h.post (hol_sin _) fun _ _ => Price.sin _

theorem cos (h : Keeps s u) : Keeps s (fun x => cos (u x)) :=
  h.post (hol_cos _) fun _ _ => Price.cos _

theorem rise (h : Keeps s u) : Keeps s (fun x => rise (u x)) :=
  h.post (hol_smoothTransition _) fun _ _ => Price.smoothTransition _

end Keeps
end

theorem expCheap {x : K} (h : x ≤ 5) : Price 0 x.exp := by
  have m : x ≤ K.real 5 := h.trans_eq (map_ofNat ..).symm
  have k := ExpOK.real 5
  exact (.of_le (by rw [K.exp_real]; exact Price.real _) (K.exp_nonneg (k.of_le m))
    (K.exp_le_exp k m))

theorem Keeps.exp [ArcTheory] [ElemTheory] {X : Type} [Arcs X] {s : Sweep X} {u : X → K}
    (h : Keeps s u) (a : u s.x ≤ 4) : Keeps s (fun x => (u x).exp) :=
  h.post (hol_exp ((ExpOK.real 4).of_le (a.trans_eq (map_ofNat ..).symm))) fun _ i => expCheap (by
    have m := (mem_disc.mp i).abs_lt_mon
    rw [mon_zero] at m
    linarith only [a,(abs_lt.mp m).2])

section
variable {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]

def Sweep.pad (x : X) (t : ℝ) (h : 0 ≤ t) : Sweep X where
  x := x
  t := t
  val := h
  U := disc t x
  self := mem_disc_self

end

theorem Sweep.id {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X]
    (x : X) (t : ℝ) (h : 0 ≤ t) : Keeps (Sweep.pad x t h) (fun y => y) :=
  ⟨.id, fun i => i⟩

/-! ## Rigging -/

structure Taut (r : Rig K) (σ : ℝ) : Prop extends r.OK where
  grain : ExactPrice 0 r.p
  spin : ExactPrice σ r.s
  cost : 0 ≤ σ

theorem box_low {x y : K} (p : Low 0 x) (a : 0 ≤ x) (b : x ≤ y) : Low 0 y :=
  p.of_abs_le (by rw [abs_of_nonneg a]; exact b.trans (le_abs_self _))

theorem unit_price {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_le h.1 h.2

namespace Taut
variable {r : Rig K} {σ : ℝ} (ok : Taut r σ)
include ok

theorem cheap : Price 0 r.s := ok.spin.price.mono ok.cost

theorem lean : Price 0 r.ℓ :=
  Price.of_le (by zprice [ok.grain])
    ((mul_nonneg (by norm_num) ok.p_pos.le).trans ok.pitch.1) ok.pitch.2

theorem laser : ExactPrice 0 r.k := by
  refine ⟨Price.of_le (by zprice []) (le_trans (by norm_num) ok.frequency.1) ok.frequency.2, ?_⟩
  exact box_low (by zprice []) (by norm_num) ok.frequency.1

theorem root : ExactPrice 0 (sqrt r.p) := by simpa using! ok.grain.sqrt ok.p_pos.le

theorem start_price (a) : Price 0 (r.start a) :=
  Price.of_abs_le (b:=0.5) (by zprice []) ((ok.start_abs a).trans (le_abs_self _))

omit ok in
theorem pace_price (r : Rig K) (a) : ExactPrice 0 (r.pace a) :=
  ⟨Price.of_le (by fprice) (r.pace_pos a).le (r.pace_range a).2,
    box_low (by zprice []) (by norm_num) (r.pace_range a).1⟩

omit ok in
theorem sign (w : Copy) : Price 0 (w.sign : K) := by
  unfold Copy.sign
  split <;> fprice

variable [ArcTheory] [ElemTheory] {X : Type} [Arcs X] {s : Sweep X}
variable {a t : X → K}

theorem start (h : Keeps s a) : Keeps s (fun x => r.start (a x)) := by
  have u := h.divc ok.grain.low
  exact (((u.sub (.const _)).left (by fprice)).rise.sub
    (((Keeps.const _).sub u).left (by fprice)).rise).left
      (by fprice [ok.root,ok.grain,sign r.copy])

theorem pace (h : Keeps s a) : Keeps s (fun x => r.pace (a x)) := by
  let y x := (sin (a x) - r.ℓ)/r.p
  have i : Keeps s y := (h.sin.sub (.const _)).divc ok.grain.low
  have j : Keeps s (fun x => 100*y x) := i.left (by fprice)
  have e (z : K) : Price 0 (rise z) := unit_price (Rig.rise_range z)
  have k : Keeps s (fun x => Rig.clamp (y x)) :=
    (Keeps.const 1).add <|
      (((j.sub (.const _)).rise.mul ((Keeps.const _).sub j).rise (e _) (e _)).mul
        (i.sub (.const _))
        (by fprice [e])
        (by unfold y; fprice [ok.grain,ok.lean,show Price 0 (sin (a s.x)) from Price.sin _]))
  have d := Rig.clamp_range (y s.x)
  have g : ExactPrice 0 (Rig.clamp (y s.x)) :=
    ⟨Price.of_le (by fprice) (le_trans (by norm_num) d.1) d.2,
      box_low (by zprice []) (by norm_num) d.1⟩
  exact (Keeps.const 1).div (k.left (by fprice)) .one (by fprice [g])

theorem time (h : Keeps s a) (k : Keeps s t) (p : Price 0 (t s.x)) :
    Keeps s (fun x => r.time (a x) (t x)) :=
  (ok.start h).add ((ok.pace h).mul k (pace_price ..).price p)

theorem tick (h : Keeps s a) (k : Keeps s t) (p : Price 0 (t s.x)) :
    Keeps s (fun x => r.tick (a x) (t x)) :=
  (k.sub (ok.start h)).div (ok.pace h) (p.sub (ok.start_price _)) (pace_price ..)

section
omit [ArcTheory] [ElemTheory]

theorem time_price {a t} (p : Price 0 t) : Price 0 (r.time a t) := by
  unfold Rig.time; fprice [ok.start_price,pace_price r,p]

theorem tick_price {a t} (p : Price 0 t) : Price 0 (r.tick a t) := by
  unfold Rig.tick; fprice [ok.start_price,pace_price r,p]

omit ok in
theorem root27 : ExactPrice 0 (sqrt 27 : K) := by
  change ExactPrice _ (K.sqrt 27)
  zprice []

theorem skew : Price 0 ((r.copy.sign : K) * r.ℓ) := by fprice [sign r.copy,ok.lean]

variable {b : X → Vec K}

theorem form (h : Keeps s b) : Keeps s (fun x => r.form (b x)) :=
  ((h.app 2).divc root27.low).add ((h.app 0).left ok.skew)

theorem pack (h : Keeps s b) : Keeps s (fun x => r.pack (b x)) := by
  apply Keeps.pi
  intro i; fin_cases i
  · exact h.app 0
  · exact h.app 1
  · exact (ok.form h).left ok.cheap

theorem unpack (h : Keeps s b) (k : Keeps s (fun x => b x 2 / r.s)) :
    Keeps s (fun x => r.unpack (b x)) := by
  apply Keeps.pi
  intro i; fin_cases i
  · exact h.app 0
  · exact h.app 1
  · exact (k.sub ((h.app 0).left ok.skew)).left root27.price

end

theorem encode {z : X → Param K} (h : Keeps s z) (p : Price 0 (z s.x).2) :
    Keeps s (fun x => r.encode (z x)) :=
  (ok.pack h.fst).pair (ok.tick (h.fst.app 1) h.snd p)

theorem parse {z : X → Coord K} (h : Keeps s z) (p : Price 0 (z s.x).2)
    (k : Keeps s (fun x => (z x).1 2 / r.s)) :
    Keeps s (fun x => r.parse (z x)) :=
  (ok.unpack h.fst k).pair (ok.time (h.fst.app 1) h.snd p)

end Taut

section
variable {X : Type} [Arcs X] {s : Sweep X}

def Sweep.min (s : Sweep X) (t : ℝ) (hn : 0 ≤ t) : Sweep X :=
  { s with t := t, val := hn }

theorem Keeps.scaleLoss {u : X → K} (h : Keeps s u) {k : K} {t σ : ℝ}
    (p : Low σ k) (le : t + σ ≤ s.t) (hn : 0 ≤ t) :
    Keeps (s.min t hn) (fun x => u x / k) := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]; exact h.hol.mul (.const _)
  intro y i
  rw [←sub_div,div_eq_mul_inv]
  exact ((h.cost i).mul_price p.inv).mono ((le_sub_iff_add_le.mpr le).trans_eq (sub_eq_add_neg ..))

theorem Keeps.mono {A : Type} [Prices A] [Arcs A] [Sub A]
    {u : X → A} (h : Keeps s u) {t : ℝ} (le : t ≤ s.t) (hn : 0 ≤ t) :
    Keeps (s.min t hn) u := ⟨h.hol, fun i => (h.cost i).mono le⟩

end

/-! ## Clipping even wild input -/

namespace Taut
variable [ArcTheory] [ElemTheory] {X : Type} [Arcs X] {s : Sweep X}
variable {σ : ℝ} {a : X → K}

omit [ArcTheory] [ElemTheory] in
private theorem bounded2 {x : K} (h : x ∈ Icc (-4 : K) 4) : Price 0 x :=
  (Price.ofNat 4).of_abs_le ((abs_le.mpr h).trans (le_abs_self _))

theorem clock {r : Rig K} (ok : Taut r σ) (h : Keeps s a) {t : X → K} (k : Keeps s t)
    {u} (hu : u ∈ Icc (1:K) 2) :
    let z x := r.time (a x) (t x)
    Keeps s (fun x => Rig.clock u (z x)) ∧ Keeps s (fun x => Rig.clock u (z x) * z x) := by
  intro z
  by_cases p : Price 0 (t s.x)
  · have g : Keeps s z := ok.time h k p
    have n : Price 0 (z s.x) := ok.time_price p
    have l : Keeps s (fun x => Rig.clock u (z x)) := by
      simp only [Rig.clock,sq]
      exact ((Keeps.const 1).add (((Keeps.const _).sub (g.mul g n n)).left (by fprice))).rise
    exact ⟨l,l.mul g (unit_price (Rig.clock_range ..)) n⟩
  have q (x) (i : x ∈ s.U) : Rig.clock u (z x) = 0 := by
    by_contra e
    apply p
    have m := Rig.clock_clear hu.1 (lt_of_le_of_ne (Rig.clock_range ..).1 (Ne.symm e))
    apply (k.iff i).mp
    rw [←r.tick_time (a x) (t x)]
    exact ok.tick_price (bounded2 (abs_le.mp (m.trans (by linarith only [hu.2]))))
  exact ⟨(Keeps.const 0).congr (fun x i => (q x i).symm),
    (Keeps.const 0).congr (fun x i => by rw [q x i,zero_mul])⟩

/-- Saturate in normalized colatitude. The factor protects
the motion even around overlarge values. -/
theorem flap (ha : Keeps s a) {B u v k : K} (pB : Price 0 B) (B0 : 0 < B)
    (l : -4 ≤ u) (r : v ≤ 4) {b : X → K} (hb : Keeps s b)
    (pb : Price 0 (a s.x) → Price 0 (b s.x)) :
    Keeps s (fun x => k + (rise (B*(a x-u)) * rise (B*(v-a x))) * b x) := by
  apply Keeps.add (.const k)
  by_cases p : Price 0 (a s.x)
  · exact ((((ha.sub (.const _)).left pB).rise.mul
      (((Keeps.const v).sub ha).left pB).rise (unit_price (Rig.rise_range _))
        (unit_price (Rig.rise_range _)))).mul hb
          (by simpa using (unit_price (Rig.rise_range _)).mul (unit_price (Rig.rise_range _)))
          (pb p)
  refine (Keeps.const 0).congr ?_
  intro x i
  dsimp only
  by_contra n
  obtain ⟨j,-⟩ := mul_ne_zero_iff.mp (Ne.symm n)
  obtain ⟨d,e⟩ := mul_ne_zero_iff.mp j
  have cut {z} (h : rise (B*z) ≠ 0) : 0 ≤ z :=
    (pos_of_mul_pos_right (Rig.rise_out ((Rig.rise_range _).1.lt_of_ne (Ne.symm h))) B0.le).le
  exact p ((ha.iff i).mp (bounded2 ⟨l.trans (sub_nonneg.mp (cut d)),
    (sub_nonneg.mp (cut e)).trans r⟩))

variable {f : Mold K} (ok : Taut f.r σ)
include ok

theorem clamp (ha : Keeps s a) : Keeps s (fun x => f.clamp (a x)) := by
  refine flap (ha.divc ok.grain.low) (by fprice) (by norm_num) (by norm_num) (by norm_num)
    (ha.sub (.const _)) ?_
  intro m
  rw [←div_mul_cancel₀ (a s.x) ok.p_pos.ne']
  zprice [m,ok.grain]

theorem saddle (ha : Keeps s a) : Keeps s (fun x => f.saddle (a x)) :=
  let q := ha.divc ok.grain.low
  (flap q (by fprice) (by norm_num) (by norm_num) (by norm_num)
    (q.sub (.const _)) (fun m => m.sub (by zprice []))).left ok.grain.price

theorem atLabel {l : X → Vec K} (h : Keeps s l)
    (k : Keeps s (fun x => l x 2 / f.r.s)) :
    Keeps s (fun x => f.atLabel (l x)) := by
  apply Keeps.pi; intro i; fin_cases i
  · exact h.app 0
  · exact ok.clamp (h.app 1)
  · exact k

theorem panel {z : X → Coord K} (h : Keeps s z)
    (k : Keeps s (fun x => (z x).1 2 / f.r.s)) :
    Keeps s (fun x => f.panel (z x)) := by
  have b := ok.unpack h.fst k
  unfold Mold.panel Mold.clip Rig.parse
  refine Keeps.pair (Keeps.pi fun i => ?_) (ok.clock (h.fst.app 1) h.snd (by constructor <;> norm_num)).2
  fin_cases i
  · exact b.app 0
  · exact ok.saddle (b.app 1)
  · exact b.app 2

end Taut

/-! ## Paint -/

section
variable {X : Type} [Arcs X]

/-- Guard-width move and angular bar tests for this shape.
These tests permit sharp paths following aperture margins, not
just the ordinary weather. -/
structure Tint (r : Rig K) (s : Sweep X) (z : X → Coord K) : Prop where
  clean : s.t = 0
  holds : Keeps s z
  ratio : Keeps s (fun x => (z x).2/r.ν)
  bar (d : K) : d ≤ 60 → Keeps s (fun x => r.bar d ((z x).1 1))

namespace Tint
variable [ArcTheory] [ElemTheory] {r : Rig K} {s : Sweep X} {z : X → Coord K}

private theorem paint {a : X → K} (h : Keeps s a) (d : K) :
    Keeps s (fun x => rise (2*(a x-d))) :=
  ((h.sub (.const d)).left (by fprice)).rise

theorem ordinary (h : Keeps s z) (wide : Low s.t r.w) (cheap : Low s.t r.ν) :
    Tint r (s.min 0 le_rfl) z := by
  refine ⟨rfl,h.mono s.val le_rfl,h.snd.scaleLoss cheap (by simp) le_rfl, ?_⟩
  intro d _
  have k := h.fst.app 1
  exact (paint ((k.sub (.const _)).scaleLoss wide (by simp) le_rfl) d).mul
    (paint (((Keeps.const _).sub k).scaleLoss wide (by simp) le_rfl) d)
    (unit_price (Rig.rise_range _)) (unit_price (Rig.rise_range _))

private theorem rides {w : K} {a : X → K} (hold : Hol a s.U)
    (pos : 0 < w) (dawn : 0 ≤ a s.x)
    (small : ∀ y ∈ s.U, High 0 ((a y - a s.x)/(|a s.x|+w)))
    {d : K} (hd : d ≤ 60) :
    Keeps (s.min 0 le_rfl) (fun x => rise (2*(a x/w-d))) := by
  simp only [abs_of_nonneg dawn] at small
  have p := add_pos_of_nonneg_of_pos dawn pos
  rcases le_total (a s.x) (200*w) with m|m
  · refine paint (a:=fun x => a x/w) ⟨?_,?_⟩ d
    · simp only [div_eq_mul_inv]
      exact hold.mul (.const _)
    intro y i
    change High 0 (a y / w - a s.x / w)
    rw [← sub_div, ←div_mul_cancel₀ (a y - a s.x) p.ne', mul_div_assoc]
    have cheap : Price 0 ((a s.x + w)/w) :=
      (Price.ofNat 201).of_le (div_nonneg p.le pos.le)
        ((div_le_iff₀ pos).mpr (by linarith only [m]))
    simpa using (small y i).mul_price cheap
  · refine (Keeps.const 1).congr fun y i => ?_
    have q := abs_lt.mp ((small y i).abs_lt (show Low 0 (1/2:K) by zprice []))
    have lower := (lt_div_iff₀ p).mp q.1
    have b : 61 ≤ a y / w := (le_div_iff₀ pos).mpr (by linarith only [pos,m,lower])
    exact (Rig.rise_in (by linarith only [hd,b])).symm

theorem relative (h : Keeps s z) (cheap : Low s.t r.ν)
    (pos : 0 < r.w) (l : 0 ≤ r.lo ((z s.x).1 1)) (u : 0 ≤ r.hi ((z s.x).1 1))
    (small : ∀ y ∈ s.U,
      High 0 (((z y).1 1 - (z s.x).1 1)/(|r.lo ((z s.x).1 1)|+r.w)) ∧
      High 0 (((z y).1 1 - (z s.x).1 1)/(|r.hi ((z s.x).1 1)|+r.w))) :
    Tint r (s.min 0 le_rfl) z := by
  refine ⟨rfl,h.mono s.val le_rfl,h.snd.scaleLoss cheap (by simp) le_rfl, ?_⟩
  intro d hd
  have k := (h.fst.app 1).hol
  refine (rides (k.sub (.const _)) pos l ?_ hd).mul
    (rides ((Hol.const _).sub k) pos u ?_ hd)
    (unit_price (Rig.rise_range _)) (unit_price (Rig.rise_range _))
  · intro y i; rw [sub_sub_sub_cancel_right]; exact (small y i).1
  · intro y i; rw [sub_sub_sub_cancel_left, ←neg_sub, neg_div]
    exact (small y i).2.neg

variable (c : Tint r s z)
include c

theorem hinge : Keeps s (fun x => r.hinge (z x)) :=
  ((Keeps.const _).add c.ratio).rise

theorem plus : Keeps s (fun x => r.plus (z x)) :=
  ((Keeps.const _).sub c.ratio).rise

theorem minus : Keeps s (fun x => r.minus (z x)) :=
  ((Keeps.const _).add c.ratio).rise

omit [ArcTheory] [ElemTheory] in
theorem shine : Keeps s (fun x => r.shine (z x).1) :=
  c.bar _ (by norm_num)

variable {σ : ℝ} (ok : Taut r σ)
include ok

theorem stencil {d u} (hd : d ≤ 60) (hu : u ∈ Icc 1 2) :
    Keeps s (fun x => r.stencil d u (z x)) :=
  (c.bar d hd).mul (ok.clock (c.holds.fst.app 1) c.holds.snd hu).1
    (unit_price (r.bar_range ..)) (unit_price (Rig.clock_range ..))

theorem canvas : Keeps s (fun x => r.canvas (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem light : Keeps s (fun x => r.light (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem mark : Keeps s (fun x => r.mark (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem flag : Keeps s (fun x => r.flag (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem haze : Keeps s (fun x => r.haze (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem label : Keeps s (fun x => r.label (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem ink : Keeps s (fun x => r.ink (z x)) :=
  c.stencil ok (by norm_num) (by constructor <;> norm_num)

theorem tag (j) : Keeps s (fun x => r.tag j (z x)) :=
  (c.label ok).mul (((c.holds.fst.app 0).divc (by zprice [])).post (Turn.hol _ _)
    (fun _ _ => unit_price (Turn.range ..))) (unit_price (r.stencil_range ..))
    (unit_price (Turn.range ..))

end Tint
end

/-! ## Bounded motion -/

section

variable {X : Type} [Arcs X]

structure Quiet {A : Type} [Sub A] [Prices A] [Arcs A] (s : Sweep X) (f : X → A) : Prop
    extends Keeps s f where
  cheap : Price 0 (f s.x)

namespace Quiet
variable {s : Sweep X}

section
variable {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
variable {f g : X → A} {u v : X → K}

theorem const {a : A} (ha : Price 0 a) : Quiet s (fun _ => a) :=
  ⟨.const _,ha⟩

theorem add (h : Quiet s f) (k : Quiet s g) : Quiet s (fun x => f x + g x) :=
  ⟨h.toKeeps.add k.toKeeps,h.cheap.add k.cheap⟩

theorem neg (h : Quiet s f) : Quiet s (fun x => -f x) :=
  ⟨h.toKeeps.neg,h.cheap.neg⟩

theorem sub (h : Quiet s f) (k : Quiet s g) : Quiet s (fun x => f x - g x) :=
  ⟨h.toKeeps.sub k.toKeeps,h.cheap.sub k.cheap⟩

theorem smul (h : Quiet s u) (k : Quiet s f) : Quiet s (fun x => u x • f x) :=
  ⟨h.toKeeps.smul k.toKeeps h.cheap k.cheap, by simpa using h.cheap.smul k.cheap⟩

theorem mul (h : Quiet s u) (k : Quiet s v) : Quiet s (fun x => u x * v x) :=
  h.smul k

theorem left (h : Quiet s u) {k : K} (hk : Price 0 k) : Quiet s (fun x => k * u x) :=
  (const hk).mul h

theorem divc (h : Quiet s u) {k : K} (hk : Low 0 k) : Quiet s (fun x => u x / k) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const (by simpa using hk.inv))

end

variable {ι : Type} [Finite ι]

theorem pi {f : X → ι → K} (h : ∀ j, Quiet s (fun x => f x j)) : Quiet s f :=
  ⟨.pi (fun j => (h j).toKeeps), price_pi_iff.mpr fun j => (h j).cheap⟩

end Quiet

variable [ArcTheory] [ElemTheory] {s : Sweep X} {v : X → K}

theorem Keeps.qsin (h : Keeps s v) : Quiet s (fun x => Ops.sin (v x)) :=
  ⟨h.sin,Price.sin _⟩

theorem Keeps.qcos (h : Keeps s v) : Quiet s (fun x => Ops.cos (v x)) :=
  ⟨h.cos,Price.cos _⟩

theorem Keeps.qexp (h : Keeps s v) (p : v s.x ≤ 4) : Quiet s (fun x => (v x).exp) :=
  ⟨h.exp p,expCheap (p.trans (by norm_num))⟩

theorem Keeps.qhyp (h : Keeps s v) (p : |v s.x| ≤ 4) :
    Quiet s (fun x => sh (v x)) ∧ Quiet s (fun x => ch (v x)) :=
  let a := h.qexp (abs_le.mp p).2
  let b := h.neg.qexp (neg_le.mp (abs_le.mp p).1)
  ⟨(a.sub b).divc (by fprice),(a.add b).divc (by fprice)⟩

end

namespace Keeps
variable {X : Type} [Arcs X] {s : Sweep X}
variable {ϕ a t : X → K}

theorem cons {v : X → Vec K} (h : Keeps s a) (k : Keeps s v) :
    Keeps s (fun x => Matrix.vecCons (a x) (v x)) :=
  .pi fun i => by cases i using Fin.cases; exact h; exact k.app _

theorem hemisphere {w : X → Pt K} (h : Keeps s w) (e : Bool) :
    Keeps s (fun x => flip e (w x)) := by
  cases e; exact h
  apply Keeps.pi; intro i; fin_cases i
  · exact (h.app 0).neg
  · exact h.app 1
  · exact (h.app 2).neg
  · exact (h.app 3).neg

variable [ArcTheory] [ElemTheory]

theorem compass (h : Keeps s ϕ) (k : Keeps s a) :
    Quiet s (fun x => polar (ϕ x) (a x)) ∧ Quiet s (fun x => east (ϕ x)) ∧
    Quiet s (fun x => south (ϕ x) (a x)) := by
  refine ⟨.pi fun i => ?_, .pi fun i => ?_, .pi fun i => ?_⟩ <;> fin_cases i
  · exact k.qsin.mul h.qcos
  · exact k.qsin.mul h.qsin
  · exact k.qcos
  · exact h.qsin.neg
  · exact h.qcos
  · exact Quiet.const Price.zero
  · exact k.qcos.mul h.qcos
  · exact k.qcos.mul h.qsin
  · exact k.qsin.neg

theorem rotate (h : Keeps s ϕ) (k : Keeps s a) (m : Keeps s t) (w : Copy) :
    Quiet s (fun x => unit w (ϕ x) (a x) (t x)) ∧ Quiet s (fun x => unitDot w (ϕ x) (a x) (t x)) :=
  let j := h.compass k
  ⟨(m.qcos.smul j.1).sub ((m.qsin.left (Taut.sign w)).smul j.2.1),
    (m.qsin.neg.smul j.1).sub ((m.qcos.left (Taut.sign w)).smul j.2.1)⟩

end Keeps

namespace Taut
variable [ArcTheory] [ElemTheory] {X : Type} [Arcs X] {s : Sweep X} {a : X → K}
variable {r : Rig K} {σ : ℝ} (ok : Taut r σ)
include ok

theorem ray (k : Quiet s a) :
    Quiet s (fun x => radial r.p r.copy (a x) (r.start (a x))) ∧
    Quiet s (fun x => radialDot r.p r.copy (a x) (r.start (a x))) ∧
    Quiet s (fun x => slope r.p r.copy (a x) (r.start (a x))) := by
  obtain ⟨b,c⟩ := (ok.start k.toKeeps).qhyp ((ok.start_abs _).trans (by norm_num))
  have v : Quiet s (fun x => vel r.p (a x)) :=
    (Quiet.const (by zprice [])).sub (k.divc ok.root.low)
  have j := k.toKeeps.qsin.left (sign r.copy)
  have l : Price 0 (tip r.p r.copy) := by
    unfold tip
    split <;> zprice [ok.grain]
  have d := (Quiet.const l).sub j
  exact ⟨(j.add (d.mul c)).add (v.mul b),(d.mul b).add (v.mul c),
    ((k.toKeeps.qcos.left (sign r.copy)).mul ((Quiet.const Price.one).sub c)).sub
      (b.divc ok.root.low)⟩

omit ok

theorem radius {f : Mold K} (ok : Taut f.r σ) {x : X → Vec K}
    (a : Quiet s (fun y => x y 1)) : Quiet s (fun y => f.radius (x y)) :=
  (Quiet.const (by fprice)).add ((ok.ray a).1.left ok.cheap)

theorem q {f : Mold K} (ok : Taut f.r σ) {x : X → Vec K} (h : Keeps s x)
    (a : Price 0 (x s.x 1)) : Keeps s (fun y => f.q (x y)) :=
  let p := h.app 0
  let u := h.app 1
  let t := ok.start u
  let b := ((h.app 2).sub (p.left ok.skew)).left root27.price
  let v := (ok.radius (f:=f) (x:=x) ⟨u,a⟩).smul (p.rotate u t f.r.copy).1
  ((b.add (t.left root27.price)).cons v.toKeeps).hemisphere _

theorem axes {f : Mold K} (ok : Taut f.r σ) {x : X → Vec K} (h : Keeps s x)
    (a : Price 0 (x s.x 1)) : Hol (fun y => f.axes (x y)) s.U := by
  let p := h.app 0
  let u := h.app 1
  let t := ok.start u
  let b := ok.radius (f:=f) (x:=x) ⟨u,a⟩
  let e := f.r.south
  let j := p.rotate u t f.r.copy
  refine hol_matrix_iffZ.mpr (fun i k => ?_)
  fin_cases k
  · exact .const ((flip e (Matrix.vecCons (sqrt 27) 0)) i)
  · exact ((((Keeps.const 0).cons j.1.toKeeps).hemisphere e).app i).hol
  · exact ((((Keeps.const 0).cons (b.smul (p.compass u).2.2).toKeeps).hemisphere e).app i).hol
  · exact ((((Keeps.const 0).cons (b.smul j.2).toKeeps).hemisphere e).app i).hol

include ok

theorem hstart (k : Keeps s a) :
    Hol (fun y => difZ r.start (a y) 1) s.U :=
  let i := ok.start (Sweep.id (a s.x) 0 le_rfl)
  (i.hol.hol_difZ_const (.disc ..) 1).comp k.hol k.maps_zero

omit ok

theorem arms {f : Mold K} (ok : Taut f.r σ) (z : f.d = Dials.zoom) (k : Quiet s a) :
    Hol (fun y => f.y (a y)) s.U ∧ Hol (fun y => f.z (a y)) s.U ∧
    Hol (fun y => f.v (a y)) s.U := by
  have j := ok.start k.toKeeps
  have l := (ok.ray k).2
  have m : Hol (fun y => f.h (a y)) s.U := by
    simp only [Mold.h,z]; exact ok.hstart k.toKeeps
  refine ⟨hol_pi_iff.mpr fun i => ?_,hol_pi_iff.mpr fun i => ?_,l.1.hol⟩ <;> fin_cases i
  · exact .const (-f.skew)
  · exact .const 0
  · exact ((Hol.const f.r.copy.sign).mul j.sin.hol).mul k.toKeeps.cos.hol
  · exact ((Hol.const f.r.copy.sign).mul k.toKeeps.sin.hol).neg
  · exact m
  · exact (Hol.const f.r.s).mul (l.2.hol.add (l.1.hol.mul m))
  · exact j.cos.hol
  · exact m

end Taut

/-! ## Launch fields on normalized test widths -/

open Geod
open scoped Matrix

def RawBand (p : K) (x : Vec K) : Prop :=
  ∃ u ∈ Set.Icc 0.04 1.16, High 0 (x 1 / p - u)

structure Primed (f : Mold K) (x : Vec K) : Prop where
  ground : f.Ground x
  pivot : ExactPrice 0 (f.crank x).pivot
  gap : ExactPrice 0 (f.crank x).disc
  top : ExactPrice 0 (f.crank x).top
  bottom : ExactPrice 0 (f.crank x).bottom
  square : ExactPrice 0 (f.crank x).square
  lead : Price 0 (f.lead x)
  χ : Price 0 (f.χ x)
  offset : Price 0 (f.crank x).offset
  focus : Price 0 (f.focus x)

/-- Through variations of the metric (one spectator in our calls). -/
structure Palette where
  r : Rig K
  g : K → Background K

def Palette.mix (p : Palette) (v : K) : Mold K where
  r := p.r
  g := p.g v
  d := Dials.zoom

abbrev Palette.nom (p : Palette) := Function.uncurry p.g

/-- Pointwise criteria on normalized labels. -/
structure Brim (p : Palette) (σ : ℝ) : Prop extends Taut p.r σ where
  prime (v) {x} : RawBand p.r.p x → Primed (p.mix v) x

theorem RawBand.range {p : K} {x} (h : RawBand p x) :
    x 1 / p ∈ Set.Icc 0.039 1.161 := by
  obtain ⟨_,⟨a,b⟩,c⟩ := h
  have e := abs_lt.mp (c.abs_lt (show Low 0 (0.001:K) by zprice []))
  constructor <;> linarith only [a,b,e.1,e.2]

theorem RawBand.move {p : K} {x} (h : RawBand p x) (l : Low 0 p)
    {y} (k : High 0 (y-x)) : RawBand p y := by
  obtain ⟨u,a,c⟩ := h
  refine ⟨u,a,High.sub_trans ?_ c⟩
  rw [←sub_div,div_eq_mul_inv]
  simpa using (k.apply 1).mul_price l.inv

theorem RawBand.cheap {p : K} {x} (h : RawBand p x) (m : ExactPrice 0 p) :
    Price 0 (x 1) := by
  have i : Price 0 (x 1 / p) :=
    Price.of_le (by zprice []) (le_trans (by norm_num) h.range.1) h.range.2
  rw [← div_mul_cancel₀ (x 1) m.low.ne_zero]; fprice [m,i]

theorem raw {f : Mold K} (hp : 0 < f.r.p) (l) : RawBand f.r.p (f.atLabel l) := by
  let a := l 1 / f.r.p
  let c := rise (200*(a-0.04))*rise (200*(1.16-a))
  let u := c*a+(1-c)*0.6
  have i : c ∈ Icc 0 1 := Rig.mul_unit (Rig.rise_range _) (Rig.rise_range _)
  refine ⟨u,?_,?_⟩
  · rcases i.1.eq_or_lt with z|h
    · unfold u; rw [←z]; constructor <;> norm_num
    have b : 0.04 ≤ a := by
      linarith only [Rig.rise_out (pos_of_mul_pos_left h (Rig.rise_range _).1)]
    have d : a ≤ 1.16 := by
      linarith only [Rig.rise_out (pos_of_mul_pos_right h (Rig.rise_range _).1)]
    unfold u; constructor <;> nlinarith only [b,d,i.1,i.2]
  · have e : (f.atLabel l) 1 / f.r.p = u := by
      change (0.6*f.r.p+c*(l 1-0.6*f.r.p))/f.r.p = c*(l 1/f.r.p)+(1-c)*0.6
      field_simp; ring
    rw [e,sub_self]; exact High.zero

structure Coats {X : Type} [Arcs X] (p : Palette) (s : Set X) (v : X → K) (x : X → Vec K) :
    Prop where
  q : Hol (fun y => (p.mix (v y)).q (x y)) s
  lead : Hol (fun y => (p.mix (v y)).lead (x y)) s
  χ : Hol (fun y => (p.mix (v y)).χ (x y)) s
  offset : Hol (fun y => ((p.mix (v y)).crank (x y)).offset) s
  focus : Hol (fun y => (p.mix (v y)).focus (x y)) s

namespace Brim
variable [ArcTheory] [ElemTheory] {p : Palette} {σ : ℝ} (b : Brim p σ)

omit [ArcTheory] in
private theorem sqHol {X : Type} [Arcs X] {g : X → K} {S : Set X} (k : Hol g S)
    (h : ∀ y ∈ S, ExactPrice 0 (g y)) : Hol (fun y => sqrt (g y)) S :=
  fun _ a i => (k a i).sqrt (h _ (i zero_mem_delta)).low fun _ t =>
    (h _ (i t)).price.sub (h _ (i zero_mem_delta)).price

omit [ArcTheory] [ElemTheory] in
private theorem bilHol {X : Type} [Arcs X] {S : Set X} {m : X → Mat4 K} {a c : X → Pt K}
    (i : Hol m S) (j : Hol a S) (k : Hol c S) :
    Hol (fun y => Geod.bil (m y) (a y) (c y)) S :=
  j.dotZ (i.mulVecZ k)

omit [ElemTheory] in
private theorem partHol {A B X : Type} [Arcs X]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : K × A → B} {t : ℝ} {x : K × A} {z : X → K × A} {v : X → A} {S : Set X}
    (m : Hol f (disc t x)) (h : Hol z S) (k : Hol v S) (i : MapsTo z S (disc t x)) :
    Hol (fun y => difZ (fun w => f ((z y).1,w)) (z y).2 (v y)) S := by
  refine ((m.hol_difZ (.disc ..)).comp (h.pair ((Hol.const 0).pair k)) (fun _ b => ⟨i b,trivial⟩)).congr ?_
  intro y a
  exact ((m.at_disc (i a)).hasDifZ_comp (f:=fun w => ((z y).1,w))
    ((HasDifZ.const _).pair .id)).difZ.symm

omit [ArcTheory] [ElemTheory] in
private theorem divHol {X : Type} [Arcs X] {S : Set X} {g : X → K}
    (k : Hol g S) (c : K) : Hol (fun y => g y / c) S := by
  simp only [div_eq_mul_inv]; exact k.mul (.const _)

include b

/-- Test all launch fields through an ordinary probe in normalized
coordinates. -/
theorem coats {v : K} {x : Vec K} (hx : RawBand p.r.p x)
    {t : ℝ} (ht : 0 ≤ t)
    (weather : Hol p.nom (disc t (v,(p.mix v).q x))) :
    Coats p (disc t (v,x)) Prod.fst Prod.snd := by
  let s := Sweep.pad (v,x) t ht
  let f (y : K × Vec K) := p.mix y.1
  let c y := (f y).crank y.2
  have i := Sweep.id (v,x) t ht
  have g := hx.cheap b.grain
  have pr (y) (a : y ∈ s.U) : Primed (f y) y.2 :=
    b.prime _ (hx.move b.grain.low ((i.snd.cost a).mono ht))
  have q : Keeps s (fun y => (f y).q y.2) := b.toTaut.q (f:=p.mix v) i.snd g
  have zone := i.fst.pair q
  have m := weather.comp zone.hol zone.maps
  have ax : Hol (fun y => (f y).axes y.2) s.U := b.toTaut.axes (f:=p.mix v) i.snd g
  have gram : Hol (fun y => (c y).m) s.U := (ax.transposeZ.matMulZ m).matMulZ ax
  have a := b.toTaut.arms (f:=p.mix v) rfl ⟨i.snd.app 1,g⟩
  have y : Hol (fun y => (c y).y) s.U := a.1
  have z : Hol (fun y => (c y).z) s.U := a.2.1
  have speed : Hol (fun y => (c y).v) s.U := (Hol.const p.r.s).mul a.2.2
  have pivot : Hol (fun y => (c y).pivot) s.U := bilHol gram (.const _) z
  have clear {w} (h : Hol w s.U) : Hol (fun y => (c y).clear (w y)) s.U :=
    h.sub (((bilHol gram h z).div pivot (fun _ h => (pr _ h).pivot)).smul (.const _))
  have ai : Hol (fun y => (c y).i) s.U := by
    refine clear (hol_pi_iff.mpr fun j => ?_)
    fin_cases j
    · exact .const 1
    · exact speed
    · exact .const 0
    · exact .const 1
  have j : Hol (fun y => (c y).j) s.U := clear (.const _)
  have w := bilHol gram ai j
  have o := bilHol gram ai ai
  have d : Hol (fun y => (c y).disc) s.U :=
    (w.pow 2).sub (o.mul (bilHol gram j j))
  have k := w.add (sqHol d (fun _ h => (pr _ h).gap))
  have n : Hol (fun y => (c y).N) s.U :=
    ai.sub ((o.div k (fun _ h => (pr _ h).top)).smul j)
  have l : Hol (fun y => (c y).gain) s.U :=
    (Hol.const (p.mix v).C).div (bilHol gram n y).neg (fun _ h => (pr _ h).bottom)
  have ln := l.smul n
  have u : Hol (fun y => (c y).χ) s.U := (bilHol gram ln (.const _)).neg
  have al : Hol (fun y => (c y).al) s.U := (divHol u (p.mix v).C).neg
  have off : Hol (fun y => (c y).offset) s.U :=
    ((bilHol gram z ((al.smul y).add (.const _))).div (bilHol gram z z)
      (fun _ h => (pr _ h).square)).neg
  have st : Hol (fun y => (c y).step) s.U := by
    refine hol_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact al
    · exact off
    · exact .const 1
  have lead : Hol (fun y => (f y).lead y.2) s.U := ax.mulVecZ ln
  have col : Hol (fun y => (f y).column y.2) s.U :=
    ax.mulVecZ ((((st.apply 0).smul y).add ((st.apply 1).smul z)).add
      ((st.apply 2).smul (.const _)))
  have m' := partHol weather zone.hol lead zone.maps
  have b' := partHol lead (Hol.id (U:=s.U)) st (fun _ h => h)
  have exc : Hol (fun y => (f y).excess y.2) s.U :=
    (divHol (((bilHol m' col col).add (bilHol m b' col)).add (bilHol m col b')) 2).sub
      ((l.mul (.const _)).mul (bilHol m col col))
  exact ⟨q.hol,lead,u,off,divHol (exc.sub (partHol u .id st (fun _ h => h))) (p.r.k^2)⟩

omit b [ArcTheory] [ElemTheory] in
theorem slice {X Y : Type} [Arcs X] [Sub X] [Prices X] [Arcs Y] {t v x}
    (f : K → X → Y) (h : Hol (fun y => f y.1 y.2) (disc t (v,x))) :
    HolAt (f v) x :=
  ⟨t,h.comp ((Hol.const v).pair .id) (fun _ k => high_prod_iff.mpr ⟨by simp,k⟩)⟩

theorem launch {v} {x} (hx : RawBand p.r.p x)
    {t} (ht : 0 ≤ t) (weather : Hol p.nom (disc t (v,(p.mix v).q x))) :
    ReadyLaunch (p.mix v) x := by
  have c := b.coats hx ht weather
  exact ⟨slice (fun w => (p.mix w).q) c.q, slice (fun w => (p.mix w).lead) c.lead,
    slice (fun w => (p.mix w).χ) c.χ, slice p.g weather⟩

end Brim

/-- Holomorphy along arbitrary tests, plus some displacement
estimates through such a test. -/
structure BrightWire {X : Type} [Arcs X] (s : Sweep X) (f : X → Mold K)
    (l : X → Launch K) : Prop where
  q : Keeps s (fun x => (f x).guide.q (l x))
  lead : Hol (fun x => (f x).guide.lead (l x)) s.U
  j : Hol (fun x => (f x).guide.j (l x)) s.U
  tile : Keeps s (fun x => (f x).fringe.tile (l x))
  base : Keeps s (fun x => (f x).fringe.base (l x))
  tilt : Hol (fun x => (f x).fringe.tilt (l x)) s.U
  focus : Hol (fun x => (f x).fringe.focus (l x)) s.U
  bias : Hol (fun x => (f x).fringe.bias (l x)) s.U

namespace Brim
variable [ArcTheory] [ElemTheory] {p : Palette} {σ : ℝ} (b : Brim p σ)
include b

omit b [ArcTheory] [ElemTheory] in
private theorem pull {X Y : Type} [Arcs X] [Arcs Y] {S : Set X}
    (f : K → Vec K → Y) {v : X → K} {x : X → Vec K} {U : Set (K × Vec K)}
    (g : Hol (fun y => f y.1 y.2) U)
    (h : Hol (fun y => (v y,x y)) S) (i : MapsTo (fun y => (v y,x y)) S U) :
    Hol (fun y => f (v y) (x y)) S :=
  g.comp h i

theorem wire {X : Type} [Arcs X] {s : Sweep X} {v : X → K} {l : X → Launch K}
    (vacu : Keeps s v) (line : Keeps s l)
    (roll : Keeps s (fun x => l x 2 / p.r.s))
    (weather : Hol p.nom (disc s.t (v s.x,(p.mix (v s.x)).guide.q (l s.x)))) :
    BrightWire s (fun x => p.mix (v x)) l := by
  let a x := (p.mix (v x)).atLabel (l x)
  have k : Keeps s a := b.toTaut.atLabel (f:=p.mix 0) line roll
  have e := vacu.pair k
  have r : RawBand p.r.p (a s.x) := raw b.p_pos _
  have m := b.coats r s.val weather
  have ch := pull (fun u => (p.mix u).χ) m.χ e.hol e.maps
  have fC : Price 0 (p.mix 0).C := by
    change Price 0 (p.r.copy.sign * p.r.p); fprice [Taut.sign p.r.copy,b.grain]
  refine {
    q := b.toTaut.q (f:=p.mix 0) k (r.cheap b.grain)
    lead := pull (fun u => (p.mix u).lead) m.lead e.hol e.maps
    j := hol_pi_iff.mpr fun i => ?_
    tile := roll.left b.laser.price
    base := (line.app 0).left fC
    tilt := divHol ch p.r.k
    focus := pull (fun u => (p.mix u).focus) m.focus e.hol e.maps
    bias := hol_pi_iff.mpr fun i => ?_
  }
  · fin_cases i
    · exact Hol.const (p.mix 0).C
    · exact Hol.const 0
    · exact divHol ch p.r.s
  · fin_cases i
    · exact Hol.const 0
    · exact divHol (pull (fun u x => ((p.mix u).crank x).offset) m.offset e.hol e.maps) p.r.k
    · exact Hol.const 0

section
omit [ArcTheory] [ElemTheory]

theorem lead (v l) : Price 0 ((p.mix v).guide.lead l) :=
  (b.prime _ (raw b.p_pos _)).lead

theorem charge (v) : Price 0 (p.mix v).C := by
  change Price 0 (p.r.copy.sign * p.r.p)
  fprice [Taut.sign p.r.copy,b.grain]

theorem j (v l) : Price (-σ) ((p.mix v).guide.j l) := by
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (b.charge v).mono (neg_nonpos.mpr b.cost)
  · exact Price.zero
  · have c := (b.prime v (raw (f:=p.mix v) b.p_pos l)).χ
    change Price (-σ) ((p.mix v).χ _/p.r.s)
    simpa using c.div b.spin.low

theorem tilt (v l) : Price 0 ((p.mix v).fringe.tilt l) := by
  have c := (b.prime v (raw (f:=p.mix v) b.p_pos l)).χ
  change Price 0 ((p.mix v).χ _/p.r.k)
  simpa using c.div b.laser.low

theorem focus (v l) : Price 0 ((p.mix v).fringe.focus l) :=
  (b.prime v (raw b.p_pos l)).focus

theorem bias (v l) : Price 0 ((p.mix v).fringe.bias l) := by
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact Price.zero
  · have c := (b.prime v (raw (f:=p.mix v) b.p_pos l)).offset
    change Price 0 (((p.mix v).crank _).offset/p.r.k)
    simpa using c.div b.laser.low
  · exact Price.zero

end

variable {w : ℝ}

theorem wide (hw : 0 ≤ w) (air : ∀ x, Hol p.nom (disc w x))
    {u} (pay : w + σ ≤ u) (v l) :
    FairZ u (v,l) (fun y => (p.mix y.1).guide.probe ((p.mix v).guide.q l) y.2) ∧
    Fringe.Joint u (fun v => (p.mix v).fringe) v l := by
  have a : w ≤ u := (le_add_of_nonneg_right b.cost).trans pay
  have pos := hw.trans a
  have neg := neg_nonpos.mpr pos
  have i := Sweep.id (v,l) u pos
  have g := b.wire (i.fst.mono a hw) (i.snd.mono a hw) ((i.snd.app 2).scaleLoss b.spin.low pay hw)
    (air _)
  refine ⟨⟨pos, (g.q.hol.sub (.const _)).pair (g.lead.pair g.j), ?_⟩,⟨⟨pos,
    (g.tile.hol.sub (.const _)).pair ((g.base.hol.sub (.const _)).pair
      (g.tilt.pair (g.focus.pair g.bias))),?_⟩⟩⟩
  · intro y h
    exact ((g.q.cost h).price.mono (neg.trans hw)).pair
      (((b.lead y.1 y.2).mono neg).pair ((b.j y.1 y.2).mono
        (neg_le_neg ((le_add_of_nonneg_left hw).trans pay))))
  · intro y h
    exact ((g.tile.cost h).price.mono (neg.trans hw)).pair
      (((g.base.cost h).price.mono (neg.trans hw)).pair
        (((b.tilt y.1 y.2).pair ((b.focus y.1 y.2).pair (b.bias y.1 y.2))).mono neg))

end Brim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
