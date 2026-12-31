module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Draft

/-!
# The cone law

Exact response and qualitative continuities. We define the tidal
functional (`cone`) using the chord formulas and verify the `Wash`
axioms (given also the tidal packet estimates of `Waterline`,
to be established subsequently). The functional is a composition
of differential and integral operators; `Receipt` spells out the
desired continuity and Fubini behavior and is closed under all
the requisite operations.

We also set up qualitative laws on packets, the scalar fields to
be estimated, and a few integration lemmas (in particular, a
geometric shell estimate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]
variable [EE.Theory] [Ward.CurlbackTheory] [FG.Theory]

section
variable {X R Y T Z V : Type} [Reps X R] [Reps Y T] [Reps Z V]
variable {p : ℝ} {s : Set X} {F : X → Input}

structure Parcel (μ : MeasureZ X) (p : ℝ) (F : X → Input) (H : Input) : Prop where
  pos : 0 ≤ p
  batch : Batch p μ.set kTube F
  germ : ∀ x ∈ kTube, H =ᶠ[hood x] fun y => ∫ᶻ a, F a y ∂μ

section
variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

structure Receipt (D : Set Y) (f : Input → Y → A) : Prop where
  zero : ∀ y ∈ D, f 0 y = 0
  lifts {X R : Type} [Reps X R] {s : Set X} {F : X → Input} {p} (hp : 0 ≤ p)
      (h : Batch p s kTube F) :
    LiftsOn (fun v => f (F v.1) v.2) (s ×ˢ D)
  send {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
      {p F H} (m : Parcel μ p F H) {y} (hy : y ∈ D) :
    f H y = ∫ᶻ a, f (F a) y ∂μ

namespace Receipt
variable {D : Set Y} {E : Set Z} {f g : Input → Y → A}

theorem null : Receipt D (fun _ _ => (0 : A)) where
  zero _ _ := rfl
  lifts _ _ := .const _
  send _ _ := by simp

theorem add (a : Receipt D f) (b : Receipt D g) :
    Receipt D (fun H y => f H y + g H y) where
  zero _ m := by rw [a.zero _ m,b.zero _ m,add_zero]
  lifts hp h := (a.lifts hp h).add (b.lifts hp h)
  send m _ e := by rw [a.send m e,b.send m e,integralZ_add]

theorem neg (a : Receipt D f) :
    Receipt D (fun H y => -f H y) where
  zero _ m := by rw [a.zero _ m,neg_zero]
  lifts hp h := (a.lifts hp h).neg
  send m _ e := by rw [a.send m e,integralZ_neg]

theorem sub (a : Receipt D f) (b : Receipt D g) :
    Receipt D (fun H y => f H y - g H y) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem sum {ι : Type} [Fintype ι] {f : ι → Input → Y → A} (a : ∀ i, Receipt D (f i)) :
    Receipt D (fun H y => ∑ i, f i H y) := by
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact null
  | insert i s h ih => simp only [Finset.sum_insert h]; exact (a i).add ih

theorem pre (a : Receipt D f) {g : Z → Y} (h : LiftsOn g E) (p : Set.MapsTo g E D) :
    Receipt E (fun H z => f H (g z)) where
  zero _ e := a.zero _ (p e)
  lifts hp k := (a.lifts hp k).comp (.pair LiftsOn.id.fst (h.comp LiftsOn.id.snd fun _ m => m.2))
    fun _ m => ⟨m.1,p m.2⟩
  send m _ e := a.send m (p e)

theorem mul {f : Input → Y → K} (a : Receipt D f) {u} (b : LiftsOn u D) :
    Receipt D (fun H y => u y * f H y) where
  zero _ m := by rw [a.zero _ m, mul_zero]
  lifts hp k := (b.comp LiftsOn.id.snd fun _ m => m.2).mul (a.lifts hp k)
  send m _ e := by rw [a.send m e, integralZ_const_mul]

theorem div {f : Input → Y → K} (a : Receipt D f) (b : K) :
    Receipt D (fun H y => f H y / b) := by
  simpa only [div_eq_inv_mul] using a.mul (.const b⁻¹)

theorem integrate {ν : MeasureZ Z} [ν.Finite] {f : Input → Y × Z → A}
    (a : Receipt (D ×ˢ ν.set) f) :
    Receipt D (fun H y => ∫ᶻ z, f H (y,z) ∂ν) where
  zero _ e := (integralZ_congr (g := fun _ => 0) fun _ h => a.zero _ ⟨e,h⟩).trans (by simp)
  lifts hp k := LiftsOn.integralZ_finite ((a.lifts hp k).comp
    (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd LiftsOn.id.snd)) fun _ m => ⟨m.1.1,m.1.2,m.2⟩)
  send m y e := by
    rename_i F H
    rw [integralZ_swap_finite (f:=fun x z => f (F x) (y,z))]
    · exact integralZ_congr fun _ h => a.send m ⟨e,h⟩
    · exact (a.lifts m.pos m.batch).comp
        (.pair LiftsOn.id.fst (.pair (.const y) LiftsOn.id.snd)) fun _ t => ⟨t.1,e,t.2⟩

theorem re {f : Input → Y → KC} (a : Receipt D f) :
    Receipt D (fun H y => (f H y).re) where
  zero _ m := by rw [a.zero _ m]; simp
  lifts hp k := (a.lifts hp k).re
  send m _ e := by rw [a.send m e, re_integralZ]

theorem cmul {f : Input → Y → KC} (a : Receipt D f) {u} (b : LiftsOn u D) :
    Receipt D (fun H y => u y * f H y) where
  zero _ m := by rw [a.zero _ m,mul_zero]
  lifts hp k := (b.comp LiftsOn.id.snd fun _ m => m.2).mul (a.lifts hp k)
  send m _ e := by rw [a.send m e, integralZ_const_mul_c]

theorem pi {ι : Type} [Finite ι] {f : Input → Y → ι → A}
    (a : ∀ i, Receipt D (fun H y => f H y i)) :
    Receipt D f where
  zero _ e := funext fun i => (a i).zero _ e
  lifts hp k := .pi fun i => (a i).lifts hp k
  send m _ e := by funext i; rw [integralZ_apply]; exact (a i).send m e

theorem pair {B U : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B U] [AddCommGroup U] [Module ℝ U] [RepsCart B U] {g : Input → Y → B}
    (a : Receipt D f) (b : Receipt D g) : Receipt D (fun H y => (f H y,g H y)) where
  zero _ e := Prod.ext (a.zero _ e) (b.zero _ e)
  lifts hp k := (a.lifts hp k).pair (b.lifts hp k)
  send m _ e := Prod.ext (by rw [fst_integralZ]; exact a.send m e)
    (by rw [snd_integralZ]; exact b.send m e)

theorem matrix {ι : Type} [Finite ι] {f : Input → Y → Matrix ι ι A}
    (a : ∀ i j, Receipt D (fun H y => f H y i j)) :
    Receipt D f :=
  pi (f := fun H y i j => f H y i j) fun i => pi (a i)

end Receipt
end

theorem batch_Q {f : X → Scalar} (h : Batch p s kTube f) (hp : 0 ≤ p) (i) :
    Batch p s kTube (fun v => Q i (f v)) := by
  let := isolated X
  let := discrete X
  have r : RegularZ p (fun v : X × KV 4 => (Hyp.frame v.2).col i) (s ×ˢ kTube) :=
    .pi fun j => ((reg_frame hp).entry j i).comp RegularZ.id'.snd
      (fun _ e => e.2) (fun _ _ _ t => (mem_kBall_prod.mp t).2)
  exact Batch.of_joint (h.joint.difZ_snd r)

namespace License
variable {n : ℕ} {f : Command}

theorem batch (a : License n f) (hp : 0 ≤ p) (h : Batch p s kTube F) {t} (ht : LiftsOn t s) :
    Batch p s kTube (fun v => f (F v) (t v)) := by
  induction a with
  | entry _ i j => exact ⟨fun _ e => (h.reg _ e).entry _ _, h.lifts.entry _ _⟩
  | add _ _ l r => exact ⟨fun _ e => (l.reg _ e).add (r.reg _ e), l.lifts.add r.lifts⟩
  | scale _ w l =>
    exact ⟨fun _ e => ((w.reg _).weaken hp).mul (l.reg _ e),
      (w.joint.comp (.pair (ht.comp LiftsOn.id.fst fun _ m => m.1) LiftsOn.id.snd)
        fun _ m => ⟨trivial,kThick_anti hp m.2⟩).mul l.lifts⟩
  | step _ _ l => exact batch_Q l hp _

theorem congr (a : License n f) {H G} {x} (e : H =ᶠ[hood x] G) (t) :
    f H t =ᶠ[hood x] f G t := by
  induction a with
  | entry => exact e.mono fun _ h => by dsimp; rw [h]
  | add _ _ l r => exact l.add r
  | scale _ _ l => exact EventuallyEq.rfl.mul l
  | step _ _ l =>
    exact (eventually_eventually_nhdsZ l).mono fun _ m => difZ_congr m _

theorem zero_field (a : License n f) (t) : f 0 t = 0 := by
  induction a with
  | entry => rfl
  | add _ _ l r => funext x; simp [l,r]
  | scale _ _ l => funext x; simp [l]
  | step _ _ l => dsimp only; rw [l]; funext x; exact (HasDifZ.const (0:KC)).difZ

theorem send_germ (a : License n f) {μ : MeasureZ X} [μ.Finite] {H}
    (m : Parcel μ p F H) (t x) (d : x ∈ kTube) :
    f H t =ᶠ[hood x] fun y => ∫ᶻ i, f (F i) t y ∂μ := by
  induction a with
  | entry _ i j =>
    refine (m.germ _ d).mono fun y e => ?_
    dsimp only at e ⊢
    rw [e]
    exact (congrFun (integralZ_apply μ (fun a i j => F a y i j) i) j).trans (integralZ_apply ..)
  | add _ _ l r =>
    exact (l.and r).mono fun _ e => (congrArg₂ (·+·) e.1 e.2).trans (integralZ_add ..).symm
  | scale _ _ l =>
    exact l.mono fun _ e => (congrArg (_ * ·) e).trans (integralZ_const_mul_c ..).symm
  | step a i l =>
    have v : ∀ᶠ y in hood x, y ∈ kThick p kTube :=
      (disc_mem_nhdsZ p).mono fun _ k => ⟨x,d,k⟩
    have b := a.batch m.pos m.batch (.const t)
    exact ((eventually_eventually_nhdsZ l).and v).mono fun _ e =>
      (difZ_congr e.1 _).trans (b.thick.commute e.2 _)

theorem receipt (a : License n f) :
    Receipt (Set.univ ×ˢ kTube) (fun H y => f H y.1 y.2) where
  zero _ _ := by rw [a.zero_field]; rfl
  lifts {X R} _ {s F _} hp h := by
    have b : Batch _ (s ×ˢ (Set.univ : Set K)) kTube (fun v => F v.1) :=
      ⟨fun _ m => h.reg _ m.1,h.lifts.comp
        (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) fun _ m => ⟨m.1.1,m.2⟩⟩
    exact (a.batch hp b LiftsOn.id.snd).lifts.comp
      (.pair (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) LiftsOn.id.snd.snd)
      fun _ m => ⟨⟨m.1,m.2.1⟩, subset_kThick m.2.2⟩
  send m _ e := hood_self (a.send_germ m _ _ e.2)

end License

/-! ## Ringing the chord -/

def rimTone (H : Input) (t : K) (r s i j) (n) :=
  (pull n (jump (S r (S s (ink H t j))) t n)
    (fun l => jump (S r (S s (ink₂ H t j l))) t n) i).re

def hum (H : Input) (t : K) : M3 K := Matrix.of fun i j =>
  chord t (fun x => (paint H t i j x).re) 0

def trill (H : Input) (t : K) (r s : X3) : M3 K := Matrix.of fun i j =>
  chord t (fun x => (S r (S s (paint H t i j)) x).re) (rimTone H t r s i j)

def chime (H : Input) (t : K) : Spectrum :=
  (hum H t, fun r s => Matrix.of fun i j =>
    trill H t r s i j + tint t r s i j (hum H t))

theorem Feed.chime_solution {j H} (f : Feed j H) (t) :
    chime (colorize H) t = linTide j t := by
  obtain ⟨p,w,l⟩ := f.lamp
  have e : hum (colorize H) t = (linTide j t).1 := Matrix.ext fun i k =>
    ((l.ray.radio t k).ring t i).trans (l.read _ _ _)
  refine Prod.ext e (funext fun r => funext fun s => Matrix.ext fun i k => ?_)
  change trill _ _ _ _ _ _ + tint _ _ _ _ _ (hum _ _) = _
  rw [e]
  exact (congrArg (· + _) ((l.ray.radio t k).ring_twice t r s i)).trans (l.read_twice _ _ _ _ _)

theorem join_lifts {t : X → K} {v : X → KV 3}
    (a : LiftsOn t s) (b : LiftsOn v s) :
    LiftsOn (fun x => ktx (t x) (v x)) s :=
  .pi (Fin.cases a (fun i => by simpa using b.apply i))

theorem path_lifts {t r : X → K} {n : X → KS2}
    (a : LiftsOn t s) (b : LiftsOn r s) (c : LiftsOn n s) (m : Set.MapsTo r s latitudes) (v : K) :
    LiftsOn (fun x => path (t x) v (r x) (n x)) s := by
  simp_rw [path,polar_point]
  exact join_lifts (a.add ((LiftsOn.const v).mul b))
    ((reg_rad.lifts.comp b (fun _ h => subset_kThick (m h))).smul c.ksph_val)

abbrev times : Set K := Set.univ
abbrev tones := times ×ˢ kProb2.set
abbrev points := times ×ˢ kTube

theorem receipt_half {f : Input → K → Note}
    (a : Receipt points (fun H v => f H v.1 v.2)) (s) :
    Receipt times (fun H t => halfChord (f H t) t s) := by
  let g (H) (v : (K × K) × KS2) :=
    v.1.2.sin * f H v.1.1 (path v.1.1 s v.1.2 v.2)
  have h : Receipt ((times ×ˢ (boxZ 0 wall).set) ×ˢ kProb2.set) g :=
    (a.pre (.pair LiftsOn.id.fst.fst
      (path_lifts LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
        (fun _ m => box_lat.subset m.1.2) s))
      fun _ m => ⟨trivial,path_mem (box_lat.subset m.1.2) _ _ _⟩).mul LiftsOn.id.fst.snd.sin
  exact h.integrate.integrate

theorem receipt_chord {f : Input → K → Note} {d : Input → K → KS2 → K}
    (a : Receipt points (fun H v => f H v.1 v.2))
    (b : Receipt tones (fun H v => d H v.1 v.2)) :
    Receipt times (fun H t => chord t (f H t) (d H t)) :=
  (((receipt_half a 1).add (receipt_half a (-1))).add b.integrate).div 2

theorem License.receipt_jump {n f} (a : License n f) :
    Receipt tones (fun H v => jump (f H v.1) v.1 v.2) :=
  (a.receipt.pre (.pair LiftsOn.id.fst
      (join_lifts (LiftsOn.id.fst.add (.const Pulse.wall)) LiftsOn.id.snd.ksph_val))
    fun x _ => ⟨trivial,east_mem x.1 _⟩).sub
  (a.receipt.pre (.pair LiftsOn.id.fst
      (join_lifts (LiftsOn.id.fst.sub (.const Pulse.wall)) LiftsOn.id.snd.ksph_val.neg))
    fun x _ => ⟨trivial,west_mem x.1 _⟩)

theorem receipt_tone (r s i j) :
    Receipt tones (fun H v => rimTone H v.1 r s i j v.2) := by
  have a := (((License.ink_pass 0 j).step s.succ).step r.succ).receipt_jump
  have b l := (((License.ink₂_pass 0 j l).step s.succ).step r.succ).receipt_jump
  have c (i) : LiftsOn (fun v => needle v.2 i) tones :=
    (LiftsOn.id.snd.ksph_val.apply i).ofK
  exact ((a.cmul (c i)).add
    ((((b _).cmul (c _)).sub ((b _).cmul (c _))).cmul (.const KC.I))).re

theorem receipt_hum (i j) : Receipt times (fun H t => hum H t i j) :=
  receipt_chord (License.paint_pass i j).receipt.re .null

theorem receipt_trill (r s i j) : Receipt times (fun H t => trill H t r s i j) :=
  receipt_chord (((License.paint_pass i j).step s.succ).step r.succ).receipt.re
    (receipt_tone ..)

theorem Clear.axis_lifts {f : Note} (a : Clear f) : LiftsOn (fun t => f (slide t)) times :=
  a.reg.lifts.comp (join_lifts .id (.const 0)) fun _ _ => subset_kThick (axis _).1

theorem receipt_tint (r s i j) : Receipt times (fun H t => tint t r s i j (hum H t)) := by
  let m := fun H t => (4:K) • hum H t
  have h (a b) : Receipt times (fun H t => m H t a b) :=
    (receipt_hum a b).mul (.const 4)
  have d (a b c) := ((fret_clear a b c).diff r.succ).axis_lifts
  have e : Receipt times (fun H t => bite (slide t) r.succ s.succ i j (m H t)) :=
    let g := (h i j).mul (d 0 s.succ 0)
    (g.add g).add (.sum fun a =>
      ((h a j).mul (d _ _ _)).add ((h i a).mul (d _ _ _)))
  have b : Receipt times (fun H t => flutter (slide t) r s i j (m H t)) :=
    .sum fun a => .sum fun k => (h a k).mul ((((filter_clear ..).sp s).sp r).axis_lifts)
  exact (b.add (e.div 16)).neg

theorem receipt_chime : Receipt times chime :=
  .pair (.matrix receipt_hum)
    (.pi fun r => .pi fun s => .matrix fun i j => (receipt_trill r s i j).add (receipt_tint ..))

def cone (H : Disk K K) := chime (colorize H)

theorem cone_zero (t) : cone 0 t = 0 := by
  have e : colorize 0 = 0 := by ext <;> simp [colorize]
  rw [cone,e, receipt_chime.zero _ trivial]

variable {G : X → Disk K K}

theorem batch_color (h : Batch p s kTube G) :
    Batch (max p 0) s kTube (colorize ∘ G) :=
  ⟨fun _ e => (color_regular (h.reg _ e)).weaken (le_max_left _ _),
   .matrix fun i j => ((h.lifts.entry i j).ofK).mono
      (fun _ e => ⟨e.1,kThick_anti (le_max_left p 0) e.2⟩)⟩

theorem cone_lifts (h : Batch p s kTube G) :
    LiftsOn (fun y => cone (G y.1) y.2) (s ×ˢ times) := by
  unfold cone
  exact receipt_chime.lifts (F := fun x => colorize (G x)) (le_max_right p _) (batch_color h)

def color : M4 K →ₗ[K] M4 KC where
  toFun u := u.map inc
  map_add' _ _ := Matrix.ext fun _ _ => map_add inc _ _
  map_smul' a u := Matrix.ext fun i j => by
    change inc (a * u i j) = a • inc (u i j)
    rw [map_mul,Algebra.smul_def]

theorem parcel_color {μ : MeasureZ X} (h : Batch p μ.set kTube G)
    {H : Disk K K} (e : ∀ x ∈ kTube, H =ᶠ[hood x] fun y => ∫ᶻ i, G i y ∂μ) :
    Parcel μ (max p 0) (fun i => colorize (G i)) (colorize H) where
  pos := le_max_right _ _
  batch := batch_color h
  germ _ m := (e _ m).mono fun _ k => (congrArg color k).trans (map_integralZ ..)

theorem cone_send {μ : MeasureZ X} [μ.Finite] (h : Batch p μ.set kTube G)
    {H : Disk K K} (e : ∀ x ∈ kTube, H =ᶠ[hood x] fun y => ∫ᶻ i, G i y ∂μ) (t) :
    cone H t = ∫ᶻ i, cone (G i) t ∂μ := by
  unfold cone
  exact receipt_chime.send (parcel_color h e) (show t ∈ times from trivial)

theorem wash (w : Waterline) (e : ∀ q u x, w.tide q u x = cone (stressH q u x)) :
    Wash w cone where
  at_zero := cone_zero
  at_solution h := Feed.chime_solution h
  at_packet q u x t := (congrFun (e q u x) t).symm
  lifts h l := (cone_lifts ⟨h,l⟩).mono fun _ m => ⟨m,trivial⟩
  integral h l := by intro _ e; exact cone_send ⟨h,l⟩ e

/-! ## Packet substitution: qualitative laws -/

variable [TubeTheory] [LinChangeTheory] [KPolarAPI] [PlumeTheory]
variable {u : K} {x : Rad} {U : ℝ}

def tide (q u x) := cone (stressH q u x)

theorem batch_packet {q u : X → K} {x : X → Rad} {cap}
    (g : ∀ i ∈ s, ∃ U ≤ cap, PulseGood U p (u i) (x i))
    (a : LiftsOn q s) (b : LiftsOn u s)
    (c : LiftsOn (fun v : X × Sp => x v.1 v.2) {v | v.1 ∈ s}) :
    Batch (pulseCost cap p) s kTube (fun i => stressH (q i) (u i) (x i)) where
  reg i m := by
    obtain ⟨_,h,k⟩ := g i m
    exact (PlumeTheory.plume k _).source_regular.weaken (add_le_add_left h _)
  lifts := PlumeTheory.source_lifts g a b c

theorem tide_lifts {q u t : X → K} {x : X → Rad} {cap}
    (g : ∀ i ∈ s, ∃ U ≤ cap, PulseGood U p (u i) (x i))
    (a : LiftsOn q s) (b : LiftsOn u s)
    (c : LiftsOn (fun v : X × Sp => x v.1 v.2) {v | v.1 ∈ s})
    (d : LiftsOn t s) : LiftsOn (fun i => tide (q i) (u i) (x i) (t i)) s := by
  unfold tide
  have e := (cone_lifts (batch_packet g a b c)).comp (.pair .id d) fun _ m => ⟨m,trivial⟩
  dsimp only at e
  exact e

theorem pp_lifts {u : X → K} {x : X → Rad} {cap}
    (g : ∀ i ∈ s, ∃ U ≤ cap, PulseGood U p (u i) (x i))
    (b : LiftsOn u s)
    (c : LiftsOn (fun v : X × Sp => x v.1 v.2) {v | v.1 ∈ s}) :
    LiftsOn (fun i => pp (u i) (x i)) s := by
  unfold pp
  exact Pointer.joint_pole (F := fun i => stressH 0 (u i) (x i))
    ((batch_packet g (.const 0) b c).lifts.mono fun _ m => ⟨m.1,subset_kThick m.2⟩)

theorem pp_arc {u : K → K} {x : K → Rad}
    (g : ∀ i ∈ delta, PulseGood U p (u i) (x i))
    (a : Arc u) (b : ∀ i ∈ delta, High (10^20*p) (u i / u 0 - 1))
    (c : ∀ v, Arc (fun i => x i v)) :
    Arc (fun i => pp (u i) (x i)) := by
  unfold pp
  exact Pointer.arc (F := fun i => stressH 0 (u i) (x i))
    (fun i m => (PlumeTheory.plume (g i m) 0).source_regular.liftsOn)
    (PlumeTheory.source_arc g a b c)

theorem roll_cross (q : KS3) (u v) :
    q.rotate *ᵥ cross3 u v = cross3 (q.rotate *ᵥ u) (q.rotate *ᵥ v) :=
  ((Reads.rep q).rotate_mulVec ((Reads.rep u).cross3 (Reads.rep v))).eq
    (((Reads.rep q).rotate_mulVec (Reads.rep u)).cross3 ((Reads.rep q).rotate_mulVec (Reads.rep v)))
    (.of_forall (S3.rotate_cross3 ..))

theorem pole_row (R : Collar.M3 K) (A : M4 K) :
    tail ((Collar.border R * A * (Collar.border R)ᵀ) 0) =
      R *ᵥ tail (A 0) := by
  funext i
  simp [tail,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n:=3),
    Collar.border,Collar.block,put, mul_comm]

theorem roll_point (q : KS3) (r n t) :
    Pointer.point (r,KS2.rotate q n,t) =
      Collar.border q.rotate *ᵥ Pointer.point (r,n,t) := by
  ext i
  rw [Pointer.point,Pointer.point]
  cases i using Fin.cases <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n:=3),Collar.border,Collar.block,put]
  rw [show (KS2.rotate q n).val = q.rotate *ᵥ n.val by rfl,
    Matrix.mulVec,dotProduct, Finset.mul_sum]
  simp_rw [mul_left_comm]

theorem roll_avg (q : KS3) {f : KS2 → KV 3} (l : Lifts f) :
    (∫ᶻ n, f (KS2.rotate q n) ∂kProb2) = integralZ kProb2 f := by
  rw [kProb_integral _, kProb_integral l, kArea2_rotate _ l]
  have e : Lifts (fun n : KS2 => (q,n)) := .pair (.const q) .id
  have k := (tightZ_ks2_rotate.regularZ le_rfl).liftsOn.comp e (fun _ _ => trivial)
  simp only [Function.uncurry] at k
  exact l.comp k fun _ _ => trivial

theorem no_angle (r t n) : z (Pointer.point (r,n,t)) = 2 / (1+r*r) - 1 := by
  simp [Pointer.point,z,Collar.factor, dotProduct_smul, smul_dotProduct, show n.val ⬝ᵥ n.val = 1 from n.property]

theorem roll_back (q : KS3) (n) : KS2.rotate q (KS2.rotate q⁻¹ n) = n := by
  apply Subtype.ext
  change q.rotate *ᵥ (q⁻¹.rotate *ᵥ n.val) = _
  rw [Matrix.mulVec_mulVec,KS3.rotate_inv,KS3.rotate_mul_transpose,Matrix.one_mulVec]

open Mist.Pointer (turn loop bill)
def listen (F : Disk K K) (r : K) (n : KS2) := ∫ᶻ t, turn F (r,n,t) ∂loop

theorem listen_lift {F : Disk K K} (h : LiftsOn F kTube) {r : K}
    (m : r ∈ (boxZ 0 1).set) : Lifts (listen F r) := by
  have a : Lifts (fun v : KS2 × K => (r,v.1,v.2)) :=
    .pair (.const _) (.pair LiftsOn.id.fst LiftsOn.id.snd)
  have b := Pointer.point_lifts.comp a (fun _ _ => trivial)
  have c := Pointer.lifts a (fun _ _ => m)
    (h.comp b fun _ _ => Pointer.tube m)
  exact LiftsOn.integralZ_finite (f := fun n t => turn F (r,n,t)) (c.mono (Set.subset_univ _))

theorem pole_roll (F G : Disk K K) (q : KS3) (h : LiftsOn F kTube)
    (g : ∀ y ∈ kTube, G (Collar.border q.rotate *ᵥ y) =
      Collar.border q.rotate * F y * (Collar.border q.rotate)ᵀ) :
    poleH G = q.rotate *ᵥ poleH F := by
  let L := Matrix.mulVecLin q.rotate
  change (∫ᶻ r in (0:K)..1, integralZ kProb2 (listen G r)) =
    L (∫ᶻ r in (0:K)..1, integralZ kProb2 (listen F r))
  rw [map_integralZ]
  refine integralZ_congr fun r m => ?_
  rw [← roll_avg q⁻¹ (listen_lift h m),map_integralZ]
  refine integralZ_congr fun n _ => ?_
  conv => lhs; rw [← roll_back q n]
  unfold listen
  rw [map_integralZ]
  refine integralZ_congr fun t _ => ?_
  generalize KS2.rotate q⁻¹ n = v
  simp only [Pointer.turn,bill,LinearMap.coe_mk,AddHom.coe_mk,no_angle]
  rw [roll_point,g _ (Pointer.tube m),pole_row,L.map_smul]
  congr 1
  exact (roll_cross q ..).symm

theorem pp_roll (g : PulseGood U p u x) (r θ) :
    pp u (KC.phase θ • rspin r x) = r.rotate *ᵥ pp u x :=
  pole_roll _ _ r (PlumeTheory.plume g 0).source_regular.liftsOn ((PlumeTheory.plume g 0).rotate r θ)

end

/-! ## Scalar sensors

Both component types share estimates after rescaling.
-/

inductive Sensor
  | eye (i j : X3)
  | hooded (r s i j : X3)

namespace Sensor

def view (d : Sensor) : Spectrum →ₗ[K] K where
  toFun v := match d with
    | eye i j => v.1 i j
    | hooded r s i j => v.2 r s i j
  map_add' _ _ := by cases d <;> rfl
  map_smul' _ _ := by cases d <;> rfl

def order : Sensor → ℕ
  | eye .. => 2
  | hooded .. => 4

def grab : Sensor → Command
  | eye i j => fun H t => paint H t i j
  | hooded r s i j => fun H t => S r (S s (paint H t i j))

def rim : Sensor → Input → K → KS2 → K
  | eye .. => fun _ _ => 0
  | hooded r s i j => fun H t => rimTone H t r s i j

variable (d : Sensor)

def body (H : Input) (t) (x) := (d.grab H t x).re
def catchTone (H : Input) (t) := chord t (d.body H t) (d.rim H t)
def zoom (u : K) := u ^ (d.order + 1)
def focus (u : K) (H : Input) (t) (x) := d.zoom u * d.body H t x

theorem budget : d.order ≤ 4 := by cases d <;> simp [order]

theorem permit : License d.order d.grab := by
  cases d with
  | eye i j => exact License.paint_pass i j
  | hooded r s i j => exact ((License.paint_pass i j).step s.succ).step r.succ

variable {p : ℝ} {H : Input}

theorem body_regular (h : RegularZ p H kTube) (hp : 0 ≤ p) (t) :
    RegularZ p (d.body H t) kTube := (d.permit.regular h hp t).re

theorem focus_regular (h : RegularZ p H kTube) (hp : 0 ≤ p) (u t) :
    RegularZ p (d.focus u H t) kTube := (RegularZ.const _).mul (d.body_regular h hp t)

theorem rim_receipt : Receipt tones (fun H y => d.rim H y.1 y.2) := by
  cases d
  · exact .null
  · exact receipt_tone ..

theorem rim_lifts (h : RegularZ p H kTube) (hp : 0 ≤ p) (t) :
    LiftsOn (d.rim H t) kProb2.set := by
  have b : Batch p times kTube (fun _ => H) :=
    ⟨fun _ _ => h,h.lifts.comp LiftsOn.id.snd fun _ m => m.2⟩
  have e := d.rim_receipt.lifts hp b
  exact e.comp (.pair (.const t) (.pair (.const t) .id))
    fun _ m => ⟨trivial,trivial,m⟩

theorem price_spectrum (v : Spectrum) : Price p v ↔ ∀ e : Sensor, Price p (e.view v) := by
  constructor
  · intro h d
    cases d
    · exact h.fst.entry _ _
    · exact ((h.snd.apply _).apply _).entry _ _
  · intro h
    exact ⟨fun i j => h (eye i j),fun r s i j => h (hooded r s i j)⟩

theorem view_shrink (u v) :
    d.view (shrinkSpectrum u v) = d.zoom u * d.view v := by cases d <;> rfl

theorem tint_price (t) {M : M3 K} (h : Price p M) (r s i j) :
    Price p (tint t r s i j M) := by
  have m : Price p ((4:K) • M) := by zprice [h]
  let x := slide t
  have b : x ∈ deck := subset_kThick (axis t).1
  have g a k := (((filter_clear i j a k).sp s).sp r).price _ b
  have e a k := (fret_clear a s.succ k).diff r.succ |>.price _ b
  have em a k l : Price p (D r.succ (fret a s.succ k) x * ((4:K) • M) l j) := by
    zprice [m.entry l j,e a k]
  have v : Price p (bite x r.succ s.succ i j ((4:K) • M)) :=
    ((em ..).add (em ..)).add (Price.sum fun a _ =>
      (em ..).add (by zprice [m.entry i a, e a.succ j.succ]))
  have w : Price p (flutter x r s i j ((4:K) • M)) :=
    Price.sum fun a _ => Price.sum fun k _ => by zprice [m.entry a k,g a k]
  dsimp [x] at v w
  unfold tint; dsimp only; zprice [v,w]

theorem chime_price (t) (h : ∀ e : Sensor, Price p (e.catchTone H t)) :
    Price p (chime H t) :=
  have a : Price p (hum H t) := fun i j => h (eye i j)
  ⟨a, fun r s i j => (h (hooded r s i j)).add (tint_price t a ..)⟩

theorem shrunk_error (t) (L : Spectrum) {U q : ℝ} {u} (size : ExactPrice U u)
    (gain : p ≤ 2*U + q)
    (b : ∀ e : Sensor, Price q (e.zoom u * e.catchTone H t))
    (a : ∀ e : Sensor, Price p (e.zoom u * e.catchTone H t - e.view L)) :
    Price p (shrinkSpectrum u (chime H t) - L) := by
  have m : Price (q-3*U) (hum H t) := by
    intro i j
    have h : Price q (u^3 * hum H t i j) := b (eye i j)
    zprice [h,size]
  rw [price_spectrum]; rintro (e|⟨r,s,i,j⟩)
  · exact a (eye ..)
  · change Price p (u^5 * (trill H t r s i j + tint t r s i j (hum H t)) - L.2 r s i j)
    rw [mul_add, add_sub_right_comm]
    exact (a (hooded r s i j)).add (by zprice [tint_price t m r s i j,size,gain])

theorem zoom_half (u t s) :
    d.zoom u * halfChord (d.body H t) t s = halfChord (d.focus u H t) t s := by
  unfold halfChord mean focus
  rw [← integralZ_const_mul]
  refine integralZ_congr fun r _ => ?_
  rw [← integralZ_const_mul]
  exact integralZ_congr fun _ _ => mul_left_comm ..

theorem zoom_catch (u t) :
    d.zoom u * d.catchTone H t =
     (halfChord (d.focus u H t) t 1 + halfChord (d.focus u H t) t (-1)
       + mean (fun n => d.zoom u * d.rim H t n))/2 := by
  rw [catchTone,chord,← mul_div_assoc,mul_add,mul_add,d.zoom_half,d.zoom_half,mean,
    ← integralZ_const_mul]

end Sensor

/-! ## Integration helpers -/

abbrev stretch := @Set.Icc K _

theorem band {a b} (h : a ≤ b) : (boxZ a b).set = stretch a b := by
  rw [boxZ_set_k,Set.uIcc_of_le h]

variable {A V : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A V] [AddCommGroup V] [Module ℝ V] [RepsCart A V]
variable {f : K → A} {a b c : K} {p q : ℝ}

theorem fence (l : LiftsOn f (stretch a c)) (u : a ≤ b) (v : b ≤ c) :
    (∫ᶻ x in a..c, f x) = (∫ᶻ x in a..b, f x) + ∫ᶻ x in b..c, f x := by
  refine (boxZ_add_k ?_).symm
  rw [Set.uIcc_of_le u, Set.uIcc_of_le v]
  exact l.mono (Set.union_subset (Set.Icc_subset_Icc le_rfl v) (Set.Icc_subset_Icc u le_rfl))

theorem band_price (u : a ≤ b) (l : LiftsOn f (stretch a b)) (v : Price p (b-a))
    (w : ∀ x ∈ stretch a b, Price q (f x)) :
    Price (p+q) (∫ᶻ x in a..b, f x) := by
  apply price_integralZ_finite
  · rwa [boxZ_mass_k]
  · rwa [band u]
  · rwa [band u]

theorem floor_up (u : 0 ≤ a) (v : a ≤ b) (p : Low q a) : Low q b :=
  p.of_abs_le (by rw [abs_of_nonneg u, abs_of_nonneg (u.trans v)]; exact v)

/-- A radial integral with at most a log divergence relative to the
cutoff scale costs no powers. Use that the cutoff is nonzero. -/
theorem log_band (u : 0 ≤ b) (l : LiftsOn f (stretch 0 b))
    (h : 0 < a) (w : ∀ x ∈ stretch 0 b, Price p ((x+a) • f x)) :
    Price p (∫ᶻ x in 0..b, f x) := by
  refine Price.close fun q lt => ?_
  obtain ⟨P,v⟩ := exists_low h.ne'
  obtain ⟨D,d⟩ := exists_price b
  let eqn n := P - (n:ℕ) * (p-q)
  suffices ∀ n, ∀ c ∈ stretch 0 b, Price (eqn n) c → Price q (∫ᶻ x in 0..c, f x) by
    obtain ⟨n,m⟩ := exists_nat_gt ((P-D)/(p-q))
    rw [div_lt_iff₀ (by linarith : 0 < p-q)] at m
    exact this n b ⟨u,le_rfl⟩ (d.mono (by unfold eqn; linarith))
  intro n
  have e (x) (m : x ∈ stretch 0 b) (r) (hx : Low r (x+a)) :
      Price (-r+p) (f x) := by
    simpa only [inv_smul_smul₀ hx.ne_zero] using hx.inv.smul (w x m)
  induction n with
  | zero =>
    rintro c ⟨z,s⟩ g
    have t : Price P (c-0) := by simpa [eqn] using g
    have k := Set.Icc_subset_Icc (le_refl (0:K)) s
    exact (band_price z (l.mono k) t
      (fun x m => e x (k m) P (floor_up h.le (by grw [← m.1]; simp) v))).mono (by linarith)
  | succ n ih =>
    rintro c ⟨z,s⟩ g
    have k := Set.Icc_subset_Icc (le_refl (0:K)) s
    let m := mon (eqn n)
    have p₀ : Price (eqn n) m := by unfold m; zprice []
    have v₀ : Low (eqn n) m := by unfold m; zprice []
    have z₀ := (mon_pos (eqn n)).le
    rcases le_total c m with r|r
    · exact ih c ⟨z,s⟩ (p₀.of_le z r)
    rw [fence (l.mono k) z₀ r]
    refine (ih _ ⟨z₀,r.trans s⟩ p₀).add ?_
    have t := g.sub (p₀.mono (show eqn (n+1) ≤ eqn n by
      unfold eqn; push_cast; linarith))
    have y := Set.Icc_subset_Icc z₀ s
    exact (band_price r (l.mono y) t (fun x h₁ => e _ (y h₁) _ (floor_up z₀
      (h₁.1.trans (le_add_of_nonneg_right h.le)) v₀))).mono (by unfold eqn; push_cast; linarith)

theorem shave_low (l : LiftsOn f (stretch a c)) (u : a ≤ b) (v : b ≤ c)
    (h : a < b → ∀ x ∈ stretch a b, f x = 0) :
    (∫ᶻ x in a..c, f x) = ∫ᶻ x in b..c, f x := by
  rcases u.eq_or_lt with rfl|m
  · rfl
  rw [fence l u v, add_eq_right]
  exact (integralZ_congr (g:=fun _ => 0) fun _ e => h m _ ((band u).subset e)).trans (integralZ_zero _)

theorem shave_high (l : LiftsOn f (stretch a c)) (u : a ≤ b) (v : b ≤ c)
    (h : b < c → ∀ x ∈ stretch b c, f x = 0) :
    (∫ᶻ x in a..c, f x) = ∫ᶻ x in a..b, f x := by
  rcases v.eq_or_lt with rfl|m
  · rfl
  rw [fence l u v, add_eq_left]
  exact (integralZ_congr (g:=fun _ => 0) fun _ e => h m _ ((band v).subset e)).trans (integralZ_zero _)

theorem span_price (u : a ≤ b) (l : LiftsOn f (stretch a b))
    (h : ∀ x ∈ stretch a b, Price q (f x))
    (d : ∀ x ∈ stretch a b, ∀ y ∈ stretch a b, f x ≠ 0 → f y ≠ 0 → Price p (x-y)) :
    Price (p+q) (∫ᶻ x in a..b, f x) := by
  by_cases h₀ : ∀ x ∈ stretch a b, f x = 0
  · rw [integralZ_congr (g:=fun _ => 0) (fun _ e => h₀ _ ((band u).subset e)),integralZ_zero]
    zprice []
  push Not at h₀
  obtain ⟨x,m,t⟩ := h₀
  refine Price.close fun r k => ?_
  let w := mon (r-q)
  have e (y) (n : y ∈ stretch a b) (s : f y ≠ 0) : x-w < y ∧ y < x+w := by
    have b : |x-y| < w := price_mon_all_iff.mp (d x m y n t s) _ (by linarith)
    rw [abs_lt] at b; constructor <;> linarith
  let c := max a (x-w)
  let z := min b (x+w)
  have w₀ : 0 ≤ w := (mon_pos _).le
  have k₁ : a ≤ c := le_max_left ..
  have k₂ : z ≤ b := min_le_left ..
  have k₃ : c ≤ z := (max_le m.1 (sub_le_self _ w₀)).trans
    (le_min m.2 (le_add_of_nonneg_right w₀))
  rw [shave_low l k₁ (k₃.trans k₂),
      shave_high (l.mono (Set.Icc_subset_Icc k₁ le_rfl)) k₃ k₂]
  · have k₄ := Set.Icc_subset_Icc k₁ k₂
    have v : Price (r-q) (w+w) := by unfold w; zprice []
    have h₁ : x-w ≤ c := le_max_right ..
    have h₂ : z ≤ x+w := min_le_right ..
    exact (band_price k₃ (l.mono k₄) (v.of_le (sub_nonneg.mpr k₃) (by linarith))
      (fun _ m => h _ (k₄ m))).mono (by linarith)
  · intro g y n; by_contra s
    have a := (e y ⟨k₁.trans (k₃.trans n.1),n.2⟩ s).2
    exact (lt_irrefl z) (lt_min g (n.1.trans_lt a))
  · intro g y n; by_contra s
    have a := (e y ⟨n.1,n.2.trans (k₃.trans k₂)⟩ s).1
    exact (lt_irrefl c) (max_lt g (a.trans_le n.2))

theorem dilate {x y} (h : x = c*a) (k : y = c*b) (u : x ≤ y)
    (l : LiftsOn f (stretch x y)) :
    (∫ᶻ t in x..y, f t) = ∫ᶻ t in a..b, c • f (c*t) := by
  subst x y
  rw [integralZ_smul]
  simpa [show Cart.Index K = Unit by rfl] using (boxZ_scale (a:=a) (b:=b) (c:=c) (f:=f) (by simpa [band u])).symm

theorem mean_price {g : KS2 → A} (l : Lifts g) (h : ∀ n, Price p (g n)) :
    Price p (integralZ kProb2 g) := by
  simpa using price_integralZ_finite (show Price 0 kProb2.mass by rw [kProb_mass]; zprice [])
    l (fun x _ => h x)

variable {g : K → KS2 → A}

theorem lift_mean (l : LiftsOn (Function.uncurry g) (stretch a b ×ˢ Set.univ)) :
    LiftsOn (fun r => integralZ kProb2 (g r)) (stretch a b) :=
  LiftsOn.integralZ_finite l

theorem log_mean (u : 0 ≤ b) (l : LiftsOn (Function.uncurry g) (stretch 0 b ×ˢ Set.univ))
    (h : 0 < a)
    (w : ∀ x ∈ stretch 0 b, ∀ n, Price p ((x+a) • g x n)) :
    Price p (∫ᶻ x in 0..b, integralZ kProb2 (g x)) := by
  refine log_band u (lift_mean l) h fun x m => ?_
  rw [← integralZ_smul]
  exact mean_price ((LiftsOn.const _).smul (l.comp (.pair (.const x) .id)
    fun _ _ => ⟨m,trivial⟩)) (w _ m)

theorem band_mean (u : a ≤ b) (l : LiftsOn (Function.uncurry g) (stretch a b ×ˢ Set.univ))
    (v : Price p (b-a))
    (w : ∀ x ∈ stretch a b, ∀ n, Price q (g x n)) :
    Price (p+q) (∫ᶻ x in a..b, integralZ kProb2 (g x)) :=
  band_price u (lift_mean l) v fun x m =>
    mean_price (l.comp (.pair (.const x) .id) fun _ _ => ⟨m,trivial⟩) (w x m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
