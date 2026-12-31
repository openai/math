module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.FreqGate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanCombine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonPatchZAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# A wall patch

In the pulse gauge we modify a temporal primitive near the wall, to meet
normalization requirements of the reflecting problem. We do so within
a collar of size given by the pulse scale itself.

Here are algebraic and analytic-width properties of the patch which will
be important when estimating the pulse. Nearer the wall it implements a
radial Poincaré homotopy.

This is used in the tidal probe argument of ADS isynth. `reg_gauge`
is for regularity (also of parameter families), `Rock.anchor` for
the structure equations, and `gauge_covariant` for the behavior
under rotations and translations of time. We work through
`deck`, the full price-zero thickening of the disk tube. All pulses
here can have complex amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

abbrev deck : Set (KV 4) := kThick 0 kTube
abbrev slide (t : K) : KV 4 := put t 0

variable {r : ℝ}
variable {X R : Type} [Reps X R] {S : Set X}

section
variable {U : ℝ} {u : K} {x y : KV 4}

theorem slide_tube (hy : y ∈ kTube) (t : K) : y + slide t ∈ kTube := by
  change ksp (y + ktx t 0) ∈ kDisk
  rw [ksp_add, ksp_ktx, add_zero]
  exact hy

theorem slide_deck (hy : y ∈ deck) (t : K) : y + slide t ∈ deck := by
  obtain ⟨x, hx, h⟩ := hy
  refine ⟨_, slide_tube hx t, ?_⟩
  change High 0 (y + _ - (x + _))
  rwa [add_sub_add_right_eq_sub]

theorem deck_thick (hr : 0 ≤ r) : kThick r deck = deck :=
  Set.Subset.antisymm ((kThick_anti hr).trans (le_of_eq kThick_idem)) subset_kThick

theorem deck_close (hx : x ∈ deck) (h : High 0 (y - x)) : y ∈ deck := by
  rw [← deck_thick (le_refl 0)]
  exact ⟨x, hx, h⟩

theorem deck_price (hy : y ∈ deck) : Price 0 (tail y) := by
  obtain ⟨x, hx, h⟩ := hy
  change High 0 (y - x) at h
  rw [← sub_add_cancel y x]
  exact h.price.ksp.add (price_kTube hx)

/-! ## The patch displacement

`patchDelta` moves a point radially by at most pulse scale, say of price U.
It is analytic on discs at this scale, also as a function of the scale,
and preserves the size of smaller discs (use maximum modulus).
-/

def wallDist (y : KV 4) : K := tail y ⬝ᵥ tail y - 1

private def truncate (u f : K) : K :=
  f * K.smoothTransition (2 - (f / u)^2)

private def latch (d : K) : K := 1 - (K.sqrt (1+d))⁻¹

private theorem patch_eq (u : K) (y : KV 4) :
    patchDelta u y = ktx 0 (latch (truncate u (wallDist y)) • tail y) := rfl

private theorem latch_zero : latch 0 = 0 := by simp [latch]

private theorem truncate_zero (hu : ExactPrice U u) {f : K} (h : ¬ Price U f) :
    truncate u f = 0 := by
  have : 2 - (f / u)^2 ≤ 0 := by zprice +sign [h, hu]
  rw [truncate, K.smoothTransition.zero_of_nonpos this, mul_zero]

private theorem price_truncate (hu : ExactPrice U u) (f : K) : Price U (truncate u f) := by
  by_cases h : Price U f
  · simpa only [truncate, add_zero] using h.mul (Price.smoothTransition (2 - (f / u)^2))
  · rw [truncate_zero hu h]; exact .zero

theorem patch_zero (hu : ExactPrice U u) (h : ¬ Price U (wallDist y)) :
    patchDelta u y = 0 := by
  rw [patch_eq, truncate_zero hu h, latch_zero, zero_smul, ktx_zero_zero]

private theorem price_latch (hU : 0 < U) {d : K} (hd : Price U d) :
    Price U (latch d) := by
  let b := K.sqrt (1 + d)
  have pos : 0 < 1 + d := by zprice +sign [hU, hd]
  have nonzero : b ≠ 0 := by unfold b; zprice +sign [hU, hd]
  have e : (1 - b⁻¹) * (b*(b+1)) = d := by
    rw [← mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ nonzero, mul_comm, ← sq_sub_sq]
    rw [K.sq_sqrt pos.le, one_pow, add_sub_cancel_left]
  unfold b at e
  unfold latch
  zprice +sign [e, hd, hU]

theorem price_patch (hU : 0 < U) (hu : ExactPrice U u) (hy : y ∈ deck) :
    Price U (patchDelta u y) := by
  rw [patch_eq, price_ktx]
  refine ⟨.zero, ?_⟩
  simpa only [add_zero] using (price_latch hU (price_truncate hu _)).smul (deck_price hy)

theorem high_wallDist (hx : x ∈ deck) (hy : y ∈ deck) (h : High r (y - x)) :
    High r (wallDist y - wallDist x) := by
  rw [wallDist, wallDist, sub_sub_sub_cancel_right, ← sub_add_sub_cancel _ (tail x ⬝ᵥ tail y),
    ← sub_dotProduct, ← dotProduct_sub]
  have : High r (tail y - tail x) := h.ksp
  zprice [this, deck_price hx, deck_price hy]

private theorem arc_truncate {u f : K → K} (hu : Arc u)
    (eu : ∀ t ∈ delta, ExactPrice U (u t))
    (hf : Arc f) (df : ∀ t ∈ delta, High U (f t - f 0)) :
    Arc fun t => truncate (u t) (f t) := by
  by_cases h : Price U (f 0)
  · refine hf.mul (((Arc.const 2).sub ((hf.div hu (fun t ht => (eu t ht).price)
      (eu 0 zero_mem_delta).low).pow 2)).smoothTransition ?_)
    have b (t) (ht : t ∈ delta) : Price 0 (2 - (f t / u t)^2) := by
      zprice [eu t ht, df t ht, h]
    exact fun t ht => (b t ht).sub (b _ zero_mem_delta)
  · exact (Arc.const 0).congr fun t ht =>
      (truncate_zero (eu t ht) (by zprice [df t ht, h])).symm

private theorem b_prices {d : K} (hd : High 0 d) :
    ExactPrice 0 (1 + d) ∧ ExactPrice 0 (K.sqrt (1+d)) := by
  zprice +sign [hd]

private theorem arc_latch {d : K → K} (hd : Arc d) (bd : ∀ t ∈ delta, High 0 (d t)) :
    Arc fun t => latch (d t) := by
  have b (t) (ht : t ∈ delta) := b_prices (bd t ht)
  have ⟨b₀,c₀⟩ := b 0 zero_mem_delta
  exact (Arc.const 1).sub ((((Arc.const 1).add hd).sqrt b₀.low
    (fun t ht => (b t ht).1.price.sub b₀.price)).inv (fun t ht => (b t ht).2.price) c₀.low)

private theorem arc_patch {u : K → K} {y : K → KV 4}
    (hU : 0 < U) (hu : Arc u) (eu : ∀ t ∈ delta, ExactPrice U (u t))
    (hy : Arc y) (my : ∀ t ∈ delta, y t ∈ deck)
    (dy : ∀ t ∈ delta, High U (y t - y 0)) :
    Arc fun t => patchDelta (u t) (y t) := by
  have a : Arc fun t => wallDist (y t) :=
    .sub (.sum fun i _ => (hy.apply _).mul (hy.apply _)) (.const 1)
  exact .ktx (.const 0) ((arc_latch
    (arc_truncate hu eu a
      (fun t ht => high_wallDist (my 0 zero_mem_delta) (my t ht) (dy t ht)))
    (fun t ht => (price_truncate (eu t ht) _).high hU)).smul hy.ksp)

private theorem patch_disc (hU : 0 < U) (hu : ExactPrice U u) (hy : y ∈ deck) :
    Hol (fun p : K × KV 4 => patchDelta p.1 p.2) (disc U (u,y)) ∧
    ∀ p ∈ disc U (u,y), Price U (patchDelta p.1 p.2) := by
  have fst (p) (hp : p ∈ disc U (u,y)) : ExactPrice U p.1 := by
    have h : High U (p.1 - u) := High.fst hp
    zprice [hu, h]
  have snd (p) (hp : p ∈ disc U (u,y)) : p.2 ∈ deck :=
    deck_close hy ((High.snd hp).mono hU.le)
  refine ⟨?_, fun p hp => price_patch hU (fst p hp) (snd p hp)⟩
  intro p h hp
  exact arc_patch hU h.fst (fun _ ht => fst _ (hp ht)) h.snd (fun _ ht => snd _ (hp ht))
    (fun _ ht => (mem_kBall_prod.mp (kBall_trans (hp ht) (kBall_symm (hp zero_mem_delta)))).2)

theorem high_patch {v : K} (hU : 0 < U) (hu : ExactPrice U u) (hy : y ∈ deck)
    (hr : U ≤ r) (hv : High r (v-u)) (hx : High r (x-y)) :
    High r (patchDelta v x - patchDelta u y) := by
  obtain ⟨h,p⟩ := patch_disc hU hu hy
  have d : High r ((v,x)-(u,y)) := .pair hv hx
  have a := h.high_sub_disc p (d.mono hr) mem_kBall d
  rw [add_sub_cancel_left] at a
  exact a

end

theorem lifts_ktx {n : ℕ} {t : X → K} {v : X → KV n}
    (ht : LiftsOn t S) (hv : LiftsOn v S) : LiftsOn (fun x => ktx (t x) (v x)) S := by
  refine .pi (fun i => ?_)
  cases i using Fin.cases
  · exact ht
  · simp only [ktx_succ]
    exact hv.apply _

private theorem lifts_patch {u : X → K} {y : X → KV 4}
    (eu : ∀ x ∈ S, ∃ U > 0, ExactPrice U (u x))
    (hu : LiftsOn u S) (hy : LiftsOn y S) :
    LiftsOn (fun x => patchDelta (u x) (y x)) S := by
  have tail' : LiftsOn (fun x => tail (y x)) S := .pi fun _ => hy.apply _
  have hf : LiftsOn (fun x => wallDist (y x)) S := by
    unfold wallDist dotProduct
    apply LiftsOn.sub _ (.const _)
    exact .sum fun i _ => (tail'.apply i).mul (tail'.apply i)
  have hn (x) (hx : x ∈ S) : u x ≠ 0 := by
    obtain ⟨_,_,h⟩ := eu x hx
    exact h.low.ne_zero
  have ht : LiftsOn (fun x => truncate (u x) (wallDist (y x))) S :=
    hf.mul (((LiftsOn.const 2).sub ((hf.div hu hn).pow 2)).smoothTransition)
  refine lifts_ktx (.const _) (((LiftsOn.const 1).sub
    ((((LiftsOn.const 1).add ht).sqrt).inv ?_)).smul tail')
  intro x hx
  obtain ⟨_,hU,h⟩ := eu x hx
  exact (b_prices ((price_truncate h _).high hU)).2.low.ne_zero

variable [Arcs X] [KClose X]

/-- Family of small pulse scales, stable on balls. -/
structure Steady (r : ℝ) (u : X → K) (S : Set X) : Prop where
  nonneg : 0 ≤ r
  scale (x) : x ∈ S → ∃ U > 0, U ≤ r ∧ ExactPrice U (u x)
  reg : RegularZ r u S
  close (x) : x ∈ S → ∀ x' ∈ kBall r x, High r (u x' - u x)

namespace Steady

variable {u : X → K} (h : Steady r u S)
include h

private theorem scale' {x} (hx : x ∈ kThick r S) : ∃ U > 0, ExactPrice U (u x) := by
  obtain ⟨v,hv,hx⟩ := hx
  obtain ⟨U,hU,hr,hf⟩ := h.scale v hv
  exact ⟨U,hU,by zprice [hf, hr, h.close v hv x hx]⟩

theorem reg_patch :
    RegularZ r (fun p : X × KV 4 => patchDelta (u p.1) p.2) (S ×ˢ deck) := by
  have hu : RegularZ r (fun p : X × KV 4 => u p.1) (S ×ˢ deck) :=
    h.reg.pre_fst (fun _ hp => hp.1)
  constructor
  · refine lifts_patch ?_ hu.lifts LiftsOn.id.snd
    rintro _ ⟨p,hp,hb⟩
    exact h.scale' ⟨_, hp.1, (mem_kBall_prod.mp hb).1⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨_,hU,hr,hx'⟩ := h.scale x hx
  intro p g m
  have c {t} (ht : t ∈ delta) := mem_kBall_prod.mp (m ht)
  refine arc_patch hU (hu.hol (x,y) ⟨hx,hy⟩ g m) ?_ g.snd ?_ ?_
  · intro t ht
    have a := h.close x hx _ (c ht).1
    zprice [a, hx', hr]
  · intro t ht
    exact deck_close hy (kBall_anti h.nonneg (c ht).2)
  · intro t ht
    exact kBall_anti hr (kBall_trans (c ht).2 (kBall_symm (c zero_mem_delta).2))

theorem price_slidePatch {x y s} (hx : x ∈ S) (hy : y ∈ deck) (hs : Price 0 (s : K)) :
    y - s • patchDelta (u x) y ∈ deck := by
  obtain ⟨_,hU,_,e⟩ := h.scale x hx
  apply deck_close hy
  rw [sub_sub_cancel_left]
  zprice [price_patch hU e hy, hs, hU]

theorem high_slidePatch {x y s x' y' s'} (hx : x ∈ S) (hy : y ∈ deck) (hs : Price 0 (s : K))
    (dx : x' ∈ kBall r x) (dy : High r (y'-y)) (ds : High r (s'-s)) :
    High r ((y' - s' • patchDelta (u x') y') - (y - s • patchDelta (u x) y)) := by
  obtain ⟨_,hU,hr,e⟩ := h.scale x hx
  rw [sub_sub_sub_comm, ← sub_add_sub_cancel (s' • _) (s' • patchDelta (u x) y),
    ← smul_sub, ← sub_smul]
  refine dy.sub ((show High r (s' • _) from ?_).add ?_)
  · zprice [high_patch hU e hy hr (h.close x hx x' dx) dy, hs, ds, h.nonneg]
  · zprice [ds, hU, price_patch hU e hy]

end Steady

section Composition

variable {A B C P Q T : Type} [Arcs A] [Arcs B] [Arcs C] [KClose A] [KClose B]
  [Reps A P] [Reps B Q] [Reps C T]

theorem reg_comp {f : A → B → C} {s : Set (A × B)} {q}
    (h : RegularZ q (fun p => f p.1 p.2) s)
    {a : X → A} {b : X → B} (ha : RegularZ r a S) (hb : RegularZ r b S)
    (m : ∀ x ∈ S, (a x,b x) ∈ s)
    (w : ∀ x ∈ S, ∀ y ∈ kBall r x, a y ∈ kBall q (a x) ∧ b y ∈ kBall q (b x)) :
    RegularZ r (fun x => f (a x) (b x)) S :=
  h.comp (ha.pair hb) (fun x => m x) fun _ hx _ hy => mem_kBall_prod.mpr (w _ hx _ hy)

variable [AddCommGroup C] [Module K C] [Prices C] [Cart C]
  [AddCommGroup T] [Module ℝ T] [RepsCart C T]

theorem reg_int {μ : MeasureZ A} [μ.Finite] {f : X → A → C}
    (h : RegularZ r (fun p => f p.1 p.2) (S ×ˢ μ.set)) :
    RegularZ r (fun x => ∫ᶻ a, f x a ∂μ) S :=
  h.integralZ_finite

end Composition

theorem reg_eval {f : X → Form1 KC} {v : X → KV 4}
    (hf : RegularZ r f S) (hv : RegularZ r v S) :
    RegularZ r (fun x => eval1 (f x) (v x)) S :=
  .sum fun i _ => (hv.apply i).smul (hf.apply i)

/-- Regular family of fields on the thickened tube. -/
abbrev Family (r : ℝ) (S : Set X) {A P : Type} [Arcs A] [Reps A P]
    (f : X → KV 4 → A) : Prop :=
  RegularZ r (fun p => f p.1 p.2) (S ×ˢ deck)

theorem price_unit {t : K} (ht : t ∈ (boxZ (0 : K) 1).set) : Price 0 t := by
  rw [boxZ_set_k, Set.uIcc_of_le zero_le_one] at ht
  exact Price.one.of_le ht.1 ht.2

theorem Steady.reg_potential {u : X → K} (h : Steady r u S)
    {f : X → KV 4 → Form1 KC} (hf : Family r S f) :
    Family r S (fun x => patchPotential (u x) (f x)) := by
  have a : RegularZ r (fun p : (X × KV 4) × K => patchDelta (u p.1.1) p.1.2)
      ((S ×ˢ deck) ×ˢ (boxZ 0 1).set) :=
    h.reg_patch.pre_fst (fun _ hp => hp.1)
  refine reg_int (reg_eval (reg_comp hf RegularZ.id'.fst.fst
    (RegularZ.id'.fst.snd.sub (RegularZ.id'.snd.smul a)) ?_ ?_) a)
  · exact fun _ hp => ⟨hp.1.1, h.price_slidePatch hp.1.1 hp.1.2 (price_unit hp.2)⟩
  · intro p hp q d
    obtain ⟨d₁,d₂⟩ := mem_kBall_prod.mp d
    obtain ⟨dx,dy⟩ := mem_kBall_prod.mp d₁
    exact ⟨dx,h.high_slidePatch hp.1.1 hp.1.2 (price_unit hp.2) dx dy d₂⟩

theorem reg_ktx {n : ℕ} {t : X → K} {v : X → KV n}
    (ht : RegularZ r t S) (hv : RegularZ r v S) :
    RegularZ r (fun x => ktx (t x) (v x)) S := by
  refine .pi (fun i => ?_)
  cases i using Fin.cases
  · exact ht
  · simp only [ktx_succ]
    exact hv.apply _

theorem high_slide {s t : K} (h : High r (s - t)) :
    High r (slide s - slide t) := by
  change High r (ktx _ _ - ktx _ _)
  rw [← ktx_sub, sub_self]
  exact h.ktx .zero

theorem reg_time {F : X → KV 4 → Form2 KC} (h : Family r S F) :
    Family r S (fun x => timePrim (F x)) := by
  unfold Family timePrim
  simp only [div_eq_mul_inv]
  refine reg_int ((RegularZ.id'.snd.mul (.const _)).smul
    ((reg_comp h RegularZ.id'.fst.fst
     (RegularZ.id'.fst.snd.add (reg_ktx RegularZ.id'.snd (.const _))) ?_ ?_).apply 0))
  · exact fun _ hp => ⟨hp.1.1, slide_deck hp.1.2 _⟩
  · intro p _ q d
    obtain ⟨d₁,d₂⟩ := mem_kBall_prod.mp d
    obtain ⟨dx,dy⟩ := mem_kBall_prod.mp d₁
    refine ⟨dx, ?_⟩
    change High r (_ - _)
    rw [add_sub_add_comm]
    exact High.add dy (high_slide d₂)

theorem reg_d0 {b : X → KV 4 → Hyp.M5 KC} (h : Family r S b) :
    Family r S (fun x => d0 (b x)) :=
  .pi fun i => .matrix fun j k => KCartDiff.difZ_snd (h.entry j k) (.const (Pi.single i 1))

theorem Steady.reg_gauge {u : X → K} (h : Steady r u S)
    {F : X → KV 4 → Form2 KC} (hf : Family r S F) :
    Family r S (fun x => gaugeWave (u x) (F x)) := by
  unfold gaugeWave
  have t := reg_time hf
  have d := reg_d0 (h.reg_potential t)
  exact t.sub d

/-! ## Radial property

Close to the wall we are doing a full Poincaré homotopy starting from
the wall. Thus on a unit ray from the center, near the wall,
the patch potential is the primitive along the ray. Subtracting
its differential thus kills the radial component. On the wall
itself, the potential vanishes, so this subtraction does not
change tangential components.
-/

theorem eval1_sub (a b : Form1 KC) (v : KV 4) :
    eval1 (a - b) v = eval1 a v - eval1 b v := by
  simp only [eval1, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem eval1_add (a : Form1 KC) (v w : KV 4) :
    eval1 a (v+w) = eval1 a v + eval1 a w := by
  simp only [eval1, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem eval1_smul (a : Form1 KC) (t : K) (v : KV 4) :
    eval1 a (t • v) = t • eval1 a v := by
  simp only [eval1, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem difZ_entry {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {m n : Type} [Finite m] [Finite n]
    {f : A → Matrix m n B} {x} (h : HolAt f x) (i j) (v) :
    difZ (fun y => f y i j) x v = difZ f x v i j := by
  let g : A → m → n → B := f
  have hg : HolAt g x := h
  exact ((hg.apply i).difZ_apply j v).trans (congrFun (hg.difZ_apply i v) j)

theorem d0_eq {f : KV 4 → Hyp.M5 KC} {x} (h : HolAt f x) (i) :
    d0 f x i = difZ f x (Pi.single i 1) :=
  Matrix.ext fun j k => difZ_entry h j k _

theorem eval1_d0 {f : KV 4 → Hyp.M5 KC} {x} (h : HolAt f x) (v) :
    eval1 (d0 f x) v = difZ f x v := by
  conv_rhs =>
    rw [show v = ∑ i, v i • Pi.single i 1 by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]]
  simp only [eval1, h.difZ_dir_sum, h.difZ_dir_smul, d0_eq h]

private theorem truncate_of_high {u f : K} (hu : ExactPrice r u) (hf : High r f) :
    truncate u f = f := by
  have b : 1 ≤ 2 - (f/u)^2 := by rw [le_sub_comm, show (2:K)-1=1 by ring]; zprice +sign [hf, hu]
  rw [truncate, K.smoothTransition.one_of_one_le b, mul_one]

def streak (t : K) (w : KV 3) (s : K) : KV 4 :=
  ktx t (s • w)

theorem streak_sub (t : K) (w : KV 3) (s s' : K) :
    streak t w s - streak t w s' = (s-s') • ktx 0 w := by
  rw [streak, streak, ← ktx_sub, ← ktx_smul, sub_self, mul_zero, sub_smul]

variable {U : ℝ} {u t : K} {w : KV 3}

private theorem patch_streak (hU : 0 < U) (hu : ExactPrice U u)
    (hw : w ⬝ᵥ w = 1) {s : K} (hs : High U (s-1)) :
    patchDelta u (streak t w s) = (s-1) • ktx 0 w := by
  have pos : 0 < s := by zprice +sign [hs, hU]
  have b : High U (s^2-1) := by rw [show s^2-1=(s-1)*(s+1) by ring]; zprice [hs, hU]
  have v : tail (streak t w s) = s • w := ksp_ktx _ _
  rw [patch_eq, wallDist, v, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul,
    smul_eq_mul, mul_one, ← sq, truncate_of_high hu b, latch, add_sub_cancel,
    K.sqrt_sq pos.le, smul_smul, ← ktx_smul, mul_zero, sub_mul, one_mul, inv_mul_cancel₀ pos.ne']

theorem wall_tube (t : K) (hw : w ⬝ᵥ w = 1) : ktx t w ∈ kTube := by
  change ksp _ ∈ kDisk
  rw [ksp_ktx]
  exact hw.le

theorem streak_deck (t : K) (hw : w ⬝ᵥ w = 1) {s : K} (hs : High 0 (s-1)) :
    streak t w s ∈ deck := by
  have e : streak t w 1 ∈ kTube := by rw [streak, one_smul]; exact wall_tube t hw
  refine ⟨_,e,?_⟩
  change High 0 (_ - _)
  rw [streak_sub]
  have h : Price 0 (ktx 0 w) := .ktx .zero (price_kDisk hw.le)
  zprice [h, hs]

theorem segment_disc {a b : K} (h : b ∈ disc r a) : Set.uIcc a b ⊆ disc r a := by
  change High r (b-a) at h
  rcases le_total a b with l | l
  · rw [Set.uIcc_of_le l]
    rintro x ⟨hx,kx⟩
    obtain ⟨q,rq,h⟩ := h
    exact ⟨q,rq,h.of_le (sub_nonneg.mpr hx) (sub_le_sub kx le_rfl)⟩
  · rw [Set.uIcc_of_ge l]
    rintro x ⟨hx,kx⟩
    obtain ⟨q,rq,h⟩ := h.sub_symm
    exact ⟨q,rq,(h.of_le (sub_nonneg.mpr kx) (sub_le_sub_left hx a)).sub_symm⟩

variable {f : KV 4 → Form1 KC}

def streakForm (f : KV 4 → Form1 KC) (t : K) (w : KV 3) (s : K) :=
  eval1 (f (streak t w s)) (ktx 0 w)

private theorem lifts_streakForm (t : K) (hw : w ⬝ᵥ w = 1) (hf : LiftsOn f deck) :
    LiftsOn (streakForm f t w) (disc 0 1) := by
  have h : LiftsOn (fun s => f (streak t w s)) (disc 0 1) :=
    hf.comp (lifts_ktx (.const t) (.smul .id (.const w))) (fun _ => streak_deck t hw)
  exact .sum (s := Finset.univ) fun i _ => .smul (.const (ktx 0 w i)) (h.apply i)

private theorem potential_radial (hU : 0 < U) (hu : ExactPrice U u)
    (hw : w ⬝ᵥ w = 1) (hf : LiftsOn f deck) {s : K} (hs : High U (s-1)) :
    patchPotential u f (streak t w s) = integralZ (boxZ 1 s) (streakForm f t w) := by
  have h : LiftsOn (streakForm f t w) (Set.uIcc s 1) := by
    rw [Set.uIcc_comm]
    exact (lifts_streakForm _ hw hf).mono (segment_disc (hs.mono hU.le))
  rw [boxZ_symm_k h, boxZ_eq_unitZ (by rw [boxZ_set_k]; exact h),
    Cart.content_k, ← neg_smul, neg_sub, ← integralZ_smul]
  unfold patchPotential
  simp only [patch_streak hU hu hw hs]
  apply integralZ_congr
  intro x _
  dsimp only
  rw [eval1_smul, streakForm]
  have e : s - Cart.boxMap s 1 x = x * (s-1) := by
    change s - (s + (1-s)*x) = _
    ring
  rw [smul_smul, ← e, ← streak_sub t, sub_sub_cancel]

theorem streak_deriv {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (b : KV 4 → A) (s : K) :
    difZ (fun s => b (streak t w s)) s 1 = difZ b (streak t w s) (ktx 0 w) := by
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  congr 1
  ext a
  congr 1
  rw [← sub_eq_iff_eq_add', streak_sub, smul_eq_mul, mul_one, add_sub_cancel_left]

theorem d0_patch (hU : 0 < U) (hu : ExactPrice U u) (hf : LiftsOn f deck)
    (hw : w ⬝ᵥ w = 1) {s : K} (hs : High U (s-1))
    (hb : HolAt (patchPotential u f) (streak t w s)) :
    eval1 (d0 (patchPotential u f) (streak t w s)) (ktx 0 w) =
      eval1 (f (streak t w s)) (ktx 0 w) := by
  have h₀ : s ∈ disc 0 1 := hs.mono hU.le
  have near : NearZ s (disc 0 1) := by
    change NearZ s (kBall 0 1)
    rw [← kBall_eq h₀]
    exact NearZ.disc ..
  rw [eval1_d0 hb, ← streak_deriv]
  refine (difZ_congr ?_ 1).trans (hasDifZ_primitive
    (lifts_streakForm t hw hf) (segment_disc h₀) near).difZ
  filter_upwards [disc_mem_nhdsZ U] with x hx
  exact potential_radial hU hu hw hf (kBall_trans hx hs)

theorem potential_wall (u t : K) (f : KV 4 → Form1 KC) (hw : w ⬝ᵥ w = 1) :
    patchPotential u f (ktx t w) = 0 := by
  have v : tail (ktx t w) = w := ksp_ktx _ _
  unfold patchPotential
  rw [patch_eq, wallDist, v, hw, sub_self, truncate, zero_mul, latch_zero, zero_smul,
    ktx_zero_zero]
  simp [eval1]

theorem tangent_null {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {b : KV 4 → A} (hz : ∀ t w, w ⬝ᵥ w = 1 → b (ktx t w) = 0)
    (hw : w ⬝ᵥ w = 1) (hb : HolAt b (ktx t w)) {v : KV 4} (hv : w ⬝ᵥ ksp v = 0) :
    difZ b (ktx t w) v = 0 := by
  let c := (ksp v ⬝ᵥ ksp v) / 4
  let g (s : K) := (1 + c * s^2)⁻¹ • (v - (2*c*s) • ktx t w)
  let p (s : K) := ktx t w + s • g s
  have hg : HolAt g 0 :=
    .smul (((HolAt.const 1).add (.mul (.const _) (.pow .id 2))).inv (by simp))
      (.sub (.const _) (.smul (.mul (.const _) .id) (.const _)))
  have hp : HolAt p 0 := .add (.const _) (.smul .id hg)
  have p₀ : p 0 = ktx t w := by simp [p]
  have dp : difZ p 0 1 = v := by
    rw [(HolAt.const _).difZ_add (.smul .id hg), HolAt.id.difZ_smul hg]
    simp [difZ_const, difZ_id, g]
  rw [← p₀] at hb ⊢
  rw [← dp, ← hb.difZ_comp hp]
  suffices e : ∀ s, b (p s) = 0 by simp_rw [e]; apply difZ_const
  intro s
  rw [← ktx_ksp (p s)]
  apply hz
  have d : ksp v ⬝ᵥ ksp v = 4*c := by unfold c; ring
  have cpos : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  simp only [p, g, ksp_add, ksp_smul, ksp_sub, ksp_ktx, add_dotProduct,
    smul_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_sub, hw, hv, show ksp v ⬝ᵥ w = 0 from (dotProduct_comm ..).trans hv, d,
    smul_eq_mul, mul_zero, sub_zero, mul_one, zero_sub]
  field_simp
  ring

theorem Family.fixed {A P : Type} [Reps A P] [Arcs A]
    {g : KV 4 → A} (hg : RegularZ r g deck) :
    Family r (Set.univ : Set K) (fun _ => g) :=
  hg.pre_snd (fun _ h => h.2)

theorem Family.slice {A P : Type} [Reps A P] [Arcs A]
    {g : X → KV 4 → A} (hg : Family r S g) {x} (hx : x ∈ S) :
    RegularZ r (g x) deck :=
  hg.right (a := x) (fun _ h => ⟨hx,h⟩)

theorem Family.out {A P : Type} [Reps A P] [Arcs A]
    {g : KV 4 → A} (hg : Family r (Set.univ : Set K) (fun _ => g)) :
    RegularZ r g deck :=
  hg.slice (Set.mem_univ 0)

theorem steady_const (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r) :
    Steady r (fun _ => u) (Set.univ : Set K) :=
  ⟨hU.le.trans hr, fun _ _ => ⟨_,hU,hr,hu⟩, .const _, fun _ _ _ _ => by rw [sub_self]; exact .zero⟩

theorem deck_mem {x} (hx : x ∈ deck) : deck ∈ nhdsZ x := by
  filter_upwards [disc_mem_nhdsZ 0]
  exact fun _ => deck_close hx

theorem hol_mem {A P : Type} [Reps A P] [Arcs A] {g : KV 4 → A}
    (hg : RegularZ r g deck) {x} (hx : x ∈ deck) : HolAt g x :=
  ⟨_,hg.hol x hx⟩

/-! ## A class of two-forms

The time primitive contracted with ∂ₜ, on closed two-forms with zero
time-mean, inverts exterior differentiation. We don't need a general
proof, as we'll anyway have explicit formulas for the time primitive.
So we work with *pairs* of closed forms such that one is the time
derivative of the other. For these pairs one has the right inversion
by the closedness equation on the latter.

Thus, even after patching (a gauge transformation), we get exact
inversion. Radial gauge and vanishing at the wall are then available
to us if we have a boundary condition on the two-form.
-/

abbrev Orb := KV 4 → Form2 KC
abbrev Ambient := Hyp.M5 KC
abbrev τ : K := 2 * K.pi

structure Vessel (r : ℝ) (F : Orb) : Prop where
  reg : RegularZ r F deck
  periodic {x} : x ∈ deck → F (x + slide τ) = F x
  skew {x} : x ∈ deck → Skew2 (F x)
  tangential (t : K) (w : KV 3) (hw : w ⬝ᵥ w = 1) (v : KV 4) : w ⬝ᵥ ksp v = 0 →
    eval1 (F (ktx t w) 0) v = 0
  closed {x} : x ∈ kTube → WCart.Closed F x

theorem trace_tangential {F : Form2 KC} (h : TraceZero w F)
    (v : KV 4) (hv : w ⬝ᵥ ksp v = 0) : eval1 (F 0) v = 0 := by
  have a : tail (ktx 1 0) = 0 := ksp_ktx _ _
  have e := h (ktx 1 0) v (by rw [a, dotProduct_zero]) hv
  rw [eval2, Fin.sum_univ_succ] at e
  simpa only [ktx_zero, ktx_succ, Pi.zero_apply, zero_mul, one_mul,
    zero_smul, Finset.sum_const_zero, add_zero] using! e

theorem skew_add {a b : Ambient} (ha : Skew a) (hb : Skew b) : Skew (a+b) := by
  rw [Skew, Matrix.transpose_add, ha, hb, neg_add]

/-- Applying a constant linear map in ambient matrix coefficients. -/
def spout (L : Ambient →ₗ[K] Ambient) (F : Orb) : Orb :=
  fun x => Matrix.of fun i j => L (F x i j)

def MeanFree (F : Orb) : Prop :=
  ∀ x ∈ deck, ∀ i j, (∫ᶻ s in 0..τ, F (x + slide s) i j) = 0

variable {F G : Orb} {x : KV 4}

theorem d0_add {a b : KV 4 → Ambient} (ha : HolAt a x) (hb : HolAt b x) (i) :
    d0 (fun y => a y + b y) x i = d0 a x i + d0 b x i := by
  rw [d0_eq (ha.add hb), d0_eq ha, d0_eq hb]
  exact ha.difZ_add hb _

theorem d0_linear {a : KV 4 → Ambient} (ha : HolAt a x) (L : Ambient →ₗ[K] Ambient) (i) :
    d0 (fun y => L (a y)) x i = L (d0 a x i) := by
  rw [d0_eq (ha.linear L), d0_eq ha]
  exact ha.difZ_linear L _

namespace Vessel

theorem hol (h : Vessel r F) (hx : x ∈ deck) (i j) :
    HolAt (fun y => F y i j) x :=
  hol_mem (h.reg.entry i j) hx

theorem map (h : Vessel r F) (L : Ambient →ₗ[K] Ambient)
    (hl : ∀ a, Skew a → Skew (L a)) : Vessel r (spout L F) where
  reg := .matrix fun i j => (h.reg.entry i j).linear L
  periodic hx := by unfold spout; rw [h.periodic hx]
  skew hx := ⟨fun i j => hl _ ((h.skew hx).1 i j), fun i j => by
    change L _ = -L _
    rw [(h.skew hx).2 i j, map_neg]⟩
  tangential t w hw v hv := by
    have e := congrArg L (h.tangential t w hw v hv)
    simp only [eval1, map_sum, map_smul, map_zero] at e
    exact e
  closed hx i j k := by
    unfold spout
    simp only [Matrix.of_apply, d0_linear (h.hol (subset_kThick hx) _ _), ← map_add,
      h.closed hx i j k, map_zero]

theorem add (h : Vessel r F) (g : Vessel r G) : Vessel r (F+G) where
  reg := h.reg.add g.reg
  periodic hx := congrArg₂ (· + ·) (h.periodic hx) (g.periodic hx)
  skew hx := ⟨fun i j => skew_add ((h.skew hx).1 _ _) ((g.skew hx).1 _ _),
    fun i j => by
      change F _ _ _ + _ = -(_ + _)
      rw [(h.skew hx).2 i j, (g.skew hx).2 i j, neg_add]⟩
  tangential t w hw v hv := by
    simp only [eval1, Pi.add_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (h.tangential t w hw v hv) (g.tangential t w hw v hv)).trans
      (add_zero _)
  closed hx i j k := by
    have hd := subset_kThick (r := 0) hx
    simp only [Pi.add_apply, Matrix.add_apply, d0_add (h.hol hd _ _) (g.hol hd _ _)]
    rw [add_add_add_comm (d0 _ _ _), add_add_add_comm (_+_), h.closed hx i j k, g.closed hx i j k, add_zero]

end Vessel

theorem MeanFree.map (h : MeanFree F) (L : Ambient →ₗ[K] Ambient) :
    MeanFree (spout L F) := by
  intro x hx i j
  simp only [spout, Matrix.of_apply, ← map_integralZ, h x hx, map_zero]

theorem MeanFree.add (h : MeanFree F) (g : MeanFree G) : MeanFree (F+G) := by
  intro x hx i j
  simp only [Pi.add_apply, Matrix.add_apply, integralZ_add, h x hx, g x hx, add_zero]

/-- A time primitive at the level of closed two-forms. We find it
explicitly using that the frequencies are high. -/
structure Rock (r : ℝ) (F G : Orb) : Prop where
  target : Vessel r F
  prim : Vessel r G
  eqn {x : KV 4} : x ∈ deck → ∀ i j, d0 (fun y => G y i j) x 0 = F x i j

theorem read_deriv {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (b : KV 4 → A) (x : KV 4) (s : K) :
    difZ (fun s => b (x + slide s)) s 1 =
      difZ b (x + slide s) (Pi.single 0 1) := by
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  congr 1
  funext a
  rw [add_assoc, smul_eq_mul, mul_one]
  have e : a • (Pi.single 0 1 : KV 4) = ktx a 0 := by
    ext i
    cases i using Fin.cases <;> simp
  rw [e]
  change b (x + ktx _ _) = b (x + (ktx _ _ + _))
  rw [← ktx_add, add_zero]

theorem reg_read {A P : Type} [Reps A P] [Arcs A] {b : KV 4 → A}
    (h : RegularZ r b deck) (hx : x ∈ deck) :
    RegularZ r (fun s => b (x + slide s)) Set.univ :=
  h.comp ((RegularZ.const x).add (reg_ktx RegularZ.id' (.const 0))) (fun _ _ => slide_deck hx _)
    (fun _ _ _ hs => by change High r (_ - _); rw [add_sub_add_left_eq_sub]; exact high_slide hs)

private theorem ftc {A P : Type} [Reps A P] [Arcs A] [AddCommGroup A] [Module K A]
    [Prices A] [Cart A] [AddCommGroup P] [Module ℝ P] [RepsCart A P]
    {a b : K → A} (ha : RegularZ r a Set.univ) (hb : RegularZ r b Set.univ)
    (p : a τ = a 0) (der : ∀ s, difZ a s 1 = b s) :
    integralZ (boxZ 0 τ) b = 0 ∧
    (integralZ (boxZ 0 τ) a = 0 → (∫ᶻ s in 0..τ, (s/τ) • b s) = a 0) := by
  have h (s) : HolAt a s := ⟨_, ha.hol _ (Set.mem_univ _)⟩
  have LA := ha.liftsOn.mono (Set.subset_univ (Set.uIcc 0 τ))
  have LB := hb.liftsOn.mono (Set.subset_univ (Set.uIcc 0 τ))
  constructor
  · rw [integralZ_eq_sub LA LB (fun s _ => der s ▸ (h s).hasDifZ 1), p, sub_self]
  intro z
  have d (s) : HasDifZ (fun t => t • a t) s 1 (a s + s • b s) := by
    have d := (HolAt.id.smul (h s)).hasDifZ 1
    rwa [HolAt.id.difZ_smul (h s), difZ_id, der, one_smul] at d
  have e := integralZ_eq_sub (LiftsOn.id.smul LA) (LA.add (LiftsOn.id.smul LB))
    (fun s _ => d s)
  rw [integralZ_add, z, zero_add, p, zero_smul, sub_zero] at e
  simp only [div_eq_inv_mul, mul_smul, integralZ_smul]
  rw [e, inv_smul_smul₀ (show τ ≠ 0 by unfold τ; zprice [])]

theorem slide_zero : slide 0 = 0 := ktx_zero_zero

private theorem Rock.calc (h : Rock r F G) (hx : x ∈ deck) (i j) :
    (∫ᶻ s in 0..τ, F (x + slide s) i j) = 0 ∧
    (MeanFree G → (∫ᶻ s in 0..τ, (s/τ) • F (x + slide s) i j) = G x i j) := by
  have p : G (x + slide τ) i j = G (x + slide 0) i j := by
    rw [slide_zero, add_zero, h.prim.periodic hx]
  have d (s) := (read_deriv (fun y => G y i j) x s).trans
    ((d0_eq (h.prim.hol (slide_deck hx s) i j) 0).symm.trans (h.eqn (slide_deck hx s) i j))
  obtain ⟨a,b⟩ := ftc (reg_read (h.prim.reg.entry i j) hx)
    (reg_read (h.target.reg.entry i j) hx) p d
  rw [slide_zero, add_zero] at b
  exact ⟨a, fun z => b (z x hx i j)⟩

theorem Rock.free (h : Rock r F G) : MeanFree F :=
  fun _ hx i j => (h.calc hx i j).1

theorem Rock.time (h : Rock r F G) (m : MeanFree G) (hx : x ∈ deck) :
    timePrim F x = G x 0 := by
  funext j
  exact (integralZ_apply _ _ _).trans ((h.calc hx 0 j).2 m)

/-- A regular skew metric seed potential with radial gauge in a collar,
width tied to the analytic width parameter. -/
structure Anchorage (r : ℝ) (F : Orb) (a : KV 4 → Form1 KC) : Prop where
  reg : RegularZ r a deck
  skew {x : KV 4} (hx : x ∈ deck) : Skew1 (a x)
  eqn {x : KV 4} (hx : x ∈ kTube) : d1 a x = F x
  radial (t : K) {w : KV 3} (hw : w ⬝ᵥ w = 1) {s} (hs : High r (s-1)) :
    Radial a (streak t w s)
  wall (t : K) {w : KV 3} (hw : w ⬝ᵥ w = 1) : a (ktx t w) = 0

private theorem skew_eval {a : Form1 KC} (ha : Skew1 a) (v : KV 4) :
    Skew (eval1 a v) := by
  have e (i) : (a i)ᵀ = -a i := ha i
  simp only [Skew, eval1, Matrix.transpose_sum, Matrix.transpose_smul, e, smul_neg,
    Finset.sum_neg_distrib]

private def badge : Ambient →ₗ[K] Ambient :=
  -(Matrix.transposeLinearEquiv _ _ K KC).toLinearMap

private theorem badge_eq {m : Ambient} : badge m = m ↔ Skew m :=
  neg_eq_iff_eq_neg

private theorem skew_potential (hU : 0 < U) (hu : ExactPrice U u)
    (sk : ∀ x ∈ deck, Skew1 (f x)) (hx : x ∈ deck) :
    Skew (patchPotential u f x) := by
  rw [← badge_eq, patchPotential]
  rw [map_integralZ]
  exact integralZ_congr fun _ ht => badge_eq.mpr
    (skew_eval (sk _ ((steady_const hU hu le_rfl).price_slidePatch (Set.mem_univ 0) hx (price_unit ht))) _)

private theorem skew_d0 {b : KV 4 → Ambient} (sk : ∀ x ∈ deck, Skew (b x))
    (hx : x ∈ deck) (hb : HolAt b x) (i) : Skew (d0 b x i) := by
  rw [← badge_eq, d0_eq hb, ← hb.difZ_linear badge]
  apply difZ_congr
  filter_upwards [deck_mem hx] with y hy
  exact badge_eq.mpr (sk _ hy)

private theorem wall_zero {a : Form1 KC}
    (hw : w ⬝ᵥ w = 1) (tan : ∀ v : KV 4, w ⬝ᵥ ksp v = 0 → eval1 a v = 0)
    (rad : eval1 a (ktx 0 w) = 0) : a = 0 := by
  have z (v : KV 4) : eval1 a v = 0 := by
    let c := w ⬝ᵥ ksp v
    rw [← sub_add_cancel v (c • ktx 0 w), eval1_add, eval1_smul, rad, smul_zero, add_zero]
    apply tan
    rw [ksp_sub, ksp_smul, ksp_ktx, dotProduct_sub, dotProduct_smul, hw, smul_eq_mul, mul_one]
    exact sub_self _
  funext i
  simpa [eval1, Pi.single_apply] using z (Pi.single i 1)

private theorem d0_sq {b : KV 4 → Ambient} (hb : RegularZ r b deck) (hx : x ∈ deck) (i j) :
    difZ (fun y => d0 b y j) x (Pi.single i 1) =
      difZ (fun y => d0 b y i) x (Pi.single j 1) := by
  have e (k) (v) : difZ (fun y => d0 b y k) x v =
      difZ (fun y => difZ b y (Pi.single k 1)) x v :=
    difZ_congr ((deck_mem hx).mono fun _ hy => d0_eq (hol_mem hb hy) k) _
  rw [e,e]
  exact (hol_mem hb hx).difZ_comm _ _

private theorem d1_change {b : KV 4 → Ambient} (hb : RegularZ r b deck)
    (hf : RegularZ r f deck) (hx : x ∈ deck) :
    d1 (f - d0 b) x = d1 f x := by
  have hd := Family.out (reg_d0 (Family.fixed hb))
  have e (i j) :
      d0 (fun y => (f - d0 b) y j) x i =
        d0 (fun y => f y j) x i - difZ (fun y => d0 b y j) x (Pi.single i 1) := by
    change d0 (fun y => (f y - d0 b y) j) x i = _
    rw [d0_eq (hol_mem ((hf.sub hd).apply j) hx), d0_eq (hol_mem (hf.apply j) hx)]
    exact (hol_mem (hf.apply j) hx).difZ_sub (hol_mem (hd.apply j) hx) _
  refine Matrix.ext fun i j => ?_
  simp only [d1, Matrix.of_apply, e]
  rw [d0_sq hb hx i j, sub_sub_sub_cancel_right]

private theorem patch_anchorage (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hf : RegularZ r f deck) (sk : ∀ x ∈ deck, Skew1 (f x))
    (tan : ∀ t w, w ⬝ᵥ w = 1 → ∀ v : KV 4, w ⬝ᵥ ksp v = 0 → eval1 (f (ktx t w)) v = 0)
    (eqn : ∀ x ∈ kTube, d1 f x = F x) :
    Anchorage r F (f - d0 (patchPotential u f)) := by
  let b := patchPotential u f
  have hb : RegularZ r b deck :=
    Family.out ((steady_const hU hu hr).reg_potential (Family.fixed hf))
  change Anchorage r F (f - d0 b)
  have rad (t : K) {w : KV 3} (hw : w ⬝ᵥ w = 1) {s : K} (hs : High r (s-1)) :
      eval1 ((f - d0 b) (streak t w s)) (ktx 0 w) = 0 := by
    rw [Pi.sub_apply, eval1_sub]
    exact sub_eq_zero.mpr (d0_patch hU hu hf.liftsOn hw (hs.mono hr)
      (hol_mem hb (streak_deck t hw (hs.mono (hU.le.trans hr))))).symm
  refine ⟨hf.sub (Family.out (reg_d0 (Family.fixed hb))), ?_, ?_, ?_, ?_⟩
  · intro x hx i
    apply badge_eq.mp
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, badge_eq.mpr (sk x hx i),
      badge_eq.mpr (skew_d0 (b := b) (fun _ => skew_potential hU hu sk) hx (hol_mem hb hx) i)]
  · exact fun hx => (d1_change hb hf (subset_kThick hx)).trans (eqn _ hx)
  · intro t w hw s hs
    unfold Radial
    have e : put 0 (tail (streak t w s)) = s • ktx 0 w := by
      change ktx 0 (ksp (ktx t _)) = _
      rw [ksp_ktx, ← ktx_smul, mul_zero]
    rw [e, eval1_smul, rad t hw hs, smul_zero]
  · intro t w hw
    refine wall_zero hw ?_ (by simpa [streak] using rad t hw (s := 1) (by rw [sub_self]; exact .zero))
    intro v hv
    have h := hol_mem hb (subset_kThick (wall_tube t hw))
    rw [Pi.sub_apply, eval1_sub, tan t w hw v hv, eval1_d0 h]
    rw [tangent_null (b := b) (fun _ _ hw => potential_wall _ _ _ hw) hw h hv, sub_zero]

theorem Rock.anchor (h : Rock r F G) (m : MeanFree G)
    (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r) :
    Anchorage r F (gaugeWave u F) := by
  have hf := Family.out (reg_time (Family.fixed h.target.reg))
  refine patch_anchorage hU hu hr hf ?_ ?_ ?_
  · intro y hy
    rw [h.time m hy]
    exact fun i => (h.prim.skew hy).1 _ _
  · intro t w hw
    rw [h.time m (subset_kThick (wall_tube t hw))]
    exact h.prim.tangential t w hw
  intro y hy
  have hd : y ∈ deck := subset_kThick hy
  have eq (i j) : d0 (fun x => timePrim F x j) y i = d0 (fun x => G x 0 j) y i := by
    rw [d0_eq (hol_mem (hf.apply j) hd), d0_eq (h.prim.hol hd _ _)]
    apply difZ_congr
    filter_upwards [deck_mem hd] with z hz
    exact congrFun (h.time m hz) j
  refine Matrix.ext fun i j => ?_
  have anti : d0 (fun x => G x j 0) y i = - d0 (fun x => G x 0 j) y i := by
    rw [d0_eq (h.prim.hol hd _ _), d0_eq (h.prim.hol hd _ _), ← (h.prim.hol hd 0 j).difZ_neg]
    apply difZ_congr
    filter_upwards [deck_mem hd] with z hz
    exact (h.prim.skew hz).2 j 0
  have e := h.prim.closed hy 0 i j
  rw [h.eqn hd, anti] at e
  simp only [d1, Matrix.of_apply, eq]
  linear_combination (norm := abel) -e

/-! ## Naturality

The gauge respects orthogonal changes of frame and translation of time.
On ambient coefficients one can apply an arbitrary constant linear map;
this includes any necessary change of frame for the ambient matrix. We
formulate on full extensions of the flux (and only need regularity on
the right side). -/

open Collar (border)
open Hyp (transform)

variable {Q : M3 K}

theorem orth_dot (hQ : Qᵀ * Q = 1) (v w : KV 3) :
    (Q *ᵥ v) ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hQ, Matrix.one_mulVec]

theorem tail_transform (t : K) (Q : M3 K) (x) :
    tail (transform t Q x) = Q *ᵥ tail x :=
  ksp_ktx _ _

theorem border_put (Q : M3 K) (t : K) (v) : border Q *ᵥ put t v = put t (Q *ᵥ v) := by
  rw [Collar.border, Collar.block_mulVec, zero_dotProduct, smul_zero, one_mul,
      add_zero, zero_add]

theorem transform_affine (t : K) (Q : M3 K) (x) :
    transform t Q x = border Q *ᵥ x + slide t := by
  conv_rhs =>
    arg 1
    arg 2
    rw [← show put (x 0) (tail x) = x from ktx_ksp _]
  rw [border_put]
  change ktx _ _ = ktx _ _ + ktx _ _
  rw [← ktx_add, add_zero]

theorem patch_transform (t : K) (hQ : Qᵀ * Q = 1) (u : K) (x) :
    patchDelta u (transform t Q x) = border Q *ᵥ patchDelta u x := by
  simp only [patchDelta, tail_transform, orth_dot hQ, border_put, Matrix.mulVec_smul]

def act (v : KV 4) : Form1 KC →ₗ[K] Ambient where
  toFun a := eval1 a v
  map_add' a b := by simp only [eval1, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [eval1, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

def Rows (Q : M3 K) (L : Ambient →ₗ[K] Ambient) (a b : Form1 KC) : Prop :=
  ∀ i, a i = L (eval1 b ((border Q).col i))

variable {L : Ambient →ₗ[K] Ambient}

theorem Rows.eval {a b : Form1 KC} (h : Rows Q L a b) (v : KV 4) :
    eval1 a v = L (eval1 b (border Q *ᵥ v)) := by
  unfold Rows at h
  simp only [eval1, h, ← map_smul, ← map_sum, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]; rfl

theorem Rows.sub {a b a' b' : Form1 KC} (h : Rows Q L a b) (h' : Rows Q L a' b') :
    Rows Q L (a-a') (b-b') :=
  fun i => by rw [Pi.sub_apply, eval1_sub, map_sub, h i, h' i]

theorem transform_slide (t : K) (Q : M3 K) (x) (s) :
    transform t Q (x + slide s) = transform t Q x + slide s := by
  rw [transform_affine, transform_affine, Matrix.mulVec_add, add_right_comm]
  rw [slide, slide, border_put, Matrix.mulVec_zero]

theorem rows_time (h : ∀ y, Rows Q L (F y 0) (G (transform t Q y) 0)) (x) :
    Rows Q L (timePrim F x) (timePrim G (transform t Q x)) := by
  intro i
  change _ = L (act _ _)
  unfold timePrim
  rw [integralZ_apply, map_integralZ, map_integralZ]
  refine integralZ_congr fun s _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, h _ i]
  rw [show transform t Q (x + put s 0) = transform t Q x + put s 0 from transform_slide ..]
  rfl

theorem rows_patch {g : KV 4 → Form1 KC}
    (hQ : Qᵀ * Q = 1) (h : ∀ y, Rows Q L (f y) (g (transform t Q y))) (u x) :
    patchPotential u f x = L (patchPotential u g (transform t Q x)) := by
  unfold patchPotential
  dsimp only
  rw [map_integralZ]
  refine integralZ_congr fun s _ => ?_
  rw [(h _).eval, patch_transform _ hQ, transform_affine, transform_affine,
    Matrix.mulVec_sub, Matrix.mulVec_smul, sub_add_eq_add_sub]

theorem transform_hol (t : K) (Q : M3 K) (x) : HolAt (transform t Q) x := by
  rw [funext (transform_affine t Q)]
  exact (HolAt.id.linear (Matrix.toLin' _)).add (.const _)

theorem transform_dif (t : K) (Q : M3 K) (x v) :
    difZ (transform t Q) x v = border Q *ᵥ v := by
  rw [funext (transform_affine t Q)]
  change difZ (fun y => Matrix.toLin' (border Q) y + slide t) x v = _
  rw [(HolAt.id.linear _).difZ_add (.const _), difZ_const, add_zero,
    HolAt.id.difZ_linear, difZ_id]
  rfl

theorem rows_d0 {a b : KV 4 → Ambient} (eqn : ∀ y, a y = L (b (transform t Q y)))
    (hb : HolAt b (transform t Q x)) :
    Rows Q L (d0 a x) (d0 b (transform t Q x)) := by
  intro i
  rw [funext eqn]
  have ht := transform_hol t Q x
  rw [d0_eq ((hb.comp ht).linear L), eval1_d0 hb, (hb.comp ht).difZ_linear,
    hb.difZ_comp ht, transform_dif, Matrix.mulVec_single]
  simp

/-- Matrix of a real rotation in the complex coefficient field. -/
abbrev rim (Q : M3 K) := (border Q).map (algebraMap K KC)

private theorem rim_col_zero (Q : M3 K) :
    (rim Q)ᵀ 0 = Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;>
    simp [rim, Collar.border, Collar.block_succ]

private theorem eval1_rim (Q : M3 K) (a : Form1 KC) (i) :
    eval1 a ((rim Q)ᵀ i) = eval1 a ((border Q).col i) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  exact algebraMap_smul KC _ _

private def casing (c : KC) (B : Ambient) : Ambient →ₗ[K] Ambient where
  toFun m := c • (Bᵀ * m * B)
  map_add' _ _ := by rw [mul_add, add_mul, smul_add]
  map_smul' s m := by
    rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm]

private theorem pull_rows (Q : M3 K) (c : KC) (B : Ambient) (g : Form2 KC) :
    Rows Q (casing c B) ((c • pull2 (rim Q) B g) 0) (g 0) := by
  intro i
  have e : eval2 g ((rim Q)ᵀ 0) ((rim Q)ᵀ i) = eval1 (g 0) ((border Q).col i) := by
    rw [rim_col_zero, ← eval1_rim, eval2, Fin.sum_univ_succ]
    simp [eval1]
  rw [pull2, Matrix.smul_apply, Matrix.of_apply, e]
  rfl

/-- Naturality of the primitive. -/
theorem gauge_covariant (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hQ : Qᵀ * Q = 1) (c : KC) (B : Ambient)
    (hg : RegularZ r G deck)
    (e : ∀ y, F y = c • pull2 (rim Q) B (G (transform t Q y)))
    (hx : transform t Q x ∈ deck) :
    gaugeWave u F x = c • pull1 (rim Q) B (gaugeWave u G (transform t Q x)) := by
  have h (y) : Rows Q (casing c B) (F y 0) (G (transform t Q y) 0) :=
    e y ▸ pull_rows _ _ _ _
  have ht := rows_time h
  have hp := rows_patch hQ ht u
  have hb := Family.out ((steady_const hU hu hr).reg_potential (reg_time (Family.fixed hg)))
  have hh : Rows Q (casing c B) (gaugeWave u F x) (gaugeWave u G (transform t Q x)) :=
    (ht x).sub (rows_d0 hp (hol_mem hb hx))
  funext i
  rw [hh i, Pi.smul_apply, pull1, eval1_rim]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist
