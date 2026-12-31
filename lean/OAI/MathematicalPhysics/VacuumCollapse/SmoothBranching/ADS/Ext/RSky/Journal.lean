module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Prices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloPlateMoire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# The journal criterion

We have to archive well enough that we can recall good normalization
for a graph. The criterion is on *real* data, to use as a checkpoint in
the compact iteration. Moreover we cannot count on passing back *exactly*
a particular choice of gauge through this checkpoint; this affects
what is practical to ask.

* `Cook`: how to store periodic gauges
* `Blank`, `Paper`: criterion and contracts
* Renderers
* `Paper.write`, `Paper.read`: correctness

# Storing periodic gauges

The first layer of the Capsule criterion - a cooker turning profile
data into a gauge and frequency correction. At reading time we know,
just from the construction:
* whole-space width,
* periodicity,
* frequency toric,
* exact gauge symmetry on the axis,
* top zero.

At writing time we can locally restore desired data with such
properties and value bounds, with small losses in ranges and width.
The desired data here are special in that they can ignore the passive
phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KGrow

section
open ZoomCalc Ultra Set

namespace Cook

@[expose] public section

abbrev Output (R : Type) := (R × R × R) × R
abbrev Meal (R : Type) := Label R → Output R

abbrev Board (R : Type) := Fin 5 → R

structure Profile where
  data : Board ℝ → Output ℝ

instance : Inhabited Profile := ⟨⟨0⟩⟩

def Profile.valid (m : Profile) : Prop :=
  Continuous m.data ∧ ∀ x, ‖m.data x‖ ≤ 1

def row {R : Type} (x : Label R) : Board R :=
  ![x.c,x.v,x.θ,x.ψ,x.t]

def turnθ {R} [Zero R] (p : R) : Label R := (0,0,(p,0),0)
def turnψ {R} [Zero R] (p : R) : Label R := (0,0,(0,p),0)
def turnT {R} [Zero R] (p : R) : Label R := (0,0,(0,0),p)

section
variable {R : Type} [Zero R]

def neutral (x : Label R) := x.atV 0
def meridian (x : Label R) := (neutral x).atAng x.θ 0
def angleless (x : Label R) := (neutral x).atAng 0 0
end

section
variable {R : Type} [Field R]

def blend (step : R → R) (Y : R) (g : Meal R) (x : Label R) : Output R :=
  let a := step (Y * (x.c - 105/1000) - 2)
  let b := step ((2407/10000 - x.c)*10000)
  b • (a • (g (neutral x)).1 + (1 - a) • (g (meridian x)).1,
    (g (angleless x)).2)
end

def spinR (P Q : ℝ) (g : Meal ℝ) : Meal ℝ :=
  Moire.raw (fun x => x.t / Q) (turnT Q)
    (Moire.raw (fun x => x.ψ / P) (turnψ P)
      (Moire.raw (fun x => x.θ / P) (turnθ P) g))

/-- Cooker with angle and time periods `P,Q` respectively, scale `Y`,
smoothing width `s`. -/
def dish (P Q Y s : ℝ) (m : Profile) : Meal ℝ :=
  blend Real.smoothTransition Y (spinR P Q
    (fun x => filterRaw Y (fun _ => s) m.data (row x)))

/-! ## Parameters and contracts at a zoom -/

variable [Zoom]

structure Batch (P Q Y : K) (w : ℝ) (P' Q' Y' s : Hy ℝ) : Prop where
  angle : P ≠ 0
  clock : Q ≠ 0
  pos : 0 < Y
  huge : ∀ c : ℝ, Ev (c < Y')
  tiny : 0 < w
  run : Price (-w) P⁻¹
  speed : Price (-w) Q⁻¹
  scale : Price (-w) Y
  angle_reads : Reads P P'
  clock_reads : Reads Q Q'
  scale_reads : Reads Y Y'
  positive : Ev (0 < s)
  width : s ≐[thin] stepR w

/-- Decoded properties. -/
structure Served (P Q Y : K) (w : ℝ) (g : Meal K) : Prop where
  hol : ∀ x, Hol g (disc w x)
  loop : ∀ x (h : Label K), h.c = 0 → IntK (h.θ/P) → IntK (h.ψ/P) →
    IntK (h.t/Q) → g (x+h) = g x
  toric : ∀ x θ ψ, (g (x.atAng θ ψ)).2 = (g x).2
  axial : ∀ x : Label K, x.c ≤ 0.105 + 2 * Y⁻¹ → ∀ ψ, (g (x.atAng x.θ ψ)).1 = (g x).1
  top : ∀ x : Label K, 0.2407 ≤ x.c → g x = 0

/-- Requested on a slab at coding time. -/
structure Recipe (P Q Y : K) (r : ℝ) (D : Set K) (g : Meal K) : Prop where
  buffer : Buffered r (slab D)
  hol : ∀ x ∈ slab D, Hol g (disc r x)
  lifts : LiftsOn g (slab D)
  size : ∀ x ∈ slab D, Cart.size (g x) < 1
  loop : ∀ x ∈ slab D, ∀ (h : Label K), h.c = 0 → IntK (h.θ/P) → IntK (h.ψ/P) →
    IntK (h.t/Q) → g (x+h) = g x
  toric : ∀ x ∈ slab D, ∀ θ ψ, (g (x.atAng θ ψ)).2 = (g x).2
  axial : ∀ x ∈ slab D, x.c ≤ 0.105 + 3 * Y⁻¹ → ∀ ψ, (g (x.atAng x.θ ψ)).1 = (g x).1
  top : ∀ x ∈ slab D, 0.2406 ≤ x.c → g x = 0

end

variable [Zoom] {P Q Y : K} {w r : ℝ} {P' Q' Y' s : Hy ℝ}

/-! ## Proof -/

/-! ### Coordinates -/

def cell {R} (b : Board R) : Label R := (b 0,b 1,(b 2,b 3),b 4)

theorem hol_row {U} : Hol row (U : Set (Label K)) := by
  have h : Hol (fun x => x) U := .id
  apply hol_pi_iff.mpr
  intro i; fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd.fst.fst
  · exact h.snd.snd.fst.snd
  · exact h.snd.snd.snd

theorem hol_cell {U} : Hol cell (U : Set (Board K)) :=
  let h : ∀ i, Hol (fun b => b i) U := hol_pi_iff.mp .id
  (h 0).pair ((h 1).pair (((h 2).pair (h 3)).pair (h 4)))

theorem row_disc {x : Label K} : MapsTo row (disc r x) (disc r (row x)) := by
  intro y hy
  apply mem_disc.mpr
  have h := mem_disc.mp hy
  apply high_pi_iff.mpr
  intro i; fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd.fst.fst
  · exact h.snd.snd.fst.snd
  · exact h.snd.snd.snd

theorem cell_disc {b : Board K} : MapsTo cell (disc r b) (disc r (cell b)) := fun _ hc =>
  let h := high_pi_iff.mp (mem_disc.mp hc)
  mem_disc.mpr ((h 0).pair ((h 1).pair (((h 2).pair (h 3)).pair (h 4))))

theorem reads_row {x : Label K} {x' : Hy (Label ℝ)} (h : Reads x x') : Reads (row x) (row x') := by
  apply reads_pi_iff.mpr
  intro i; fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd.fst.fst
  · exact h.snd.snd.fst.snd
  · exact h.snd.snd.snd

theorem reads_cell {b : Board K} {b' : Hy (Board ℝ)} (h : Reads b b') : Reads (cell b) (cell b') :=
  let h := reads_pi_iff.mp h
  (h 0).pair ((h 1).pair (((h 2).pair (h 3)).pair (h 4)))

/-! ### Smoothing -/

section Frost
variable (hb : Batch P Q Y w P' Q' Y' s)
include hb

theorem smooth_in [TransferTheory] [FilterTheory] {m : Hy Profile}
    (hm : Ev m.valid) :
    ∃ g : Meal K, (∀ x, Hol g (disc w x)) ∧
      ModelsOn g (fun x => filterRaw Y' (fun _ => s) m.data (row x)) univ := by
  have rate : RateZ (filterRaw Y' (fun _ => s) m.data) (univ : Set (Board K)) 0 w :=
    boxRateZ_const_iff.mp
      (filterRaw_boxRate hb.scale_reads.moderate (hb.positive.mono fun h _ => h)
        (hm.mono fun h => h.1) (fun _ => hb.width.2)
        (fun _ _ _ _ _ _ => .of_le (.of_forall (norm_nonneg _))
          (hm.mono fun h => stepR_zero.symm ▸ h.2 _)))
  let b := shadowZ (Board K) (Output K) (filterRaw Y' (fun _ => s) m.data)
  exact ⟨fun x => b (row x),
    fun _ => (rate.mono (subset_univ _)).hol_shadowZ.comp hol_row row_disc,
    fun _ _ _ hx => rate.tame.models_shadowZ trivial (reads_row hx)⟩

omit hb [Zoom] in
def clip (v : Output ℝ) : Output ℝ := (max ‖v‖ 1)⁻¹ • v

omit hb [Zoom] in
theorem clipped (b : Board ℝ → Output ℝ) (h : Continuous b) :
    (Profile.mk (clip ∘ b)).valid := by
  constructor
  · exact ((h.norm.max continuous_const).inv₀ (fun _ => by positivity)).smul h
  · intro x
    change ‖(max _ _)⁻¹ • b x‖ ≤ 1
    have hp : 0 < max ‖b x‖ 1 := by positivity
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
    exact le_max_left _ _

theorem smooth_out [FilterTheory] {g : Meal K} {D}
    (hg : Recipe P Q Y r D g) (hr : r < w) :
    ∃ m : Hy Profile, Ev m.valid ∧
      ModelsOn g (fun x => filterRaw Y' (fun _ => s) m.data (row x)) (slab D) := by
  let H := cell ⁻¹' slab D
  have hl : LiftsOn (g ∘ cell) H :=
    hg.lifts.comp ⟨cell, fun _ _ _ hx => reads_cell hx⟩ (fun _ hx => hx)
  obtain ⟨b,hb',hc⟩ := hl.exists_continuous
  let m : Hy Profile := ⟨clip ∘ b⟩
  have hv : Ev m.valid := hc.mono fun h => clipped _ h.1
  have hm : ModelsOn (g ∘ cell) m.data H := by
    intro a ha x hx
    have ht := hb' ha hx
    exact ht.congr ((ht.size.ev_lt .one (hg.size _ ha)).mono fun h =>
      show b x = clip (b x) from by rw [clip, max_eq_right h.le, inv_one, one_smul])
  refine ⟨m,hv,?_⟩
  intro a ha x hx
  let S := box (fun _ => r) (row a)
  have hc : MapsTo cell S (disc r a) := by
    unfold S; rw [box_const]; exact cell_disc
  have hsub : S ⊆ H := fun _ hx => hg.buffer ha (hc hx)
  have hδ : s ≺[thin] stepR r := fun h =>
    hr.not_ge ((stepR_thin_iff).mp (h.trans hb.width.1))
  exact (hm.mono hsub).filtered (σ:=fun _ => s)
    ((hg.hol a ha).comp hol_cell hc) (hv.mono fun h => h.1)
    hb.huge (fun _ => hδ) mem_box_self (reads_row hx)

end Frost

/-! ### Periodizing -/

variable {g : Meal K}

def spin (P Q : K) (g : Meal K) : Meal K :=
  Moire.wrap (fun x => x.t / Q) (turnT Q)
    (Moire.wrap (fun x => x.ψ / P) (turnψ P)
      (Moire.wrap (fun x => x.θ / P) (turnθ P) g))

theorem survives (t : Label K → K) (p : Label K) (g : Meal K) {h}
    (ht : ∀ x, t (x+h) = t x) (hg : ∀ x, g (x+h) = g x) (x) :
    Moire.wrap t p g (x+h) = Moire.wrap t p g x :=
  Moire.congr _ _ _ _ _ _ _ _ (ht _) fun _ _ => by rw [add_sub_right_comm,hg]

theorem spin_loop (hp : P ≠ 0) (hq : Q ≠ 0) (x h : Label K)
    (hc : h.c = 0) (hv : h.v = 0) (hθ : IntK (h.θ/P)) (hψ : IntK (h.ψ/P)) (ht : IntK (h.t/Q)) :
    spin P Q g (x+h) = spin P Q g x := by
  have h₁ (x) : spin P Q g (x + (h.θ/P) • turnθ P) = spin P Q g x :=
    survives _ _ _ (by simp [turnθ, Label.t])
      (survives _ _ _ (by simp [turnθ, Label.ψ, Label.ang])
        (fun _ => Moire.moves _ _ _ hθ
          (by simp [turnθ, Label.θ, Label.ang, add_div, hp]))) x
  have h₂ (x) : spin P Q g (x + (h.ψ/P) • turnψ P) = spin P Q g x :=
    survives _ _ _ (by simp [turnψ, Label.t])
      (fun _ => Moire.moves _ _ _ hψ (by simp [turnψ, Label.ψ, Label.ang, add_div, hp])) x
  have h₃ (x) : spin P Q g (x + (h.t/Q) • turnT Q) = spin P Q g x :=
    Moire.moves _ _ _ ht (by simp [turnT, Label.t, add_div, hq])
  have e : h = (h.θ/P) • turnθ P + (h.ψ/P) • turnψ P + (h.t/Q) • turnT Q := by
    unfold Label.c at hc; unfold Label.v at hv
    ext <;> simp [turnθ, turnψ, turnT, Label.θ, Label.ψ, Label.ang, Label.t, hp,hq,hc,hv]
  rw [e, ← add_assoc, ← add_assoc, h₃, h₂, h₁]

theorem Recipe.spin_eq {D} (hg : Recipe P Q Y r D g) (hp : P ≠ 0) (hq : Q ≠ 0)
    {x} (hx : x ∈ slab D) : spin P Q g x = g x := by
  refine Moire.same _ _ _ (fun j hj => Moire.same _ _ _ (fun k hk =>
    Moire.same _ _ _ (fun i hi => ?_)))
  rw [sub_sub,sub_sub,sub_eq_add_neg]
  apply hg.loop x hx
  · simp [turnT,turnψ,turnθ,Label.c]
  · simpa [turnT,turnψ,turnθ,Label.θ, Label.ang,hp,neg_div] using hi.neg
  · simpa [turnT,turnψ,turnθ,Label.ψ, Label.ang,hp,neg_div] using hk.neg
  · simpa [turnT,turnψ,turnθ,Label.t,hq,neg_div] using hj.neg

theorem Batch.spin_models (hb : Batch P Q Y w P' Q' Y' s) {D} {g' : Hy (Meal ℝ)}
    (h : ModelsOn g g' (slab D)) : ModelsOn (spin P Q g) (spinR P' Q' g') (slab D) := by
  have closed (p : Label K) (hp : p.c = 0) :
      ∀ x ∈ slab D, ∀ j : K, IntK j → x - j • p ∈ slab D := by
    intro x hx j _
    change x.c - j * p.c ∈ D
    rw [hp,mul_zero,sub_zero]
    exact hx
  refine ((h.moire ?_ ?_ (closed _ rfl)).moire ?_ ?_ (closed _ rfl)).moire ?_ ?_ (closed _ rfl)
  · exact fun _ _ _ hx => hx.snd.snd.fst.fst.div hb.angle_reads hb.angle
  · exact .pair .zero (.pair .zero (.pair (.pair hb.angle_reads .zero) .zero))
  · exact fun _ _ _ hx => hx.snd.snd.fst.snd.div hb.angle_reads hb.angle
  · exact .pair .zero (.pair .zero (.pair (.pair .zero hb.angle_reads) .zero))
  · exact fun _ _ _ hx => hx.snd.snd.snd.div hb.clock_reads hb.clock
  · exact .pair .zero (.pair .zero (.pair (.pair .zero .zero) hb.clock_reads))

private theorem wrap_hol [ElemTheory] {C : K}
    (hc : Price (-w) C⁻¹) {p : Label K} {t : Label K → K}
    (ht : ∀ x, Hol t (disc w x))
    (tf : ∀ x, MapsTo t (disc w x) (disc w (t x)))
    (h : ∀ x, Hol g (disc w x)) (x) :
    Hol (Moire.wrap (fun y => t y / C) p g) (disc w x) := by
  simp_rw [div_eq_mul_inv]
  refine Moire.hol _ _ _ ((ht x).mul (.const _)) ?_ (fun _ _ => h _)
  intro y hy
  apply mem_disc.mpr
  rw [← sub_mul]
  simpa using (mem_disc.mp (tf _ hy)).mul_price hc

theorem Batch.spin_hol [ElemTheory] (hb : Batch P Q Y w P' Q' Y' s)
    (h : ∀ x, Hol g (disc w x)) : ∀ x, Hol (spin P Q g) (disc w x) :=
  wrap_hol hb.speed
    (fun _ => Hol.id.snd.snd.snd)
    (fun _ _ hy => (mem_disc.mp hy).snd.snd.snd)
    (wrap_hol hb.run
      (fun _ => Hol.id.snd.snd.fst.snd)
      (fun _ _ hy => (mem_disc.mp hy).snd.snd.fst.snd)
      (wrap_hol hb.run
        (fun _ => Hol.id.snd.snd.fst.fst)
        (fun _ _ hy => (mem_disc.mp hy).snd.snd.fst.fst)
        h))

/-! ### Blending -/

theorem Batch.blend_models (hb : Batch P Q Y w P' Q' Y' s) {D} {g' : Hy (Meal ℝ)}
    (h : ModelsOn g g' (slab D)) :
    ModelsOn (blend K.smoothTransition Y g)
      (blend Real.smoothTransition Y' g') (slab D) := by
  intro x hx x' h'
  have h₁ : Reads (g (neutral x)) (g' (neutral x')) :=
    h (by exact hx) (h'.fst.pair (.pair .zero h'.snd.snd))
  have h₂ : Reads (g (meridian x)) (g' (meridian x')) := h (by exact hx)
    (h'.fst.pair (.pair .zero (.pair (h'.snd.snd.fst.fst.pair .zero) h'.snd.snd.snd)))
  have h₃ : Reads (g (angleless x)) (g' (angleless x')) := h (by exact hx)
    (h'.fst.pair (.pair .zero (.pair (.pair .zero .zero) h'.snd.snd.snd)))
  have ha := (((hb.scale_reads.mul (h'.fst.sub
    ((Reads.ofNat 105).div (Reads.ofNat 1000) (by norm_num)))).sub
    (Reads.ofNat 2))).smoothTransition
  have hb := ((((Reads.ofNat 2407).div (Reads.ofNat 10000) (by norm_num)).sub h'.fst).mul
    (Reads.ofNat 10000)).smoothTransition
  exact hb.smul (((ha.smul h₁.fst).add ((Reads.one.sub ha).smul h₂.fst)).pair h₃.snd)

theorem Batch.blend_hol [ElemTheory] (hb : Batch P Q Y w P' Q' Y' s)
    (h : ∀ x, Hol g (disc w x)) (x) : Hol (blend K.smoothTransition Y g) (disc w x) := by
  have i : Hol (fun x => x) (disc w x) := .id
  have z : High w ((0:K) - 0) := by rw [sub_self]; exact .zero
  have h₁ : Hol (fun y => g (neutral y)) (disc w x) :=
    (h (neutral x)).comp (i.fst.pair (.pair (.const _) i.snd.snd)) (fun _ hy =>
      let e := mem_disc.mp hy
      e.fst.pair (z.pair e.snd.snd))
  have h₂ : Hol (fun y => g (meridian y)) (disc w x) :=
    (h (meridian x)).comp (i.fst.pair (.pair (.const _)
      (.pair (i.snd.snd.fst.fst.pair (.const _)) i.snd.snd.snd))) (fun _ hy =>
      let e := mem_disc.mp hy
      e.fst.pair (z.pair ((e.snd.snd.fst.fst.pair z).pair e.snd.snd.snd)))
  have h₃ : Hol (fun y => g (angleless y)) (disc w x) :=
    (h (angleless x)).comp (i.fst.pair (.pair (.const _)
      (.pair (.pair (.const _) (.const _)) i.snd.snd.snd))) (fun _ hy =>
      let e := mem_disc.mp hy
      e.fst.pair (z.pair ((z.pair z).pair e.snd.snd.snd)))
  have ha := (hol_smoothTransition (Y * (x.c - 105/1000)-2)).comp
    (((Hol.const Y).mul (i.fst.sub (.const (105/1000)))).sub (.const 2))
    (by
      intro y hy; apply mem_disc.mpr
      rw [sub_sub_sub_cancel_right, ← mul_sub, sub_sub_sub_cancel_right]
      simpa using hb.scale.mul_high (mem_disc.mp hy).fst)
  have hb := (hol_smoothTransition ((2407/10000 - x.c)*10000)).comp
    (((Hol.const (2407/10000)).sub i.fst).mul (.const 10000))
    (by
      intro y hy; apply mem_disc.mpr
      rw [← sub_mul, sub_sub_sub_cancel_left, ← neg_sub]
      simpa using ((mem_disc.mp hy).fst.mono hb.tiny.le).neg.mul_price (Price.ofNat 10000))
  exact hb.smul (((ha.smul h₁.fst).add (((Hol.const 1).sub ha).smul h₂.fst)).pair h₃.snd)

def plate (P Q Y : K) (g : Meal K) : Meal K :=
  blend K.smoothTransition Y (spin P Q g)

theorem plate_loop (hp : P ≠ 0) (hq : Q ≠ 0) (x h : Label K)
    (hc : h.c = 0) (hθ : IntK (h.θ/P)) (hψ : IntK (h.ψ/P)) (ht : IntK (h.t/Q)) :
    plate P Q Y g (x+h) = plate P Q Y g x := by
  have n : neutral (x+h) = neutral x + neutral h :=
    Prod.ext rfl (Prod.ext (zero_add _).symm rfl)
  have m : meridian (x+h) = meridian x + meridian h :=
    Prod.ext rfl (Prod.ext (zero_add _).symm
      (Prod.ext (Prod.ext rfl (zero_add _).symm) rfl))
  have a : angleless (x+h) = angleless x + angleless h :=
    Prod.ext rfl (Prod.ext (zero_add _).symm
      (Prod.ext (Prod.ext (zero_add _).symm (zero_add _).symm) rfl))
  have c : (x+h).c = x.c := by change x.c + h.c = _; rw [hc,add_zero]
  have z : IntK (0/P) := by simp
  unfold plate blend
  rw [c,n,m,a,
    spin_loop hp hq _ (neutral h) hc rfl hθ hψ ht,
    spin_loop hp hq _ (meridian h) hc rfl hθ z ht,
    spin_loop hp hq _ (angleless h) hc rfl z z ht]

theorem Batch.served [ElemTheory] (hb : Batch P Q Y w P' Q' Y' s)
    (h : ∀ x, Hol g (disc w x)) : Served P Q Y w (plate P Q Y g) where
  hol := hb.blend_hol (hb.spin_hol h)
  loop := plate_loop hb.angle hb.clock
  toric _ _ _ := rfl
  axial x hx ψ := by
    have h : K.smoothTransition (Y * (x.c - 105/1000) - 2) = 0 :=
      K.smoothTransition.zero_of_nonpos (by
        linarith only [mul_le_mul_of_nonneg_left hx hb.pos.le,mul_inv_cancel₀ hb.pos.ne'])
    simp only [plate,blend,show (x.atAng x.θ ψ).c = x.c from rfl,h,zero_smul]
    rfl
  top x hx := by
    have h : K.smoothTransition ((2407/10000-x.c)*10000) = 0 :=
      K.smoothTransition.zero_of_nonpos (by linarith only [hx])
    simp only [plate,blend,h,zero_smul]

theorem Recipe.neutral_eq {D} (hg : Recipe P Q Y r D g) {x} (hx : x ∈ slab D) :
    g (neutral x) = g x := by
  let h : Label K := (0,-x.v,(0,0),0)
  have e : neutral x = x + h := by
    ext <;> simp [neutral,Label.atV,h, Label.c, Label.v]
  rw [e]
  apply hg.loop x hx h rfl
  · change IntK (0 / _); simp
  · change IntK (0 / _); simp
  · change IntK (0 / _); simp

theorem Recipe.blend_eq {D} (hg : Recipe P Q Y r D g) (hy : 0 < Y)
    {x} (hx : x ∈ slab D) :
    blend K.smoothTransition Y g x = g x := by
  have hn : neutral x ∈ slab D := hx
  let a := K.smoothTransition (Y * (x.c - 105/1000)-2)
  have hm :
      (a • (g (neutral x)).1 + (1-a) • (g (meridian x)).1,
        (g (angleless x)).2) = g (neutral x) := by
    refine Prod.ext ?_ (hg.toric _ hn 0 0)
    change _ • _ + _ • _ = _
    rcases le_total x.c (0.105 + 3 * Y⁻¹) with h|h
    · have e : (g (meridian x)).1 = _ := hg.axial _ hn h 0
      rw [e, ← add_smul,add_sub_cancel,one_smul]
    · have e : a = 1 := K.smoothTransition.one_of_one_le (by
        linarith only [mul_le_mul_of_nonneg_left h hy.le,mul_inv_cancel₀ hy.ne'])
      rw [e,sub_self,one_smul,zero_smul,add_zero]
  unfold blend; dsimp only
  rw [hm,hg.neutral_eq hx]
  rcases le_total 0.2406 x.c with h|h
  · rw [hg.top _ hx h,smul_zero]
  · rw [K.smoothTransition.one_of_one_le (by linarith only [h]),one_smul]

public section

/-! ## Serving and ordering -/

variable [FilterTheory]

theorem Batch.serve [TransferTheory] [ElemTheory]
    (hb : Batch P Q Y w P' Q' Y' s) {m : Hy Profile} (hm : Ev m.valid) :
    ∃ g, Served P Q Y w g ∧ ModelsOn g (dish P' Q' Y' s m) univ := by
  obtain ⟨g,hh,h⟩ := smooth_in hb hm
  exact ⟨plate P Q Y g,hb.served hh,hb.blend_models (hb.spin_models (D:=univ) h)⟩

theorem Batch.order (hb : Batch P Q Y w P' Q' Y' s)
    {D} (hg : Recipe P Q Y r D g) (hr : r < w) :
    ∃ m : Hy Profile, Ev m.valid ∧ ModelsOn g (dish P' Q' Y' s m) (slab D) := by
  obtain ⟨m,hm,h⟩ := smooth_out hb hg hr
  have h := (hb.spin_models h).congr (fun _ => hg.spin_eq hb.angle hb.clock)
  exact ⟨m,hm,(hb.blend_models h).congr (fun _ => hg.blend_eq hb.pos)⟩

end

end Cook
end

@[expose] public section

/-! # Raw criterion and contracts -/

open ZoomCalc Ultra Set

/-! ## Raw data -/

variable [Request] [Design] [Forecast]

/-- Data supplying a graph, base tune, and marker at phase-space
arguments (in cylinder coordinates). -/
structure Blank where
  y : Almanac ℝ
  peak : ℝ
  cap : ℝ
  tune : Label ℝ → ℝ
  g : Cylinder ℝ → ℝ
  m : ℝ × Cylinder ℝ → ℝ

namespace Blank
variable (s : Blank)

abbrev f := s.y.time.inherited

/-- Choose profile data; try serving them as gauge and frequency
correction, then perform tests. -/
def meal (b : Cook.Profile) :=
  Cook.dish (2*Real.pi) (2*Real.pi / s.f) s.y.X (s.y.X⁻¹ ^ c 84) b

/-- Derivatives taken with this infinitesimal step. It is a good
scale both for low diagnostics on the gauge and for higher-level ones
(probing the graph after transformation). -/
abbrev h := s.y.X⁻¹ ^ c 132

variable (b : Cook.Profile)

def C (x) := (s.meal b x).1
def r (x) := (s.meal b x).2

def low (x) (n) (v) :=
  ‖(Render.iterZ s.h n (s.C b) x v, Render.iterZ s.h n (s.r b) x v)‖

def u (z : Cylinder ℝ) := z.2.1 - (s.C b z.1).2.2

def diff (z : Cylinder ℝ) (v) :=
  let j := Render.difZ s.h (s.C b) z.1 v
  j.1 + j.2.1 * s.u b z + j.2.2 * z.2.2

def scale (z) := 1 + s.diff b z Label.dθ

def source (z : Cylinder ℝ) : Cylinder ℝ :=
  (z.1.atC ((z.1.c - s.diff b z Label.dψ) / s.scale b z), s.u b z,
    (z.2.2 + (s.C b z.1).2.1) / s.scale b z)

def mark (x θ) := s.m (θ,s.source b (x,0))

def push (z) := s.diff b z Label.dt + s.scale b z * s.g (s.source b z)

def slope (z) :=
  (Render.difZ s.h (s.push b) z (0,1,0),Render.difZ s.h (s.push b) z (0,0,1))

def residual (x) :=
  ‖(s.push b (x,0),s.slope b (x,0)) - (s.tune x + s.r b x,0)‖

def offset (x) :=
  let h := Render.difZ s.h (s.slope b) (x,0)
  ‖(((h (0,1,0)).1,(h (0,0,1)).1),((h (0,1,0)).2,(h (0,0,1)).2)) -
    (Real.sqrt 27)⁻¹ • ((-1/3,0),(0,3))‖

def fresh (x) := ‖(s.C b x,s.r b x)‖
def anchor (x : Label ℝ) := |(s.C b (x.atAng (Real.pi/2) 0)).1|

/-- Samples queried for the criterion. -/
def test (x : Label ℝ) (θ : ℝ) : Prop :=
  ‖(x,θ)‖ ≤ 10 + 10/s.f ∧
    x.c ∈ Icc (0.094 - 2*s.y.X⁻¹) (0.2409 + 2*s.y.X⁻¹)

def precision := s.y.X⁻¹ ^ (s.y.page.ratio * s.y.page.v 234.8)

def Honest : Prop :=
  ∀ x θ, s.test x θ →
    (∀ n : Fin 3, ∀ v, ‖v‖ ≤ 1 → s.low b x n.val v ≤ s.cap - s.y.X⁻¹) ∧
    s.offset b x ≤ 1e-12 - s.y.X⁻¹ ∧
    s.residual b x ≤ s.precision ∧
    (x.c ≤ 0.105 + 2*s.y.X⁻¹ → s.mark b x θ ≤ 0.01) ∧
    (|s.peak-x.c| ≤ 54*s.y.width.wide →
      s.fresh b x ≤ s.y.X⁻¹ ^ c 130 ∧ s.anchor b x ≤ s.precision)

/-- The journal criterion. -/
def Good : Prop := ∃ b, b.valid ∧ s.Honest b

end Blank

/-! ## At a zoom -/

variable [Block] [Zoom] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Wave

variable (a : Wave)

/-- The domain for writing the next journal. -/
def shelf : Set K :=
  {v | ∃ u ∈ Icc (0.094 - 2*a.y.X⁻¹) (0.2409 + 2*a.y.X⁻¹),
    v ∈ disc (a.y.x * c 80) u}

abbrev shelfBand : Set K := Icc 0.0939 0.24091
abbrev spinT := 2*K.pi / a.y.time.inherited

/-- Common circumstances for reading and writing. -/
structure Paper (g : Graph) (m : K × Cylinder K → K) (s : Hy Blank) : Prop where
  valid : a.Valid
  offer : a.Offered g
  link : a.y.toAlmanac.Link s.y
  peak : Reads a.peak s.peak
  cap : Reads (a.d 640) s.cap
  tune : ModelsOn a.tune s.tune (slab shelfBand)
  graph : ModelsOn g s.g a.tube
  marker : ModelsOn m s.m (univ ×ˢ a.tube)
  tone : ∀ x ∈ slab shelfBand, ∀ h, a.Loop h → a.tune (x+h) = a.tune x
  loop : ∀ z ∈ a.tube, ∀ h, a.Loop h → ∀ θ τ, IntK (τ/(2*K.pi)) →
    m (θ+τ,(z.1+h,z.2)) = m (θ,z)

/-- Obtained by reading. -/
structure Record (g : Graph) (m : K × Cylinder K → K) (C : Gauge) (r : Note) : Prop where
  book : a.Book g C r (a.w 10) a.E a.y.X⁻¹
  top : ∀ x ∈ slab a.core, 0.2407 ≤ x.c → C x = 0 ∧ r x = 0
  marked : ∀ x ∈ slab a.core, x.c ∈ a.axis →
    ∀ θ, m (θ,C.source (x,0)) ≤ 0.01

/-- To write the journal. -/
structure Certificate (g : Graph) (m : K × Cylinder K → K) (C : Gauge) (r : Note) : Prop where
  recipe : Cook.Recipe (2*K.pi) a.spinT a.y.X (a.y.x * c 80) a.shelf (fun x => (C x,r x))
  low : ∀ x ∈ slab a.shelf, a.low C r (2*a.y.X⁻¹) x
  jet : ∀ x ∈ slab a.shelf, (C.push g).jet x = (a.tune x + r x,0)
  tame : ∀ x ∈ slab a.shelf, tame (C.push g) (2*a.y.X⁻¹) x
  fresh : ∀ x ∈ slab a.shelf, |a.D x.c| ≤ 54*a.δ → High a.N (C x,r x) ∧ C.anchored x
  marked : ∀ x ∈ slab a.shelf, x.c ≤ 0.105 + 2*a.y.X⁻¹ → ∀ θ, m (θ,C.source (x,0)) = 0

/-! ## Arithmetic and renderers -/

abbrev accuracy := a.y.X⁻¹ ^ (a.y.page.ratio * a.y.page.v 234.8)

omit [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] in
theorem buffer_shelf : Buffered (a.y.x*c 80) a.shelf :=
  fun _ ⟨u,hu,h⟩ _ hy => ⟨u,hu,disc_eq h ▸ hy⟩

variable {a} {g : Graph} {m : K × Cylinder K → K} {s : Hy Blank}

namespace Valid
variable (h : a.Valid)
include h

theorem shelf_band : a.shelf ⊆ shelfBand := by
  rintro y ⟨u, ⟨lo,hi⟩, hy⟩
  have d : |y-u| ≤ 1e-8 := by kgrow [hy,a.y.pos]
  rw [shelfBand,mem_Icc]
  kgrow [d,lo,hi,h.x_small]

theorem core_band : a.core ⊆ shelfBand :=
  h.core_mem.trans (Icc_subset_Icc (by norm_num) (by norm_num))

theorem open_core {x} (hx : x ∈ a.core) :
    0.094 - 2*a.y.X⁻¹ < x ∧ x < 0.2409 + 2*a.y.X⁻¹ := by
  obtain ⟨u, ⟨lo,hi⟩, hu⟩ := hx
  have d : |x-u| < a.y.X⁻¹ := by kgrow [hu,h.X.low,h.X.pos,a.y.pos]
  kgrow [d,lo,hi]

theorem open_axis {x} (hx : x ∈ a.axis) : x < 0.105 + 2*a.y.X⁻¹ := by
  obtain ⟨u,hi,hu⟩ := hx
  rw [mem_Iic] at hi
  have d : x-u < a.y.X⁻¹ := by kgrow [hu,h.X.low,h.X.pos,a.y.pos]
  kgrow [d,hi]

theorem accuracy : Calendar.Stamp a.E a.accuracy := by
  unfold E Slip.f; rw [mul_assoc, ← Nat.cast_mul]; exact h.X.pow _

theorem Y_pos : 0 < a.y.X := inv_pos.mp h.X.pos

theorem Y_huge (c : ℝ) : K.real c < a.y.X := by
  have : Low (-a.y.x) a.y.X := by simpa using h.X.inv.low
  kgrow [this,h.Y_pos,a.y.pos,Price.real c]

end Valid

namespace Paper
variable (h : a.Paper g m s)
include h

theorem inv : Reads a.y.X⁻¹ s.y.X⁻¹ := h.link.X.inv h.valid.Y_pos.ne'

theorem precision : Reads a.accuracy s.precision :=
  (h.inv.pow _).congr (h.link.page.mono fun e => by unfold Blank.precision; rw [e])

theorem batch :
    Cook.Batch (2*K.pi) a.spinT a.y.X (a.y.x*c 84)
      (2*Real.pi) (2*Real.pi / s.f) s.y.X (s.y.X⁻¹ ^ c 84) := by
  have ha := h.valid
  have hp : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  have hf := ha.timing.inherited_pos
  have hpi := (Reads.ofNat 2).mul (.real Real.pi)
  exact
    { angle := hp.ne'
      clock := (div_pos hp hf).ne'
      pos := ha.Y_pos
      huge := fun c => (Reads.real c).ev_lt h.link.X (ha.Y_huge c)
      tiny := by eprice [a.y.pos]
      run := by kgrow [a.y.pos]
      speed := by unfold spinT; kgrow [a.y.pos,ha.timing.inherited_price]
      scale := by
        have he : Price (-a.y.x) a.y.X := by simpa using ha.X.inv.price
        exact he.mono (by eprice [a.y.pos])
      angle_reads := hpi
      clock_reads := hpi.div h.link.time.inherited hf.ne'
      scale_reads := h.link.X
      positive := Reads.zero.ev_lt (h.inv.pow _) (ha.X.pow _).pos
      width := (h.inv.pow _).exactPrice_iff.mp (ha.X.pow _).exactPrice }

end Paper

/-! ### Renderer assumptions -/

variable (a)

/-- Gauge functions with their models on a slab (`D` will be the
shelf or core). -/
structure Print (C : Gauge) (r : Note) (s : Hy Blank) (b : Hy Cook.Profile)
    (D : Set K) : Prop where
  band : D ⊆ shelfBand
  buffer : Buffered (a.w 10) (slab D)
  hol : ∀ x ∈ slab D, Hol C (disc (a.w 10) x)
  rent : ∀ x ∈ slab D, Hol r (disc (a.w 10) x)
  C_models : ModelsOn C (s.C b) (slab D)
  r_models : ModelsOn r (s.r b) (slab D)

/-- The disc used for probing. -/
abbrev spot (x : Label K) : Set (Cylinder K) := disc (a.y.x*c 132) (x,0)

/-- Regularity once low tests pass; stated separately since it
doesn't involve models. -/
structure Path (g : Graph) (C : Gauge) (x : Label K) : Prop where
  scale : ∀ z ∈ a.spot x, C.scale z ≠ 0
  tube : MapsTo C.source (a.spot x) a.tube
  push : Hol (C.push g) (a.spot x)

/-- A disc fact used in the journal proof (will verify with the
engine). -/
def Charts : Prop :=
  ∀ ⦃g C r D⦄, a.Offered g → D ⊆ shelfBand → Buffered (a.w 10) (slab D) →
    Paid (a.w 10) (slab D) C → (∀ x ∈ slab D, a.low C r a.y.X⁻¹ x) →
    ∀ x ∈ slab D, a.Path g C x

variable {a} {C : Gauge} {r : Note} {b : Hy Cook.Profile} {D : Set K}

omit [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] in
theorem Print.paid (p : a.Print C r s b D) :
    Paid (a.w 10) (slab D) C := .mk ⟨_,p.C_models⟩ p.hol

omit [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] in
theorem Print.paid_r (p : a.Print C r s b D) :
    Paid (a.w 10) (slab D) r := .mk ⟨_,p.r_models⟩ p.rent

namespace Paper

variable (h : a.Paper g m s)
include h

theorem step : Reads (a.y.X⁻¹ ^ c 132) s.h := h.inv.pow _
theorem cost : ExactPrice (a.y.x*c 132) (a.y.X⁻¹ ^ c 132) :=
  (h.valid.X.pow _).exactPrice
section
omit [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] h

theorem pos : 0 < a.y.x*c 132 := by eprice [a.y.pos]
theorem thin : a.w 10 ≤ a.y.x*c 132 := by eprice [a.y.pos]

end

variable [TransferTheory] [FilterTheory]
variable (p : a.Print C r s b D)
include p
variable {x : Label K} {x' : Hy (Label ℝ)}

theorem reads_low (hx : x ∈ slab D) (hx' : Reads x x')
    {n : ℕ} {v : Fin n → Label K} {v' : Hy (Fin n → Label ℝ)} (hv : Reads v v') :
    Reads (Cart.size (iterZ n C x v,iterZ n r x v)) (s.low b x' n v') :=
  let m := (p.C_models.mono (p.buffer hx)).render_iterZ
    (p.hol _ hx) h.step h.cost pos thin hx' hv
  let m' := (p.r_models.mono (p.buffer hx)).render_iterZ
    (p.rent _ hx) h.step h.cost pos thin hx' hv
  (m.pair m').size

theorem run (hx : x ∈ slab D) (path : a.Path g C x)
    {z} (hz : z ∈ a.spot x) {z' : Hy (Cylinder ℝ)} (hz' : Reads z z') :
    Reads (C.source z) (s.source b z') ∧ Reads (C.push g z) (s.push b z') := by
  have h₁ := p.buffer hx (disc_anti thin (mem_disc.mpr (mem_disc.mp hz).fst))
  have hC := p.C_models h₁ hz'.fst
  have hu := hz'.snd.fst.sub hC.snd.snd
  have hd {v} {v' : Hy (Label ℝ)} (hv : Reads v v') :
      Reads (C.diff z v) (s.diff b z' v') :=
    let hh := (p.C_models.mono (p.buffer h₁)).render_difZ
      (p.hol _ h₁) h.step h.cost pos thin hz'.fst hv
    (hh.fst.add (hh.snd.fst.mul hu)).add (hh.snd.snd.mul hz'.snd.snd)
  have dθ := hd (.pair .zero (.pair .zero (.pair (.pair .one .zero) .zero)))
  have dψ := hd (.pair .zero (.pair .zero (.pair (.pair .zero .one) .zero)))
  have dt := hd (.pair .zero (.pair .zero (.pair (.pair .zero .zero) .one)))
  have scale := Reads.one.add dθ
  have hn := path.scale z hz
  have source : Reads (C.source z) (s.source b z') :=
    .pair (((hz'.fst.fst.sub dψ).div scale hn).pair hz'.fst.snd)
      (hu.pair ((hz'.snd.snd.add hC.snd.fst).div scale hn))
  exact ⟨source,dt.add (scale.mul (h.graph (path.tube hz) source))⟩

variable {θ : K} {θ' : Hy ℝ}

/-- Read all remaining diagnostics. -/
theorem render [ArcTheory] (hx : x ∈ slab D) (path : a.Path g C x)
    (hx' : Reads x x') (ht : Reads θ θ') :
    Reads (Cart.size ((C.push g).hess x - NM.diag)) (s.offset b x') ∧
    Reads (Cart.size ((C.push g).jet x - (a.tune x + r x,0))) (s.residual b x') ∧
    Reads (m (θ,C.source (x,0))) (s.mark b x' θ') ∧
    Reads (Cart.size (C x,r x)) (s.fresh b x') ∧
    Reads |C.a x.anchor| (s.anchor b x') := by
  have push : ModelsOn (C.push g) (s.push b) (a.spot x) :=
    fun _ hz _ hz' => (h.run p hx path hz hz').2
  have du : Reads Cylinder.du (0,1,0) := .pair .zero (.pair .one .zero)
  have dp : Reads Cylinder.dp (0,0,1) := .pair .zero (.pair .zero .one)
  have slope : ModelsOn (C.push g).slope (s.slope b) (a.spot x) := by
    intro z hz z' hz'
    have d {v} {v' : Hy (Cylinder ℝ)} (hv : Reads v v') :=
      (push.mono (by rw [disc_eq hz])).render_difZ
        (path.push.center hz) h.step h.cost pos le_rfl hz' hv
    exact (d du).pair (d dp)
  have hz : (x,0) ∈ a.spot x := mem_disc_self
  have hz' : Reads ((x,0) : Cylinder K) (x',0) := hx'.pair .zero
  refine ⟨?_,?_,?_,?_,?_⟩
  · have sh : Hol (C.push g).slope (a.spot x) :=
      (path.push.hol_difZ_const (.disc ..) _).pair (path.push.hol_difZ_const (.disc ..) _)
    have hu := slope.render_difZ sh h.step h.cost pos le_rfl hz' du
    have hp := slope.render_difZ sh h.step h.cost pos le_rfl hz' dp
    have diag : Reads NM.diag ((Real.sqrt 27)⁻¹ • ((-1/3,0),(0,3))) :=
      ((Reads.ofNat 27).sqrt.inv (K.sqrt_pos.mpr (by norm_num)).ne').smul
        (.pair (.pair (Reads.one.neg.div (Reads.ofNat 3) (by norm_num)) .zero)
          (.pair .zero (Reads.ofNat 3)))
    exact (((hu.fst.pair hp.fst).pair (hu.snd.pair hp.snd)).sub diag).size
  · exact (((push hz hz').pair (slope hz hz')).sub
      (((h.tune (p.band hx) hx').add (p.r_models hx hx')).pair .zero)).size
  · have hp : (θ,C.source (x,0)) ∈ univ ×ˢ a.tube := ⟨trivial,path.tube hz⟩
    exact h.marker hp (ht.pair (h.run p hx path hz hz').1)
  · exact ((p.C_models hx hx').pair (p.r_models hx hx')).size
  · have a : Reads x.anchor (x'.atAng (Real.pi/2) 0) :=
      hx'.fst.pair (hx'.snd.fst.pair (.pair
        (((Reads.real _).div (Reads.ofNat 2) (by norm_num)).pair .zero) hx'.snd.snd.snd))
    exact (p.C_models (show x.anchor ∈ slab D from hx) a).fst.abs

end Paper

end Wave

end

/-! # Writing and reading the journal -/

open ZoomCalc Ultra Set Filter

section

variable [Zoom]

/-! ## Normal slots -/

lemma normal_dif {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f g : Cylinder K → A} {w : ℝ} {x y}
    (h : ∀ n ∈ disc w 0, f (x,n) = g (y,n)) {n} (hn : n ∈ disc w 0) (v) :
    difZ f (x,n) (0,v) = difZ g (y,n) (0,v) := by
  apply difZ_congr_line
  filter_upwards [(limZ_line n v).tendsto.eventually_mem (disc_mem_nhdsZ w)] with t ht
  change f (x + t • 0,n+_) = g (y + t • 0,n+_)
  rw [smul_zero,add_zero,add_zero]
  exact h _ (disc_eq hn ▸ ht)

public theorem Graph.normal {f g : Graph} {w : ℝ} {x y}
    (h : ∀ n ∈ disc w 0, f (x,n) = g (y,n)) :
    f.jet x = g.jet y ∧ f.hess x = g.hess y := by
  have hs (n) (hn : n ∈ disc w 0) : f.slope (x,n) = g.slope (y,n) :=
    Prod.ext (normal_dif h hn _) (normal_dif h hn _)
  refine ⟨Prod.ext (h _ mem_disc_self) (hs _ mem_disc_self),?_⟩
  simp only [hess,Cylinder.du,Cylinder.dp,normal_dif hs mem_disc_self]

/-- Equality on a `v`-slice makes mixed-slot lifts agree. -/
public theorem Gauge.glide {C C' : Gauge} (x h : Label K)
    (hc : h.c = 0) (he : ∀ y : Label K, y.v = x.v → C' (y+h) = C y) (n) :
    C'.source (x+h,n) = ((C.source (x,n)).1+h,(C.source (x,n)).2) ∧
    C'.scale (x+h,n) = C.scale (x,n) ∧
    C'.diff (x+h,n) Label.dt = C.diff (x,n) Label.dt := by
  have ehe := he x rfl
  have eu : C'.u (x+h,n) = C.u (x,n) := by simp only [u,d,ehe]
  have diff' (v : Label K) (hv : v.v = 0) : C'.diff (x+h,n) v = C.diff (x,n) v := by
    have e : difZ C' (x+h) v = difZ C x v := by
      apply difZ_congr_line
      refine .of_forall fun t => ?_
      rw [add_right_comm]
      exact he _ (by change x.v + t * v.v = _; rw [hv,mul_zero,add_zero])
    simp only [diff,eu,e]
  have escale : C'.scale (x+h,n) = C.scale (x,n) :=
    congrArg (1+·) (diff' _ rfl)
  refine ⟨?_,escale,diff' _ rfl⟩
  simp only [source, eu, escale, diff' Label.dψ rfl, b, ehe]
  exact Prod.ext (Prod.ext (by simp [Label.atC,Label.c,show h.1 = 0 from hc]) rfl) rfl

/-! ## Size -/

namespace File

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

public theorem pair_size [GenericAPI.SizeTheory]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (z : A × B) : Cart.size z = max (Cart.size z.1) (Cart.size z.2) := by
  apply eq_of_forall_ge_iff
  intro r
  rw [max_le_iff,Cart.size_le_iff,Cart.size_le_iff,Cart.size_le_iff]
  exact ⟨fun h => ⟨⟨h.1,fun i => h.2 (.inl i)⟩,h.1,fun i => h.2 (.inr i)⟩,fun h =>
    ⟨h.1.1,by rintro (i|i); exact h.1.2 i; exact h.2.2 i⟩⟩

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Reps A R] [RepsCart A R] [HasSupNorm A R]

lemma size_extract {r : K} {B : Hy ℝ} (h : Reads r B) {x : Hy R} (hx : Ev (‖x‖ ≤ B)) :
    ∃ a : A, Reads a x ∧ Cart.size a ≤ r :=
  let ⟨a,ha⟩ := (h.moderate.of_bound (.of_le (.of_forall (norm_nonneg _)) hx)).exists_norm_value (A:=A)
  ⟨a,ha,ha.size.le h hx⟩

lemma size_send {a : A} (ha : Cart.size a ≤ 1) : ∃ x : Hy R, Reads a x ∧ Ev (‖x‖ ≤ 1) := by
  obtain ⟨x,hx⟩ := exists_reads a
  have h := hx.size.max .one
  rw [max_eq_right ha] at h
  have h' := (h.inv one_ne_zero).smul hx
  rw [inv_one,one_smul] at h'
  refine ⟨_,h',.of_forall ?_⟩
  intro
  have hp : 0 < max ‖x‖ 1 := by positivity
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
  exact le_max_left _ _

section
open OfScientific
lemma dec (m s e) : Reads (ofScientific m s e : K) (ofScientific m s e) := by
  have h := Reads.real (ofScientific m s e : ℚ)
  rw [map_ratCast] at h
  simpa only [Rat.cast_ofScientific] using h
lemma eps : Reads (0.01 : K) 0.01 := dec ..
end
end File
end

namespace Wave

variable [Request] [Design] [Forecast]
variable [Block] [Zoom] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]
variable {a : Wave} {g : Graph} {m : K × Cylinder K → K} {s : Hy Blank}
variable {C : Gauge} {r : Note} {b : Hy Cook.Profile}

namespace Paper
open File
variable (h : a.Paper g m s)
include h

/-! ## Reading constants -/

def limit (a : Wave) := 10 + 10/a.y.time.inherited

lemma range : Reads (limit a) (10 + 10/s.f) :=
  (Reads.ofNat 10).add ((Reads.ofNat 10).div h.link.time.inherited h.valid.timing.inherited_pos.ne')

lemma left : Reads (0.094 - 2*a.y.X⁻¹) (0.094 - 2*s.y.X⁻¹) :=
  Reads.sub (dec ..) ((Reads.ofNat 2).mul h.inv)

lemma right : Reads (0.2409 + 2*a.y.X⁻¹) (0.2409 + 2*s.y.X⁻¹) :=
  (dec ..).add ((Reads.ofNat 2).mul h.inv)

lemma neck : Reads (0.105 + 2*a.y.X⁻¹) (0.105 + 2*s.y.X⁻¹) :=
  (dec ..).add ((Reads.ofNat 2).mul h.inv)

lemma ridge : Reads (54*a.δ) (54*s.y.width.wide) :=
  (Reads.ofNat 54).mul h.link.width.wide

lemma margin : Reads (1e-12 - a.y.X⁻¹) (1e-12 - s.y.X⁻¹) :=
  (dec ..).sub h.inv

/-! ## Writing -/

lemma publish [FilterTheory] (c : a.Certificate g m C r) :
    ∃ b : Hy Cook.Profile, Ev b.valid ∧ a.Print C r s b a.shelf := by
  have h₁ : a.y.x * Design.c 80 ≤ a.w 10 := by eprice [a.y.pos]
  obtain ⟨b,hb,hm⟩ := h.batch.order c.recipe (by eprice [a.y.pos])
  have hm : ModelsOn (fun x => (C x,r x)) (s.meal b) (slab a.shelf) := hm
  exact ⟨b,hb,{
    band := h.valid.shelf_band
    buffer := c.recipe.buffer.weaken h₁
    hol := fun _ hx => (c.recipe.hol _ hx).fst.mono (disc_anti h₁)
    rent := fun _ hx => (c.recipe.hol _ hx).snd.mono (disc_anti h₁)
    C_models := fun _ hx _ hx' => (hm hx hx').fst
    r_models := fun _ hx _ hx' => (hm hx hx').snd
  }⟩

variable [TransferTheory] [ArcTheory] [FilterTheory] [GenericAPI.SizeTheory]

public theorem write (charts : a.Charts) (cert : a.Certificate g m C r) :
    Ev s.Good := by
  obtain ⟨b,hb,p⟩ := h.publish cert
  have margin : a.y.X⁻¹ < 2*a.y.X⁻¹ := by kgrow [h.valid.X.pos]
  have path := charts h.offer p.band p.buffer p.paid (r:=r) (fun _ hx j hj v hv =>
    (cert.low _ hx j hj v hv).trans (sub_le_sub_left margin.le _))
  refine ev_exists.mpr ⟨b,hb.and (ev_forall.mpr fun x' => ev_forall.mpr fun θ' =>
    ev_imp.mpr fun test => ?_)⟩
  obtain ⟨⟨x,θ⟩,hxθ,_⟩ := size_extract (A:=Label K × K) h.range
    (x:=(x',θ')) (test.mono (fun t => t.1))
  have hx' : Reads x x' := hxθ.fst
  have hc : Reads x.c x'.c := hx'.fst
  have hx : x ∈ slab a.shelf := ⟨x.c,
    ⟨h.left.le hc (test.mono fun t => t.2.1),hc.le h.right (test.mono fun t => t.2.2)⟩,
    mem_disc_self⟩
  obtain ⟨hO,hR,hM,hF,hA⟩ := h.render p hx (path _ hx) hx' hxθ.snd
  refine Ev.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))
  · refine eventually_all.mpr fun j => ev_forall.mpr fun v' => ev_imp.mpr fun hv' => ?_
    obtain ⟨v,rv,hv⟩ := size_extract (A:=Fin j.val → Label K) Reads.one hv'
    have low := cert.low _ hx j (by omega) v hv
    exact ((h.reads_low p hx hx' rv).ev_lt (h.cap.sub h.inv)
      (low.trans_lt (sub_lt_sub_left margin _))).mono fun t => t.le
  · exact (hO.ev_lt h.margin ((cert.tame _ hx).trans_lt
      (sub_lt_sub_left margin _))).mono fun t => t.le
  · refine (hR.ev_lt h.precision ?_).mono fun t => t.le
    rw [cert.jet _ hx,sub_self,Cart.size_zero]
    exact h.valid.accuracy.pos
  · refine ev_imp.mpr fun hm => (hM.ev_lt eps ?_).mono fun t => t.le
    rw [cert.marked _ hx (hc.le h.neck hm) θ]; norm_num
  · refine ev_imp.mpr fun hh => ?_
    obtain ⟨fresh,anch⟩ := cert.fresh _ hx ((h.peak.sub hc).abs.le h.ridge hh)
    refine Ev.and ((hF.ev_lt (h.inv.pow _) ?_).mono fun t => t.le)
      ((hA.ev_lt h.precision ?_).mono fun t => t.le)
    · have hs := h.valid.X.pow (Design.c 130)
      simpa only [abs_of_pos hs.pos,abs_of_nonneg (Cart.size_nonneg _)] using
        (Cart.high_size.mpr fresh).abs_lt hs.low
    · rw [anch,abs_zero]
      exact h.valid.accuracy.pos

end Paper

/-! ## Reading -/

open File

structure Edition (a : Wave) (C : Gauge) (r : Note) (s : Hy Blank) (b : Hy Cook.Profile)
    : Prop where
  print : a.Print C r s b a.core
  served : Cook.Served (2*K.pi) a.spinT a.y.X (a.y.x*c 84) (fun x => (C x,r x))
  honest : Ev (s.Honest b)

def Small (a : Wave) (x : Label K) (θ : K) : Prop :=
  Cart.size (x,θ) < Paper.limit a

section
omit [Block] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Edition

lemma loop (f : Edition a C r s b) {k} (hk : a.Loop k) (x : Label K) :
    C (x+k) = C x ∧ r (x+k) = r x := by
  have ht : IntK (k.t/a.spinT) := by
    rw [spinT,div_div_eq_mul_div,mul_comm k.t]
    exact hk.round.fast
  exact Prod.mk.inj (f.served.loop x k hk.c hk.θ hk.ψ ht)

lemma loop_anchor (f : Edition a C r s b) {k} (hk : a.Loop k) (x : Label K) :
    C ((x+k).anchor) = C x.anchor := by
  let j := k.atAng 0 0
  have hz : IntK (0/(2*K.pi)) := by simp
  have hj : a.Loop j := ⟨hk.c,hz,hz,hk.round⟩
  rw [← (f.loop hj x.anchor).1]
  congr 1
  simp [Label.anchor,Label.atAng,j,Label.v,Label.t]

end Edition
end

namespace Paper

variable (h : a.Paper g m s)
include h

lemma edition [FilterTheory] [TransferTheory] [ElemTheory] (hs : Ev s.Good) :
    ∃ C r b, Edition a C r s b := by
  obtain ⟨b,hb⟩ := ev_exists.mp hs
  obtain ⟨f,hf,mf⟩ := h.batch.serve (hb.mono fun t => t.1)
  have mf : ModelsOn f (s.meal b) univ := mf
  have ht : a.y.x * c 84 ≤ a.w 10 := by eprice [a.y.pos]
  refine ⟨fun x => (f x).1,fun x => (f x).2,b,?_,hf,hb.mono (fun t => t.2)⟩
  exact
    { band := h.valid.core_band
      buffer := a.buffer_core.slab.weaken (by eprice [a.y.pos])
      hol := fun _ _ => (hf.hol _).fst.mono (disc_anti ht)
      rent := fun _ _ => (hf.hol _).snd.mono (disc_anti ht)
      C_models := fun _ _ _ hx => (mf trivial hx).fst
      r_models := fun _ _ _ hx => (mf trivial hx).snd }

variable [GenericAPI.SizeTheory]

lemma compact {x} (hx : x ∈ slab a.core) (θ : K) :
    ∃ y ∈ slab a.core, ∃ β k τ, a.Small y β ∧ a.Loop k ∧ IntK (τ/(2*K.pi)) ∧
      x = y+k ∧ θ = β+τ := by
  have hp := h.valid.timing.inherited_pos
  have cut (t : K) : ∃ t', IntK ((t-t')/(2*K.pi)) ∧ |t'| ≤ K.pi :=
    let ⟨t',_,hh,ht,_⟩ := Round.reduce zero_lt_one 0 t 0
    ⟨t',by simpa using hh.slow,ht⟩
  obtain ⟨v,t,hr,hv,ht⟩ := Round.reduce hp a.y.time.slow x.v x.t
  obtain ⟨u,ui,hu⟩ := cut x.θ
  obtain ⟨w,wi,hw⟩ := cut x.ψ
  obtain ⟨β,bi,hβ⟩ := cut θ
  let y : Label K := (x.c,v,(u,w),t)
  refine ⟨y,hx,β,x-y,θ-β,?_,⟨sub_self _,ui,wi,hr⟩,bi,(add_sub_cancel _ _).symm,(add_sub_cancel _ _).symm⟩
  have hb : 10 < limit a := lt_add_of_pos_right _ (div_pos (by norm_num) hp)
  have hpi : K.pi < 10 := by kgrow []
  have hi := hpi.trans hb
  have hc : |x.c| < 10 := by
    obtain ⟨lo,hi⟩ := h.valid.core_mem hx
    kgrow [lo,hi]
  dsimp only [Small,y]
  simp only [pair_size, Cart.size_k,max_lt_iff]
  have : |t| < limit a :=
    ht.trans_lt ((div_lt_div_of_pos_right hpi hp).trans (lt_add_of_pos_left _ (by norm_num)))
  exact ⟨⟨hc.trans hb,hv.trans_lt hi,⟨hu.trans_lt hi,hw.trans_lt hi⟩,this⟩,hβ.trans_lt hi⟩

omit [GenericAPI.SizeTheory] in
lemma query {x θ} (hx : x ∈ slab a.core) (hs : a.Small x θ)
    {x' : Hy (Label ℝ)} {θ' : Hy ℝ} (hx' : Reads x x') (ht : Reads θ θ') :
    Ev (s.test x' θ') := by
  obtain ⟨lo,hi⟩ := h.valid.open_core hx
  filter_upwards [
    (hx'.pair ht).size.ev_lt h.range hs,
    h.left.ev_lt hx'.fst lo,
    hx'.fst.ev_lt h.right hi] with _ t l r
  exact ⟨t.le,l.le,r.le⟩

variable [TransferTheory] [FilterTheory]
variable (f : Edition a C r s b)
include f

lemma low {x} (hx : x ∈ slab a.core) : a.low C r a.y.X⁻¹ x := by
  obtain ⟨y,hy,θ,k,_,hs,hk,_,rfl,_⟩ := h.compact hx 0
  intro j hj v hv
  rw [← iterZ_add_const, ← iterZ_add_const _ r,
    funext (fun x => (f.loop hk x).1),funext (fun x => (f.loop hk x).2)]
  obtain ⟨x',hx'⟩ := exists_reads y
  obtain ⟨θ',ht⟩ := exists_reads θ
  obtain ⟨v',hv',vv⟩ := size_send hv
  apply (h.reads_low f.print hy hx' hv').le (h.cap.sub h.inv)
  filter_upwards [f.honest,h.query hy hs hx' ht,vv] with _ p h v
  exact (p _ _ h).1 ⟨j,by omega⟩ _ v

def Correct (a : Wave) (g : Graph) (m : K × Cylinder K → K) (C : Gauge) (r : Note)
    (x : Label K) (θ : K) : Prop :=
  Price a.E ((C.push g).jet x - (a.tune x + r x,0)) ∧
  tame (C.push g) a.y.X⁻¹ x ∧
  (x.c ∈ a.axis → m (θ,C.source (x,0)) ≤ 0.01) ∧
  (x.c ∈ a.ridge → Price a.N (C x,r x) ∧ Price a.E (C.a x.anchor))

lemma center [ArcTheory] {x θ} (hx : x ∈ slab a.core) (hs : a.Small x θ)
    (path : a.Path g C x) : Correct a g m C r x θ := by
  obtain ⟨x',hx'⟩ := exists_reads x
  obtain ⟨θ',ht⟩ := exists_reads θ
  obtain ⟨hO,hR,hM,hF,hA⟩ := h.render f.print hx path hx' ht
  have e := (f.honest.and (h.query hx hs hx' ht)).mono fun t => (t.1 _ _ t.2).2
  refine ⟨?_, hO.le h.margin (e.mono fun t => t.1), ?_, ?_⟩
  · exact Cart.price_size.mp (h.valid.accuracy.price.of_le (Cart.size_nonneg _)
      (hR.le h.precision (e.mono fun t => t.2.1)))
  · intro hm
    exact hM.le eps ((e.and (hx'.fst.ev_lt h.neck (h.valid.open_axis hm))).mono fun t =>
      t.1.2.2.1 t.2.le)
  · intro hr
    have hm : |a.peak-x.c| < 54*a.δ :=
      (h.valid.ridge_D hr).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) h.valid.δ.pos)
    have e' := (e.and ((h.peak.sub hx'.fst).abs.ev_lt h.ridge hm)).mono fun t =>
      t.1.2.2.2 t.2.le
    exact ⟨Cart.price_size.mp ((h.valid.X.pow _).price.of_le (Cart.size_nonneg _)
      (hF.le (h.inv.pow _) (e'.mono fun t => t.1))),
      h.valid.accuracy.price.of_abs_le
        ((hA.le h.precision (e'.mono fun t => t.2)).trans (le_abs_self _))⟩

variable [ArcTheory]

lemma every (charts : a.Charts) {x} (hx : x ∈ slab a.core) (θ) :
    Correct a g m C r x θ := by
  obtain ⟨y,hy,β,k,τ,hs,hk,ht,rfl,rfl⟩ := h.compact hx θ
  have path := charts h.offer f.print.band f.print.buffer f.print.paid (fun _ => h.low f) y hy
  have glide := Gauge.glide y k hk.c (fun y _ => (f.loop hk y).1)
  have same (n) (hn : n ∈ disc (a.y.x*c 132) 0) :
      C.push g (y+k,n) = C.push g (y,n) := by
    have hz : (y,n) ∈ a.spot y :=
      mem_disc.mpr (High.pair (by rw [sub_self]; exact .zero) (mem_disc.mp hn))
    obtain ⟨e,p,d⟩ := glide n
    unfold Gauge.push
    rw [e,p,d,h.offer.loop _ (path.tube hz) _ hk]
  obtain ⟨jet,hess⟩ := Graph.normal same
  have hc : (y+k).c = y.c := by change y.c + k.c = _; rw [hk.c,add_zero]
  unfold Correct tame Gauge.a
  rw [jet,hess,h.tone _ (h.valid.core_band hy) k hk,
    (f.loop hk y).2,(f.loop hk y).1,f.loop_anchor hk,hc,
    (glide 0).1,h.loop _ (path.tube mem_disc_self) k hk β τ ht]
  exact h.center f hy hs path

omit f

public theorem read [ElemTheory] (charts : a.Charts) (hs : Ev s.Good) :
    ∃ C r, a.Record g m C r := by
  obtain ⟨C,r,b,f⟩ := h.edition hs
  have ridge {x : Label K} (hx : x ∈ slab a.ridge) :=
    (h.every f charts (show x ∈ slab a.core from h.valid.ridge_core hx) 0).2.2.2 hx
  refine ⟨C,r,?_,fun x _ hx => Prod.mk.inj (f.served.top x hx),
    fun _ hx ha θ => (h.every f charts hx θ).2.2.1 ha⟩
  exact
    { paid := f.print.paid
      rent := f.print.paid_r
      low := fun _ => h.low f
      toric := fun x _ => f.served.toric x
      loop := fun x _ _ hk => f.loop hk x
      axis := fun x _ hx => f.served.axial x (h.valid.open_axis hx).le
      jet := fun _ hx => (h.every f charts hx 0).1
      tame := fun _ hx => (h.every f charts hx 0).2.1
      fresh := fun _ hx => (ridge hx).1
      anchor := fun _ hx => (ridge hx).2 }

end Paper

end Wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
