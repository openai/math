module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Rails
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Playing through a Station session

The iteration itself, over the zoom field (ADS `rell`, renewal
and reservation). Here we don't care how the response to any
candidate stationary source is computed, just that

* it can be used again in the wave program;
* a divergence price controls both gauge and Einstein residual;
* we can solve the repair problem with a supported source change,
  taking into account the change *also* in connection;
* relief: an independent stress solution within the polar cap of
  the reservation, when we can afford to use it.

See `Engine`. Programs are called at every step using corrections
exactly as in the manuscript strategy, rather than in e.g. an
approximate Banach space. We'll install the engine via Ell tools
afterwards.

## Part I: gears

We use the contravariant-density divergence. This has a simple dependence
on the metric (only via the Christoffel symbols, no differentiation of
the stress term there). In particular:

* divergence still preserves our regularity tests if derivatives do;
* cheapness from the residual equation on a disc also gives a gain
  for the divergence, up to the width;
* changing metric of an already cheap term is particularly inexpensive;
* the Tie repair equation works for our masks.

See ADS `rell` (contravariant reservation, corrected-divergence equation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section

open Ultra ZoomCalc

open EE.Spot Ell Cal

variable [Zoom] {w p q : ℝ} {r : Probes} {g h S T : Cloth K} {x : KV 4}

/-! ### Regularity -/

namespace Regular

private abbrev rel (w : ℝ) (r : Probes) : EE.Rel K (KV 4 → K) where
  r _ _ := Regular w r
  mono h _ := h
  add := add
  mul := mul
  neg := neg
  zero := const _
  one := const _
  half := const _

private theorem as_mat (hg : Regular w r g) :
    (rel w r).mat_pi 0 0 g :=
  hg.entry

theorem det (hg : Regular w r g) :
    Regular w r (fun x => (g x).det) :=
  (rel w r).det_pi hg.as_mat

theorem adjugate (hg : Regular w r g) :
    Regular w r (fun x => (g x).adjugate) :=
  matrix ((rel w r).adjugate_pi hg.as_mat)

theorem matInv [ArcTheory] (hg : Regular w r g) (hp : ∀ x, ExactPrice p (g x).det) :
    Regular w r (fun x => (g x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hg.det.inv hp).smul hg.adjugate

end Regular

/-- The tests allow differentiation. -/
def Tracks (w : ℝ) (r : Probes) : Prop :=
  ∀ f : KV 4 → K, Regular w r f → ∀ i, Regular w r (D i f)

namespace Tracks

theorem dm_reg (t : Tracks w r) (hg : Regular w r g) : Regular w r (dm g) :=
  .pi fun i => .matrix fun j k => t _ (hg.entry j k) i

variable [ArcTheory]

theorem christ_reg (t : Tracks w r) (hg : Warm w r g) :
    Regular w r (christ g) :=
  .pi fun i => .pi fun j => .pi fun k =>
    (Regular.rel w r).christ_pi
      (dg := 0) (dg' := dm g) (hg.toRegular.matInv hg.det_price).as_mat
      (fun l => ((t.dm_reg hg.toRegular).apply l).as_mat) i j k

theorem div_reg (t : Tracks w r) (hg : Warm w r g) (hs : Regular w r S) :
    Regular w r (divDen g S) :=
  .pi fun i =>
    (Regular.rel w r).divDen_pi
      (Γ := 0) (Γ' := christ g) (dh := 0) (dh' := dm S)
      (fun j k => (((t.christ_reg hg).apply j).apply k).apply)
      hs.as_mat (fun j => ((t.dm_reg hs).apply j).as_mat) i

end Tracks

/-! ### Connection estimate -/

def cheapRel (p : ℝ) : EE.Rel K K where
  r _ a b := Price 0 a ∧ Price 0 b ∧ Price p (a-b)
  mono h _ := h
  add ha hb := ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, by
    rw [add_sub_add_comm]; exact ha.2.2.add hb.2.2⟩
  mul {_ _ a b c d} ha hb := by
    refine ⟨by simpa using ha.1.mul hb.1, by simpa using ha.2.1.mul hb.2.1, ?_⟩
    rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
    exact ((ha.2.2.mul hb.1).mono (by simp)).add ((ha.2.1.mul hb.2.2).mono (by simp))
  neg ha := ⟨ha.1.neg, ha.2.1.neg, by rw [← neg_sub']; exact ha.2.2.neg⟩
  zero := ⟨.zero, .zero, by rw [sub_self]; exact .zero⟩
  one := ⟨.one, .one, by rw [sub_self]; exact .zero⟩
  half := by
    have e : Price 0 (EE.half : K) := by
      apply Price.of_mon
      rw [mon_zero]
      norm_num [EE.half]
    exact ⟨e,e, by rw [sub_self]; exact .zero⟩

section Matrix
variable {m : Type} [Fintype m] [DecidableEq m] {a b : Matrix m m K}

omit [Fintype m] [DecidableEq m] in
theorem cheap_mat (ha : Price 0 a) (hb : Price 0 b) (hp : Price p (a-b)) :
    (cheapRel p).mat 0 a b :=
  fun i j => ⟨ha.entry i j, hb.entry i j, hp.entry i j⟩

theorem price_mat_inv (ha : Price 0 a) (hd : ExactPrice 0 a.det) : Price 0 a⁻¹ := by
  have e := (cheapRel 0).adjugate (cheap_mat ha ha (ha.sub ha))
  have had : Price 0 a.adjugate := price_matrix_iff.mpr (fun i j => (e i j).1)
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simpa using hd.inv.price.smul had

theorem price_mat_inv_sub (ha : Price 0 a) (da : ExactPrice 0 a.det)
    (hb : Price 0 b) (db : ExactPrice 0 b.det) (hp : Price p (a-b)) :
    Price p (a⁻¹ - b⁻¹) := by
  rw [Matrix.inv_sub_inv]
  · have e : Price p (b-a) := by simpa using hp.neg
    simpa using ((price_mat_inv ha da).mul e).mul (price_mat_inv hb db)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    exact iff_of_true (isUnit_iff_ne_zero.mpr da.ne_zero) (isUnit_iff_ne_zero.mpr db.ne_zero)
end Matrix

namespace Warm

variable {w' : ℝ} {r' : Probes}

theorem christ_sub_dm (hg : Warm w r g) (hh : Warm w' r' h)
    (hp : Price p (g x - h x)) (hd : Price p (dm g x - dm h x)) :
    Price p (christ g x - christ h x) := by
  intro i j k
  exact ((cheapRel p).christ
    (cheap_mat
      (price_mat_inv (hg.bound.apply x) (hg.det_price x))
      (price_mat_inv (hh.bound.apply x) (hh.det_price x))
      (price_mat_inv_sub (hg.bound.apply x) (hg.det_price x)
        (hh.bound.apply x) (hh.det_price x) hp))
    (fun a => cheap_mat ((hg.dm_bound.apply x).apply a) ((hh.dm_bound.apply x).apply a)
      (hd.apply a)) i j k).2.2

theorem christ_bound (hg : Warm w r g) : Price 0 (christ g) := by
  intro x i j k
  have hu := price_mat_inv (hg.bound.apply x) (hg.det_price x)
  exact ((cheapRel 0).christ (cheap_mat hu hu (hu.sub hu))
    (fun a =>
      let h := (hg.dm_bound.apply x).apply a
      cheap_mat h h (h.sub h)) i j k).1

end Warm

/-! ### Differentiating the cheap component -/

theorem price_coord (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem Regular.nice (hg : Regular w r g) (x : KV 4) : niceM g x :=
  niceM_zoom.mpr (hg.atZ x)

theorem Regular.dm_price [ArcTheory] (hs : Regular w r S)
    (hp : ∀ y ∈ disc w x, Price p (S y)) :
    Price (p-w) (dm S x) := by
  intro i j k
  simpa only [add_zero] using! ((hs.entry j k).hol x).price_difZ_disc
    (fun y hy => (hp y hy).entry j k) mem_disc_self (price_coord i)

theorem Warm.christ_sub [ZoomTheory] [ArcTheory]
    (hg : Warm w r g) (hh : Warm w r h)
    (hw : 0 ≤ w) (hp : Price p (g - h)) :
    Price (p-w) (christ g - christ h) := by
  intro x
  apply hg.christ_sub_dm hh ((hp.apply x).mono (sub_le_self _ hw))
  rw [← dm_linear.sub (hg.toRegular.nice x) (hh.toRegular.nice x)]
  exact (hg.toRegular.sub hh.toRegular).dm_price fun y _ => hp.apply y

theorem Warm.div_price [ArcTheory] (hg : Warm w r g)
    (hs : Regular w r S) (hw : 0 ≤ w)
    (hp : ∀ y ∈ disc w x, Price p (S y)) :
    Price (p-w) (divDen g S x) := by
  intro i
  unfold divDen EE.divDen
  apply Price.add
  · exact .sum fun a _ => ((hs.dm_price hp).apply a).entry a i
  · refine .sum fun a _ => .sum fun b _ => ?_
    exact (((((hg.christ_bound.apply x).apply i).apply a).apply b).mul
      ((hp x mem_disc_self).entry a b)).mono (by simpa using sub_le_self p hw)

/-! ### Dependence of divergence on the metric -/

def correction (g h S : Cloth K) : KV 4 → KV 4 :=
  fun x i => ∑ a, ∑ b, (christ g x i a b - christ h x i a b) * S x a b

theorem div_change (g h S : Cloth K) :
    divDen g S - divDen h S = correction g h S := by
  funext x i
  unfold divDen EE.divDen correction
  simp [sub_mul, Finset.sum_sub_distrib]

theorem div_change_at (g h S : Cloth K) (x : KV 4) :
    divDen g S x - divDen h S x = correction g h S x :=
  congrFun (div_change _ _ _) x

theorem div_change_price (hp : Price p (christ g x - christ h x))
    (hq : Price q (S x)) :
    Price (p+q) (divDen g S x - divDen h S x) := by
  rw [div_change_at]
  intro i
  exact .sum fun a _ => .sum fun b _ =>
    (((hp.apply i).apply a).apply b).mul (hq.entry a b)

theorem corr_add_mul {S T U : Cloth K} {c : K} (hST : S x + c • T x = U x) :
    correction g h S x + c • correction g h T x = correction g h U x := by
  funext i
  unfold correction
  rw [← hST]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm c]

section
variable [ZoomTheory]

theorem div_add_at (hs : Regular w r S) (ht : Regular w r T)
    (g : Cloth K) (x : KV 4) :
    divDen g (S+T) x = divDen g S x + divDen g T x :=
  (divDen_linear g).add (hs.nice x) (ht.nice x)

theorem div_sub_at (hs : Regular w r S) (ht : Regular w r T)
    (g : Cloth K) (x : KV 4) :
    divDen g (S-T) x = divDen g S x - divDen g T x :=
  (divDen_linear g).sub (hs.nice x) (ht.nice x)

theorem div_zero (g : Cloth K) : divDen g 0 = 0 :=
  funext (divDen_linear g).zero

theorem div_congr (hs : Regular w r S) (he : Set.EqOn S T (disc p x))
    (g : Cloth K) :
    divDen g S x = divDen g T x :=
  (divDen_linear g).congr (hs.nice x) <| he.eventuallyEq_of_mem (NearZ.disc ..)

/-! ### Constraint repair formula -/

/-- We want `D S + c D F = 0`. This is the forcing term to repair `S`,
calculated at its own metric; `S` here has already incorporated the
solution in the region `c=1`. -/
def force (g : Cloth K) (c : KV 4 → K) (S F : Cloth K) : KV 4 → KV 4 :=
  -(divDen g S + c • divDen g F)

variable {F : Cloth K} {c : KV 4 → K}

/-- Forcing vanishes on a disc where we already have the solution. -/
theorem force_vanish (hs : Regular w r S) (hf : Regular w r F)
    (he : Set.EqOn (S + F) 0 (disc p x)) (hc : c x = 1) (g : Cloth K) :
    force g c S F x = 0 := by
  change -(divDen g S x + c x • divDen g F x) = 0
  rw [hc, one_smul, ← div_add_at hs hf, div_congr (hs.add hf) he, div_zero]
  exact neg_zero

/-- Repair identity: `h` is the metric after adding `B`. -/
theorem repaired {σ B : Cloth K} (hs : Regular w r S) (hb : Regular w r B)
    (hσ : S + c • F = σ)
    (he : divDen h B = force g c S F - correction h g σ) :
    divDen h (S+B) = -(c • divDen h F) := by
  funext y
  rw [div_add_at hs hb, he]
  change divDen h S y + (-(divDen g S y + c y • divDen g F y) - correction h g σ y) =
    -(c y • divDen h F y)
  rw [← corr_add_mul (show S y + c y • F y = σ y from congrFun hσ y)]
  rw [← div_change_at, ← div_change_at, smul_sub]
  abel

end

/-! ### Stress and force algebra -/

structure Stress (w : ℝ) (r : Probes) (S : Cloth K) : Prop
    extends Regular w r S, KSymM S

structure Pull (w : ℝ) (r : Probes) (f : KV 4 → KV 4) : Prop
    extends Regular w r f, KSymV f

namespace Stress

theorem mono (hs : Stress w r S) {w' : ℝ} {r' : Probes}
    (hw : w ≤ w') (hr : r' ⊆ r) : Stress w' r' S :=
  ⟨hs.toRegular.mono hw hr, hs.toKSymM⟩

theorem zero : Stress w r 0 where
  toRegular := .const _
  symm _ := Matrix.isSymm_zero
  toric _ := ⟨fun _ => rfl, by simp⟩
  rev _ := by simp [AxK.ReversibleAt]

theorem add (hs : Stress w r S) (ht : Stress w r T) : Stress w r (S+T) where
  toRegular := hs.toRegular.add ht.toRegular
  symm x := (hs.symm x).add (ht.symm x)
  toric x :=
    { time := fun t => congrArg₂ (· + ·) ((hs.toric x).time t) ((ht.toric x).time t)
      axial := fun z => by
        rw [Pi.add_apply, Pi.add_apply, (hs.toric x).axial, (ht.toric x).axial, mul_add, add_mul] }
  rev _ := by rw [AxK.ReversibleAt, Pi.add_apply, Pi.add_apply, hs.rev, ht.rev, mul_add, add_mul]

theorem neg (hs : Stress w r S) : Stress w r (-S) where
  toRegular := hs.toRegular.neg
  symm x := (hs.symm x).neg
  toric x :=
    { time := fun t => congrArg Neg.neg ((hs.toric x).time t)
      axial := fun z => by
        rw [Pi.neg_apply, Pi.neg_apply, (hs.toric x).axial, mul_neg, neg_mul] }
  rev _ := by rw [AxK.ReversibleAt, Pi.neg_apply, Pi.neg_apply, hs.rev, mul_neg, neg_mul]

theorem sub (hs : Stress w r S) (ht : Stress w r T) : Stress w r (S-T) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

theorem mask (hs : Stress w r S) {c : KV 4 → K} (hc : Mask w r c) :
    Stress w r (c • S) where
  toRegular := hc.toRegular.smul hs.toRegular
  symm x := (hs.symm x).smul (c x)
  toric x :=
    { time := fun t => congrArg₂ (· • ·) (hc.time t x) ((hs.toric x).time t)
      axial := fun z => by
        rw [Pi.smul_apply', Pi.smul_apply', (hs.toric x).axial, hc.axial,
          Matrix.mul_smul, Matrix.smul_mul] }
  rev _ := by
    rw [AxK.ReversibleAt, Pi.smul_apply', Pi.smul_apply', hs.rev, hc.rev,
      Matrix.mul_smul, Matrix.smul_mul]

end Stress

namespace Pull

variable {f k : KV 4 → KV 4}

theorem add (hf : Pull w r f) (hk : Pull w r k) : Pull w r (f+k) where
  toRegular := hf.toRegular.add hk.toRegular
  time x t := congrArg₂ (· + ·) (hf.time x t) (hk.time x t)
  axial _ _ := by rw [Pi.add_apply, Pi.add_apply, hf.axial, hk.axial, Matrix.mulVec_add]
  rev _ := by rw [Pi.add_apply, Pi.add_apply, hf.rev, hk.rev, Matrix.mulVec_add]

theorem neg (hf : Pull w r f) : Pull w r (-f) where
  toRegular := hf.toRegular.neg
  time x t := congrArg Neg.neg (hf.time x t)
  axial _ _ := by rw [Pi.neg_apply, Pi.neg_apply, hf.axial, Matrix.mulVec_neg]
  rev _ := by rw [Pi.neg_apply, Pi.neg_apply, hf.rev, Matrix.mulVec_neg]

theorem mask (hf : Pull w r f) {c : KV 4 → K} (hc : Mask w r c) :
    Pull w r (c • f) where
  toRegular := hc.toRegular.smul hf.toRegular
  time x t := congrArg₂ (· • ·) (hc.time t x) (hf.time x t)
  axial _ _ := by rw [Pi.smul_apply', Pi.smul_apply', hf.axial, hc.axial, Matrix.mulVec_smul]
  rev _ := by rw [Pi.smul_apply', Pi.smul_apply', hf.rev, hc.rev, Matrix.mulVec_smul]

end Pull

/-! ### Support -/

theorem shell_subset {a b : K} (hab : a ≤ b) : shell a ⊆ shell b :=
  fun _ hx => le_trans hx hab

def Kept (a : K) (S : Cloth K) : Prop :=
  Function.support S ⊆ shell a

namespace Kept
variable {a b : K}

theorem eq (hs : Kept a S) (hx : x ∉ shell a) : S x = 0 :=
  not_ne_iff.mp fun he => hx (hs he)

theorem of (hs : ∀ x, x ∉ shell a → S x = 0) : Kept a S :=
  fun x hx => by_contra fun h => hx (hs x h)

theorem mono (hs : Kept a S) (hab : a ≤ b) : Kept b S :=
  Set.Subset.trans hs (shell_subset hab)

theorem add (hs : Kept a S) (ht : Kept a T) : Kept a (S+T) := by
  apply of
  intro x hx
  rw [Pi.add_apply, hs.eq hx, ht.eq hx, add_zero]

end Kept

/-! ### Toolkit requested for the iteration -/

class RailTheory : Prop where
  tracks [Zoom] {h : K} {w : ℝ} {r : Probes} : Trackable h r → Tracks w r
  sym [Zoom] {w : ℝ} {r : Probes} {g S : Cloth K} :
    Warm w r g → Stress w r S → KSymV (divDen g S)
  compact [Zoom] {W : Hy (Set (V 4))} :
    Ev (W ⊆ rawShell 0.34) → shadowSet W ⊆ shell 0.34
  expand [Zoom] {x : KV 4} :
    x ∈ shell 0.30 → disc 0 x ⊆ shell 0.36
  avoid [Zoom] {a : K} {x : KV 4} :
    x ∉ shell a → ∃ p, disc p x ⊆ (shell a)ᶜ

variable [RailTheory]

theorem Kept.div [ZoomTheory] {a : K} (hs : Kept a S) (hr : Regular w r S)
    (g : Cloth K) (hx : x ∉ shell a) : divDen g S x = 0 := by
  obtain ⟨p,hp⟩ := RailTheory.avoid hx
  rw [div_congr hr (T := 0) (p := p) (fun _ hy => hs.eq (hp hy)), div_zero]
  rfl

theorem Tracks.div [ArcTheory] (t : Tracks w r) (hg : Warm w r g) (hs : Stress w r S) :
    Pull w r (divDen g S) :=
  ⟨t.div_reg hg hs.toRegular, RailTheory.sym hg hs⟩

end

/-! ## Part II: playing the session -/

open scoped RealArith

open Ultra ZoomCalc

open Cal EE.Spot

variable [Zoom] [Request] [Design] [Forecast]

structure Booth extends d : Dial where
  A : Arena
  R : Reservation
  ground : Hy (Ground ℝ)
  θ : Hy ℝ
  e : ℝ
  Λ : K
  init : Cloth K
  g : Cloth K → Cloth K
  load : Cloth K → Cloth K

namespace Booth
variable (b : Booth)

abbrev G : Ground K := Ground.shadow b.ground
abbrev seed := b.g b.init
abbrev terrain := Terrain b.d b.A b.G.h b.ground b.θ b.e
abbrev channel := Channel b.d b.A b.G.h b.ground b.θ b.e
abbrev eligible := Eligible b.d b.A b.seed

/-- Incremental loss budget. -/
def loss := b.gain / 10

structure Candidate (i : ℕ) (S : Cloth K) : Prop
    extends Stress (b.width i) (b.A.probe i) S where
  kept : Kept 0.35 S
  change : Price (b.start - 5*b.loss) (S - b.init)

/-- Repair data supported with clearance in the channel. -/
def Inside {E : Type} [Zero E] {i : ℕ} (C : b.channel i) (f : KV 4 → E) : Prop :=
  ∀ x ∈ shadowSet (fun [_] => (C.W : Set (V 4))ᶜ),
    ∀ y ∈ disc (b.width (i+1)) x, f y = 0

/-- Repair request. `T` has tentatively been corrected for the active
region; `σ` is the part of it we'll tie to this repair. -/
structure Repair {i : ℕ} (C : b.channel i) (T σ : Cloth K)
    (f : KV 4 → KV 4) : Prop where
  source : b.Candidate (i+1) T
  stress : Stress (b.width (i+1)) (b.A.probe (i+1)) σ
  pulls : Pull (b.width (i+1)) (b.A.probe (i+1)) f
  inside : b.Inside C σ
  pulls_inside : b.Inside C f
  edit : Price (20*b.gain) (σ-T)
  amount : Price (b.ask i - 4*b.loss) f

structure Repaired {i : ℕ} (C : b.channel i) (T σ : Cloth K)
    (f : KV 4 → KV 4) (B : Cloth K) : Prop
    extends Stress (b.width (i+1)) (b.A.probe (i+1)) B where
  volume : Price (b.ask i - 5*b.loss) B
  support : Function.support B ⊆ shadowSet C.W
  tied : divDen (b.g (T+B)) B = f - correction (b.g (T+B)) (b.g T) σ

def Relief (i : ℕ) (g : Cloth K) : Prop :=
  ∀ {p : ℝ} {f : KV 4 → KV 4},
    Pull (b.width (i+1)) (b.A.probe (i+1)) f → Price p f →
    ∃ B, Stress (b.width (i+1)) (b.A.probe (i+1)) B ∧ Price p B ∧
      Function.support B ⊆ b.R.ribbon (i+1) ∧
      ∀ x ∈ b.A.deep i,
        ∃ z : K, Price 0 z ∧ (x ∈ b.R.ribbon i → z = 1) ∧
          divDen g B x = z • f x

structure Engine : Prop extends b.d.Armed where
  rules : Rules b.d b.A b.seed b.Λ b.load
  reserved : Reserved b.d b.A b.seed b.R
  terrain : b.terrain
  begin : b.Candidate 0 b.init
  cheap : Price (-b.loss) b.init
  fixed : Price b.start (divDen b.seed b.init)
  entry : ∀ x ∈ b.A.deep 0, x ∈ shell 0.35 →
    Price b.start (b.init x + b.load b.seed x)
  ready {i S} : i ≤ b.N → b.Candidate i S → b.eligible i (b.g S)
  lip {i S T q} : i ≤ b.N → b.Candidate i S → b.Candidate i T →
    Price q (S-T) → Price (q-b.loss) (b.g S - b.g T)
  clear {i S} : i ≤ b.N → b.Candidate i S →
    Price (b.ask i) (divDen (b.g S) S) →
    Clear b.G b.Λ S (b.g S) (b.ask i - b.loss)
  repair {i C T σ f} : i < b.N → b.Repair (i := i) C T σ f →
    ∃ B, b.Repaired C T σ f B
  relief {i S} : i < b.N → b.R.fee + 10*b.gain < b.ask i →
    b.Candidate i S → b.Relief i (b.g S)

/-! ### Playback state -/

/-- Total load, including the charge on the reservation. -/
abbrev bill (S J : Cloth K) := b.load (b.g S) + J

structure Charge (i : ℕ) (J : Cloth K) : Prop
    extends Stress (b.width i) (b.A.probe i) J where
  support : Function.support J ⊆ b.R.ribbon i
  deviation : Price (b.R.fee + 8*b.gain) (J - b.R.nominal)
  early : b.ask i ≤ b.R.fee + 10*b.gain → J = b.R.nominal

structure State (i : ℕ) (S J : Cloth K) : Prop extends b.Engine where
  le : i ≤ b.N
  current : b.Candidate i S
  closed : Price (b.ask i) (divDen (b.g S) S)
  charge : b.Charge i J
  paid : ∀ x ∈ b.A.deep i, Price (b.ask i) (S x + b.bill S J x)
  previous : ∀ k ≤ i, ∀ x ∈ b.A.deep k,
    Price (b.ask k - b.gain) (S x + b.bill S J x)

structure Step (i : ℕ) (S J : Cloth K) : Prop extends b.State i S J where
  lt : i < b.N

variable {b} {i : ℕ} {S J : Cloth K} {x : KV 4}

section Price
omit [Zoom] [Request] [Design] [Forecast]
variable {E : Type} [Prices E] [AddCommGroup E] [PriceGroup E] {p : ℝ} {a c : E}

private theorem via (h : Price p (a - c)) (hc : Price p c) : Price p a := by
  simpa using h.add hc
end Price

namespace Engine
variable (h : b.Engine)
include h

theorem width_loss (hi : i ≤ b.N + 1) : b.width i ≤ b.loss := by
  have hc : (10:ℝ) ≤ c 200 := by
    eprice []
  unfold loss
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left hc (h.width_pos _).le).trans (h.gain_covers hi).le

theorem funds :
    0 < b.gain ∧ b.loss = b.gain/10 ∧ 10^6*b.gain < b.start ∧ b.start ≤ b.R.fee :=
  ⟨b.gain_pos, rfl, h.gain_start, h.reserved.fee⟩

theorem source_cheap (hs : b.Candidate i S) : Price (-b.loss) S :=
  via (hs.change.mono (by rarith [h.funds])) h.cheap

theorem charge_cheap (hj : b.Charge i J) : Price b.R.fee J :=
  via (hj.deviation.mono (by rarith [h.funds])) h.reserved.bound

theorem charge_kept (hi : i ≤ b.N) (hj : b.Charge i J) : Kept 0.30 J :=
  hj.support.trans (h.reserved.ribbon i hi)

theorem begin_at (hi : i ≤ b.N) : b.Candidate i b.init :=
  { h.begin with
    toStress := h.begin.toStress.mono (b.width_mono.monotone (Nat.zero_le i))
      (h.terrain.probe (Nat.zero_le i) (Nat.le_succ_of_le hi)) }

theorem initial : b.State 0 b.init b.R.nominal := by
  have paid : ∀ x ∈ b.A.deep 0, Price (b.ask 0) (b.init x + b.bill b.init b.R.nominal x) := by
    intro x hx
    rw [h.ask_zero, bill, Pi.add_apply, ← add_assoc]
    refine Price.add ?_ ((h.reserved.bound.apply x).mono h.reserved.fee)
    by_cases hm : x ∈ shell 0.35
    · exact h.entry x hx hm
    · have hw : Kept 0.30 (b.load (b.g b.init)) :=
        (h.rules _ (Nat.zero_le _) _ (h.ready (Nat.zero_le _) h.begin)).support
      rw [h.begin.kept.eq hm, hw.eq (fun ha => hm (shell_subset (by norm_num) ha)), add_zero]
      exact .zero
  exact {
    toEngine := h
    le := Nat.zero_le _
    current := h.begin
    closed := by rw [h.ask_zero]; exact h.fixed
    charge := {
      toRegular := h.reserved.toRegular
      toKSymM := h.reserved.toKSymM
      support := h.reserved.support
      deviation := by rw [sub_self]; exact .zero
      early := fun _ => rfl }
    paid := paid
    previous := by
      rintro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact fun x hx => (paid x hx).mono (sub_le_self _ b.gain_pos.le) }

end Engine

namespace Step
variable (h : b.Step i S J)
include h

theorem succ : i+1 ≤ b.N := h.lt

/-- Bundle the local numerical constraints. -/
theorem bounds :
    (0 < b.gain ∧ b.loss = b.gain/10 ∧ 10^6*b.gain < b.start ∧ b.start ≤ b.R.fee) ∧
    b.start ≤ b.ask i ∧ b.ask (i+1) ≤ b.ask i + b.gain ∧
    b.width (i+1) ≤ b.loss :=
  ⟨h.funds, h.start_le_ask _, b.ask_step _, h.width_loss (Nat.le_succ_of_le h.succ)⟩

theorem source : b.Candidate (i+1) S :=
  { h.current with
    toStress := h.current.toStress.mono (b.width_mono (Nat.lt_succ_self i)).le
      (h.terrain.probes _ h.le) }

theorem charge_reg : Stress (b.width (i+1)) (b.A.probe (i+1)) J :=
  h.charge.toStress.mono (b.width_mono (Nat.lt_succ_self i)).le (h.terrain.probes _ h.le)

theorem hot : Warm (b.width (i+1)) (b.A.probe (i+1)) (b.g S) :=
  (h.ready h.succ h.source).toWarm

theorem play : RuleAt b.d b.A b.seed b.Λ b.load i (b.g S) :=
  h.rules i h.le _ (h.ready h.le h.current)

theorem load_reg : Stress (b.width (i+1)) (b.A.probe (i+1)) (b.load (b.g S)) :=
  ⟨h.play.toRegular, h.play.toKSymM⟩

theorem bill_reg : Stress (b.width (i+1)) (b.A.probe (i+1)) (b.bill S J) :=
  h.load_reg.add h.charge_reg

theorem disc_deep (hx : x ∈ b.A.deep i) :
    disc (b.width (i+1)) x ⊆ b.A.deep i :=
  (disc_anti (b.width_mono (Nat.lt_succ_self i)).le).trans
    (h.terrain.stable i h.le x hx)

/-! ### Recovering on a disc -/

theorem recover_local [RailTheory] [ZoomTheory] (hx : x ∈ b.A.deep i)
    {q : ℝ} (lo : b.start - b.gain ≤ q) (hi : q ≤ b.ask i - b.loss)
    (hj : ∀ y ∈ disc (b.width (i+1)) x, Price q (J y)) :
    Price (q + 20*b.gain) (divDen (b.g S) (b.load (b.g S)) x) := by
  by_cases hm' : x ∉ shell 0.30
  · rw [Kept.div h.play.support h.play.toRegular _ hm']
    exact .zero
  have hm := not_not.mp hm'
  have ha : q ≤ b.ask i := by rarith [hi, h.funds]
  apply h.play.recovers x hx hm q ⟨lo, ha⟩
  intro y hy
  have hy' : y ∈ shell 0.36 := RailTheory.expand hm (disc_anti (h.width_pos _).le hy)
  have pe := ((h.clear h.le h.current h.closed).ein_sub y hy').mono hi
  have ps := (h.paid y (h.disc_deep hx hy)).mono ha
  have z := (pe.add ps).sub (hj y hy)
  rwa [← add_assoc, sub_add_cancel, bill, Pi.add_apply, ← add_assoc, add_sub_cancel_right] at z

/-- Full recovery off the ribbon. -/
theorem away [RailTheory] [ZoomTheory] (hx : x ∈ b.A.deep i)
    (ha : x ∉ b.R.ribbon i) :
    Price (b.ask i + b.gain) (divDen (b.g S) (b.bill S J) x) := by
  have z (y : KV 4) (hy : y ∈ disc (b.width (i+1)) x) : J y = 0 := by
    have hn := (h.reserved.stable i h.le).compl x ha
      (disc_anti (b.width_mono (Nat.lt_succ_self i)).le hy)
    exact not_ne_iff.mp fun hy' => hn (h.charge.support hy')
  have e : Set.EqOn (b.bill S J) (b.load (b.g S)) (disc (b.width (i+1)) x) := by
    intro y hy
    rw [bill, Pi.add_apply, z y hy, add_zero]
  rw [div_congr h.bill_reg.toRegular e]
  exact (h.recover_local hx (by rarith [h.bounds]) le_rfl
    (fun y hy => by rw [z y hy]; exact .zero)).mono (by rarith [h.funds])

theorem early_charge [ArcTheory] [ZoomTheory] (hx : x ∈ b.A.deep i)
    (he : b.ask i ≤ b.R.fee + 10*b.gain) :
    Price (b.ask i + b.gain) (divDen (b.g S) J x) := by
  have pj := h.charge_cheap h.charge
  rcases le_total (b.ask i + 2*b.gain) b.R.fee with hfee|hfee
  · exact (h.hot.div_price h.charge_reg.toRegular (h.width_pos _).le
      (fun y _ => pj.apply y)).mono (by rarith [hfee, h.bounds])
  · have d := h.reserved.div i h.lt hfee x hx
    rw [← h.charge.early he] at d
    have c := h.hot.christ_sub (h.ready h.succ (h.begin_at h.succ)).toWarm
      (h.width_pos _).le (h.ready h.le h.current).close
    exact via
      ((div_change_price (c.apply x) (pj.apply x)).mono (by rarith [he, h.bounds]))
      (d.mono (by rarith [he, h.bounds]))

/-- Recovery with a reservation, when we need to preserve the exact
charge (including of course when it's still far cheaper than our ask). -/
theorem early [ArcTheory] [ZoomTheory] [RailTheory] (hx : x ∈ b.A.deep i)
    (he : b.ask i ≤ b.R.fee + 10*b.gain) :
    Price (b.ask i + b.gain) (divDen (b.g S) (b.bill S J) x) := by
  let q := min (b.ask i - b.loss) b.R.fee
  have lo : b.start - b.gain ≤ q := by
    apply le_min <;> rarith [h.bounds]
  have paid := h.recover_local hx lo (min_le_left ..)
    (fun y _ => ((h.charge_cheap h.charge).apply y).mono (min_le_right ..))
  have earn : b.ask i + b.gain ≤ q + 20*b.gain := by
    rw [← sub_le_iff_le_add]
    apply le_min <;> rarith [he, h.funds]
  rw [bill, div_add_at h.play.toRegular h.charge_reg.toRegular]
  exact (paid.mono earn).add (h.early_charge hx he)

/-- Baseline estimate for the divergence of the whole bill. -/
theorem cost [ArcTheory] [ZoomTheory] (hx : x ∈ b.A.deep i) :
    Price (b.ask i - b.loss) (divDen (b.g S) (b.bill S J) x) := by
  have pd := h.hot.div_price (h.source.toRegular.add h.bill_reg.toRegular)
    (h.width_pos _).le (fun y hy => h.paid y (h.disc_deep hx hy))
  rw [div_add_at h.source.toRegular h.bill_reg.toRegular] at pd
  have ps := h.closed.apply x
  rw [← add_sub_cancel_left (divDen (b.g S) S x) (divDen (b.g S) (b.bill S J) x)]
  exact (pd.mono (by rarith [h.bounds])).sub (ps.mono (by rarith [h.funds]))

theorem tracks [RailTheory] : Tracks (b.width (i+1)) (b.A.probe (i+1)) :=
  RailTheory.tracks (h.terrain.track (i+1) (Nat.le_succ_of_le h.succ))

end Step

/-- Intermediate point of a step. `J'` is the new reservation at stage
`i+1`. Where we price the bill with the active mask, we're now covered. -/
structure Covered (C : b.channel i) (S J J' : Cloth K) : Prop
    extends b.Step i S J where
  newCharge : b.Charge (i+1) J'
  update : Price (b.ask i - b.loss) (J' - J)
  covered : ∀ x, C.c x ≠ 0 →
    Price (b.ask i + b.gain) (divDen (b.g S) (b.bill S J') x)

namespace Step

variable (h : b.Step i S J) (C : b.channel i)
include h

theorem renew_charge : b.Charge (i+1) J where
  toStress := h.charge_reg
  support := h.charge.support.trans (h.reserved.expands i h.lt)
  deviation := h.charge.deviation
  early he := h.charge.early ((b.ask_mono (Nat.le_succ i)).trans he)

theorem renew_late {B : Cloth K} (he : b.R.fee + 10*b.gain < b.ask i)
    (hb : Stress (b.width (i+1)) (b.A.probe (i+1)) B)
    (pb : Price (b.ask i - b.loss) B)
    (sb : Function.support B ⊆ b.R.ribbon (i+1)) :
    b.Charge (i+1) (J+B) where
  toStress := h.charge_reg.add hb
  support := (Function.support_add _ _).trans (Set.union_subset h.renew_charge.support sb)
  deviation := by
    rw [add_sub_right_comm]
    exact h.charge.deviation.add (pb.mono (by rarith [he, h.funds]))
  early he' := False.elim (he.not_ge ((b.ask_mono (Nat.le_succ i)).trans he'))

variable [ArcTheory] [ZoomTheory] [RailTheory]

theorem cover : ∃ J', Covered C S J J' := by
  rcases le_or_gt (b.ask i) (b.R.fee + 10*b.gain) with he|he
  · exact ⟨J, h, h.renew_charge, by rw [sub_self]; exact .zero,
      fun _ hx => h.early (C.deep hx) he⟩
  let f := -(C.c₀ • divDen (b.g S) (b.bill S J))
  have pf : Price (b.ask i - b.loss) f := by
    apply Price.neg
    intro x
    rw [Pi.smul_apply']
    by_cases hx : C.c₀ x = 0
    · rw [hx, zero_smul]
      exact .zero
    · simpa using (C.outer.bound.apply x).smul (h.cost (C.vanishes hx))
  obtain ⟨B, hb, pb, sb, pay⟩ :=
    h.relief h.lt he h.current ((h.tracks.div h.hot h.bill_reg).mask C.outer).neg pf
  refine ⟨J+B, h, h.renew_late he hb pb sb, by simpa using pb, ?_⟩
  intro x hx
  obtain ⟨z,pz,full,eq⟩ := pay x (C.deep hx)
  rw [show b.bill S (J+B) = b.bill S J + B from (add_assoc ..).symm,
      div_add_at h.bill_reg.toRegular hb.toRegular, eq, Pi.neg_apply, Pi.smul_apply',
      C.order x hx, one_smul]
  by_cases ha : x ∈ b.R.ribbon i
  · rw [full ha, one_smul, add_neg_cancel]
    exact .zero
  · have earn := h.away (C.deep hx) ha
    exact earn.add ((pz.smul earn.neg).mono (by simp))

end Step

/-! ### Repair in the waste -/

namespace Covered

variable {C : b.channel i} {J' : Cloth K} (h : Covered C S J J')

def tentative (C : b.channel i) (S J' : Cloth K) :=
  S - C.c • (S + b.bill S J')

def tiedPart (C : b.channel i) (S : Cloth K) :=
  S - C.c • S

local notation "F" => b.bill S J'
local notation "T" => tentative C S J'
local notation "σ" => tiedPart C S
local notation "f" => force (b.g T) C.c T F

theorem sigma_eq : T + C.c • F = σ := by
  rw [tentative, tiedPart, smul_add]
  abel

theorem tentative_plus (hc : C.c x = 1) : T x + F x = 0 := by
  rw [tentative, Pi.sub_apply, Pi.smul_apply', hc, one_smul, Pi.add_apply]
  abel

theorem inside_part : b.Inside C σ := by
  intro x hx y hy
  rw [tiedPart, Pi.sub_apply, Pi.smul_apply', C.reaches x hx y hy, one_smul, sub_self]

include h

theorem cost_new : Price (20*b.gain) F :=
  h.play.bound.add ((h.charge_cheap h.newCharge).mono (by rarith [h.funds]))

theorem bill_new : Stress (b.width (i+1)) (b.A.probe (i+1)) F :=
  h.load_reg.add h.newCharge.toStress

theorem part : Stress (b.width (i+1)) (b.A.probe (i+1)) σ :=
  h.source.toStress.sub (h.source.toStress.mask C.inner)

theorem edit_price : Price (20*b.gain) (σ - T) := by
  rw [← sigma_eq (J' := J'), add_sub_cancel_left]
  intro x
  rw [Pi.smul_apply']
  simpa using (C.inner.bound.apply x).smul (h.cost_new.apply x)

theorem paid_new (hx : x ∈ b.A.deep i) :
    Price (b.ask i - b.loss) (S x + F x) := by
  have hd : Price (b.ask i - b.loss) (F x - b.bill S J x) := by
    simpa [bill] using h.update.apply x
  have hp := h.paid x hx
  rw [show S x + F x = (S x + b.bill S J x) + (F x - b.bill S J x) by abel]
  exact (hp.mono (by rarith [h.funds])).add hd

theorem revise : Price (b.ask i - b.loss) (T - S) := by
  rw [tentative, sub_right_comm, sub_self, zero_sub]
  apply Price.neg
  intro x
  rw [Pi.smul_apply', Pi.add_apply]
  by_cases hx : C.c x = 0
  · rw [hx, zero_smul]; exact .zero
  · simpa using (C.inner.bound.apply x).smul (h.paid_new (C.deep hx))

variable [RailTheory]

theorem tight : Kept 0.34 T := by
  apply Kept.of
  intro x hx
  have hw : x ∉ shadowSet C.W := fun hm => hx (RailTheory.compact C.compact hm)
  have hk : Kept 0.30 F :=
    Kept.add h.play.support (h.charge_kept h.succ h.newCharge)
  have e : F x = 0 := hk.eq (fun hm => hx (shell_subset (by norm_num) hm))
  simpa [e] using tentative_plus (S := S) (J' := J') (C.off hw)

theorem tentative_ok : b.Candidate (i+1) T where
  toStress :=
    h.source.toStress.sub ((h.source.toStress.add h.bill_new).mask C.inner)
  kept := h.tight.mono (by norm_num)
  change := (h.revise.mono (by rarith [h.bounds])).sub_trans h.current.change

theorem tentative_hot : Warm (b.width (i+1)) (b.A.probe (i+1)) (b.g T) :=
  (h.ready h.succ h.tentative_ok).toWarm

variable [ZoomTheory]

theorem inside_force : b.Inside C f := by
  intro x hx y hy
  apply force_vanish (p := b.width (i+1))
    h.tentative_ok.toRegular h.bill_new.toRegular _ (C.reaches x hx y hy)
  rw [disc_eq hy]
  exact fun z hz => tentative_plus (C.reaches x hx z hz)

variable [ArcTheory] {U : Cloth K}

omit [RailTheory] in
theorem conn {q : ℝ} (hu : b.Candidate (i+1) U) (hp : Price q (U-S)) :
    Price (q - 2*b.loss) (christ (b.g U) - christ (b.g S)) :=
  ((h.ready h.succ hu).toWarm.christ_sub h.hot (h.width_pos _).le
    (h.lip h.succ hu h.source hp)).mono (by rarith [h.bounds])

omit [RailTheory] in
/-- Price gained on the covered bill goes through to the new candidates. -/
theorem covered_price (hu : b.Candidate (i+1) U) (hp : Price (b.ask i - 5*b.loss) (U-S)) :
    Price (b.ask i + b.gain) (C.c • divDen (b.g U) F) := by
  intro x
  rw [Pi.smul_apply']
  by_cases hx : C.c x = 0
  · rw [hx, zero_smul]; exact .zero
  have hd := div_change_price ((h.conn hu hp).apply x) (h.cost_new.apply x)
  have pa := via (hd.mono (by rarith [h.bounds])) (h.covered x hx)
  simpa using (C.inner.bound.apply x).smul pa

theorem div_price : Price (b.ask i - 4*b.loss) (divDen (b.g T) T) := by
  intro x
  -- Via old source with new metric
  have hd := div_change_price ((h.conn h.tentative_ok h.revise).apply x)
    ((h.source_cheap h.current).apply x)
  have ps := h.closed.apply x
  apply via _ (via (hd.mono (by rarith [h.funds])) (ps.mono (by rarith [h.funds])))
  rw [← div_sub_at h.tentative_ok.toRegular h.source.toRegular]
  exact (h.tentative_hot.div_price (h.tentative_ok.toRegular.sub h.source.toRegular)
    (h.width_pos _).le (fun y _ => h.revise.apply y)).mono (by rarith [h.bounds])

theorem request : b.Repair C T σ f where
  source := h.tentative_ok
  stress := h.part
  inside := inside_part
  edit := h.edit_price
  pulls := ((h.tracks.div h.tentative_hot h.tentative_ok.toStress).add
    ((h.tracks.div h.tentative_hot h.bill_new).mask C.inner)).neg
  pulls_inside := h.inside_force
  amount := by
    have p := h.covered_price h.tentative_ok (h.revise.mono (by rarith [h.funds]))
    exact (h.div_price.add (p.mono (by rarith [h.funds]))).neg

/-- After repair, the tentative solution through the deep region has
become consistent with an improved divergence price globally. -/
theorem advance_source :
    ∃ U, b.Candidate (i+1) U ∧ Kept 0.34 U ∧
      Price (b.ask i - 5*b.loss) (U-S) ∧
      Price (b.ask (i+1)) (divDen (b.g U) U) ∧
      ∀ x ∈ b.A.deep (i+1), U x + F x = 0 := by
  obtain ⟨B,hb⟩ := h.repair h.lt h.request
  have k := h.tight.add (hb.support.trans (RailTheory.compact C.compact))
  have p : Price (b.ask i - 5*b.loss) (T+B-S) := by
    rw [add_sub_right_comm]
    exact (h.revise.mono (by rarith [h.funds])).add hb.volume
  have hu : b.Candidate (i+1) (T+B) :=
    { toStress := h.tentative_ok.toStress.add hb.toStress
      kept := k.mono (by norm_num)
      change := (p.mono (by rarith [h.bounds])).sub_trans h.current.change }
  refine ⟨_, hu, k, p, ?_, ?_⟩
  · rw [repaired h.tentative_ok.toRegular hb.toRegular sigma_eq hb.tied]
    exact (h.covered_price hu p).neg.mono (b.ask_step _)
  · intro x hx
    have z : B x = 0 := not_ne_iff.mp fun hn => C.away hx (hb.support hn)
    rw [Pi.add_apply, z, add_zero]
    exact tentative_plus (C.full hx)

omit [RailTheory] [ArcTheory] [ZoomTheory] in
theorem bill_lip (hu : b.Candidate (i+1) U) (hp : Price (b.ask i - 5*b.loss) (U-S)) :
    Price (b.ask (i+1)) (b.bill U J' - F) := by
  rw [bill, bill, add_sub_add_right_eq_sub]
  have lo : b.start - b.gain ≤ b.ask i - 5*b.loss - b.loss := by
    rarith [h.bounds]
  have hi : b.ask i - 5*b.loss - b.loss ≤ b.ask (i+1) :=
    le_trans (by rarith [h.funds]) (b.ask_mono (Nat.le_succ i))
  exact ((h.rules _ h.succ _ (h.ready h.succ hu)).lip _
    (h.ready h.succ h.source) _ ⟨lo, hi⟩ (h.lip h.succ hu h.source hp)).mono
      (by rarith [h.bounds])

omit [RailTheory] [ArcTheory] [ZoomTheory] in
theorem carry (hu : b.Candidate (i+1) U) (hp : Price (b.ask i - 5*b.loss) (U-S))
    (k : ℕ) (hk : k ≤ i) (hx : x ∈ b.A.deep k) :
    Price (b.ask k - b.gain) (U x + b.bill U J' x) := by
  have mono := b.ask_mono hk
  apply via _ (h.previous k hk x hx)
  rw [add_sub_add_comm]
  have z : Price (b.ask i - b.loss) (F x - b.bill S J x) := by
    simpa [bill] using h.update.apply x
  have pd := (h.bill_lip hu hp).apply x
  exact ((hp.apply x).mono (by rarith [h.funds, mono])).add
    ((pd.mono (by rarith [h.funds, mono, b.ask_mono (Nat.le_succ i)])).sub_trans
      (z.mono (by rarith [h.funds, mono])))

theorem advance : ∃ U, b.State (i+1) U J' ∧ Kept 0.34 U := by
  obtain ⟨U, hu, tight, hp, closed, deep⟩ := h.advance_source
  have paid : ∀ x ∈ b.A.deep (i+1), Price (b.ask (i+1)) (U x + b.bill U J' x) := by
    intro x hx
    rw [← sub_add_cancel (b.bill U J' x) (F x), add_comm (_ - _) _, ← add_assoc,
      deep x hx, zero_add]
    exact (h.bill_lip hu hp).apply x
  exact ⟨U, {
    toEngine := h.toEngine
    le := h.succ
    current := hu
    closed := closed
    charge := h.newCharge
    paid := paid
    previous := by
      intro k hk x hx
      rcases hk.eq_or_lt with he|lt
      · subst k
        exact (paid x hx).mono (sub_le_self _ b.gain_pos.le)
      · exact h.carry hu hp k (Nat.le_of_lt_succ lt) hx }, tight⟩

end Covered

theorem Engine.every [RailTheory] [ArcTheory] [ZoomTheory] (h : b.Engine) (hi : i ≤ b.N) :
    ∃ S J, b.State i S J ∧ (0 < i → Kept 0.34 S) := by
  induction i with
  | zero => exact ⟨_, _, h.initial, fun hz => (Nat.lt_irrefl _ hz).elim⟩
  | succ i ih =>
    obtain ⟨S,J,s,_⟩ := ih (Nat.le_of_succ_le hi)
    have t : b.Step i S J := ⟨s, hi⟩
    obtain ⟨C⟩ := h.terrain.channel i hi
    obtain ⟨J',cov⟩ := t.cover C
    obtain ⟨U,next,k⟩ := cov.advance
    exact ⟨_,_, next, fun _ => k⟩

/-! ### Endpoint -/

private theorem fee_paid (h : b.State b.N S J) {p : ℝ}
    (hr : x ∈ b.R.ribbon b.N → p ≤ b.R.fee + 8*b.gain) :
    Price p (b.R.nominal x - J x) := by
  by_cases hx : x ∈ b.R.ribbon b.N
  · exact (h.charge.deviation.apply x).sub_symm.mono (hr hx)
  have ex : ∀ i ≤ b.N, b.R.ribbon 0 ⊆ b.R.ribbon i := by
    intro i hi
    induction i with
    | zero => exact .rfl
    | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (h.reserved.expands i hi)
  have a : b.R.nominal x = 0 :=
    not_ne_iff.mp fun ha => hx (ex b.N le_rfl (h.reserved.support ha))
  have c : J x = 0 := not_ne_iff.mp fun hc => hx (h.charge.support hc)
  rw [a,c,sub_self]
  exact .zero

end Booth

omit [Request] [Design] [Forecast] in
theorem Clear.mono {G : Ground K} {Λ : K} {S g : Cloth K} {p q : ℝ}
    (h : Clear G Λ S g p) (hq : q ≤ p) : Clear G Λ S g q where
  div := h.div.mono hq
  gauge x hx := (h.gauge x hx).mono hq
  ein_sub x hx := (h.ein_sub x hx).mono hq

namespace Booth
variable {b : Booth}

theorem State.session {S J : Cloth K} (h : b.State b.N S J) :
    Session b.d b.A b.seed b.G b.Λ b.load b.R S (b.g S) where
  toEligible := h.ready h.le h.current
  toClear := (h.clear h.le h.current h.closed).mono (by rarith [h.funds, h.ask_N])
  source := h.current.toRegular
  ledger := by
    intro i hi x hx p hp hr
    have lo := (h.previous i hi x hx).mono (hp.trans (by rarith [h.funds]))
    apply via _ lo
    rw [bill, Pi.add_apply, add_assoc, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    exact fee_paid h hr

theorem Engine.finish [RailTheory] [ArcTheory] [ZoomTheory] (h : b.Engine) :
    ∃ S, b.Candidate b.N S ∧ Kept 0.34 S ∧
      Session b.d b.A b.seed b.G b.Λ b.load b.R S (b.g S) := by
  obtain ⟨S, J, h, k⟩ := h.every le_rfl
  exact ⟨S, h.current, k b.N_pos, h.session⟩

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
