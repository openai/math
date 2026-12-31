module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge.Exterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Stationary gauge calculus

First the exterior calculus of homotopies and their averages. Then
the stationary (non-microlocal) cylinder primitive, including a cubical
compact-support construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## de Rham calculus in zoom

For the ADS qecho gauge choices. Homotopy formula on a ribbon of pullbacks.
Both single trajectories and families averaged in an auxiliary parameter.
-/

section

open ZoomCalc
open scoped ZoomCalc.Fast

variable [Zoom] {n : ℕ}

abbrev Form (n : ℕ) := W → T n

def d (f : Form n) : Form (n + 1) := fun x => curl fun i => difZ f x (unit i)

structure Cocycle (f : Form n) (S : Set W) : Prop where
  alt : ∀ x ∈ S, Alt (f x)
  shut : ∀ x ∈ S, d f x = 0

def jac (g : W → W) (x : W) : J :=
  fun i j => difZ g x (unit j) i

def pb (g : W → W) (f : Form n) : Form n :=
  fun x => pull (jac g x) (f (g x))

/-! ### Local calculus -/

section
variable {x : W} {f g : Form n}

open Filter in
theorem d_congr (h : f =ᶠ[nhdsZ x] g) : d f x = d g x := by
  unfold d
  simp only [difZ_congr h]

theorem d_const (c : T n) (x : W) : d (fun _ => c) x = 0 := by
  unfold d
  simp only [difZ_const]
  exact map_zero curl

variable [ArcTheory]

theorem d_add (hf : HolAt f x) (hg : HolAt g x) :
    d (f + g) x = d f x + d g x := by
  unfold d
  rw [← map_add]
  exact congrArg curl (funext fun i => hf.difZ_add hg _)

theorem d_sub (hf : HolAt f x) (hg : HolAt g x) :
    d (f - g) x = d f x - d g x := by
  unfold d
  rw [← map_sub]
  exact congrArg curl (funext fun i => hf.difZ_sub hg _)

theorem d_scale {c : W → K} (hc : HolAt c x) (hf : HolAt f x) :
    d (fun y => c y • f y) x =
    wed (fun i => difZ c x (unit i)) (f x) + c x • d f x := by
  unfold d
  rw [← curl_row, ← map_smul, ← map_add]
  exact congrArg curl (funext fun i => hc.difZ_smul hf _)

theorem d_d (hf : HolAt f x) : d (d f) x = 0 := by
  have e (v) := (hasDifZ_pi_iff.mpr fun i =>
    (hf.holAt_difZ_const (unit i)).hasDifZ v).linear curl
  unfold d
  simp only [(e _).difZ]
  exact curl_curl fun i j => hf.difZ_comm ..

theorem d_cut {f : Form (n + 1)} (hf : HolAt f x) (hz : d f x = 0) (i : Ix) :
    d (fun y => cut i (f y)) x = difZ f x (unit i) := by
  have h := congrArg (cut i) hz
  rw [d, cut_curl, map_zero, sub_eq_zero] at h
  unfold d
  simp only [hf.difZ_linear]
  exact h.symm

theorem d_sum {ι : Type} [Fintype ι] {f : ι → Form n} (hf : ∀ i, HolAt (f i) x) :
    d (fun y => ∑ i, f i y) x = ∑ i, d (f i) x := by
  unfold d
  rw [← map_sum]
  congr 1
  funext j
  rw [Finset.sum_apply]
  exact (HasDifZ.sum (fun i _ => (hf i).hasDifZ _)).difZ

end

theorem alt_small (hn : n < 2) (a : T n) : Alt a := by
  interval_cases n <;> trivial

theorem alt_d (hn : n < 2) (f : Form n) (x) : Alt (d f x) :=
  alt_curl fun _ => alt_small hn _

/-- Differential of pullback in an arbitrary parameter. -/
theorem hasDif_pull {X : Type} [Add X] [SMul K X] {m : X → J} {b : J}
    {a : X → T n} {w : T n} {x v} (hm : HasDifZ m x v b) (ha : HasDifZ a x v w)
    (h : Alt (a x)) :
    HasDifZ (fun y => pull (m y) (a y)) x v
      (shear (m x) b (a x) + pull (m x) w) := by
  induction n with
  | zero =>
    simp only [shear, pull₀, zero_add]
    exact ha
  | succ n ih =>
    have hrow (i) : HasDifZ (fun y => cut i (pull (m y) (a y))) x v
        (cut i (shear (m x) b (a x) + pull (m x) w)) := by
      simp only [map_add, cut_shear h, cut_pull, ← Finset.sum_add_distrib]
      apply HasDifZ.sum
      intro j _
      rw [add_assoc, ← smul_add]
      exact ((hm.apply j).apply i).smul (ih (ha.linear (cut j)) (h.cutrow j))
    apply hasDifZ_pi_iff.mpr
    intro t
    rw [← Fin.cons_self_tail t]
    exact (hrow _).apply _

theorem holAt_pull {m : W → J} {a : Form n} {x}
    (hm : HolAt m x) (ha : HolAt a x) :
    HolAt (fun y => pull (m y) (a y)) x := by
  apply holAt_pi_iff.mpr
  intro s
  simp only [pull_apply]
  apply HolAt.sum
  intro t _
  refine HolAt.mul ?_ (ha.apply t)
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert k s' hk ih =>
    simp only [Finset.prod_insert hk]
    exact ((hm.apply _).apply _).mul ih

section
variable [ArcTheory]
variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
variable {g : W → W} {f : Form n} {x : W}

theorem dif_sum {f : W → Y} (hf : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • difZ f x (unit i) := by
  simp only [← hf.difZ_dir_smul, ← hf.difZ_dir_sum, resolve]

theorem holAt_jac (hg : HolAt g x) : HolAt (jac g) x :=
  holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j =>
    (hg.holAt_difZ_const (unit j)).apply i

theorem holAt_pb (hg : HolAt g x) (hf : HolAt f (g x)) :
    HolAt (pb g f) x :=
  holAt_pull (holAt_jac hg) (hf.comp hg)

theorem d_pb (hg : HolAt g x) (hf : HolAt f (g x)) (ha : Alt (f (g x))) :
    d (pb g f) x = pb g (d f) x := by
  let b (i j k : Ix) := difZ (fun y => difZ g y (unit k)) x (unit i) j
  have hm (i : Ix) : HasDifZ (jac g) x (unit i) (b i) :=
    hasDifZ_pi_iff.mpr fun j => hasDifZ_pi_iff.mpr fun k =>
      ((hg.holAt_difZ_const (unit k)).hasDifZ (unit i)).apply j
  unfold d pb
  rw [pull_curl]
  conv_rhs => rw [← zero_add (curl _)]
  rw [← curl_shear (f (g x)) (jac g x) (b := b), ← map_add]
  · congr 1
    funext i
    rw [(hasDif_pull (hm i) ((hg.hasDifZ _).comp hf) ha).difZ,
        dif_sum hf]
    rfl
  · exact fun i j k => congrFun (hg.difZ_comm (unit i) (unit k)) j

theorem pb_comp {g' : W → W} (hg : HolAt g x) (hg' : HolAt g' (g x)) (f : Form n) :
    pb g (pb g' f) x = pb (g' ∘ g) f x := by
  refine pull_comp (fun i j => ?_) (f _)
  unfold jac
  rw [Function.comp_def, hg'.difZ_comp hg, dif_sum hg', Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end

theorem jac_id (x : W) : jac id x = unit := by
  funext i j
  change difZ (fun y => y) x (unit j) i = _
  simp only [difZ_id, unit_eval, eq_comm]

theorem pb_id (f : Form n) : pb id f = f := by
  funext x; rw [pb, jac_id, pull_unit, id_eq]

/-! ### Homotopy equation -/

abbrev Track := K → W → W

def vel (g : Track) (a : K) (x : W) : W := difZ (fun t => g t x) a 1

def tipForm (g : Track) (f : Form (n + 1)) (a : K) : Form n :=
  fun x => tip (jac (g a) x) (vel g a x) (f (g a x))

section

variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable {Z : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [PriceGroup Z]

theorem dif_left (f : X → Y → Z) (x y v) :
    difZ (fun u => f u y) x v = difZ (Function.uncurry f) (x, y) (v, 0) := by
  rw [← difZ_line (f := Function.uncurry f), ← difZ_line (x := x)]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]; rfl

theorem dif_right (f : X → Y → Z) (x y v) :
    difZ (f x) y v = difZ (Function.uncurry f) (x, y) (0, v) := by
  rw [← difZ_line (f := Function.uncurry f), ← difZ_line (x := y)]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]; rfl

end

section
variable [ArcTheory] {g : Track} {a : K} {x : W}

theorem tip_eq (hg : HolAt (Function.uncurry g) (a, x)) {f : Form (n + 1)}
    (hf : HolAt f (g a x)) (ha : Alt (f (g a x))) (hz : d f (g a x) = 0) :
    d (tipForm g f a) x = difZ (fun t => pb (g t) f x) a 1 := by
  have hgt : HolAt (fun t => g t x) a := hg.comp (f := fun t => (t, x)) (.pair .id (.const x))
  have hgx : HolAt (g a) x := hg.comp (.pair (.const a) .id)
  have ev : vel g a = fun y => difZ (Function.uncurry g) (a, y) (1, 0) :=
    funext fun y => dif_left g a y 1
  have hv : HolAt (vel g a) x := by
    rw [ev]
    exact (hg.holAt_difZ_const _).comp (.pair (.const a) .id)
  have hcomm (v) : HasDifZ (fun t => difZ (g t) x v) a 1 (difZ (vel g a) x v) := by
    simp only [ev, dif_right g]
    have e := dif_right (fun t y => difZ (Function.uncurry g) (t, y) (1, 0)) a x v
    rw [e]
    change HasDifZ _ _ _ (difZ (fun p => difZ (Function.uncurry g) p _) _ _)
    rw [hg.difZ_comm]
    exact ((HasDifZ.id (x := a) (v := 1)).pair (.const x)).comp
      (g := fun p => difZ (Function.uncurry g) p (0, v)) (hg.holAt_difZ_const (0, v))
  have hm : HasDifZ (fun t => jac (g t) x) a 1 (jac (vel g a) x) :=
    hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => (hcomm _).apply _
  have hc i : HolAt (fun y => cut i (f y)) (g a x) := hf.linear _

  change d (fun y => ∑ i, vel g a y i • pb (g a) (fun z => cut i (f z)) y) _ =
      difZ (fun t => pull (jac (g t) x) (f (g t x))) _ _
  rw [d_sum, (hasDif_pull hm ((hgt.hasDifZ 1).comp hf) ha).difZ, shear,
    dif_sum hf, map_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [d_scale (hv.apply i) (holAt_pb hgx (hc i)),
        d_pb hgx (hc i) (ha.cutrow i), map_smul]
    simp only [pb, d_cut hf hz, hv.difZ_apply]
    rfl
  · exact fun i => (hv.apply i).smul (holAt_pb hgx (hc i))

end

/-! ### Through-width regularity -/

variable {r : ℝ}

section

variable {X R : Type} [Reps X R] [Arcs X] [KClose X] {S : Set X}

theorem reg_pull {m : X → J} {a : X → T n}
    (hm : RegularZ r m S) (ha : RegularZ r a S) :
    RegularZ r (fun x => pull (m x) (a x)) S := by
  refine .pi fun s => ?_
  simp only [pull_apply]
  exact .sum fun t _ => .mul (.prod (fun k _ => (hm.apply _).apply _)) (ha.apply _)

theorem reg_tip {m : X → J} {v : X → W} {a : X → T (n + 1)}
    (hm : RegularZ r m S) (hv : RegularZ r v S) (ha : RegularZ r a S) :
    RegularZ r (fun x => tip (m x) (v x) (a x)) S :=
  .sum fun i _ => .smul (hv.apply i) (reg_pull hm (ha.linear (cut i)))

theorem reg_swap {Y Z R' R'' : Type} [Reps Y R'] [Arcs Y] [KClose Y] [Reps Z R''] [Arcs Z]
    {S : Set X} {U : Set Y} {f : X × Y → Z}
    (hf : RegularZ r f (S ×ˢ U)) : RegularZ r (fun p => f (p.2, p.1)) (U ×ˢ S) := by
  refine hf.comp (.pair (.snd .id') (.fst .id')) (fun _ h => ⟨h.2, h.1⟩) ?_
  intro _ _ _ h
  simpa only [mem_kBall_prod] using (mem_kBall_prod.mp h).symm

variable [KCartDiff]

theorem reg_jac_snd {A : Set (X × W)} {g : X × W → W} (hg : RegularZ r g A) :
    RegularZ r (fun p => jac (fun y => g (p.1, y)) p.2) A :=
  .pi fun i => .pi fun j => (hg.difZ_snd (.const (unit j))).apply i

end

theorem reg_d [KCartDiff] {f : Form n} {S} (hf : RegularZ r f S) :
    RegularZ r (d f) S :=
  .linear (.pi fun i => hf.difZ_self (.const (unit i))) curl

theorem reg_jac [KCartDiff] {g : W → W} {S} (hg : RegularZ r g S) :
    RegularZ r (jac g) S :=
  .pi fun i => .pi fun j => (hg.difZ_self (.const (unit j))).apply i

theorem germ {X R Y R' : Type} [AddCommGroup X] [Module K X] [Prices X]
    [Arcs X] [Cart X] [Reps X R] [Arcs Y] [Reps Y R']
    {f : X → Y} {S} (hf : RegularZ r f S) {x} (hx : x ∈ S) :
    HolAt f x :=
  ⟨r, hf.hol _ hx⟩

/-- Through-width map control, also on all discs centred in the set. -/
structure Stable {X R Y R' : Type} [Reps X R] [Reps Y R'] [Arcs X] [Arcs Y]
    [KClose X] [KClose Y] (r : ℝ) (g : X → Y) (S : Set X) (U : Set Y) : Prop where
  reg : RegularZ r g S
  maps : Set.MapsTo g S U
  ball (x) : x ∈ S → Set.MapsTo g (kBall r x) (kBall r (g x))

variable {S U : Set W}

theorem Stable.pb_reg [KCartDiff] {g : W → W} (hg : Stable r g S U) {f : Form n}
    (hf : RegularZ r f U) : RegularZ r (pb g f) S :=
  reg_pull (reg_jac hg.reg) (hf.comp hg.reg hg.maps hg.ball)

theorem Stable.pb_cocycle [ArcTheory] {g : W → W} (hg : Stable r g S U) {f : Form n}
    (hf : RegularZ r f U) (hc : Cocycle f U) : Cocycle (pb g f) S where
  alt _ hx := (hc.alt _ (hg.maps hx)).pulled _
  shut _ hx := by
    rw [d_pb (germ hg.reg hx) (germ hf (hg.maps hx)) (hc.alt _ (hg.maps hx)),
        pb, hc.shut _ (hg.maps hx), map_zero]

/-! ### Averaging derivatives -/

section
variable {X : Type} {μ : MeasureZ X}

theorem alt_integral {f : X → T n} (ha : ∀ z ∈ μ.set, Alt (f z)) :
    Alt (integralZ μ f) := by
  induction n using Nat.twoStepInduction with
  | zero | one => trivial
  | more n _ ih =>
    rw [Alt]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [map_integralZ]
      exact ih fun _ hz => (ha _ hz).cutrow i
    · simp only [map_integralZ, ← integralZ_neg]
      exact integralZ_congr fun _ hz => (ha _ hz).swap i j

variable [IntegrationTheory]
variable {R : Type} [Reps X R] [Arcs X] [KClose X] [μ.Finite]

theorem dif_integral {Y R' : Type} [AddCommGroup Y] [Module K Y]
    [Prices Y] [Arcs Y] [Cart Y] [Reps Y R']
    {S : Set Y} {f : X → Y → T n}
    (hf : RegularZ r (Function.uncurry f) (μ.set ×ˢ S)) {x} (hx : x ∈ S) (v) :
    difZ (fun y => ∫ᶻ z, f z y ∂μ) x v = ∫ᶻ z, difZ (f z) x v ∂μ := by
  refine (hasDifZ_integralZ_finite_hol ?_ ?_ (.disc r x) v).difZ
  · exact fun _ hz => (hf.right (fun _ hy => ⟨hz, hy⟩)).hol _ hx
  · intro y hy
    exact hf.lifts.comp (.pair .id (.const y)) fun z hz =>
      ⟨(z, x), ⟨hz, hx⟩, mem_kBall_prod.mpr ⟨mem_kBall, hy⟩⟩

theorem d_integral {f : X → Form n}
    (hf : RegularZ r (Function.uncurry f) (μ.set ×ˢ S)) {x} (hx : x ∈ S) :
    d (fun y => ∫ᶻ z, f z y ∂μ) x = ∫ᶻ z, d (f z) x ∂μ := by
  unfold d
  rw [← map_integralZ]
  congr 1
  funext i
  rw [integralZ_apply]
  exact dif_integral hf hx _

end

/-! ### Ribbon and its average -/

abbrev interval : Set K := Set.Icc 0 1

/-- Two families of forms satisfying the homotopy equation --- for instance
pullback and tip on a regular strip, for closed input. -/
structure Ribbon (r : ℝ) (p : K → Form (n + 1)) (q : K → Form n) (S : Set W) : Prop where
  preg : RegularZ r (Function.uncurry p) (interval ×ˢ S)
  qreg : RegularZ r (Function.uncurry q) (interval ×ˢ S)
  cycle : ∀ a ∈ interval, Cocycle (p a) S
  alt : ∀ a ∈ interval, ∀ x ∈ S, Alt (q a x)
  eqn : ∀ a ∈ interval, ∀ x ∈ S, d (q a) x = difZ (fun t => p t x) a 1

def ray (q : K → Form n) : Form n := fun x => ∫ᶻ a, q a x ∂unitZ

theorem unit_set : (unitZ : MeasureZ K).set = interval := unitZ_set_k

namespace Ribbon

variable {p : K → Form (n + 1)} {q : K → Form n} (h : Ribbon r p q S)
include h

theorem alt_ray {x} (hx : x ∈ S) : Alt (ray q x) :=
  alt_integral fun _ ha => h.alt _ (unit_set ▸ ha) _ hx

variable [IntegrationTheory]

theorem reg_ray [GenericTheory] : RegularZ r (ray q) S :=
  (reg_swap (unit_set.symm ▸ h.qreg)).integralZ_finite

theorem d_ray [KCartDiff] [ArcTheory] {x} (hx : x ∈ S) :
    d (ray q) x = p 1 x - p 0 x := by
  have hp := h.preg.left (fun _ ha => ⟨ha, hx⟩)
  unfold ray
  rw [d_integral (unit_set.symm ▸ h.qreg) hx]
  have e : Set.uIcc (0 : K) 1 = interval := Set.uIcc_of_le zero_le_one
  calc
    _ = ∫ᶻ a, difZ (fun t => p t x) a 1 ∂unitZ :=
      integralZ_congr fun _ ha => h.eqn _ (unit_set ▸ ha) _ hx
    _ = _ := integralZ_eq_sub (e.symm ▸ hp.liftsOn)
      (e.symm ▸ (hp.difZ_self (.const 1)).liftsOn)
      (fun _ ha => (germ hp (e ▸ ⟨ha.1.le, ha.2.le⟩)).hasDifZ 1)

end Ribbon

/-- Map sweeping out a ribbon. -/
abbrev TrackOK (r : ℝ) (g : Track) (S U : Set W) : Prop :=
  Stable r (Function.uncurry g) (interval ×ˢ S) U

theorem Stable.right {X Y Z R R' R'' : Type} [Reps X R] [Reps Y R'] [Reps Z R'']
    [Arcs X] [Arcs Y] [Arcs Z] [KClose X] [KClose Y] [KClose Z]
    {g : X × Y → Z} {A : Set X} {B : Set Y} {C : Set Z}
    (h : Stable r g (A ×ˢ B) C) {x} (hx : x ∈ A) :
    Stable r (fun y => g (x, y)) B C where
  reg := h.reg.right fun _ hy => ⟨hx, hy⟩
  maps _ hy := h.maps ⟨hx, hy⟩
  ball _ hy _ he := h.ball _ ⟨hx, hy⟩ (mem_kBall_prod.mpr ⟨mem_kBall, he⟩)

namespace TrackOK

variable [KCartDiff] {g : Track} (h : TrackOK r g S U)
include h

theorem reg_vel : RegularZ r (Function.uncurry (vel g)) (interval ×ˢ S) :=
  reg_swap ((reg_swap h.reg).difZ_snd (.const 1))

theorem reg_tipForm {f : Form (n + 1)} (hf : RegularZ r f U) :
    RegularZ r (Function.uncurry (tipForm g f)) (interval ×ˢ S) :=
  let h := reg_tip (reg_jac_snd h.reg) h.reg_vel (hf.comp h.reg h.maps h.ball)
  h

theorem ribbon [ArcTheory] {f : Form (n + 1)} (hf : RegularZ r f U) (hc : Cocycle f U) :
    Ribbon r (fun a => pb (g a) f) (tipForm g f) S where
  preg :=
    let h := reg_pull (reg_jac_snd h.reg) (hf.comp h.reg h.maps h.ball)
    h
  qreg := h.reg_tipForm hf
  cycle _ ha := (h.right ha).pb_cocycle hf hc
  alt a ha x hx :=
    (hc.alt (g a x) (show Function.uncurry g (a, x) ∈ U from h.maps ⟨ha, hx⟩)).tipped
      (jac (g a) x) (vel g a x)
  eqn a ha x hx :=
    have hm : Function.uncurry g (a, x) ∈ U := h.maps ⟨ha, hx⟩
    tip_eq (g := g) (a := a) (x := x) (germ h.reg ⟨ha, hx⟩) (germ hf hm) (hc.alt _ hm) (hc.shut _ hm)

end TrackOK

section

variable {X R : Type} [Reps X R] [Arcs X] [KClose X] {A : Set X}
variable {f : X × K × W → T n}

theorem reg_slice_right (hf : RegularZ r f (A ×ˢ interval ×ˢ S)) {a} (ha : a ∈ interval) :
    RegularZ r (fun p => f (p.1, a, p.2)) (A ×ˢ S) :=
  hf.comp (.pair (.fst .id') (.pair (.const a) (.snd .id')))
    (fun _ h => ⟨h.1, ha, h.2⟩)
    (fun _ _ _ h => mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp h).1,
      mem_kBall_prod.mpr ⟨mem_kBall, (mem_kBall_prod.mp h).2⟩⟩)

theorem reg_slice_left (hf : RegularZ r f (A ×ˢ interval ×ˢ S)) {x} (hx : x ∈ S) :
    RegularZ r (fun p => f (p.1, p.2, x)) (A ×ˢ interval) :=
  hf.comp (.pair (.fst .id') (.pair (.snd .id') (.const x)))
    (fun _ h => ⟨h.1, h.2, hx⟩)
    (fun _ _ _ h => mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp h).1,
      mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp h).2, mem_kBall⟩⟩)

variable [IntegrationTheory] [GenericTheory]

/-- The homotopy equation persists under averaging (tip and pullback
averaged independently). -/
theorem Ribbon.mean {p : X → K → Form (n + 1)} {q : X → K → Form n}
    {μ : MeasureZ X} [μ.Finite]
    (h : ∀ z ∈ μ.set, Ribbon r (p z) (q z) S)
    (hp : RegularZ r (fun u => p u.1 u.2.1 u.2.2) (μ.set ×ˢ interval ×ˢ S))
    (hq : RegularZ r (fun u => q u.1 u.2.1 u.2.2) (μ.set ×ˢ interval ×ˢ S)) :
    Ribbon r (fun a x => ∫ᶻ z, p z a x ∂μ) (fun a x => ∫ᶻ z, q z a x ∂μ) S where
  preg := (reg_swap hp).integralZ_finite
  qreg := (reg_swap hq).integralZ_finite
  cycle a ha := {
    alt := fun x hx => alt_integral fun z hz => ((h z hz).cycle a ha).alt x hx
    shut := fun x hx =>
      (d_integral (f := fun z => p z a) (reg_slice_right hp ha) hx).trans
        ((integralZ_congr fun z hz => ((h z hz).cycle a ha).shut x hx).trans
          (integralZ_zero _))
  }
  alt a ha x hx := alt_integral fun z hz => (h z hz).alt a ha x hx
  eqn a ha x hx :=
    (d_integral (f := fun z => q z a) (reg_slice_right hq ha) hx).trans <|
      (integralZ_congr fun z hz => (h z hz).eqn a ha x hx).trans <|
        (dif_integral (f := fun z t => p z t x) (reg_slice_left hp hx) ha 1).symm

end

section
variable {X R : Type} [Reps X R] [Arcs X] [KClose X]
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [KCartDiff]
variable {μ : MeasureZ X} [μ.Finite] {g : X → Track}

/-- Noise-averaged ribbon of a family of tracks. -/
theorem mean_track
    (h : Stable r (fun u => g u.1 u.2.1 u.2.2) (μ.set ×ˢ interval ×ˢ S) U)
    {f : Form (n + 1)} (hf : RegularZ r f U) (hc : Cocycle f U) :
    Ribbon r (fun a x => ∫ᶻ z, pb (g z a) f x ∂μ) (fun a x => ∫ᶻ z, tipForm (g z) f a x ∂μ) S := by
  have hj : RegularZ r (fun u => jac (g u.1 u.2.1) u.2.2) (μ.set ×ˢ interval ×ˢ S) := by
    refine .pi fun i => .pi fun j =>
      ((h.reg.difZ_snd (.const (0, unit j))).apply i).congr ?_
    exact fun u _ => congrFun (dif_right (g u.1) u.2.1 u.2.2 (unit j)).symm i
  have hv : RegularZ r (fun u => vel (g u.1) u.2.1 u.2.2) (μ.set ×ˢ interval ×ˢ S) :=
    (h.reg.difZ_snd (.const (1, 0))).congr fun u _ => (dif_left (g u.1) u.2.1 u.2.2 1).symm
  have hfg := hf.comp h.reg h.maps h.ball
  exact Ribbon.mean (p := fun z a => pb (g z a) f) (q := fun z => tipForm (g z) f)
    (fun z hz => TrackOK.ribbon (g := g z) (h.right hz) hf hc)
    (reg_pull hj hfg) (reg_tip hj hv hfg)

end

end

/-!
## Stationary cylinder primitive

The middle, non-microlocal, part of the ADS qecho gauge operator.
After going to reference coordinates we only need a classical primitive
preserving a fine uniform width, liftability and pathwise analyticity.
We use homotopy on explicit tracks.

* `centered`, for the top degree: contract space radially.
* `rel`, for degrees up to two: compact support version. First dilate to
  shrink support into a little cube. Then for each axis take homotopies
  shifting directly out of either side of the cube. Splice to get
  cube-supported output; this leaves an error term wedged with that
  axis. After all three spatial axes this has to vanish.
-/

open ZoomCalc
open scoped ZoomCalc.Fast

variable [Zoom] {n : ℕ} {w r : ℝ}

/-- Time period shift. We formulate periodicity by adding `tick j`. -/
def tick (j : K) : W := (2 * K.pi * j) • unit 0

def Clocked (S : Set W) {Y : Type} (f : W → Y) : Prop :=
  ∀ x ∈ S, ∀ j : K, IntK j → f (x + tick j) = f x

/-- A stationary problem, possibly with parameters. No phase decomposition
needed here; in the application all these fields will be phase-independent. -/
structure Deck (X : Type) where
  dom : Set X
  tests : Set (K → X)
  maps {p} : p ∈ tests → Set.MapsTo p delta dom
  r : ℝ
  nonneg : 0 ≤ r

variable {X R : Type} [Reps X R]

structure Fiber (D : Deck X) (w : ℝ) (a : X → Form n) (S : Set W) : Prop where
  reg : ∀ z ∈ D.dom, RegularZ D.r (a z) S
  clock : ∀ z ∈ D.dom, Clocked S (a z)
  price : ∀ z ∈ D.dom, ∀ x ∈ S, Price w (a z x)
  joint : LiftsOn (Function.uncurry a) (D.dom ×ˢ S)

/-- Stationary fields. -/
structure Grain (D : Deck X) (w : ℝ) (a : X → Form n) (S : Set W)
    : Prop extends Fiber D w a S where
  arc : ∀ p ∈ D.tests, ∀ x ∈ S, Arc (fun t => a (p t) x)

variable {D : Deck X} {S U : Set W}

/-! ### Prices, arcs and lifts -/

theorem price_pull {m : J} {a : T n} (hm : Price 0 m) (ha : Price w a) :
    Price w (pull m a) := by
  intro s
  rw [pull_apply]
  refine .sum fun t _ => ?_
  have p : Price _ (∏ k, m (t k) (s k)) :=
    .prod (fun k _ => (hm.apply _).apply _)
  simpa only [Finset.sum_const_zero, zero_add] using p.mul (ha.apply t)

theorem price_tip {m : J} {v : W} {a : T (n + 1)}
    (hm : Price 0 m) (hv : Price 0 v) (ha : Price w a) :
    Price w (tip m v a) := by
  refine .sum fun i _ => ?_
  have p : Price w (cut i a) := fun _ => ha.apply _
  simpa only [zero_add] using (hv.apply i).smul (price_pull hm p)

theorem lifts_pull {m : X → J} {a : X → T n} {A}
    (hm : LiftsOn m A) (ha : LiftsOn a A) :
    LiftsOn (fun z => pull (m z) (a z)) A :=
  have h := reg_pull (r := 0) (S := (Set.univ : Set (J × T n))) (.fst .id') (.snd .id')
  have l := h.liftsOn.comp (hm.pair ha) (fun _ _ => Set.mem_univ _)
  l

theorem lifts_tip {m : X → J} {v : X → W} {a : X → T (n + 1)} {A}
    (hm : LiftsOn m A) (hv : LiftsOn v A) (ha : LiftsOn a A) :
    LiftsOn (fun z => tip (m z) (v z) (a z)) A :=
  .sum fun i _ => .smul (hv.apply i) (lifts_pull hm (ha.linear (cut i)))

theorem arc_pull {m : K → J} {a : K → T n} (hm : Arc m) (ha : Arc a) :
    Arc (fun t => pull (m t) (a t)) := by
  apply arc_pi_iff.mpr
  intro s
  simp only [pull_apply]
  refine .sum fun t _ => .mul ?_ (ha.apply _)
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert k s' hk ih =>
    simp only [Finset.prod_insert hk]
    exact ((hm.apply _).apply _).mul ih

theorem arc_tip {m : K → J} {v : K → W} {a : K → T (n + 1)}
    (hm : Arc m) (hv : Arc v) (ha : Arc a) :
    Arc (fun t => tip (m t) (v t) (a t)) :=
  .sum fun i _ => .smul (hv.apply i) (arc_pull hm (ha.linear (cut i)))

/-! ### Stationary tracks -/

structure Plain (r : ℝ) (g : Track) (S : Set W) : Prop extends TrackOK r g S S where
  fee : ∀ t ∈ interval, ∀ x ∈ S, Price 0 (jac (g t) x)
  speed : ∀ t ∈ interval, ∀ x ∈ S, Price 0 (vel g t x)
  rotation : ∀ t x j, g t (x + tick j) = g t x + tick j

/-- Jacobian under time shifts. -/
theorem jac_tick {g : W → W} {j} (h : ∀ x, g (x + tick j) = g x + tick j)
    [ArcTheory] {x} (hx : HolAt g x) :
    jac g (x + tick j) = jac g x := by
  funext i k
  have e : HasDifZ g (x + tick j) (unit k) (difZ g x (unit k) + 0) := by
    refine ((hx.hasDifZ (unit k)).add (.const (tick j))).congr_line
      (Filter.Eventually.of_forall fun t => ?_)
    rw [add_right_comm x (tick j), h]
  rw [jac, e.difZ, add_zero]
  rfl

theorem Plain.track {g : Track} (h : Plain r g S) : TrackOK r g S S := h.toStable

namespace Plain

variable {g : Track} (h : Plain D.r g S) {t : K}
include h
variable [ArcTheory] [KCartDiff]

theorem pb_grain (ht : t ∈ interval) {a : X → Form n} (ha : Grain D w a S) :
    Grain D w (fun z => pb (g t) (a z)) S :=
  have hh : Stable D.r (g t) S S := h.right ht
  { reg := fun _ hz => hh.pb_reg (ha.reg _ hz)
    clock := by
      intro z hz x hx j hj
      rw [pb, jac_tick (fun x => h.rotation t x j) (germ hh.reg hx), h.rotation,
          ha.clock z hz _ (hh.maps hx) j hj]
      rfl
    price := fun _ hz _ hx => price_pull (h.fee t ht _ hx) (ha.price _ hz _ (hh.maps hx))
    joint :=
      have l := lifts_pull ((reg_jac hh.reg).liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2))
        (ha.joint.comp (LiftsOn.id.fst.pair (hh.reg.liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2)))
          (fun _ hx => ⟨hx.1, hh.maps hx.2⟩))
      l
    arc := fun _ hp _ hx => arc_pull (.const _) (ha.arc _ hp _ (hh.maps hx)) }

variable [IntegrationTheory] [GenericTheory]

theorem ray_grain {a : X → Form (n + 1)} (ha : Grain D w a S) :
    Grain D w (fun z => ray (tipForm g (a z))) S := by
  have hl z (hz : z ∈ D.dom) := h.track.reg_tipForm (ha.reg z hz)
  have hi z (hz : z ∈ D.dom) x (hx : x ∈ S) :
      LiftsOn (fun t => tipForm g (a z) t x) unitZ.set :=
    have l := (hl z hz).liftsOn.comp (.pair .id (.const x) (U := unitZ.set))
      (fun _ ht => ⟨unit_set ▸ ht, hx⟩)
    l
  refine {
    reg := fun z hz =>
      have a' : RegularZ D.r (Function.uncurry (tipForm g (a z))) (unitZ.set ×ˢ S) :=
        unit_set.symm ▸ hl z hz
      have q := (reg_swap a').integralZ_finite (μ := unitZ)
      q
    clock := ?_
    price := ?_
    joint := ?_
    arc := ?_
  }
  · intro z hz x hx j hj
    apply integralZ_congr
    rw [unit_set]
    intro t ht
    have hh : Stable D.r (g t) S S := h.right ht
    have e : vel g t (x + tick j) = vel g t x := by
      unfold vel
      simp only [h.rotation]
      have ht' := germ (h.reg.left (fun _ ht => ⟨ht, hx⟩)) ht
      have eh := ((ht'.hasDifZ 1).add (.const (tick j))).difZ
      rw [add_zero] at eh
      exact eh
    change tipForm g (a z) t (x + tick j) = _
    rw [tipForm, jac_tick (fun x => h.rotation t x j) (germ hh.reg hx), e,
        h.rotation, ha.clock z hz _ (hh.maps hx) j hj]
    rfl
  · intro z hz x hx
    rw [← zero_add w]
    apply price_integralZ_finite (by rw [unitZ_mass]; exact .one) (hi z hz x hx)
    rw [unit_set]
    intro t ht
    have q := price_tip (h.fee t ht x hx) (h.speed t ht x hx)
      (ha.price z hz (g t x) (show Function.uncurry g (t, x) ∈ S from h.maps ⟨ht, hx⟩))
    exact q
  · refine LiftsOn.integralZ_finite (μ := unitZ) (f := fun (p : X × W) t => tipForm g (a p.1) t p.2) ?_
    rw [unit_set]
    have hs : LiftsOn (fun p => (p.2, p.1.2)) ((D.dom ×ˢ S) ×ˢ interval) :=
      LiftsOn.id.snd.pair LiftsOn.id.fst.snd
    have hm : Set.MapsTo (fun p => (p.2, p.1.2)) ((D.dom ×ˢ S) ×ˢ interval)
        (interval ×ˢ S) :=
      fun _ hx => ⟨hx.2, hx.1.2⟩
    have l := lifts_tip ((reg_jac_snd h.reg).liftsOn.comp hs hm)
      (h.track.reg_vel.liftsOn.comp hs hm)
      (ha.joint.comp (LiftsOn.id.fst.fst.pair (h.reg.liftsOn.comp hs hm))
        (fun _ hx => ⟨hx.1.1, h.maps (hm hx)⟩))
    exact l
  · intro p hp x hx
    refine arc_integralZ_finite (μ := unitZ) (f := fun t b => tipForm g (a (p t)) b x) ?_
      (fun _ ht => hi _ (D.maps hp ht) _ hx)
    rw [unit_set]
    intro t ht
    have q := arc_tip (.const (jac (g t) x)) (.const (vel g t x))
      (ha.arc _ hp (g t x) (show Function.uncurry g (t, x) ∈ S from h.maps ⟨ht, hx⟩))
    exact q

end Plain

namespace Grain

variable {a b : X → Form n}

theorem add (ha : Grain D w a S) (hb : Grain D w b S) :
    Grain D w (fun z => a z + b z) S where
  reg z hz := (ha.reg z hz).add (hb.reg z hz)
  clock z hz x hx j hj := congrArg₂ (· + ·) (ha.clock z hz x hx j hj) (hb.clock z hz x hx j hj)
  price z hz x hx := (ha.price z hz x hx).add (hb.price z hz x hx)
  joint := ha.joint.add hb.joint
  arc p hp x hx := (ha.arc p hp x hx).add (hb.arc p hp x hx)

theorem sub (ha : Grain D w a S) (hb : Grain D w b S) :
    Grain D w (fun z => a z - b z) S where
  reg z hz := (ha.reg z hz).sub (hb.reg z hz)
  clock z hz x hx j hj := congrArg₂ (· - ·) (ha.clock z hz x hx j hj) (hb.clock z hz x hx j hj)
  price z hz x hx := (ha.price z hz x hx).sub (hb.price z hz x hx)
  joint := ha.joint.sub hb.joint
  arc p hp x hx := (ha.arc p hp x hx).sub (hb.arc p hp x hx)

theorem scale (ha : Grain D w a S) {c : W → K}
    (hc : RegularZ D.r c S) (hclock : Clocked S c) (hp : ∀ x, Price 0 (c x)) :
    Grain D w (fun z x => c x • a z x) S where
  reg z hz := hc.smul (ha.reg z hz)
  clock z hz x hx j hj := congrArg₂ (· • ·) (hclock x hx j hj) (ha.clock z hz x hx j hj)
  price z hz x hx := zero_add w ▸ (hp x).smul (ha.price z hz x hx)
  joint := (hc.liftsOn.comp LiftsOn.id.snd (fun _ h => h.2)).smul ha.joint
  arc p hp x hx := (Arc.const _).smul (ha.arc p hp x hx)

end Grain

theorem price_unit (i : Ix) : Price 0 (unit i) := by
  intro j
  rw [unit_eval]
  split
  · exact .one
  · exact .zero

theorem price_wedge {a : T n} (ha : Price w a) (i) :
    Price w (wed (unit i) a) := by
  intro s
  rw [wed_apply]
  refine .sum fun k _ => ?_
  have ht := (Price.one (A := K)).neg
  simpa only [mul_zero, zero_add] using
    ((ht.pow k.val).mul ((price_unit i).apply (s k))).mul
      (ha.apply (s ∘ k.succAbove))

theorem Grain.wedge {a : X → Form n} (ha : Grain D w a S) (i) :
    Grain D w (fun z x => wed (unit i) (a z x)) S where
  reg z hz := (ha.reg z hz).linear _
  clock z hz x hx j hj := congrArg _ (ha.clock z hz x hx j hj)
  joint := ha.joint.linear _
  arc p hp x hx := (ha.arc p hp x hx).linear _
  price z hz x hx := price_wedge (ha.price z hz x hx) i

/-! ### Affine tracks -/

/-- Region for the cube argument. -/
def room : Set W := {x | Price 0 (space x)}

theorem radius_bound {x : W} (hx : x ∈ kTube) : krad (space x) ≤ 1 := by
  rw [← sq_le_one_iff₀ (krad_nonneg _), krad_sq]
  exact hx

theorem tube_room : kTube ⊆ room := fun _ hx =>
  price_krad_iff.mp (Price.one.of_le (krad_nonneg _) (radius_bound hx))

def spatial : W →ₗ[K] W where
  toFun x i := if i = 0 then 0 else x i
  map_add' _ _ := by funext i; simp; split <;> simp
  map_smul' _ _ := by funext i; simp

theorem spatial_val (x : W) (i : Ix) :
    spatial x i = if i = 0 then 0 else x i := rfl

theorem spatial_price {x : W} (hx : Price r (space x)) :
    Price r (spatial x) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [spatial_val, ite_eq_left rfl]; exact .zero
  | succ i =>
    rw [spatial_val, ite_eq_right i.succ_ne_zero]
    exact hx.apply i

theorem space_price {x : W} (hx : Price r x) : Price r (space x) :=
  fun i => hx.apply i.succ

theorem tick_spatial (j) : spatial (tick j) = 0 := by
  funext i
  by_cases h : i = 0 <;> simp [spatial_val, h, tick, unit_eval, Ne.symm]

def slide (c : K) (v : W) : Track :=
  fun t x => x + (1 - t) • (c • spatial x + v)

theorem slide_end (c v) : slide c v 1 = id := by
  funext x
  rw [slide, sub_self, zero_smul, add_zero, id_eq]

theorem slide_dif (c v t x u) :
    difZ (slide c v t) x u = u + (1 - t) • c • spatial u := by
  have h := HasDifZ.id (x := x) (v := u)
  have e := (h.add ((((h.linear spatial).const_smul c).add (.const v)).const_smul (1 - t))).difZ
  rw [add_zero] at e
  exact e

theorem slide_vel (c v t x) :
    vel (slide c v) t x = -(c • spatial x + v) := by
  have h := (HasDifZ.const (1 : K)).sub (HasDifZ.id (x := t) (v := 1))
  have e := ((HasDifZ.const x).add (h.smul (.const (c • spatial x + v)))).difZ
  rw [smul_zero, add_zero, zero_sub, neg_one_smul, zero_add] at e
  exact e

private theorem psmul {a : K} {b : W} (ha : Price 0 a) (hb : Price 0 b) :
    Price 0 (a • b) := by simpa only [zero_add] using ha.smul hb

theorem price_interval {t} (ht : t ∈ interval) : Price 0 t :=
  Price.one.of_le ht.1 ht.2

theorem slide_room {c v} (hc : Price 0 c) (hv : Price 0 v) {t} (ht : t ∈ interval)
    {x} (hx : x ∈ room) : slide c v t x ∈ room :=
  Price.add hx (space_price (psmul (Price.one.sub (price_interval ht))
    ((psmul hc (spatial_price hx)).add hv)))

theorem plain_slide (hr : 0 ≤ r) {c v} (hc : Price 0 c) (hv : Price 0 v)
    (hs : S ⊆ room) (hm : ∀ t ∈ interval, Set.MapsTo (slide c v t) S S) :
    Plain r (slide c v) S where
  reg := .add (.snd .id') (.smul (.sub (.const 1) (.fst .id'))
    (.add (.smul (.const c) ((RegularZ.id').snd.linear spatial)) (.const v)))
  maps := fun _ h => hm _ h.1 h.2
  ball := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨s, y⟩ h
    have ht' : High r (s - t) := (mem_kBall_prod.mp h).1
    have hx' : High r (y - x) := (mem_kBall_prod.mp h).2
    have hs' : Price 0 s := by
      simpa only [sub_add_cancel] using (ht'.price.mono hr).add (price_interval ht)
    have hp := (psmul hc (spatial_price (hs hx))).add hv
    change High r (slide _ _ s y - slide _ _ t x)
    rw [slide, slide, add_sub_add_comm]
    apply hx'.add
    rw [← sub_add_sub_cancel _ ((1 - s) • (c • spatial x + v))]
    apply High.add
    · rw [← smul_sub, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
      have hsp : High r (spatial (y - x)) :=
        let ⟨_, hq, h⟩ := hx'
        ⟨_, hq, spatial_price (space_price h)⟩
      simpa only [zero_add] using (Price.one.sub hs').smul_high (hc.smul_high hsp)
    · rw [← sub_smul, sub_sub_sub_cancel_left]
      simpa only [add_zero] using ht'.sub_symm.smul_price hp
  fee := by
    intro t ht x hx i j
    rw [jac, slide_dif]
    have hu := price_unit j
    exact (hu.add (psmul (Price.one.sub (price_interval ht))
      (psmul hc (spatial_price (space_price hu))))).apply i
  speed := by
    intro t _ x hx
    rw [slide_vel]
    exact ((psmul hc (spatial_price (hs hx))).add hv).neg
  rotation := by
    intro t x j
    rw [slide, slide, map_add, tick_spatial, add_zero, add_right_comm]

theorem plain_room (hr : 0 ≤ r) {c v} (hc : Price 0 c) (hv : Price 0 v) :
    Plain r (slide c v) room :=
  plain_slide hr hc hv .rfl fun _ ht _ => slide_room hc hv ht

theorem slide_space (c t) (x) :
    space (slide c 0 t x) = (1 + (1 - t) * c) • space x := by
  funext i
  change slide c 0 t x i.succ = (1 + (1 - t) * c) • x i.succ
  rw [slide, add_zero, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, spatial_val,
      ite_eq_right i.succ_ne_zero, add_smul, one_smul, mul_smul]

/-! ### Absolute primitive -/

/-- Contract space to the axis. Gives an absolute primitive when degree
is at least two, in particular in top degree. -/
def centered (a : Form (n + 1)) := ray (tipForm (slide (-1) 0) a)

theorem plain_centered (hr : 0 ≤ r) :
    Plain r (slide (-1) 0) kTube := by
  refine plain_slide hr Price.one.neg .zero tube_room ?_
  intro t ht x hx
  change space _ ⬝ᵥ space _ ≤ 1
  rw [slide_space, mul_neg_one, ← sub_eq_add_neg, sub_sub_cancel,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have zp : 0 ≤ space x ⬝ᵥ space x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (mul_le_of_le_one_left (mul_nonneg ht.1 zp) ht.2).trans
    ((mul_le_of_le_one_left zp ht.2).trans hx)

structure Finds (a : Form (n + 1)) (b : Form n) (S : Set W) : Prop where
  alt : ∀ x ∈ S, Alt (b x)
  eqn : ∀ x ∈ S, d b x = a x

theorem zero_in : (0 : K) ∈ interval := ⟨le_rfl, zero_le_one⟩

section
variable [KCartDiff] [ArcTheory] [IntegrationTheory]

theorem centered_grain [GenericTheory] {a : X → Form (n + 1)} (ha : Grain D w a kTube) :
    Grain D w (fun z => centered (a z)) kTube :=
  (plain_centered D.nonneg).ray_grain ha

theorem centered_finds (hr : 0 ≤ r) {a : Form (n + 2)} (ha : RegularZ r a kTube)
    (hc : Cocycle a kTube) :
    Finds a (centered a) kTube := by
  have h := (plain_centered hr).track
  have b := h.ribbon ha hc
  refine ⟨fun _ => b.alt_ray, fun x hx => ?_⟩
  rw [centered, b.d_ray hx, slide_end, pb_id, sub_eq_self, pb]
  apply (hc.alt _ ((h.right zero_in).maps hx)).pull_single_row (i := 0)
  intro j hj
  funext k
  rw [jac, slide_dif, sub_zero, one_smul, neg_one_smul, Pi.add_apply, Pi.neg_apply,
      spatial_val, ite_eq_right hj, add_neg_cancel, Pi.zero_apply]

end

/-! ### Cube primitive -/

def cube : Set W := {x | ∀ i : Ix, i ≠ 0 → |x i| ≤ 1 / 4}

/-- Weight the homotopy into the positive side. -/
def chi (s : K) := K.smoothTransition (8 * s)

def slope (s : K) := difZ chi s 1

theorem price_chi (s : K) : Price 0 (chi s) := Price.smoothTransition _

theorem chi_zero {s} (hs : s ≤ 0) : chi s = 0 :=
  K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs)

theorem chi_one {s} (hs : 1 / 4 ≤ s) : chi s = 1 :=
  K.smoothTransition.one_of_one_le (by linarith only [hs])

theorem reg_chi [ElemTheory] : RegularZ 0 chi Set.univ := by
  refine regularZ_smoothTransition.comp (.mul (.const 8) .id') (Set.mapsTo_univ _ _) ?_
  intro x _ y hy
  change High 0 (8 * y - 8 * x)
  rw [← mul_sub]
  simpa only [zero_add] using (Price.ofNat (A := K) 8).mul_high hy

theorem reg_slot (hr : 0 ≤ r) {c : K → K} (h : RegularZ 0 c Set.univ) (i : Ix) :
    RegularZ r (fun x => c (x i)) S := by
  refine h.comp (.apply .id' i) (Set.mapsTo_univ _ _) ?_
  rintro x _ y ⟨_, hq, hy⟩
  have hy' : Price _ (y - x) := hy
  exact ⟨_, hr.trans_lt hq, hy'.apply i⟩

theorem clock_slot {i : Ix} (hi : i ≠ 0) (c : K → K) : Clocked S (fun x => c (x i)) := by
  intro x _ j _
  change c _ = _
  simp only [Pi.add_apply, tick, Pi.smul_apply, unit_eval, ite_eq_right (Ne.symm hi), smul_zero,
    add_zero]

theorem price_slope [ElemTheory] [ArcTheory] (s : K) : Price 0 (slope s) := by
  have h : Hol chi (disc 0 s) := reg_chi.hol s (Set.mem_univ _)
  simpa only [zero_add, sub_zero, slope] using h.price_difZ_disc (fun _ _ => price_chi _) mem_kBall .one

theorem slope_row [ElemTheory] [ArcTheory] (x : W) (i : Ix) :
    (fun j => difZ (fun y => chi (y i)) x (unit j)) = slope (x i) • unit i := by
  funext j
  have h := germ reg_chi (Set.mem_univ (x i))
  rw [h.difZ_comp (f := fun y : W => y i) (.apply .id i), HolAt.id.difZ_apply, difZ_id, h.difZ_eq_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  simp only [slope, unit_eval, eq_comm]

/-- Homotopy endpoint to either side of axis i. -/
def shift (i : Ix) (s : K) := slide 0 (s • unit i)

def arm (i : Ix) (s : K) (a : Form (n + 1)) : Form n :=
  ray (tipForm (shift i s) a)

/-- Localized homotopy and residue. -/
def splice (i : Ix) (a : Form (n + 1)) : Form n :=
  arm i (-1) a + (fun x => chi (x i) • ((arm i 1 a - arm i (-1) a) x))

def scrap (i : Ix) (a : Form (n + 1)) : Form (n + 1) :=
  fun x => slope (x i) • wed (unit i) ((arm i (-1) a - arm i 1 a) x)

theorem shift_coord (i s t x j) :
    shift i s t x j = if i = j then x j + (1 - t) * s else x j := by
  rw [shift, slide, zero_smul, zero_add, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, unit_eval]
  split
  · rw [smul_eq_mul, smul_eq_mul, mul_one]
  · rw [smul_zero, smul_zero, add_zero]

theorem plain_shift (hr : 0 ≤ r) (i) {s} (hs : Price 0 s) : Plain r (shift i s) room :=
  plain_room hr .zero (psmul hs (price_unit i))

section
variable [KCartDiff] [ArcTheory] [IntegrationTheory] [GenericTheory]

variable {a : X → Form (n + 1)} (ha : Grain D w a room)
include ha

theorem arm_grain (i : Ix) {s} (hs : Price 0 s) :
    Grain D w (fun z => arm i s (a z)) room :=
  (plain_shift D.nonneg i hs).ray_grain ha

variable [ElemTheory] {i : Ix}

theorem splice_grain (hi : i ≠ 0) : Grain D w (fun z => splice i (a z)) room :=
  have hm := arm_grain ha i Price.one.neg
  have h := hm.add (((arm_grain ha i .one).sub hm).scale (reg_slot D.nonneg reg_chi i)
    (clock_slot hi _) (fun _ => price_chi _))
  h

theorem scrap_grain (hi : i ≠ 0) : Grain D w (fun z => scrap i (a z)) room :=
  have hs : RegularZ 0 slope Set.univ := reg_chi.difZ_self (.const 1)
  have h := (((arm_grain ha i Price.one.neg).sub (arm_grain ha i .one)).wedge i).scale
    (reg_slot D.nonneg hs i) (clock_slot hi _) (fun _ => price_slope _)
  h

end

def Little (a : Form n) : Prop := ∀ x ∈ room, x ∉ cube → a x = 0

theorem ray_zero {g : Track} {a : Form (n + 1)} {x}
    (h : ∀ t ∈ interval, a (g t x) = 0) :
    ray (tipForm g a) x = 0 := by
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  rw [unit_set]
  intro t ht
  simp only [tipForm, h t ht, tip, map_zero, smul_zero, Finset.sum_const_zero]

section
variable {a : Form (n + 1)} {x : W} {i : Ix}

theorem shift_room {s} (hs : Price 0 s) {t} (ht : t ∈ interval)
    (hx : x ∈ room) : shift i s t x ∈ room :=
  slide_room .zero (psmul hs (price_unit i)) ht hx

theorem outside {j : Ix} (hj : j ≠ 0) (h : 1 / 4 < |x j|) : x ∉ cube :=
  fun hx => h.not_ge (hx j hj)

theorem Little.no_arm (h : Little a) (hx : x ∈ room) {s} (hs : Price 0 s)
    {j} (hj : j ≠ 0) (hl : ∀ t ∈ interval, 1 / 4 < |shift i s t x j|) :
    arm i s a x = 0 :=
  ray_zero fun _ ht => h _ (shift_room hs ht hx) (outside hj (hl _ ht))

theorem Little.splice (h : Little a) (i) : Little (splice i a) := by
  intro x hx hn
  change ¬ ∀ j : Ix, j ≠ 0 → |x j| ≤ 1 / 4 at hn
  push Not at hn
  obtain ⟨j, hj, hl⟩ := hn
  rw [Gauge.splice, Pi.add_apply, Pi.sub_apply]
  by_cases e : i = j
  · subst i
    rcases lt_or_ge (x j) 0 with hm|hm
    · rw [abs_of_neg hm] at hl
      rw [chi_zero hm.le, zero_smul, add_zero]
      apply h.no_arm hx Price.one.neg hj
      intro t ht
      rw [shift_coord, ite_eq_left rfl, mul_neg_one]
      exact lt_of_lt_of_le (by linarith only [hl, ht.2]) (neg_le_abs _)
    · rw [abs_of_nonneg hm] at hl
      rw [chi_one hl.le, one_smul, add_sub_cancel]
      apply h.no_arm hx .one hj
      intro t ht
      rw [shift_coord, ite_eq_left rfl, mul_one]
      exact lt_of_lt_of_le (by linarith only [hl, ht.2]) (le_abs_self _)
  · have hz {s} (hs : Price 0 s) : arm i s a x = 0 :=
      h.no_arm hx hs hj fun t _ => by rw [shift_coord, ite_eq_right e]; exact hl
    rw [hz Price.one.neg, hz .one, sub_self, smul_zero, add_zero]

theorem Little.weight (h : Little a) (hx : x ∈ room) (hi : i ≠ 0) :
    chi (x i) • pb (shift i 1 0) a x = 0 ∧
      chi (x i) • pb (shift i (-1) 0) a x = pb (shift i (-1) 0) a x := by
  have hz {s} (hs : Price 0 s) (e : 1 / 4 < |x i + s|) :
      pb (shift i s 0) a x = 0 := by
    rw [pb, h _ (shift_room hs zero_in hx), map_zero]
    exact outside hi (by rwa [shift_coord, ite_eq_left rfl, sub_zero, one_mul])
  constructor
  · rcases le_total (x i) 0 with hl|hl
    · rw [chi_zero hl, zero_smul]
    · rw [hz .one (lt_of_lt_of_le (by linarith only [hl]) (le_abs_self _)), smul_zero]
  · rcases le_total (1 / 4) (x i) with hl|hl
    · rw [chi_one hl, one_smul]
    · rw [hz Price.one.neg (lt_of_lt_of_le (by linarith only [hl]) (neg_le_abs _)), smul_zero]

theorem scrap_uses (i : Ix) (a : Form (n + 1)) (x) : Uses i (scrap i a x) :=
  (uses_wed (fun j e => show unit i j = 0 by rw [unit_eval, ite_eq_right (Ne.symm e)]) _).smul _

theorem tip_shift (i s) (a : Form (n + 1)) (t x) :
    tipForm (shift i s) a t x = (-s) • cut i (a (shift i s t x)) := by
  have jm : jac (shift i s t) x = unit := by
    funext j k
    rw [jac, shift, slide_dif, zero_smul, smul_zero, add_zero]
    simp only [unit_eval, eq_comm]
  have v : vel (shift i s) t x = (-s) • unit i := by
    rw [shift, slide_vel, zero_smul, zero_add, neg_smul]
  rw [tipForm, jm, v, tip]
  simp [unit_eval, ite_smul, pull_unit]

theorem scrap_preserves (hx : x ∈ room) {j} (hne : i ≠ j)
    (h : ∀ x ∈ room, Uses j (a x)) : Uses j (scrap i a x) := by
  have hu {s} (hs : Price 0 s) : Uses j (arm i s a x) := by
    intro u he
    rw [arm, ray, integralZ_apply]
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    rw [unit_set]
    intro t ht
    change tipForm (shift i s) a t x u = 0
    rw [tip_shift]
    exact ((h _ (shift_room hs ht hx)).cutrow hne).smul _ _ he
  exact (((hu Price.one.neg).sub (hu .one)).wedge _).smul _

end

open Filter

theorem room_near {x : W} (hx : x ∈ room) : ∀ᶠ y in nhdsZ x, y ∈ room := by
  filter_upwards [eventually_high_nhdsZ (x := x) 0] with y hy
  rw [← sub_add_cancel y x]
  exact (space_price hy.price).add hx

theorem outside_near {x : W} (hn : x ∉ cube) : ∀ᶠ y in nhdsZ x, y ∉ cube := by
  change ¬ ∀ j : Ix, j ≠ 0 → |x j| ≤ 1 / 4 at hn
  push Not at hn
  obtain ⟨j, hj, h⟩ := hn
  obtain ⟨p, hp⟩ := exists_low (sub_pos.mpr h).ne'
  filter_upwards [eventually_high_nhdsZ (x := x) p] with y hy
  have e : |y j - x j| < |x j| - 1 / 4 := by
    simpa only [Pi.sub_apply, abs_of_pos (sub_pos.mpr h)] using (hy.apply j).abs_lt hp
  rw [abs_sub_comm] at e
  apply outside hj
  linarith only [e, abs_sub_abs_le_abs_sub (x j) (y j)]

theorem Little.d {a : Form n} (h : Little a) : Little (Gauge.d a) := by
  intro x hx hn
  have e : a =ᶠ[nhdsZ x] (fun _ => 0) := by
    filter_upwards [room_near hx, outside_near hn] using h
  rw [d_congr e, d_const]

/-- Input to an axis step. -/
structure Piece (D : Deck X) (w : ℝ) (a : X → Form (n + 1)) : Prop where
  grain : Grain D w a room
  cycle : ∀ z ∈ D.dom, Cocycle (a z) room
  little : ∀ z ∈ D.dom, Little (a z)

/-- Three successive axes. -/
def three (a : Form (n + 1)) : Form n :=
  splice 1 a + splice 2 (scrap 1 a) + splice 3 (scrap 2 (scrap 1 a))

namespace Piece

variable [KCartDiff] [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable {a : X → Form (n + 1)} (ha : Piece D w a)
include ha
variable {z : X} {x : W} {i : Ix}

theorem d_splice (hi : i ≠ 0) (hz : z ∈ D.dom) (hx : x ∈ room) :
    d (splice i (a z)) x = a z x - scrap i (a z) x := by
  have hb {s} (hs : Price 0 s) := germ ((arm_grain ha.grain i hs).reg z hz) hx
  have hd {s} (hs : Price 0 s) :
      d (arm i s (a z)) x = a z x - pb (shift i s 0) (a z) x := by
    have b := (plain_shift D.nonneg i hs).track.ribbon (ha.grain.reg z hz) (ha.cycle z hz)
    rw [arm, b.d_ray hx, shift, slide_end, pb_id]
  have hp : HolAt (arm i 1 (a z)) x := hb .one
  have hm : HolAt (arm i (-1) (a z)) x := hb Price.one.neg
  have hpm : HolAt (arm i 1 (a z) - arm i (-1) (a z)) x := hp.sub hm
  have hc := germ (reg_slot D.nonneg reg_chi i) hx
  have ⟨hz₁, hz₂⟩ := (ha.little z hz).weight hx hi
  rw [splice, d_add hm (hc.smul hpm), d_scale hc hpm, d_sub hp hm, hd .one,
    hd Price.one.neg, slope_row, wed_row_smul, scrap]
  simp only [Pi.sub_apply, map_sub, smul_sub, hz₁, hz₂]
  abel

theorem scrap_piece (hn : n < 2) (hi : i ≠ 0) :
    Piece D w (fun z => scrap i (a z)) where
  grain := scrap_grain ha.grain hi
  little z hz x hx ho := by
    have hd := ha.d_splice hi hz hx
    have h := ha.little z hz
    rw [h x hx ho, (h.splice i).d x hx ho, zero_sub] at hd
    exact neg_eq_zero.mp hd.symm
  cycle z hz := {
    alt := by
      intro x hx
      rw [← sub_sub_cancel (a z x) (scrap i (a z) x), ← ha.d_splice hi hz hx]
      exact ((ha.cycle z hz).alt x hx).sub (alt_d hn _ _)
    shut := by
      intro x hx
      have e : scrap i (a z) =ᶠ[nhdsZ x] a z - d (splice i (a z)) := by
        filter_upwards [room_near hx] with y hy
        rw [Pi.sub_apply, ha.d_splice hi hz hy, sub_sub_cancel]
      have hr := (splice_grain ha.grain hi).reg z hz
      rw [d_congr e, d_sub (germ (ha.grain.reg z hz) hx) (germ (reg_d hr) hx),
          d_d (germ hr hx), (ha.cycle z hz).shut x hx, sub_self]
  }

theorem three_works (hn : n < 2) :
    Grain D w (fun z => three (a z)) room ∧
    ∀ z ∈ D.dom, Finds (a z) (three (a z)) room ∧ Little (three (a z)) := by
  have i : (1 : Ix) ≠ 0 := by decide
  have j : (2 : Ix) ≠ 0 := by decide
  have k : (3 : Ix) ≠ 0 := by decide
  have hb := ha.scrap_piece hn i
  have hc := hb.scrap_piece hn j
  have g := splice_grain ha.grain i
  have h := splice_grain hb.grain j
  have l := splice_grain hc.grain k
  refine ⟨(g.add h).add l, fun z hz => ⟨⟨fun _ _ => alt_small hn _, fun x hx => ?_⟩, ?_⟩⟩
  · have e : scrap 3 (scrap 2 (scrap 1 (a z))) x = 0 := by
      apply uses123 (by omega)
      · exact scrap_preserves hx (by decide) fun _ hy =>
          scrap_preserves hy (by decide) fun _ _ => scrap_uses _ _ _
      · exact scrap_preserves hx (by decide) fun _ _ => scrap_uses _ _ _
      · exact scrap_uses _ _ _
    rw [three, d_add (germ ((g.add h).reg z hz) hx) (germ (l.reg z hz) hx),
        d_add (germ (g.reg z hz) hx) (germ (h.reg z hz) hx),
        ha.d_splice i hz hx, hb.d_splice j hz hx, hc.d_splice k hz hx, e]
    abel
  · intro x hx hn
    rw [three, Pi.add_apply, Pi.add_apply, (ha.little z hz).splice _ x hx hn,
        (hb.little z hz).splice _ x hx hn, (hc.little z hz).splice _ x hx hn]
    simp only [add_zero]

end Piece

/-! ### Dilation -/

def dilate : Track := slide 7 0

theorem plain_dilate (hr : 0 ≤ r) : Plain r dilate room :=
  plain_room hr (Price.ofNat _) .zero

/-- Compact-support primitive on the tube. Input to be extended by
zero elsewhere in space. -/
def rel (a : Form (n + 1)) : Form n :=
  ray (tipForm dilate a) + three (pb (dilate 0) a)

theorem in_cube_of_dilate {x} (h : dilate 0 x ∈ kTube) : x ∈ cube := by
  intro i hi
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    have p : |space (dilate 0 x) i| ≤ 1 := by
      rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs, sq]
      exact le_trans (Finset.single_le_sum (f := fun j =>
        space (dilate 0 x) j * space (dilate 0 x) j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)) h
    rw [dilate, slide_space, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos
        (by norm_num : (0 : K) < 1 + (1 - 0) * 7)] at p
    change |space x i| ≤ _
    linarith only [p]

/-- In addition to giving a primitive, the construction preserves vanishing
near the boundary, with a test by radial segments. -/
theorem rel_works [KCartDiff] [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
    {a : X → Form (n + 1)} (hn : n < 2) (ha : Grain D w a room)
    (hc : ∀ z ∈ D.dom, Cocycle (a z) room)
    (hs : ∀ z ∈ D.dom, ∀ x ∈ room, x ∉ kTube → a z x = 0) :
    Grain D w (fun z => rel (a z)) room ∧
    ∀ z ∈ D.dom, Finds (a z) (rel (a z)) room ∧
      ∀ x ∈ room, x ∉ cube → (∀ t ∈ interval, a z (dilate t x) = 0) → rel (a z) x = 0 := by
  have hd := plain_dilate D.nonneg
  have g : Stable D.r (dilate 0) room room := hd.right zero_in
  have h : Piece D w (fun z => pb (dilate 0) (a z)) := {
    grain := hd.pb_grain zero_in ha
    cycle := fun z hz => g.pb_cocycle (ha.reg z hz) (hc z hz)
    little := by
      intro z hz x hx ho
      rw [pb, hs z hz _ (g.maps hx) (fun h => ho (in_cube_of_dilate h)), map_zero]
  }
  obtain ⟨hb, hq⟩ := h.three_works hn
  have hp := hd.ray_grain ha
  refine ⟨hp.add hb, fun z hz => ⟨⟨fun _ _ => alt_small hn _, fun x hx => ?_⟩, ?_⟩⟩
  · have h1 : dilate 1 = id := slide_end _ _
    rw [rel, d_add (germ (hp.reg z hz) hx) (germ (hb.reg z hz) hx),
        (hd.track.ribbon (ha.reg z hz) (hc z hz)).d_ray hx, (hq z hz).1.eqn x hx, h1, pb_id,
        sub_add_cancel]
  · intro x hx ho he
    rw [rel, Pi.add_apply, ray_zero he, (hq z hz).2 x hx ho, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge
