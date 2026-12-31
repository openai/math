module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Radial primitives through a potential coincidence

Use a radial shift (matching the singular heading when needed) as
a change of variables over a fixed interval in the primitive. Its
end misses the desired variable endpoint by a remainder that is
short *in sheet cells*. Thus partial integration preserves sheet
regularity. Full moments enjoy a broad disc width in the remaining
variables when neither endpoint meets the support.

Integrals are in stretched radius (e.g. the primitive's physical
radial derivative is `1/s` times the integrand).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

variable (e : Port)

theorem arc_setR {y : K → KV 4} {v : K → K} (hy : Arc y) (hv : Arc v) :
    Arc (fun t => e.setR (y t) (v t)) :=
  arc_rad hy ((Arc.const _).add ((Arc.const _).mul hv))

theorem lifts_setR {A B : Type} [Reps A B] {U : Set A} {y : A → KV 4} {v : A → K}
    (hy : LiftsOn y U) (hv : LiftsOn v U) :
    LiftsOn (fun t => e.setR (y t) (v t)) U :=
  liftsOn_rad hy ((LiftsOn.const _).add ((LiftsOn.const _).mul hv))

variable {F R : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]

def slot (f : KV 4 → F) (y : KV 4) (l u : K) : F :=
  ∫ᶻ v in l..u, f (e.setR y v)

def prim (f : KV 4 → F) (l : K) (y : KV 4) :=
  e.slot f y l (e.r y)

theorem slot_rad (f : KV 4 → F) (y v l u) :
    e.slot f (e.setR y v) l u = e.slot f y l u := by
  simp only [slot, setR_setR]

variable {e} {b : Bool} {f : KV 4 → F} {y : KV 4} {l u : K}

namespace Ready

theorem nearZ_band (hu : u ∈ e.P.band) : NearZ u e.P.band :=
  ⟨0, fun _ k => band_near hu k⟩

theorem band_box (hl : l ∈ e.P.band) (hu : u ∈ e.P.band) :
    (boxZ l u).set ⊆ e.P.band := by
  rw [boxZ_set_k]; exact band_between hl hu

variable (h : e.Ready)
include h

theorem prim_rad (f : KV 4 → F) (l y u) :
    e.prim f l (e.setR y u) = e.slot f y l u := by
  rw [prim, h.r_setR, slot_rad]

theorem box_setR {p} {z} (k : z ∈ disc p y) (g : High p (u - l)) :
    e.setR z u ∈ e.box p (e.setR y l) := by
  simpa only [thin_rad] using h.thin_box (disc_rad k g)

omit [AddCommGroup F] [Prices F] [Arcs F] in
theorem lifts_line [Reps F R] (k : LiftsOn f e.pad) (hy : y ∈ e.pad) :
    LiftsOn (fun v => f (e.setR y v)) e.P.band :=
  k.comp (e.lifts_setR (.const y) .id) (fun _ hv => h.pad_setR hy.2 hv)

section
variable [Reps F R] [AddCommGroup R] [Module ℝ R] [RepsCart F R] [IntegrationTheory]

theorem lifts_prim (k : LiftsOn f e.pad) (hl : l ∈ e.P.band) :
    LiftsOn (e.prim f l) e.pad :=
  liftsOn_boxZ (.const l) (e.lifts_r.mono (Set.subset_univ _))
    (k.comp (e.lifts_setR LiftsOn.id.fst LiftsOn.id.snd)
      (fun _ g => h.pad_setR g.1.2 (band_box hl g.1.1 g.2)))

theorem slot_add (k : LiftsOn f e.pad) (hy : y ∈ e.pad) (hl : l ∈ e.P.band)
    (hu : u ∈ e.P.band) {v} (hv : v ∈ e.P.band) :
    e.slot f y l u + e.slot f y u v = e.slot f y l v :=
  boxZ_add_k ((h.lifts_line k hy).mono (Set.union_subset
    (band_between hl hu) (band_between hu hv)))

theorem has_slot (k : LiftsOn f e.pad) (hy : y ∈ e.pad) (hl : l ∈ e.P.band)
    (hu : u ∈ e.P.band) :
    HasDifZ (e.slot f y l) u 1 (f (e.setR y u)) :=
  hasDifZ_primitive (h.lifts_line k hy) (band_between hl hu) (nearZ_band hu)

/-- Substitution keeping both the old and new paths inside the band. -/
theorem slot_subst (k : LiftsOn f e.pad) (hy : y ∈ e.pad)
    (hl : l ∈ e.P.band) (hu : u ∈ e.P.band)
    {φ ψ : K → K} (ap : LiftsOn φ e.P.band) (ad : LiftsOn ψ e.P.band)
    (mp : Set.MapsTo φ e.P.band e.P.band)
    (dp : ∀ v ∈ e.P.band, HasDifZ φ v 1 (ψ v)) :
    (∫ᶻ v in l..u, ψ v • f (e.setR y (φ v))) = e.slot f y (φ l) (φ u) := by
  have lp : LiftsOn (e.slot f y l) e.P.band :=
    liftsOn_boxZ (f := fun _ v => f (e.setR y v)) (.const l) .id
      ((h.lifts_line k hy).comp LiftsOn.id.snd fun _ g => band_box hl g.1 g.2)
  have bc := band_between hl hu
  have eq := integralZ_eq_sub ((lp.comp ap mp).mono bc)
    ((ad.smul ((h.lifts_line k hy).comp ap mp)).mono bc)
    (fun v gv =>
      have kv := bc (Set.uIoo_subset_uIcc_self gv)
      (h.has_slot k hy hl (mp kv)).comp_k (dp v kv))
  exact eq.trans (sub_eq_of_eq_add' (h.slot_add k hy hl (mp hl) (mp hu)).symm)

end

theorem cell_between [AxK.Theory] [ArcTheory] {z}
    (hl : e.setR y l ∈ e.cell b z) (hu : e.setR y u ∈ e.cell b z)
    {v} (gv : v ∈ Set.uIcc l u) :
    e.setR y v ∈ e.cell b z := by
  apply h.cell_trans hl
  have ku := h.cell_trans (h.cell_symm hl) hu
  have uv : High e.P.T (u - l) := by
    simpa only [h.r_setR] using (h.cell_box _ _ ku).2
  have arr (w) : e.expand (e.setR y w) = e.expand (e.setR y l) + (w-l) • ray := by
    rw [h.expand_setR, h.expand_setR, ← withRad_add_ray, add_sub_cancel]
  change e.Near .. at ku ⊢
  rw [arr u] at ku
  rw [arr v]
  exact h.near_radial b uv ku (Set.abs_sub_left_of_mem_uIcc gv)

theorem box_between {z p}
    (hl : e.setR y l ∈ e.box p z) (hu : e.setR y u ∈ e.box p z)
    {v} (gv : v ∈ Set.uIcc l u) :
    e.setR y v ∈ e.box p z := by
  have uv : High p (u - l) := by
    simpa only [h.r_setR] using (e.box_trans (box_symm hl) hu).2
  exact e.box_trans hl (h.box_setR mem_disc_self (uv.of_abs_le (Set.abs_sub_left_of_mem_uIcc gv)))

end Ready

/-- Path `γ`, based roughly around `y`, with a chosen alignment `a`. -/
structure Whistle (e : Port) (b : Bool) where
  y : KV 4
  pad : y ∈ e.pad
  γ : K → KV 4
  arc : Arc γ
  path : Set.MapsTo γ delta (e.box e.P.T y)
  a : e.Alignment b
  cover : ∀ v ∈ e.P.band, e.expand (e.setR y v) ∈ a.U

namespace Whistle
variable (w : e.Whistle b)

def pair (t v : K) : KV 4 × KV 4 := (withRad w.y v, withRad (w.γ t) v)
def φ (t v : K) := v + w.a.D (w.pair t v)
def ψ (t v : K) := 1 + difZ w.a.D (w.pair t v) (ray, ray)

variable (h : e.Ready) {t v : K}
include h

theorem here (kv : v ∈ e.P.band) : withRad w.y v ∈ w.a.U := by
  rw [← h.expand_setR]
  exact w.cover v kv

theorem bundle (kt : t ∈ delta) : Set.MapsTo (w.pair t) e.P.band w.a.bundle :=
  fun _ kv => ⟨w.here h kv, disc_rad (w.path kt).1 (by simp)⟩

theorem maps (kt : t ∈ delta) : Set.MapsTo (w.φ t) e.P.band e.P.band := by
  intro v kv
  have p := w.bundle h kt kv
  apply Ready.band_near kv
  rw [φ, add_sub_cancel_left]
  exact (w.a.high p.1 p.2).mono h.T_pos.le

theorem cell (kt : t ∈ delta) (kv : v ∈ e.P.band) :
    e.setR (w.γ t) (w.φ t v) ∈ e.cell b (e.setR w.y v) := by
  have p := w.bundle h kt kv
  show e.Near ..
  rw [h.expand_setR, h.expand_setR, φ, withRad_add_ray]
  exact w.a.align p.1 p.2

omit h in
theorem lifts_pair (t) : LiftsOn (w.pair t) e.P.band :=
  (liftsOn_rad (.const _) .id).pair (liftsOn_rad (.const _) .id)

theorem lifts_φ (kt : t ∈ delta) : LiftsOn (w.φ t) e.P.band :=
  LiftsOn.id.add (w.a.lifts.comp (w.lifts_pair t) (w.bundle h kt))

theorem lifts_ψ [TransferTheory] [FilterTheory] (kt : t ∈ delta) :
    LiftsOn (w.ψ t) e.P.band :=
  (LiftsOn.const _).add ((w.a.lifts_dir _).comp (w.lifts_pair t) (w.bundle h kt))

omit h in
theorem arc_pair (v) : Arc (fun t => w.pair t v) :=
  (Arc.const _).pair (arc_rad w.arc (.const _))

omit h in
theorem pair_path (v) : Set.MapsTo (fun t => w.pair t v) delta
    (disc e.P.T (withRad w.y v) ×ˢ disc e.P.T (withRad w.y v)) :=
  fun _ kt => ⟨mem_disc_self, disc_rad (w.path kt).1 (by simp)⟩

theorem arc_φ (kv : v ∈ e.P.band) : Arc (fun t => w.φ t v) :=
  (Arc.const _).add ((w.a.hol (w.here h kv)) (w.arc_pair v) (w.pair_path v))

variable [ArcTheory]

theorem arc_ψ (kv : v ∈ e.P.band) : Arc (fun t => w.ψ t v) :=
  (Arc.const _).add
    (((w.a.hol (w.here h kv)).hol_difZ_const (.prod (.disc ..) (.disc ..)) _)
      (w.arc_pair v) (w.pair_path v))

theorem dif_φ (kt : t ∈ delta) (kv : v ∈ e.P.band) :
    HasDifZ (w.φ t) v 1 (w.ψ t v) := by
  have d x : HasDifZ (withRad x) v 1 ray := by
    rw [show withRad x = fun u => withRad x 0 + u • ray by
      ext1; rw [← withRad_add_ray, zero_add]]
    have := (HasDifZ.const (withRad x 0)).add
      ((HasDifZ.id (x := v) (v := 1)).smul (.const ray))
    rwa [zero_add, one_smul, smul_zero, add_zero] at this
  exact HasDifZ.id.add (((d w.y).pair (d (w.γ t))).comp
    ⟨_, w.a.hol_bundle (w.bundle h kt kv)⟩)

variable [AxK.Theory]

omit [ArcTheory] in
theorem pad_path : Set.MapsTo w.γ delta e.pad :=
  fun _ kt => pad_near w.pad (e.box_mono h.T_pos.le (w.path kt))

variable [Reps F R] [AddCommGroup R] [Module ℝ R] [RepsCart F R] [IntegrationTheory]

/-- Integral between the shifted endpoints. -/
theorem shifted [TransferTheory] [FilterTheory] (k : e.Reg b f)
    (hl : l ∈ e.P.band) (hu : u ∈ e.P.band) :
    Arc (fun t => e.slot f (w.γ t) (w.φ t l) (w.φ t u)) := by
  let g (t v : K) := w.ψ t v • f (e.setR (w.γ t) (w.φ t v))
  have ag : Arc (fun t => integralZ (boxZ l u) (g t)) := by
    apply arc_integralZ_finite
    · intro v gv
      have kv := Ready.band_box hl hu gv
      exact (w.arc_ψ h kv).smul ((k.hol _ (h.pad_setR w.pad.2 kv))
        (e.arc_setR w.arc (w.arc_φ h kv)) (fun _ kt => w.cell h kt kv))
    · intro t kt
      exact ((w.lifts_ψ h kt).smul ((h.lifts_line k.lifts (w.pad_path h kt)).comp
        (w.lifts_φ h kt) (w.maps h kt))).mono (Ready.band_box hl hu)
  exact ag.congr (fun _ kt => h.slot_subst k.lifts (w.pad_path h kt) hl hu
    (w.lifts_φ h kt) (w.lifts_ψ h kt) (w.maps h kt) (fun _ => w.dif_φ h kt))

/-- Integral between a shifted endpoint `φ` and an actual endpoint `r`.
Either the latter remains in the cell too, or we're in a box of
extra regularity (the main example is vanishing there). -/
theorem tail (k : e.Reg b f) (kv : v ∈ e.P.band)
    {r : K → K} (ar : Arc r) (mr : Set.MapsTo r delta (disc e.P.T v))
    (g : Hol f (e.box e.P.T (e.setR w.y v)) ∨
      ∀ t ∈ delta, e.setR (w.γ t) (r t) ∈ e.cell b (e.setR w.y v)) :
    Arc (fun t => e.slot f (w.γ t) (w.φ t v) (r t)) := by
  apply arc_boxZ (w.arc_φ h kv) ar
  · intro t kt
    have kr := Ready.band_near kv (disc_anti h.T_pos.le (mr kt))
    exact (h.lifts_line k.lifts (w.pad_path h kt)).mono
      (Ready.band_box (w.maps h kt kv) kr)
  intro x kx
  let u (t) := Cart.boxMap (w.φ t v) (r t) x
  have au : Arc u :=
    (w.arc_φ h kv).add ((ar.sub (w.arc_φ h kv)).mul (.const x))
  have mu t : u t ∈ Set.uIcc (w.φ t v) (r t) :=
    boxZ_set_k _ _ ▸ Cart.mapsTo_boxMap _ _ kx
  rcases g with broad | stay
  · exact broad (e.arc_setR w.arc au) (fun t kt =>
      h.box_between (h.cell_box _ _ (w.cell h kt kv))
        (h.box_setR (w.path kt).1 (mr kt)) (mu t))
  · exact (k.hol _ (h.pad_setR w.pad.2 kv)) (e.arc_setR w.arc au) (fun t kt =>
      h.cell_between (w.cell h kt kv) (stay t kt) (mu t))

variable [TransferTheory] [FilterTheory]

theorem primitive (k : e.Reg b f) (hl : l ∈ e.P.band)
    (start : Hol f (e.box e.P.T (e.setR w.y l)))
    (finish : Hol f (e.box e.P.T w.y) ∨ Set.MapsTo w.γ delta (e.cell b w.y)) :
    Arc (fun t => e.prim f l (w.γ t)) := by
  have s := w.tail h k hl (.const l) (fun _ _ => mem_disc_self) (.inl start)
  have u := w.shifted h k hl w.pad.1
  have ar := e.hol_r w.arc (Set.mapsTo_univ ..)
  have a := w.tail h k w.pad.1 ar (fun _ kt => (w.path kt).2) (by
    simp only [h.setR_r]
    exact finish)
  apply ((u.add a).sub s).congr
  intro t kt
  have kγ := w.pad_path h kt
  exact sub_eq_of_eq_add' ((h.slot_add k.lifts kγ (w.maps h kt hl) (w.maps h kt w.pad.1) kγ.1).trans
    (h.slot_add k.lifts kγ (w.maps h kt hl) hl kγ.1).symm)

end Whistle

/-- Extra width along a radial section (e.g. zero input there). -/
def Edge (e : Port) {A : Type} [Arcs A] (l : K) (f : KV 4 → A) : Prop :=
  ∀ y ∈ e.pad, Hol f (e.box e.P.T (e.setR y l))

theorem setR_shift (e : Port) (y t v) :
    e.setR (AxK.shiftT t y) v = AxK.shiftT t (e.setR y v) := by
  ext i; fin_cases i <;> rfl

namespace Reg

variable [Reps F R]

theorem slot_time (k : e.Reg b f) (h : e.Ready)
    (hy : y ∈ e.pad) (hl : l ∈ e.P.band) (hu : u ∈ e.P.band) (t) :
    e.slot f (AxK.shiftT t y) l u = e.slot f y l u := by
  apply integralZ_congr
  intro v kv
  simp only [setR_shift]
  exact k.time (h.pad_setR hy.2 (Ready.band_box hl hu kv)) _

variable [AddCommGroup R] [Module ℝ R] [RepsCart F R]
variable [AxK.Theory] [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem primitive (k : e.Reg b f) (h : e.Ready)
    (hl : l ∈ e.P.band) (g : e.Edge l f) :
    e.Reg b (e.prim f l) := by
  refine ⟨h.lifts_prim k.lifts hl, ?_, ?_⟩
  · intro y hy γ kγ m
    obtain ⟨a, ha⟩ := h.alignment b y hy
    let w : e.Whistle b := ⟨y, hy, γ, kγ, fun _ kt => h.cell_box _ _ (m kt), a, ha⟩
    exact w.primitive h k hl (g y hy) (.inr m)
  · intro y hy t
    rw [prim, prim, r_shift]
    exact k.slot_time h hy hl hy.1 t

theorem prim_hol (k : e.Reg b f) (h : e.Ready)
    (hl : l ∈ e.P.band) (hy : y ∈ e.pad)
    (g : Hol f (e.box e.P.T (e.setR y l))) (s : Hol f (e.box e.P.T y)) :
    Hol (e.prim f l) (e.box e.P.T y) := by
  intro γ kγ m
  obtain ⟨a, ha⟩ := h.alignment b y hy
  let w : e.Whistle b := ⟨y, hy, γ, kγ, m, a, ha⟩
  exact w.primitive h k hl g (.inl s)

theorem prim_edge (k : e.Reg b f) (h : e.Ready)
    (hl : l ∈ e.P.band) (hu : u ∈ e.P.band)
    (g : e.Edge l f) (s : e.Edge u f) :
    e.Edge u (e.prim f l) :=
  fun y hy => k.prim_hol h hl (h.pad_setR hy.2 hu) (g _ (h.pad_setR hy.2 hu)) (s y hy)

theorem slot_hol (k : e.Reg b f) (h : e.Ready)
    (hl : l ∈ e.P.band) (hu : u ∈ e.P.band) (hy : y ∈ e.pad)
    (g : e.Edge l f) (s : e.Edge u f) :
    Hol (fun z => e.slot f z l u) (disc e.P.T y) := by
  intro γ kγ m
  exact ((k.prim_edge h hl hu g s y hy)
    (e.arc_setR kγ (.const u)) (fun _ kt => h.box_setR (m kt) (by simp))).congr
      (fun _ _ => h.prim_rad ..)

theorem dif_prim (k : e.Reg b f) (h : e.Ready)
    (hl : l ∈ e.P.band) (g : e.Edge l f) (hy : y ∈ e.pad) :
    e.P.s • difZ (e.prim f l) y ray = f y := by
  have hp := (k.primitive h hl g).holAt h hy
  have hu : HolAt (e.setR y) (e.r y) := ⟨0, fun _ ka _ => e.arc_setR (.const y) ka⟩
  have d := (h.has_slot k.lifts hy hl hy.1).difZ
  rw [h.setR_r, show e.slot f y l = fun v => e.prim f l (e.setR y v)
      from funext fun _ => (h.prim_rad ..).symm] at d
  rw [HolAt.difZ_comp _ hu, h.setR_r, dif_setR, hp.difZ_dir_smul] at d
  · exact d
  · rwa [h.setR_r]

end Reg

/-! ### Moment calculus

Some useful linearity/estimate lemmas. Differentiation under the
integral uses narrower discs where no alignment is needed. -/

def total (e : Port) (f : KV 4 → F) (y) :=
  e.slot f y e.P.lowEdge e.P.highEdge

theorem total_map {G : Type} [AddCommGroup G] [Module K G] [Prices G] [Arcs G] [Cart G]
    (e : Port) (f : KV 4 → F) (L : F →ₗ[K] G) (y) :
    L (e.total f y) = e.total (fun y => L (f y)) y :=
  map_integralZ ..

theorem total_add (e : Port) (f g : KV 4 → F) (y) :
    e.total (fun y => f y + g y) y = e.total f y + e.total g y :=
  integralZ_add ..

theorem total_sub (e : Port) (f g : KV 4 → F) (y) :
    e.total (fun y => f y - g y) y = e.total f y - e.total g y :=
  integralZ_sub ..

theorem total_sum {ι : Type} (e : Port) (s : Finset ι) (f : ι → KV 4 → F) (y) :
    e.total (fun y => ∑ i ∈ s, f i y) y = ∑ i ∈ s, e.total (f i) y :=
  integralZ_sum ..

theorem total_rad (e : Port) (f : KV 4 → F) (y v) :
    e.total f (e.setR y v) = e.total f y :=
  e.slot_rad ..

namespace Ready
variable (h : e.Ready)
include h

theorem low : e.P.lowEdge ∈ e.P.band := h.band_interval Set.left_mem_uIcc

theorem high : e.P.highEdge ∈ e.P.band := h.band_interval Set.right_mem_uIcc

theorem total_congr {g : KV 4 → F}
    (k : ∀ v ∈ e.P.band, f (e.setR y v) = g (e.setR y v)) :
    e.total f y = e.total g y :=
  integralZ_congr (fun v kv => k v (band_box h.low h.high kv))

variable [Reps F R] [AddCommGroup R] [Module ℝ R] [RepsCart F R] [IntegrationTheory]

theorem lifts_total (k : LiftsOn f e.pad) :
    LiftsOn (e.total f) e.pad :=
  liftsOn_boxZ (.const _) (.const _)
    (k.comp (e.lifts_setR LiftsOn.id.fst LiftsOn.id.snd)
      (fun _ hv => h.pad_setR hv.1.2 (band_box h.low h.high hv.2)))

variable [GenericTheory] {p : ℝ}

theorem price_slot (k : LiftsOn f e.pad) (hy : y ∈ e.pad)
    (hl : l ∈ e.P.band) (hu : u ∈ e.P.band)
    (g : ∀ v ∈ e.P.band, Price p (f (e.setR y v))) :
    Price p (e.slot f y l u) := by
  rw [← zero_add p]
  exact price_integralZ_finite
    (by rw [boxZ_mass_k]; exact (h.band_price hu).sub (h.band_price hl))
    ((h.lifts_line k hy).mono (band_box hl hu)) (fun v kv => g v (band_box hl hu kv))

theorem price_total (k : LiftsOn f e.pad) (hy : y ∈ e.pad)
    (g : ∀ v ∈ e.P.band, Price p (f (e.setR y v))) : Price p (e.total f y) :=
  h.price_slot k hy h.low h.high g

end Ready

theorem setR_translate (e : Port) (y) {v : KV 4} (hv : v 3 = 0) (r) :
    e.setR (y + v) r = e.setR y r + v := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change _ = _ + v 3
    rw [hv, add_zero]
    rfl

theorem dif_setR_tangent (e : Port) (f : KV 4 → F) (y) {v : KV 4} (hv : v 3 = 0) (r) :
    difZ (fun z => f (e.setR z r)) y v = difZ f (e.setR y r) v :=
  difZ_congr_line (Filter.Eventually.of_forall
    (fun t => congrArg f (e.setR_translate _ (by simp [hv]) _)))

namespace Reg

variable [Reps F R] [AddCommGroup R] [Module ℝ R] [RepsCart F R]
variable [AxK.Theory] [ArcTheory] [IntegrationTheory]

theorem total_dif (k : e.Reg b f) (h : e.Ready) (hy : y ∈ e.pad)
    {v : KV 4} (hv : v 3 = 0) :
    difZ (e.total f) y v = e.total (fun z => difZ f z v) y := by
  have bc := Ready.band_box h.low h.high
  let D := disc (e.spin + e.spin) y
  have hd := hasDifZ_integralZ_finite_hol
    (μ := boxZ e.P.lowEdge e.P.highEdge) (D := D)
    (f := fun y t => f (e.setR y t))
    (fun t kt =>
      (k.hol_disc h (h.pad_setR hy.2 (bc kt))).comp
        (fun _ ka _ => e.arc_setR ka (.const t))
        (fun _ d => (h.box_setR d (by simp)).1))
    (fun _ d =>
      (h.lifts_line k.lifts (h.cell_pad b hy (h.disc_cell _ _ d))).mono bc)
    (.disc ..) v
  exact hd.difZ.trans (integralZ_congr (fun t _ => e.dif_setR_tangent f y hv t))

variable [TransferTheory] [FilterTheory]

/-- FTC (also useful in slots shorter than the whole segment). -/
theorem slot_dif (k : e.Reg b f) (h : e.Ready) (hy : y ∈ e.pad)
    (hl : l ∈ e.P.band) (hu : u ∈ e.P.band) :
    e.P.s • e.slot (fun z => difZ f z ray) y l u =
      f (e.setR y u) - f (e.setR y l) := by
  have bc := Ready.band_between hl hu
  unfold slot
  rw [← integralZ_smul]
  apply integralZ_eq_sub ((h.lifts_line k.lifts hy).mono bc)
    ((LiftsOn.const _).smul ((h.lifts_line (k.dif h ray).lifts hy).mono bc))
  intro t kt
  have hs := k.holAt h (h.pad_setR hy.2 (bc (Set.uIoo_subset_uIcc_self kt)))
  have ha : HolAt (e.setR y) t :=
    ⟨0, fun _ ka _ => e.arc_setR (.const y) ka⟩
  have d := (ha.hasDifZ 1).comp hs
  rw [dif_setR, hs.difZ_dir_smul] at d
  exact d

theorem total_dif_ray (k : e.Reg b f) (h : e.Ready) (hy : y ∈ e.pad)
    (hl : f (e.setR y e.P.lowEdge) = 0)
    (hu : f (e.setR y e.P.highEdge) = 0) :
    e.total (fun z => difZ f z ray) y = 0 := by
  have eq := k.slot_dif h hy h.low h.high
  rw [hl, hu, sub_self] at eq
  exact (smul_eq_zero.mp eq).resolve_left h.s_pos.ne'

theorem hol_total (k : e.Reg b f) (h : e.Ready)
    (hl : e.Edge e.P.lowEdge f) (hu : e.Edge e.P.highEdge f) (hy : y ∈ e.pad) :
    Hol (e.total f) (disc e.P.T y) :=
  k.slot_hol h h.low h.high hy hl hu

theorem total (k : e.Reg b f) (h : e.Ready)
    (hl : e.Edge e.P.lowEdge f) (hu : e.Edge e.P.highEdge f) :
    e.Reg b (e.total f) where
  lifts := h.lifts_total k.lifts
  hol := fun _ hy => (k.hol_total h hl hu hy).mono (fun _ g => (h.cell_box _ _ g).1)
  time := fun hy => k.slot_time h hy h.low h.high

end Reg

/-! ### Second physical primitive and its jump -/

def lever (e : Port) (f : KV 4 → F) (y) := e.r y • f y

/-- The affine jump in units `s²`. -/
def jump (e : Port) (f : KV 4 → F) (y) :=
  e.r y • e.total f y - e.total (e.lever f) y

def twice (e : Port) (f : KV 4 → F) (l : K) (y) :=
  e.P.s ^ 2 • (e.r y • e.prim f l y - e.prim (e.lever f) l y)

theorem reg_r (e : Port) (b) : e.Reg b e.r where
  lifts := e.lifts_r.mono (Set.subset_univ _)
  hol _ _ := e.hol_r
  time := fun _ _ => rfl

theorem Edge.lever (k : e.Edge l f) : e.Edge l (e.lever f) :=
  fun y hy => e.hol_r.smul (k y hy)

section
variable [Reps F R] [AddCommGroup R] [Module ℝ R] [RepsCart F R]

namespace Reg

theorem lever (k : e.Reg b f) : e.Reg b (e.lever f) :=
  (e.reg_r b).smul k

variable [IntegrationTheory]

theorem jump_identity (k : e.Reg b f) (h : e.Ready) (hy : y ∈ e.pad) :
    e.twice f e.P.lowEdge y - e.twice f e.P.highEdge y = e.P.s ^ 2 • e.jump f y := by
  simp only [twice, prim, jump, Port.total]
  rw [← h.slot_add k.lifts hy h.low h.high hy.1,
      ← h.slot_add k.lever.lifts hy h.low h.high hy.1,
      smul_add, ← smul_sub]
  congr 1
  abel

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem jump (k : e.Reg b f) (h : e.Ready)
    (hl : e.Edge e.P.lowEdge f) (hu : e.Edge e.P.highEdge f) :
    e.Reg b (e.jump f) :=
  ((e.reg_r b).smul (k.total h hl hu)).sub (k.lever.total h hl.lever hu.lever)

theorem twice (k : e.Reg b f) (h : e.Ready) (hl : l ∈ e.P.band) (g : e.Edge l f) :
    e.Reg b (e.twice f l) :=
  (Reg.const _).smul (((e.reg_r b).smul (k.primitive h hl g)).sub
    (k.lever.primitive h hl g.lever))

theorem dif_twice (k : e.Reg b f) (h : e.Ready) (hl : l ∈ e.P.band)
    (g : e.Edge l f) (hy : y ∈ e.pad) :
    difZ (e.twice f l) y ray = e.P.s • e.prim f l y := by
  have d₀ := ((k.primitive h hl g).holAt h hy).hasDifZ ray
  have d₁ := ((k.lever.primitive h hl g.lever).holAt h hy).hasDifZ ray
  have dr := ((e.reg_r b).holAt h hy).hasDifZ ray
  apply (((dr.smul d₀).sub d₁).const_smul (e.P.s ^ 2)).difZ.trans
  rw [dif_r, ray_three, sq, mul_smul, smul_sub, smul_add, smul_smul,
      mul_one_div_cancel h.s_pos.ne', one_smul,
      smul_comm e.P.s (e.r y), k.dif_prim h hl g hy, k.lever.dif_prim h hl g.lever hy]
  rw [Port.lever, add_sub_cancel_right]

theorem dif_dif_twice (k : e.Reg b f) (h : e.Ready) (hl : l ∈ e.P.band)
    (g : e.Edge l f) (hy : y ∈ e.pad) :
    difZ (fun y => difZ (e.twice f l) y ray) y ray = f y := by
  have eq : Set.EqOn (fun y => difZ (e.twice f l) y ray)
      (fun y => e.P.s • e.prim f l y) e.pad :=
    fun _ hz => k.dif_twice h hl g hz
  rw [difZ_congr (g := fun y => e.P.s • e.prim f l y) ((h.wide_pad.near hy).mono eq)]
  exact ((((k.primitive h hl g).holAt h hy).hasDifZ ray).const_smul _).difZ.trans
    (k.dif_prim h hl g hy)

end Reg

namespace Ready
variable [IntegrationTheory] [GenericTheory] (h : e.Ready) {p : ℝ}
include h

theorem price_twice (k : e.Reg b f) (hl : l ∈ e.P.band) (hy : y ∈ e.pad)
    (g : ∀ v ∈ e.P.band, Price p (f (e.setR y v))) :
    Price (p + 2 * e.spin) (e.twice f l y) ∧ Price p (e.jump f y) := by
  have aux {l u} (a : l ∈ e.P.band) (b : u ∈ e.P.band) :
      Price p (e.r y • e.slot f y l u - e.slot (e.lever f) y l u) := by
    apply Price.sub
    · simpa only [zero_add] using (h.band_price hy.1).smul (h.price_slot k.lifts hy a b g)
    · apply h.price_slot k.lever.lifts hy a b
      intro v kv
      rw [lever, h.r_setR]
      simpa only [zero_add] using (h.band_price kv).smul (g v kv)
  refine ⟨?_, aux h.low h.high⟩
  rw [add_comm]
  simpa only [twice, prim, Nat.cast_ofNat] using (h.s_price.price.pow 2).smul (aux hl hy.1)

end Ready

end

theorem slot_zero (g : ∀ v ∈ Set.uIcc l u, f (e.setR y v) = 0) :
    e.slot f y l u = 0 := by
  refine Eq.trans ?_ (integralZ_zero (boxZ l u))
  apply integralZ_congr
  rw [boxZ_set_k]
  exact fun v => g v

theorem twice_zero (g : ∀ v ∈ Set.uIcc l (e.r y), f (e.setR y v) = 0) :
    e.twice f l y = 0 := by
  have gz : ∀ v ∈ Set.uIcc l (e.r y), e.lever f (e.setR y v) = 0 :=
    fun v kv => by rw [lever, g v kv, smul_zero]
  rw [twice, prim, prim, slot_zero g, slot_zero gz, smul_zero, sub_zero, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port
