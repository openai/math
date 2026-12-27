module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Horizon.Horizon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.FilterMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

/-! # The ray cone

`X.infinity` for a geometry `X` is a conical, tight geometry. Points identify
isometrically with directions at infinity lying in the tight part at unit
time (equivalently any positive time). See `ev` (evaluate a ray),
`ofDirection`, `tracks_sup` and friends. Filter maps act functorially
via `Raw.FilterMap.infinity`.
-/

open _root_.Filter Filter Topology Set CategoryTheory MonoidalCategory CAT

namespace Raw

variable {G : Rig} {A B C : G}

def perfectView (X : Raw G) [X.Geo] := (Horizon.exists_perfect X).choose

def infinity (X : Raw G) [X.Geo] : Raw G := X.perfectView.sky

variable {X : Raw G} [X.Geo] {t : ℝ}

theorem perfectView_perfect : X.perfectView.Perfect :=
  (Horizon.exists_perfect X).choose_spec

instance : X.infinity.Geo := X.perfectView.geo
instance : X.infinity.Conical := X.perfectView.cone
instance : X.infinity.AllTight := perfectView_perfect.tight

theorem obeys_infinity {L : Law} : X.Obeys L → X.infinity.Obeys L :=
  X.perfectView.obeys

/-- Direction in X associated to a point at infinity. -/
def skyRay : X.infinity.pt A → Direction (X.pt A) := X.perfectView.look

/-- Position on the corresponding ray from zero. -/
def ev (t : ℝ) (x : X.infinity.pt A) : X.pt A := (skyRay x).flow 0 t

variable (x y : X.infinity.pt A)

@[simp] theorem dist_skyRay : dist (skyRay x) (skyRay y) = dist x y := X.perfectView.dist_look ..

@[simp] theorem skyRay_zero (X : Raw G) [X.Geo] (A : G) :
    skyRay (0 : X.infinity.pt A) = 0 := X.perfectView.look_zero A

@[simp] theorem skyRay_speed : (skyRay x).speed = dist 0 x := X.perfectView.speed x

theorem isometry_skyRay (X : Raw G) [X.Geo] (A : G) :
    Isometry (skyRay (X := X) (A := A)) :=
  isometry_iff_dist_eq.mpr dist_skyRay

@[fun_prop] theorem continuous_skyRay (X : Raw G) [X.Geo] (A : G) :
    Continuous (skyRay (X := X) (A := A)) :=
  (isometry_skyRay X A).continuous

@[simp] theorem skyRay_mix (s : ℝ) : skyRay (mix s x y) = mix s (skyRay x) (skyRay y) :=
  X.perfectView.mix_look ..

@[simp] theorem skyRay_scale (s : ℝ) : skyRay (scale s x) = scale s (skyRay x) :=
  X.perfectView.scale_look ..

@[simp] theorem skyRay_plus : skyRay (plus x y) = plus (skyRay x) (skyRay y) := by
  simp [plus, mid]

@[simp] theorem pair_skyRay : pair (skyRay x) (skyRay y) = pair x y := by simp [pair]

theorem ray_ev : Ray (fun t => ev t x) (dist 0 x) := by
  rw [← skyRay_speed]
  exact (skyRay x).ray _

@[simp] theorem ev_time_zero : ev 0 x = 0 := (skyRay x).flow_zero 0

theorem ev_nonpos (ht : t ≤ 0) : ev t x = 0 := (skyRay x).start 0 ht

@[simp] theorem ev_max (t : ℝ) : ev (max t 0) x = ev t x := (skyRay x).flow_max ..

theorem ev_ext {x y : X.infinity.pt A} (h : ∀ t ≥ 0, ev t x = ev t y) : x = y :=
  (isometry_skyRay X A).injective (Direction.ext _ _ 0 h)

theorem limit_dist_ev :
    Tendsto (fun t => dist (ev t x) (ev t y)/t) atTop (𝓝 (dist x y)) := by
  rw [← dist_skyRay]
  exact Direction.dist_lim ..

theorem limit_bus_ev :
    Tendsto (fun t => (skyRay x).bus 0 (ev t y)/t) atTop (𝓝 (-pair y x)) := by
  rw [← pair_skyRay]
  exact Direction.bus_slope ..

@[simp] theorem norm_ev (ht : 0 ≤ t) (x : X.infinity.pt A) :
    dist 0 (ev t x) = t * dist 0 x := by
  rw [ev, Direction.dist_flow _ _ ht, skyRay_speed]

@[simp] theorem vol_ev (ht : 0 ≤ t) (x : X.infinity.pt A) :
    vol (ev t x) = t * vol x :=
  X.perfectView.vol_look ht x

theorem dist_ev (ht : 0 ≤ t) (x y : X.infinity.pt A) :
    dist (ev t x) (ev t y) ≤ t * dist x y := by
  rw [← dist_skyRay]
  exact Direction.dist_flow_le _ _ _ ht

theorem lipschitz_ev (X : Raw G) [X.Geo] (A : G) (t : ℝ) :
    LipschitzWith t.toNNReal (ev (X := X) (A := A) t) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_ev (le_max_right t 0) x y

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.rayEv {I : Type*} [TopologicalSpace I] {t : I → ℝ}
    {x : I → X.infinity.pt A} (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun i => ev (t i) (x i)) := by unfold ev; fun_prop

theorem monotone_ev (X : Raw G) [X.Geo] (A : G) (t : ℝ) :
    Monotone (ev (X := X) (A := A) t) :=
  X.perfectView.mono t A

@[simp] theorem ev_zero (X : Raw G) [X.Geo] (A : G) (t : ℝ) :
    ev t (0 : X.infinity.pt A) = 0 := by simp [ev]

@[simp] theorem ev_shift (ht : 0 ≤ t) (s : ℝ) (x : X.infinity.pt A) :
    ev t (shift s x) = shift (t*s) (ev t x) := by
  have h := X.perfectView.look_shift t s x
  rw [max_eq_left ht] at h
  exact h

@[simp] theorem ev_act (t : ℝ) (e : A ≅ B) (x : X.infinity.pt A) :
    ev t (e ◃ x) = e ◃ ev t x :=
  X.perfectView.look_act ..

@[simp] theorem ev_ten (t : ℝ) (x : X.infinity.pt A) (y : X.infinity.pt B) :
    ev t (x ⊗ₛ y) = ev t x ⊗ₛ ev t y :=
  X.perfectView.look_ten ..

@[simp] theorem ev_blk (t : ℝ) (s : SumFrame A B C) (x : X.infinity.pt A) (y : X.infinity.pt B) :
    ev t s⟬x,y⟭ = s⟬ev t x,ev t y⟭ :=
  X.perfectView.look_blk ..

@[simp] theorem ev_scale (ht : 0 ≤ t) (s : ℝ) (x : X.infinity.pt A) :
    ev t (scale s x) = ev (s*t) x := by
  rcases le_total s 0 with hs|hs
  · rw [scale_nonpos hs, ev_zero, ev_nonpos x (mul_nonpos_of_nonpos_of_nonneg hs ht)]
  rw [ev, skyRay_scale, Direction.scale_flow _ hs, ev]

theorem near_ev (t : ℝ) (x : X.infinity.pt A) : Near 0 (ev t x) := by
  have h : Near 0 (ev 1 (scale t x)) := (X.perfectView.near_iff _).mpr (near (0 : X.infinity.pt A) _)
  simpa using h

theorem tracks_ev : Tracks (skyRay x) (fun t => ev t x) := Direction.tracks _ _

theorem tracks_mix (s : ℝ) (x y : X.infinity.pt A) :
    Tracks (skyRay (mix s x y)) (fun t => mix s (ev t x) (ev t y)) := by
  rw [skyRay_mix]
  exact (tracks_ev x).mix (tracks_ev y) s

theorem tracks_sup : Tracks (skyRay (x ⊔ y)) (fun t => ev t x ⊔ ev t y) :=
  X.perfectView.tracks_sup _ _

theorem tracks_inf : Tracks (skyRay (x ⊓ y)) (fun t => ev t x ⊓ ev t y) :=
  X.perfectView.tracks_inf _ _

theorem tracks_proj (s : SumFrame A B C) (z : X.infinity.pt C) :
    Tracks (skyRay (prj s z)) (fun t => prj s (ev t z)) :=
  X.perfectView.tracks_proj _ _

theorem tracks_restr (s : SumFrame A B C) (z : X.infinity.pt C) :
    Tracks (skyRay (rst s z)) (fun t => rst s (ev t z)) :=
  X.perfectView.tracks_restr _ _

/-- Insert a direction if tight at unit time. -/
def ofDirection (D : Direction (X.pt A)) (h : Near 0 (D.flow 0 1)) : X.infinity.pt A :=
  (perfectView_perfect.surj D h).choose

@[simp] theorem skyRay_ofDirection (D : Direction (X.pt A)) (h) :
    skyRay (ofDirection D h) = D :=
  (perfectView_perfect.surj D h).choose_spec

@[simp] theorem ev_ofDirection (t : ℝ) (D : Direction (X.pt A)) (h) :
    ev t (ofDirection D h) = D.flow 0 t := by simp [ev]

@[simp] theorem ofDirection_skyRay (h) : ofDirection (skyRay x) h = x :=
  (isometry_skyRay X A).injective (skyRay_ofDirection ..)

theorem mem_range_skyRay (ht : 0 < t) (D : Direction (X.pt A)) :
    D ∈ range skyRay ↔ Near 0 (D.flow 0 t) := by
  constructor
  · rintro ⟨x,rfl⟩; exact near_ev t x
  intro h
  have k : Near 0 ((scale t D).flow 0 1) := by simpa [Direction.scale_flow _ ht.le]
  refine ⟨scale t⁻¹ (ofDirection _ k), ?_⟩
  rw [skyRay_scale, skyRay_ofDirection, scale_scale (inv_nonneg.mpr ht.le) ht.le,
    inv_mul_cancel₀ ht.ne', scale_one]

theorem realizes {p : ℝ → X.pt A} {c : ℝ} (hr : Ray p c) (hz : p 0 = 0)
    (hn : Near 0 (p 1)) :
    ∃ x : X.infinity.pt A, ∀ t ≥ 0, ev t x = p t := by
  have h (t : ℝ) (ht : 0 ≤ t) : hr.dir.flow 0 t = p t := by
    simpa [hz] using hr.dir_flow ht
  refine ⟨ofDirection hr.dir (by rwa [h 1 zero_le_one]), ?_⟩
  intro t ht
  rw [ev_ofDirection, h _ ht]

namespace FilterMap

variable {Y : Raw G} [Y.Geo] (f : FilterMap X Y)

private theorem exists_map (x : X.infinity.pt A) :
    ∃ y : Y.infinity.pt A, ∀ t, ev t y = f.map (ev t x) := by
  obtain ⟨D,hD⟩ := exists_direction_of_radial (0 : Y.pt A) (fun t => f.map (ev t x)) (by
    intro s t _ h
    unfold ev
    rw [flow_max_mix (skyRay x) 0 h, f.map_mix, f.map_zero])
  have hn : Near 0 (D.flow 0 1) := by
    rw [hD]
    simpa using (near_ev 1 x).map _ (f.continuous A) (f.monotone A) f.map_shift
  exact ⟨ofDirection D hn, fun t => by rw [ev_ofDirection, hD]⟩

private theorem tracks_map {x : X.infinity.pt A} {y : Y.infinity.pt A}
    (he : ∀ t, ev t y = f.map (ev t x)) {p}
    (h : Tracks (skyRay x) p) :
    Tracks (skyRay y) (fun t => f.map (p t)) := by
  obtain ⟨c,b⟩ := f.bound
  have t := (h 0).const_mul c
  rw [mul_zero] at t
  apply Tracks.of 0 (squeeze_slope t ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [← ev, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (b ..) hs

private theorem dist_map_limit {c : ℝ}
    (hc : ∀ x y : X.pt A, dist (f.map x) (f.map y) ≤ c * dist x y)
    {x x' : X.infinity.pt A} {y y' : Y.infinity.pt A}
    (he : ∀ t, ev t y = f.map (ev t x)) (he' : ∀ t, ev t y' = f.map (ev t x')) :
    dist y y' ≤ c * dist x x' := by
  apply le_of_tendsto_of_tendsto (limit_dist_ev ..) ((limit_dist_ev ..).const_mul c)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [he, he', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc ..) ht

theorem exists_infinity :
    ∃ g : FilterMap X.infinity Y.infinity,
      ∀ {A : G} (t : ℝ) (x : X.infinity.pt A), ev t (g.map x) = f.map (ev t x) := by
  choose g he using fun (A : G) (x : X.infinity.pt A) => exists_map f x
  refine ⟨⟨g _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun t x => he _ x t⟩
  · obtain ⟨c,h⟩ := f.bound
    exact ⟨c,fun x y => dist_map_limit f h (he _ x) (he _ y)⟩
  · intro A; exact ev_ext fun t _ => by simp [he]
  · intro A s x; exact ev_ext fun t ht => by simp [he, ht]
  · intro A B e x; exact ev_ext fun t _ => by simp [he]
  · intro A B C s x y; exact ev_ext fun t _ => by simp [he]
  · intro A B x y; exact ev_ext fun t _ => by simp [he]
  · intro A t x y
    apply (isometry_skyRay Y A).injective
    apply (tracks_map f (he _ _) (tracks_mix t x y)).unique
    simpa only [he, f.map_mix] using tracks_mix t (g _ x) (g _ y)
  · intro A x y
    apply (isometry_skyRay Y A).injective
    apply (tracks_map f (he _ _) (tracks_sup x y)).unique
    simpa only [he, f.map_sup] using tracks_sup (g _ x) (g _ y)
  · intro A x y
    apply (isometry_skyRay Y A).injective
    apply (tracks_map f (he _ _) (tracks_inf x y)).unique
    simpa only [he, f.map_inf] using tracks_inf (g _ x) (g _ y)

def infinity : FilterMap X.infinity Y.infinity := f.exists_infinity.choose

@[simp] theorem ev_infinity (t : ℝ) (x : X.infinity.pt A) :
    ev t (f.infinity.map x) = f.map (ev t x) :=
  f.exists_infinity.choose_spec t x

theorem dist_infinity {c : ℝ}
    (hc : ∀ x y : X.pt A, dist (f.map x) (f.map y) ≤ c * dist x y)
    (x y : X.infinity.pt A) :
    dist (f.infinity.map x) (f.infinity.map y) ≤ c * dist x y :=
  dist_map_limit f hc (fun t => f.ev_infinity t x) (fun t => f.ev_infinity t y)

theorem tracks_infinity {x : X.infinity.pt A} {p}
    (h : Tracks (skyRay x) p) :
    Tracks (skyRay (f.infinity.map x)) (fun t => f.map (p t)) :=
  tracks_map f (fun t => f.ev_infinity t x) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.FilterMap
