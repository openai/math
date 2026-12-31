module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Splitting
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseScene
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# The solver domain

The basic geometry (including width, frame, budgets) used for
improvement by cone steps. Covers both flat and curved.
Also polarization recovery by vertical integration to the
less-singular edge of a cone.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

variable [Zoom]

section
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.Grow

structure House (β : Hy X → Budget) (w : Hy ℝ) (α : Hy (X → ℝ))
    (D : Hy (Set X)) (S : Hy Co) : Prop where
  width : Ev (0 < w)
  base (z : Hy X) : subp ≤ β z
  opened : Ev (IsOpen D)
  rect : Ev (Rectangular w D)
  medium {z : Hy X} : Ev (z ∈ D) → Medium (β z) w (α z) S z
  mono {z y : Hy X} : R w y ≲[β z] R w z * (1 + R w z) → β y ≤ β z
  log {z : Hy X} {t : Hy ℝ} : Ev (z ∈ D) →
    t ≲[β z] R w z * (1 + R w z) → Real.arsinh (t/w) ≲[β z] 1
  vertical {h : Hy Half} {z : Hy X} {t : Hy ℝ} :
    Ev (z ∈ D) → Ev (OnCone h w z) →
    Ev (setS h z t ∈ D) → Ev (OnCone h w (setS h z t)) →
    α (setS h z t) ≐[β z] α z
  room {h : Hy Half} {z : Hy X} : Ev (z ∈ D) → Ev (OnCone h w z) →
    ∃ l : Hy ℝ, R w z ≲[β z] w + l ∧
      Ev (|s h z| ≤ l ∧ ∀ t, |t| ≤ l → setS h z t ∈ D ∧ OnCone h w (setS h z t))

structure Venue {I : Type} [TopologicalSpace I]
    (β : Hy X → Budget) (w : Hy ℝ) (α : Hy (X → ℝ))
    (K : Hy (Set I)) (D : Hy (I → Set X)) (S : Hy (I → Co)) : Prop where
  width : Ev (0 < w)
  house {t : Hy I} : Ev (t ∈ K) → House β w α (D t) (S t)
  travel : Travels K D S

section

variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}

namespace House

include p

lemma nhds (hz : Ev (z ∈ D)) : Ev (D ∈ 𝓝 z) :=
  (p.opened.and hz).mono fun h => h.1.mem_nhds h.2

lemma monoR (ht : R w y ≲[β z] R w z) : β y ≤ β z :=
  p.mono (by ugrow [ht, positive_R p.width z])

lemma logR (hz : Ev (z ∈ D)) (ht : t ≲[β z] R w z) :
    Real.arsinh (t/w) ≲[β z] 1 :=
  p.log hz (by ugrow [ht, positive_R p.width z])

lemma log_s (hz : Ev (z ∈ D)) (hc : Ev (OnCone h w z)) :
    Real.arsinh (s h z / w) ≲[β z] 1 :=
  p.logR hz (by ugrow [vert_size p.width hc,sizes p.width z])

end House

/-- Handy comparisons for moves within a cone. -/
structure Visit (β : Hy X → Budget) (w : Hy ℝ) (D : Hy (Set X))
    (h : Hy Half) (z y : Hy X) : Prop where
  mem : Ev (y ∈ D)
  cone : Ev (OnCone h w y)
  bearing : Ev (bearing h y = bearing h z)
  budget : β y ≤ β z

structure Column (β : Hy X → Budget) (w : Hy ℝ) (α : Hy (X → ℝ))
    (D : Hy (Set X)) (h : Hy Half) (z y : Hy X) : Prop extends Visit β w D h z y where
  rho : Ev (ρ y = ρ z)
  comp : α y ≐[β z] α z
  radial : R w y ≐[β z] R w z

namespace House

include p

lemma column (hz : Ev (z ∈ D)) (hc : Ev (OnCone h w z)) (ht : Ev (setS h z t ∈ D))
    (hc' : Ev (OnCone h w (setS h z t))) :
    Column β w α D h z (setS h z t) :=
  let hr : R w (setS h z t) ≐[β z] R w z := by
    ugrow [set_size p.width hc hc',positive_R p.width (setS h z t)]
  ⟨⟨ht,hc',.of_forall (bearing_setS ..),p.monoR hr.1⟩,
    .of_forall (ρ_setS ..),p.vertical hz hc ht hc',hr⟩

lemma narrow (hz : Ev (z ∈ D)) (hc : Ev (OnCone h w z)) (ht : Ev (|t| ≤ |s h z|)) :
    Column β w α D h z (setS h z t) := by
  refine p.column hz hc ?_ (set_inner hc ht)
  filter_upwards [p.rect,hz,hc,ht] with i r z c h using r.vertical z c h

lemma edge (hz : Ev (z ∈ D)) (hc : Ev (OnCone h w z)) :
    ∃ k : Hy ℝ, R w z ≲[β z] w + |k| ∧
      ∀ t : Hy ℝ, Ev (t ∈ uIcc k (s h z)) →
        Column β w α D h z (setS h z t) ∧ d w z ≲[β z] d w (setS h z t) := by
  obtain ⟨l,pay,fit⟩ := p.room hz hc
  let k : Hy ℝ := fun [_] => if 0 ≤ s h z then l else -l
  have e : Ev (l = |k|) := fit.mono fun g => by
    have hl := (abs_nonneg _).trans g.1
    dsimp only [k]
    split <;> simp [abs_of_nonneg hl]
  refine ⟨k, by ugrow [pay,e,p.width], fun t ht => ?_⟩
  have a : Ev (|s h z| ≤ |t| ∧ |t| ≤ l) := by
    filter_upwards [fit,ht] with i g ht
    dsimp only [k] at ht
    have b := g.1
    split at ht
    · rename_i hs
      rw [abs_of_nonneg hs] at b ⊢
      rw [uIcc_of_ge b] at ht
      rw [abs_of_nonneg (hs.trans ht.1)]
      exact ht
    · rename_i hs
      rw [abs_of_neg (not_le.mp hs)] at b ⊢
      rw [uIcc_of_le (neg_le.mp b)] at ht
      rw [abs_of_neg (ht.2.trans_lt (not_le.mp hs))]
      exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  obtain ⟨m,c⟩ := ev_and.mp ((fit.and a).mono fun g => g.1.2 _ g.2.2)
  exact ⟨p.column hz hc m c, by ugrow [a,vert_size p.width hc,set_size p.width hc c]⟩

variable [Gravity.API] [Calibrated]

omit [Zoom] p [Gravity.API] [Calibrated] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Medium.mono {b b' : Budget} {a : Hy ℝ} (m : Medium b w a S z)
    (e : b ≤ b') : Medium b' w a S z :=
  ⟨m.width, m.sturdy.mono_budget e, m.ride⟩

/-- Recover polarization by charging vertical moves to larger d. -/
lemma polar {A : Hy ℝ} {f : Hy Fabric}
    (hz : Ev (z ∈ D)) (hf : Thin (β z) w A f z)
    (hv : ∀ h : Hy Half, Ev (OnCone h w z) → ∀ y : Hy X, Column β w α D h z y →
      d w z ≲[β z] d w y → Thin (β z) w A f y ∧
        Thin (β z) w (A / (R w y * d w y * (α y)^2)) (Lin S f) y) :
    Polar (β z) w A f z := by
  refine ⟨hf, fun {h} hc => ?_⟩
  have hw := p.width
  obtain ⟨k,hk,g⟩ := p.edge hz hc
  have big (t : Hy ℝ) (ht : Ev (t ∈ uIcc k (s h z))) := by
    have c := (g t ht).1
    obtain ⟨a,b⟩ := hv h hc _ c (g t ht).2
    exact And.intro (a.dark hw c.cone)
      (((p.medium c.mem).mono c.budget).vertical_gain c.cone a b)
  have hk0 : Ev (k ∈ uIcc k (s h z)) := .of_forall left_mem_uIcc
  have ck := (g k hk0).1
  have sk := set_size hw hc ck.cone
  have dk : R w z ≐[β z] d w (setS h z k) := by
    ugrow [hk,sk,sizes hw (setS h z k)]
  have o : Thin (β z) w (w + |k|) (fun _ => k) z := .const (by ugrow [hw])
  have bd : Thin (β z) w (A / R w z) (fun y => offTT h f (setS h y k)) z :=
    thin_vertical hw (.of_forall one_pos) (by ugrow []) hc o ck.cone
      ((big k hk0).1.mono (by ugrow [dk]))
  have int : Thin (β z) w (A / R w z) (vprim h (fun _ => k) (pd 0 (offTT h f))) z :=
    thin_vprim hw (.of_forall one_pos) (by ugrow []) hc o
      (p.logR hz (by ugrow [sk,dk])) (p.log_s hz hc) fun t ht =>
        ⟨(g t ht).1.cone, (big t ht).2.mono (by ugrow [(g t ht).1.radial])⟩
  have sub := int.congr (germ_vprim_pd (.of_forall (by intro; exact continuousAt_const))
    (fun t ht => (big t ht).1.cd hw 1))
  exact (sub.add bd).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

end House

end

/-! ## Examples -/

omit [Zoom] in
private lemma floor_room {b : Budget} {w : Hy ℝ} {D : Hy (Set X)}
    {h : Hy Half} {z : Hy X}
    (hw : Ev (0 < w)) (r : Ev (Rectangular w D))
    (hz : Ev (z ∈ D)) (hc : Ev (OnCone h w z))
    (m : Hy ℝ) (hp : R w z ≲[b] m) (hm : Ev (0 < m ∧ m ≤ ρ z / 48))
    (fit : Ev (∀ t, |t| ≤ m → OnCone h w (setS h z t) → setS h z t ∈ D)) :
    ∃ l : Hy ℝ, R w z ≲[b] w + l ∧
      Ev (|s h z| ≤ l ∧ ∀ t, |t| ≤ l → setS h z t ∈ D ∧ OnCone h w (setS h z t)) := by
  by_cases g : Ev (w + |s h z| ≤ m)
  · refine ⟨m, by ugrow [hp,hm,hw], ?_⟩
    filter_upwards [g,hw,hm,fit] with i g w' m' f
    refine ⟨by rarith [w',g], fun t ht => ?_⟩
    have c : OnCone h w (setS h z t) := by
      rw [OnCone, ρ_setS, s_setS]
      rarith [ht,soft_le w t,w',m',g,abs_nonneg (s h z),abs_of_pos w']
    exact ⟨f t ht c, c⟩
  · have e : Ev (m < w + |s h z|) := (ev_not.mpr g).mono not_le.mp
    refine ⟨fun [_] => |s h z|, by ugrow [hp,hm,e], ?_⟩
    filter_upwards [r,hz,hc] with i r z c
    exact ⟨le_rfl,fun _ t => ⟨r.vertical z c t,c.setS_mem t⟩⟩

section Plane
variable [Early]

namespace FlatCost

lemma huge (z : Hy X) : Huge 0 (b⁻¹ * R 1 z) :=
  b_huge.mono (by ugrow [b_pos, sizes (.of_forall one_pos) z])

lemma of_poly {x : Hy ℝ} {z : Hy X} (hx : Huge 0 x)
    (h : b⁻¹ * R 1 z ≲[Budget.poly 0 x] 1) :
    Pulse.flat z ≤ Budget.subpow 0 x :=
  ((huge z).subpow_le_iff_poly_le hx).mpr
    (((huge z).poly_le_iff (Budget.poly_powers _ _)).mpr h)

lemma size (z : Hy X) :
    Ev (0 < b⁻¹ * R 1 z) ∧
    (1 ≺[Pulse.flat z] b⁻¹ * R 1 z) ∧
    b⁻¹ * R 1 z ≐[Budget.poly 0 (b⁻¹ * R 1 z)] 1 :=
  ⟨(huge z).pos,(huge z).one_strict,(huge z).same_poly⟩

lemma base (z : Hy X) : subp ≤ Pulse.flat z :=
  ((huge z).le_subpow_iff (Budget.subpow_powers _ _)).mpr
    (by ugrow [b_tick,sizes (.of_forall one_pos) z])

lemma mono {z y : Hy X} (hy : R 1 y ≲[Pulse.flat z] R 1 z * (1 + R 1 z)) :
    Pulse.flat y ≤ Pulse.flat z :=
  of_poly (huge z) (by
    ugrow [hy, size z,b_tick,sizes (.of_forall one_pos) z,
      base z,Budget.subpow_le_poly 0 (b⁻¹ * R 1 z)])

lemma log {z : Hy X} {t : Hy ℝ} (ht : t ≲[Pulse.flat z] R 1 z * (1 + R 1 z)) :
    Real.arsinh t ≲[Pulse.flat z] 1 := by
  have h : Ev (|Real.arsinh t| ≤ (3:ℕ) * Real.log (b⁻¹ * R 1 z)) := by
    have e : Ev (|t| + √(1+t^2) ≤ (b⁻¹ * R 1 z)^3) := by
      ugrow [ht,size z,b_tick,base z,sizes (.of_forall one_pos) z]
    filter_upwards [e, (size z).1] with i e p
    rw [abs_le, neg_le, ← Real.arsinh_neg]
    simp only [← Real.exp_le_exp (y := ((3:ℕ):ℝ) * Real.log _),Real.exp_nat_mul,
      Real.exp_log p, Real.exp_arsinh, neg_sq]
    constructor <;> rarith [e, abs_le.mp (le_refl |t|)]
  ugrow [h,(huge z).log_subpow]

end FlatCost

lemma house_flat : House Pulse.flat 1 1 univ 1 where
  width := .of_forall one_pos
  base := FlatCost.base
  opened := .of_forall isOpen_univ
  rect := .of_forall (rectangular_univ _)
  medium _ := medium_one _ (.of_forall one_pos) _
  mono := FlatCost.mono
  log _ ht := by simpa only [div_one] using FlatCost.log ht
  vertical _ _ _ _ := by ugrow []
  room {h z} hz hc := floor_room (.of_forall one_pos) (.of_forall (rectangular_univ _))
    hz hc (ρ z / 48)
    (by ugrow [cone_sizes (.of_forall one_pos) hc])
    (hc.mono fun c => ⟨div_pos c.pos (by norm_num), le_rfl⟩)
    (.of_forall fun _ _ _ => trivial)

lemma venue_flat {I : Type} [TopologicalSpace I] (K : Hy (Set I)) :
    Venue Pulse.flat 1 1 K (fun _ => univ) 1 :=
  ⟨house_flat.width, fun _ => house_flat, fun _ _ _ _ => Arrives.constant 1⟩

end Plane

section Sky

variable [Depth] [Bench] [Early] [Slow] [Brief]

omit [Early] [Slow] in
private lemma sky_vertical {u : Hy Kit} {i : Hy Lift} {h : Hy Half} {z : Hy X} {t : Hy ℝ}
    (hz : Ev (z ∈ Ω u i)) (hc : Ev (OnCone h r z))
    (hy : Ev (setS h z t ∈ Ω u i)) (hd : Ev (OnCone h r (setS h z t))) :
    tail r (setS h z t) ≐[subp] tail r z := by
  have e : Ev (0 < tail r z ∧ Real.exp (-2) ≤ tail r (setS h z t) / tail r z ∧
      tail r (setS h z t) / tail r z ≤ Real.exp 2) := by
    filter_upwards [hz,hc,hy,hd,Ω_label,δ_tick.1] with j hz hc hy hd f d
    refine ⟨tail_pos .., ?_⟩
    rw [tail, tail, ← Real.exp_sub, ← sub_div, Real.exp_le_exp, Real.exp_le_exp, ← abs_le,
        abs_div, abs_of_pos (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2))]
    refine (div_le_iff₀ (by positivity)).mpr ((R_sub_le ..).trans ?_)
    refine (rad_le' _).trans ?_
    rw [ρ, sp_sub, sp_setS, sub_self, rad_zero, add_zero, Pi.sub_apply, abs_le]
    have a := abs_lt.mp (f _ _ _ hz _ hc)
    have b := abs_lt.mp (f _ _ _ hy _ hd)
    rw [s] at a
    rw [s, ρ_setS] at b
    constructor <;> linarith only [a,b,d,Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)]
  have p : Ev (0 < Real.exp (-2)) := .of_forall (Real.exp_pos _)
  ugrow [p,e]

private lemma sky_room {u : Hy Kit} {i : Hy Lift} {h : Hy Half} {z : Hy X}
    (hz : Ev (z ∈ Ω u i)) (hc : Ev (OnCone h r z)) :
    ∃ l : Hy ℝ, R r z ≲[subp] r + l ∧
      Ev (|s h z| ≤ l ∧ ∀ t, |t| ≤ l → setS h z t ∈ Ω u i ∧ OnCone h r (setS h z t)) := by
  refine floor_room r_pos (.of_forall (by intro; exact Tube.rectangular _ _)) hz hc
    (min (ρ z / 48) (δ / 16)) ?_ ?_ ?_
  · rcases ev_or.mp (.of_forall (min_choice (ρ z / 48) (δ / 16))) with l | l <;>
      tempoB [l, Ω_R hz, δ_tick, cone_sizes r_pos hc]
  · filter_upwards [hc,δ_pos] with j c d
    exact ⟨lt_min (div_pos c.pos (by norm_num)) (by positivity), min_le_left ..⟩
  · filter_upwards [hc,hz,δ_pos] with j c g d t h k
    rw [Ω, Tube.onCone_iff k, ρ_setS, s_setS, bearing_setS]
    rcases (Tube.onCone_iff c).mp g with p|p
    · exact .inl p
    · exact .inr ⟨show |t| < 4 * δ / 32 from by rarith [d,(le_min_iff.mp h).2], p.2⟩

lemma venue_sky [SceneTheory] {A : Hy Lot} (ha : Sweep A) :
    Venue (fun _ => subp) r (tail r) (seats A) (patchSet A) (cloth A) where
  width := r_pos
  house ht :=
    { width := r_pos
      base := fun _ => le_rfl
      opened := Ω_open.mono fun g => g _ _
      rect := .of_forall (by intro; exact Tube.rectangular _ _)
      medium := fun hz =>
        let p := ha.scene_patch ht hz
        ⟨r_pos, p.sturdy _, p.ride⟩
      mono := fun _ => le_rfl
      log := fun hz h => arsinh_cost (by ugrow [h,Ω_R hz])
      vertical := sky_vertical
      room := sky_room }
  travel := fun _ ht _ hz => (ha.scene_patch ht hz).arrives

end Sky

/-! ## Cone paths

We integrate in radius starting at the foot of the ridge
(or, when high order in flat space calls for it, from the far side).
The ridge itself uses a closed inequality: we can engineer a twist
on the whole path and use it in another integral. For identities on
neighborhoods we then only need the open part (`Crest`).
-/

def toe (w : ℝ) (h : Half) (z : X) : ℝ := 24 * soft w (s h z)

def anchor (w : ℝ) (h : Half) (back : Bool) (z : X) : ℝ :=
  if back then ρ z ^ 2 else toe w h z

/-- Open region for the improvement formulas. -/
def crest (w : ℝ) (D : Set X) (h : Half) : Set X :=
  {z ∈ D | toe w h z < ρ z}

def Crest (w : Hy ℝ) (D : Hy (Set X)) (h : Hy Half) (z : Hy X) : Prop :=
  Ev (z ∈ crest w D h)

structure Ridge (w : Hy ℝ) (D : Hy (Set X)) (h : Hy Half) (z : Hy X) : Prop where
  mem : Ev (z ∈ D)
  cone : Ev (OnCone h w z)
  toe_le : Ev (toe w h z ≤ ρ z)

/-- Can use the indicated integration side (`back=true` only in flat). -/
def Room (w : Hy ℝ) (D : Hy (Set X)) (back : Bool) : Prop :=
  back = true → Ev (w = 1 ∧ D = univ)

/-- On a radial segment. -/
def Path (w : Hy ℝ) (h : Hy Half) (z : Hy X) (back : Bool) (t : Hy ℝ) : Prop :=
  Ev (t ∈ uIcc (anchor w h back z) (ρ z))

variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ} {back : Bool}

omit [Zoom] in section

lemma room_front : Room w D false := by rintro ⟨⟩

lemma continuous_toe (w : ℝ) (h : Half) : Continuous (toe w h) :=
  continuous_const.mul ((continuous_soft w).comp (continuous_s h))

lemma open_crest {w : ℝ} {D : Set X} {h : Half} (hD : IsOpen D) :
    IsOpen (crest w D h) :=
  hD.inter (isOpen_lt (continuous_toe w h) continuous_ρ)

lemma Crest.mem (hz : Crest w D h z) : Ev (z ∈ D) := hz.mono fun t => t.1

lemma Crest.cone (hz : Crest w D h z) : Ev (OnCone h w z) :=
  hz.mono fun t => (mul_le_mul_of_nonneg_right (by norm_num) (soft_nonneg ..)).trans_lt t.2

lemma Crest.ridge (hz : Crest w D h z) : Ridge w D h z :=
  ⟨hz.mem, hz.cone, hz.mono fun t => t.2.le⟩

lemma toe_sizes (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) :
    Ev (0 < d w z ∧ d w z ≤ toe w h z ∧ toe w h z ≤ 96 * d w z) := by
  filter_upwards [hw,hc] with i w' c
  unfold toe
  exact ⟨d_pos w' _, by rarith [soft_nonneg w (s h z), d_le_s w' h z],
    by rarith [soft_s_le_d w' c.time.le]⟩

lemma crest_of_thin {b : Budget} (hw : Ev (0 < w)) (hz : Ev (z ∈ D))
    (hc : Ev (OnCone h w z)) (hd : d w z ≺[b] R w z) :
    Crest w D h z := by
  have e : Ev (toe w h z < ρ z) := by ugrow [hd, toe_sizes hw hc, cone_sizes hw hc]
  exact hz.and e

lemma path_anchor : Path w h z back (anchor w h back z) := .of_forall left_mem_uIcc

lemma Path.front (ht : Path w h z false t) (hz : Ridge w D h z) :
    Ev (t ∈ Icc (toe w h z) (ρ z)) :=
  (ht.and hz.toe_le).mono fun g => (uIcc_of_le g.2).subset g.1

lemma Path.rear (ht : Path w h z true t) (hz : Ridge w D h z)
    (hr : Room w D true) :
    Ev (t ∈ Icc (ρ z) (ρ z ^ 2)) := by
  filter_upwards [ht,hz.toe_le,hr rfl] with i ht g e
  unfold toe at g
  have p : 1 ≤ ρ z := by rarith [g,left_le_soft w (s h z),le_abs_self w,e.1]
  exact (uIcc_of_ge (le_self_pow₀ p (by decide : 2 ≠ 0))).subset ht

lemma Path.lower (ht : Path w h z back t) (hz : Ridge w D h z) (hr : Room w D back) :
    Ev (toe w h z ≤ t) := by
  cases back
  · exact (ht.front hz).mono fun g => g.1
  · exact (hz.toe_le.and (ht.rear hz hr)).mono fun g => g.1.trans g.2.1

lemma Path.size (ht : Path w h z back t) (hw : Ev (0 < w))
    (hz : Ridge w D h z) (hr : Room w D back) (b : Budget) :
    t ≲[b] R w z * (1 + R w z) := by
  have v := toe_sizes hw hz.cone
  have s := cone_sizes hw hz.cone
  cases back
  · have e := ht.front hz
    simp only [mem_Icc] at e
    ugrow [s,v,e]
  · have e := ht.rear hz hr
    simp only [mem_Icc] at e
    ugrow [s,e]

end

structure Spoke (β : Hy X → Budget) (w : Hy ℝ) (D : Hy (Set X)) (h : Hy Half)
    (z : Hy X) (t : Hy ℝ) : Prop extends Ridge w D h (atRadius h z t),
      Visit β w D h z (atRadius h z t) where
  pos : Ev (0 < t)
  rho : Ev (ρ (atRadius h z t) = t)
  optical : Ev (s h (atRadius h z t) = s h z)
  radial : R w (atRadius h z t) ≐[β z] t
  cost : d w (atRadius h z t) ≐[β z] d w z

namespace House

include p

lemma crest_nhds (hz : Crest w D h z) : Ev (crest w D h ∈ 𝓝 z) :=
  (p.opened.and hz).mono fun e => (open_crest e.1).mem_nhds e.2

lemma crest_inner (hz : Crest w D h z) (ht : Ev (|t| ≤ |s h z|)) :
    Crest w D h (setS h z t) := by
  filter_upwards [hz,ht,(p.narrow hz.mem hz.cone ht).mem] with i hz ht g
  refine ⟨g,?_⟩
  rw [ρ_setS, toe, s_setS]
  exact (mul_le_mul_of_nonneg_left (soft_mono w ht) (by norm_num)).trans_lt hz.2

lemma spoke (hz : Ridge w D h z) (hr : Room w D back) (ht : Path w h z back t) :
    Spoke β w D h z t := by
  have hw := p.width
  have hl := ht.lower hz hr
  have pos : Ev (0 < t) :=
    ((toe_sizes hw hz.cone).and hl).mono fun e => (e.1.1.trans_le e.1.2.1).trans_le e.2
  have pu := pos.and hz.cone
  have eρ : Ev (ρ (atRadius h z t) = t) := pu.mono fun e => ρ_put e.1.le e.2.unit
  have es : Ev (s h (atRadius h z t) = s h z) := pu.mono fun e => s_put e.1.le e.2.unit
  have eb : Ev (bearing h (atRadius h z t) = bearing h z) :=
    pu.mono fun e => bearing_put e.1 e.2.unit
  have et : Ev (toe w h (atRadius h z t) = toe w h z) :=
    es.mono fun e => by rw [toe, e, toe]
  have c : Ev (OnCone h w (atRadius h z t)) := by
    filter_upwards [es,eρ,hl,pos] with i s' r' l u
    unfold toe at l
    rw [OnCone, s', r']
    rarith [l,u]
  have rad : R w (atRadius h z t) ≐[β z] t := by ugrow [eρ, cone_sizes hw c]
  refine
    { pos := pos
      cone := c
      rho := eρ
      optical := es
      bearing := eb
      radial := rad
      cost := by ugrow [et,toe_sizes hw hz.cone,toe_sizes hw c]
      toe_le := by filter_upwards [et,eρ,hl] with _ e r h; rwa [e,r]
      budget := p.mono (rad.1.trans (ht.size hw hz hr (β z)))
      mem := ?_ }
  cases back
  · filter_upwards [ht.front hz,hz.mem,hz.cone,p.rect,c,eρ,es,eb] with i ht m x r y e s b
    exact r m x y (e.trans_le ht.2) (by rw [s]) b
  · exact (hr rfl).mono fun g => by dsimp only at g; rw [g.2]; trivial

end House

/-! ## Weight for cone steps -/

/-- Level of a field or source. `j` for vertex improvement, `k` for cone. -/
def level (w : ℝ) (j k : ℕ) (z : X) : ℝ :=
  w / R w z * R w z ^ j * (d w z / R w z)^k

def rearward (j k : ℕ) : Bool := decide (j < k)

variable (j k : ℕ)

omit [Zoom] in section

lemma level_step (w : ℝ) (z : X) :
    level w j (k+1) z = level w j k z * (d w z / R w z) := by
  simp only [level, pow_succ, mul_assoc]

lemma charge (w : Hy ℝ) (z : Hy X) :
    Ev (level w j (k+1) z = level w j k z * (d w z / R w z)) :=
  .of_forall (level_step ..)

lemma level_antitone (b : Budget) (hw : Ev (0 < w)) (z : Hy X)
    {m : ℕ} (hm : m ≤ k) : level w j k z ≲[b] level w j m z := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold level
  have e : d w z / R w z ≲[b] 1 := by ugrow [sizes hw z]
  have u := e.pow l
  simp only [one_pow] at u
  simp only [pow_add]
  ugrow [u]

lemma level_mono {b : Budget} (hr : R w y ≐[b] R w z) (hd : d w y ≲[b] d w z) :
    level w j k y ≲[b] level w j k z := by
  have h : d w y / R w y ≲[b] d w z / R w z := by ugrow [hd,hr]
  unfold level
  ugrow [hr, hr.1.pow j, h.pow k]

lemma level_vertical {b : Budget} (hw : Ev (0 < w)) (hc : Ev (OnCone h w z))
    (ht : Ev (|t| ≤ |s h z|)) :
    level w j k (setS h z t) ≲[b] level w j k z := by
  exact level_mono j k (by ugrow [set_size hw hc (set_inner hc ht),positive_R hw (setS h z t)])
    (inner_d b hw hc ht)

lemma level_outer (hw : Ev (0 < w)) (z : Hy X) :
    Ev (level w (k+j) k z * R w z = w * R w z ^ j * d w z ^ k) := by
  filter_upwards [positive_R hw z] with i hp
  rw [level, pow_add, div_pow]
  field_simp

lemma level_inner (hw : Ev (0 < w)) (z : Hy X) :
    Ev (level w j (j+1+k) z * R w z ^ 2 =
        w * d w z ^ (j+1+k) * (R w z)⁻¹ ^ k) := by
  filter_upwards [positive_R hw z] with i hp
  simp only [level, div_pow, pow_add, pow_one, inv_pow]
  field_simp

lemma level_in (hl : k ≤ j) (hw : Ev (0 < w)) {b : Budget}
    (hr : R w y ≲[b] R w z) (hd : d w y ≲[b] d w z) :
    level w j k y * R w y ≲[b] level w j k z * R w z := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  ugrow [level_outer l k hw z,level_outer l k hw y,hr.pow l,hd.pow k]

lemma level_out (hl : j < k) (hw : Ev (0 < w)) {b : Budget}
    (hr : R w z ≲[b] R w y) (hd : d w y ≲[b] d w z) :
    level w j k y * R w y ^ 2 ≲[b] level w j k z * R w z ^ 2 := by
  have hi : (R w y)⁻¹ ≲[b] (R w z)⁻¹ := by ugrow [hr,positive_R hw z]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  ugrow [level_inner j l hw z,level_inner j l hw y, hi.pow l,hd.pow (j+1+l)]

end

namespace House

include p

lemma spoke_out (hl : j < k)
    (hz : Ridge w D h z) (hr : Room w D true) (ht : Path w h z true t) :
    R w z ≲[β z] t ∧
    level w j k (atRadius h z t) * t^2 ≲[β z] level w j k z * R w z^2 := by
  have g := ht.rear hz hr
  simp only [mem_Icc] at g
  have d : R w z ≲[β z] t := by ugrow [g,cone_sizes p.width hz.cone]
  have s := p.spoke hz hr ht
  refine ⟨d,?_⟩
  ugrow [s.radial, level_out j k hl p.width (d.trans s.radial.2) s.cost.1]

lemma level_path (hz : Ridge w D h z) (hr : Room w D (rearward j k))
    (ht : Path w h z (rearward j k) t) :
    level w j k (atRadius h z t) * t ≲[β z] level w j k z * R w z := by
  rcases lt_or_ge j k with hl | hl
  · simp only [rearward, hl, decide_true] at hr ht
    ugrow [p.spoke_out j k hl hz hr ht,positive_R p.width z]
  · simp only [rearward, not_lt.mpr hl, decide_false] at hr ht
    have g := ht.front hz
    simp only [mem_Icc] at g
    have s := p.spoke hz hr ht
    have d : t ≲[β z] R w z := by ugrow [g,s.pos,cone_sizes p.width hz.cone]
    ugrow [s.radial, level_in j k hl p.width (s.radial.1.trans d) s.cost.1]

/-- Gain for the moving-endpoint term. -/
lemma level_boundary (hl : j < k) (hz : Ridge w D h z) (hr : Room w D true) :
    R w z * level w j k (atRadius h z (anchor w h true z)) ≲[β z] level w j (k+1) z := by
  have e := p.spoke_out j k hl hz hr path_anchor
  have ht : Ev (anchor w h true z = ρ z ^ 2) := .of_forall rfl
  have g : Ev (w = 1) := (hr rfl).mono And.left
  ugrow [e, charge j k w z, ht, g, sizes p.width z, cone_sizes p.width hz.cone]

end House

end

/-! ## Family conveniences -/

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}
  {D : Hy (I → Set X)} {S : Hy (I → Co)} {f g : Hy (I → Fabric)}

omit [Zoom] in section

namespace Travels
open SmoothBranching.Rig.Pulse.Travels

lemma add (hf : Travels K D f) (hg : Travels K D g) : Travels K D (f+g) :=
  fun _ ht _ hz => (hf ht hz).add (hg ht hz)

lemma sub (hf : Travels K D f) (hg : Travels K D g) : Travels K D (f-g) :=
  fun _ ht _ hz => (hf ht hz).sub (hg ht hz)

lemma neg (hf : Travels K D f) : Travels K D (-f) :=
  fun _ ht _ hz => (hf ht hz).neg

lemma zero : Travels K D (0 : Hy (I → Fabric)) :=
  fun _ _ _ _ => .constant 0

lemma smul {p : Hy (I → X → ℝ)} (hp : Travels K D p) (hf : Travels K D f) :
    Travels K D (p • f) :=
  fun _ ht _ hz => (hp ht hz).smul (hf ht hz)

lemma scale (hf : Travels K D f) (c : Hy ℝ) : Travels K D (c • f) :=
  fun _ ht _ hz => (Arrives.constant c).smul (hf ht hz)

lemma linearize [Calibrated] (hs : Travels K D S) (hf : Travels K D f)
    (h : ∀ t : Hy I, Ev (t ∈ K) → ∀ z : Hy X, Ev (z ∈ D t) → Ev ((S t z).det ≠ 0)) :
    Travels K D (fun t => Lin (S t) (f t)) :=
  fun _ ht _ hz => (hs ht hz).linearize (hf ht hz) ht (h _ ht _ hz)

end Travels

end

namespace Venue

variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)} (v : Venue β w α K D S)
  {z : Hy X}
include v

lemma medium (hu : Ev (u ∈ K)) (hz : Ev (z ∈ D u)) :
    Medium (β z) w (α z) (S u) z :=
  (v.house hu).medium hz

lemma linearize [Calibrated] (hf : Travels K D f) :
    Travels K D (fun t => Lin (S t) (f t)) :=
  v.travel.linearize hf (fun _ ht _ hz => (v.medium ht hz).sturdy.det)

end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
