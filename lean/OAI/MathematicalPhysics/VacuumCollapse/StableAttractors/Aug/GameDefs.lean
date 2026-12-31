module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Setting the stage

Internal API used throughout the slab theory.

* At a poly host we will freeze various parameters (`Game`, with
  hypotheses `Valid`) and vary initial state and feed. The slab length is
  always the period. The host has an additional outflow margin
  if rates are allowed to vary.
* `Guest`: candidate, nearby on the negligible scale (for
  feed and path monitor).
* `Drive`: space for varying feeds. At a host, the feeds of guests
  have the form “host feed plus negligible drive”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Source.Config

open Source (Config)
open Set Function Filter Topology

/-! ## Regularity budgets -/

/-- Spatial budget of slates. -/
def letters (c : Config) := 6 * c.r / 10

/-- Spacetime budget of slates (also time budget). -/
def depth (c : Config) := 12*c.W

/-- Parameter regularity through total wave inputs. -/
def layers (c : Config) := 8*c.W

/-- Spatial budget of total wave outputs in the printing argument. -/
def bandwidth (c : Config) := 8 * c.r / 10

/-- Level for the IVP domain. -/
def base (c : Config) := c.r - 100

/-- Level for the regular part of the IVP map; allows room below `high`. -/
def roof (c : Config) (h : ℕ) := min (c.r + 8000) (h - 400)

/-- Budget arithmetic for slabs (`Ready` configuration). -/
scoped macro "costs" c:ident "[" hs:term,* "]" : tactic =>
  `(tactic| budget $c [$hs,*] [base, roof, testLevels, letters, depth, layers, bandwidth] via_enat)

variable {c : Config}

/-! ## Feeds with bounds and support -/

/-- Drive for changing the feed (unused speed slot if rates cannot move).
Like `Dose`, but for use in the IVP: no periodization;
variable force regularity.
Definition with own instances, to streamline elaboration. -/
def Drive (c : Config) (B : Set (X 3)) (h : ℕ) := Speed ℝ × Psy c B × Force h

variable {B : Set (X 3)} {h : ℕ}

namespace Drive

instance : NormedAddCommGroup (Drive c B h) :=
  inferInstanceAs (NormedAddCommGroup (Speed ℝ × Psy c B × Force h))
instance : NormedSpace ℝ (Drive c B h) :=
  inferInstanceAs (NormedSpace ℝ (Speed ℝ × Psy c B × Force h))

def view : Drive c B h ≃L[ℝ] Speed ℝ × Psy c B × Force h :=
  ContinuousLinearEquiv.refl ℝ _

def send (move : Bool) (e : Drive c B h) : Feed ℝ :=
  (if move then e.1 else 0, e.2.1.funOf, e.2.2.val)

def pack (c : Config) (B : Set (X 3)) (h : ℕ) (u : Feed ℝ) : Drive c B h :=
  (u.speed, Psy.pack c B u.profile, Force.pack h u.force)

variable (x y : Drive c B h) (m : Bool)

theorem zero : send m (0 : Drive c B h) = 0 := by cases m <;> rfl

theorem add : (x+y).send m = x.send m + y.send m := by
  cases m
  · exact Prod.ext (add_zero _).symm rfl
  rfl

theorem smul (r : ℝ) : (r • x).send m = r • x.send m := by
  cases m
  · exact Prod.ext (smul_zero r).symm rfl
  rfl

theorem bound : (x.send m).Bound c B h ‖x‖ := by
  refine ⟨?_, x.2.1.support,
    x.2.1.cBd.mono ((le_max_left ..).trans (le_max_right ..)),
    x.2.2.cBd.mono ((le_max_right ..).trans (le_max_right ..))⟩
  cases m
  · exact norm_zero.le.trans (norm_nonneg _)
  · exact le_max_left ..

theorem reg : (x.send m).Reg h := ⟨x.2.1.valid, _, x.2.2.cBd⟩

theorem allowed : (x.send m).Allowed m := by rintro rfl; rfl

theorem rateOK (p : Play c) : p.RateOK m (p.feed + x.send m).rates := by
  intro hm
  change p.rates + (x.send m).speed = _
  rw [x.allowed _ hm, add_zero]

theorem injective : Injective (Drive.send true : Drive c B h → _) := fun _ _ e =>
  Prod.ext (congrArg Feed.speed e) (Prod.ext
    (Psy.ext (congrArg Feed.profile e))
    (CKSpace.ext (fun z _ => congrFun (congrArg Feed.force e) z)))

end Drive

namespace Feed.Bound

variable {u : Feed ℝ} {r} (hB : u.Bound c B h r)
  (hv : Source.Valid u.profile) {m : Bool}
include hB hv

theorem pack_le : ‖Drive.pack c B h u‖ ≤ r :=
  max_le hB.speed (max_le (Psy.norm_pack hv hB.support hB.profile)
    (Force.norm_pack hB.force))

theorem send_pack (hm : u.Allowed m) : (Drive.pack c B h u).send m = u := by
  refine Prod.ext ?_ (Prod.ext (Psy.fun_pack hv hB.support c) (Force.val_pack hB.force))
  cases m
  · exact (hm rfl).symm
  rfl

end Feed.Bound

/-- Lifting any bounded linear family of raw feed increments to drives. -/
theorem Drive.lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Bool} {F : E → Feed ℝ} {M : ℝ}
    (ha : ∀ x y, F (x+y) = F x + F y) (hs : ∀ r : ℝ, ∀ x, F (r • x) = r • F x)
    (hb : ∀ x, (F x).Bound c B h (M * ‖x‖))
    (hv : ∀ x, Source.Valid (F x).profile)
    (hm : ∀ x, (F x).Allowed m) :
    ∃ L : E →L[ℝ] Drive c B h, ∀ x, (L x).send m = F x := by
  let f := Drive.pack c B h ∘ F
  have ht (x) : (f x).send true = F x :=
    (hb x).send_pack (hv x) (by simp [Feed.Allowed])
  have hf (x y) : f (x+y) = f x + f y :=
    Drive.injective (by rw [ht, Drive.add, ht, ht, ha])
  have hg (r : ℝ) (x) : f (r • x) = r • f x :=
    Drive.injective (by rw [ht, Drive.smul, ht, hs])
  let l : E →ₗ[ℝ] Drive c B h := ⟨⟨f, hf⟩, hg⟩
  exact ⟨l.mkContinuous _ (fun x => (hb x).pack_le (hv x)),
    fun x => (hb x).send_pack (hv x) (hm x)⟩

/-! ## Hosts and guests -/

/-- A robust radius for outflow. -/
def Margin (K : Scale) (p : ℋ (Play c)) (move : Bool) : Prop :=
  ∃ δ : ℋ ℝ, K.Modt δ⁻¹ ∧ Ev (0 < δ ∧ p.Guard move δ)

/-- Poly hypotheses including any permission to tune. -/
structure Venue (K : Scale) (s : Stage) (p : ℋ (Play c)) (move : Bool)
    : Prop extends PolyHost K s p where
  margin : Margin K p move

/-- Negligibly modified feed, obeying the rate permissions. -/
structure Tweak (K : Scale) (p : ℋ (Play c)) (move : Bool) (u : ℋ (Feed ℝ)) : Prop where
  speed : Ev (p.RateOK move u.rates)
  profile : Ev (Source.Valid u.profile)
  changeFeed : ∃ (B : Set (X 3)) (r : ℋ ℝ), Box B ∧ K.Negl r ∧
    Ev (Feed.Bound c B (forceReg c) r (u - p.feed))

/-- A nearby candidate, as in `Near`, but with negligible nearness.
Doesn't itself suppose the poly or host hypotheses. -/
structure Guest (K : Scale) (p : ℋ (Play c)) (move : Bool) (q : ℋ (Play c))
    : Prop extends Tweak K p move q.feed where
  stage : Ev (q.toStage = p.toStage)
  candidate : Ev q.Candidate
  path : K.Negl (p.delta q)

variable {K : Scale} {p q : ℋ (Play c)} {s : Stage} {m : Bool} {u : ℋ (Feed ℝ)}

theorem Venue.tweak (hp : Venue K s p m) (hB : Box B) (le : forceReg c ≤ h)
    {x : ℋ (Drive c B h)} (hx : K.Negl x) (hu : Ev (u = p.feed + x.send m)) :
    Tweak K p m u := by
  refine ⟨hu.mono fun e => e.symm ▸ x.rateOK _ p, ?_, B, _, hB, hx.norm, ?_⟩
  · evt [hp.feed, hu] with hf he
    rw [he]
    exact hf.profile.add (x.reg _).profile
  · evt [hu]
    rw [hu, add_sub_cancel_left]
    exact (x.bound _).lower le

/-- At a venue, tweaked feeds are exactly those obtained from negligible
drives (in some box, at full regularity). -/
theorem Tweak.drive (g : Tweak K p m u) (hp : Venue K s p m) :
    ∃ B₀, Box B₀ ∧ ∀ B, B₀ ⊆ B → ∀ k, k ≤ forceReg c →
      ∃ x : ℋ (Drive c B k), K.Negl x ∧ Ev (u = p.feed + x.send m) := by
  obtain ⟨B₀, r, hB, hr, hb⟩ := g.changeFeed
  refine ⟨B₀, hB, fun B le k hk => ?_⟩
  have hb' := hb.mono fun h => (h.widen le).lower hk
  have hv : Ev (Source.Valid (Feed.profile (u - p.feed))) :=
    (g.profile.and hp.feed).mono fun h => h.1.sub h.2.profile
  refine ⟨Drive.pack c B k (u - p.feed), hr.mono_norm ?_, ?_⟩
  · exact (hb'.and hv).mono fun h => h.1.pack_le h.2
  · evt [hb', hv, g.speed] with hb hv hs
    rw [hb.send_pack hv (fun hm => sub_eq_zero.mpr (hs hm)), add_sub_cancel]

theorem Venue.can (h : Venue K s p m) : Ev (p.Out m) :=
  let ⟨_, _, g⟩ := h.margin; g.mono fun g => ⟨_, g⟩

theorem Venue.refl (h : Venue K s p m) : Guest K p m p := by
  refine ⟨h.tweak .empty le_rfl .zero ?_, Ev.all rfl, h.candidate, ?_⟩
  · exact Ev.all (by intro; rw [Drive.zero, add_zero])
  exact Scale.Negl.zero.congr (Ev.all (dist_self _).symm)

theorem PolyHost.venue (h : PolyHost K s p) : Venue K s p false := ⟨h, h.out⟩

theorem Guest.stage_eq (g : Guest K p m q) (h : Venue K s p m) : Ev (q.toStage = s) :=
  g.stage.mp (h.stage.mono fun e e' => e'.trans e)

/-! ## The parameters of a slab -/

/-- Standard parameters of a slab.
`B` controls profile support for perturbations, and `h` the force regularity.
`move` allows varying rates; `free` freezes feedback, and in this case
we also allow shifting the slab in time. -/
structure Game (c : Config) where
  s : Stage
  B : Set (X 3)
  h : ℕ
  move : Bool
  free : Bool

namespace Game
variable (g : Game c)

abbrev I (a : ℝ) := Icc a (a+g.s.L)

/-- Parameters anchored at a poly host. -/
structure Valid (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ) : Prop extends Venue K g.s p g.move where
  box : Box g.B
  budget : c.r + 501 ≤ g.h ∧ g.h ≤ forceReg c
  start : Ev (a ∈ g.s.block)
  origin : g.free = false → Ev (a = 0)

end Game

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
