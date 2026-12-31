module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxMarks

/-!
# Comoving calculus

See ADS qpackwall: changes by rephasing both characteristics together,
when studying the dependence on the marks. These act on the whole doubled
cylinder (including the poles).

Here, the scalar rephasing is `Step`, the action `turn`. A step is
bi-regular and close to a translation. We also use analytic families of
steps (`Walk`), and motions compatible with a varying strip (`Strip.Slide`).

In general the inverse family of a walk need not be a walk; instead we
expect analyticity when the *argument* of the inverse family is also
moving, compatibly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Wave Rays

namespace Box

section

variable [Request] [Design] [Block]

/-- An analytic family of steps. Unlike `StepArc`, needn't start at
the identity. -/
structure Walk (f : K → K → K) : Prop where
  ok {t} : t ∈ delta → Step (f t)
  arc (x : K) : Arc (fun t => f t x)

theorem StepArc.walk {f} (h : StepArc f) : Walk f := ⟨h.ok, h.arc⟩

theorem Step.walk {f} (h : Step f) : Walk (fun _ => f) :=
  ⟨fun _ => h, fun _ => .const _⟩

end

open Function (invFun)

local macro "∀cfg, " e:term : term =>
  `(∀ [Request] [Design] [Block], $e)
local macro "∀step " f:ident ", " e:term : term =>
  `(∀cfg, ∀ {$f}, Step $f → $e)
local macro "∀walk " f:ident ", " e:term : term =>
  `(∀cfg, ∀ {$f}, Walk $f → $e)
local macro "∀joint " f:ident U:ident ", " e:term : term =>
  `(∀cfg, ∀ {X R : Type} [Reps X R] {$f : X → K → K} {$U : Set X},
    (∀ x ∈ $U, Step ($f x)) →
    LiftsOn (Function.uncurry $f) ($U ×ˢ Set.univ) → $e)

/-- Step and motion facts. -/
class StepTheory : Prop where
  strictMono : ∀step f, StrictMono f
  bijective : ∀step f, Function.Bijective f
  regularZ : ∀step f, RegularZ (3 * Jj) f Set.univ
  inv : ∀step f, Step (invFun f)
  comp : ∀step f, ∀ {g}, Step g → Step (f ∘ g)

  price_close : ∀step f, ∀ {x y q}, Price q (x - y) →
    Price (q + 20) (f x - f y - (x - y))
  price_sub : ∀step f, ∀ {x y q}, Price q (x - y) → Price q (f x - f y)
  price_dif : ∀step f, ∀ x {v q}, Price q v →
    Price (q + 20) (difZ f x v - v)

  joint_inv : ∀joint f U, LiftsOn (fun p => invFun (f p.1) p.2) (U ×ˢ Set.univ)

  -- Cylinder
  co_turn : ∀step f, ∀ x σ, co (turn f x) σ = f (co x σ)
  n_turn : ∀step f, ∀ x, n (turn f x) = n x

  turn_id : ∀ [Zoom], ∀ x, turn id x = x
  turn_turn : ∀step f, ∀ {g}, Step g → ∀ x, turn f (turn g x) = turn (f ∘ g) x
  mirror_turn : ∀step f, ∀ x, KESU.mirror (turn f x) = turn f (KESU.mirror x)
  inversion_turn : ∀step f, ∀ x, KESU.inversion (turn f x) = turn f (KESU.inversion x)
  shift_turn : ∀step f, ∀ {a}, K.sin a = 0 →
    ∀ x, KESU.shift a (turn f x) = turn f (KESU.shift a x)

  z_turn_nonneg : ∀step f, ∀ x, 0 ≤ KESU.z (turn f x) ↔ 0 ≤ KESU.z x
  z_turn_pos : ∀step f, ∀ x, 0 < KESU.z (turn f x) ↔ 0 < KESU.z x

  price_χ_turn : ∀step f, ∀ {x q}, Price q (Rays.s x * KESU.z x) →
    Price (q + 20) (χ (turn f x) - χ x)
  price_s_turn : ∀step f, ∀ {x q}, Price q (Rays.s x) →
    Price (q + 20) (Rays.s (turn f x) - Rays.s x)
  price_z_turn : ∀step f, ∀ {x q}, Price q (KESU.z x) →
    Price (q + 20) (KESU.z (turn f x) - KESU.z x)
  price_time_turn : ∀step f, ∀ {x q}, Price q (Rays.s x) →
    Price (q + 20) ((turn f x).1 - f x.1)
  price_mid_turn : ∀step f, ∀ {x q}, Price q (KESU.z x) →
    Price (q + 20) (mid (turn f x) - f (mid x))

  regularZ_turn : ∀step f, RegularZ (3 * Jj) (turn f) Set.univ
  close_turn : ∀step f, ∀ {x y q}, kClose q x y → kClose q (turn f x) (turn f y)
  turn_nearby : ∀step f, ∀ {g q}, Step g → (∀ x, Price q (f x - g x)) →
    ∀ x, kClose q (turn f x) (turn g x)
  joint_turn : ∀joint f U, LiftsOn (fun p => turn (f p.1) p.2) (U ×ˢ Set.univ)

  -- Tube
  un_turnT : ∀step f, ∀ x,
    KESU.unstereo (turnT f x) = turn f (KESU.unstereo x)
  turnT_tube : ∀step f, ∀ {x}, turnT f x ∈ kTube ↔ x ∈ kTube
  turnT_thick : ∀step f, ∀ {q}, 0 ≤ q →
    Set.MapsTo (turnT f) (kThick q kTube) (kThick q kTube)
  turnT_kCylMap : ∀step f, ∀ x, turnT f (kCylMap x) = kCylMap (turnW f x)

  regularZ_turnT : ∀step f, RegularZ (3 * Jj) (turnT f) (kThick 0 kTube)
  close_turnT : ∀step f, ∀ {x y q}, x ∈ kThick 0 kTube → y ∈ kThick 0 kTube →
    kClose q x y → kClose q (turnT f x) (turnT f y)
  price_dif_turnT : ∀step f, ∀ {x}, x ∈ kThick 0 kTube → ∀ {v q}, Price q v →
    Price q (difZ (turnT f) x v)
  turnT_nearby : ∀step f, ∀ {g q}, Step g → (∀ x, Price q (f x - g x)) →
    ∀ {x}, x ∈ kThick 0 kTube → kClose q (turnT f x) (turnT g x)
  joint_turnT : ∀joint f U, LiftsOn (fun p => turnT (f p.1) p.2) (U ×ˢ Set.univ)

  -- Wall
  regularZ_turnW : ∀step f, RegularZ (3 * Jj) (turnW f) Set.univ
  close_turnW : ∀step f, ∀ {x y q}, kClose q x y → kClose q (turnW f x) (turnW f y)
  joint_turnW : ∀joint f U, LiftsOn (fun p => turnW (f p.1) p.2) (U ×ˢ Set.univ)

  -- Width geometry
  core_turn : ∀step f, ∀ {L M}, Width L → Width M →
    (∀ t, ExactPrice 0 (M (f t) / L t)) →
    ∀ x, Core M (turn f x) ↔ Core L x
  rim_turn : ∀step f, ∀ {L M}, Width L → Width M →
    (∀ t, ExactPrice 0 (M (f t) / L t)) →
    ∀ {p}, 0 < p → ∀ x, Rim M p (turn f x) ↔ Rim L p x
  adj_turn : ∀step f, ∀ {L M}, Width L → Width M →
    (∀ t, ExactPrice 0 (M (f t) / L t)) →
    ∀ {p}, 0 < p → ∀ {x y}, Adj M p (turn f x) (turn f y) ↔ Adj L p x y
  width_comp : ∀step f, ∀ {L}, Width L → Width (L ∘ f)

  -- Comoving arcs through the width ceiling
  push : ∀walk f, ∀ {x} {y : K → K}, Set.MapsTo y delta (kBall (3 * Jj) x) →
    Arc y → Arc (fun t => f t (y t))
  pop : ∀walk f, ∀ {x} {y : K → K}, (∀ t ∈ delta, y t ∈ kBall (3 * Jj) (f t x)) →
    Arc y → Arc (fun t => invFun (f t) (y t))
  arc_dif : ∀walk f, ∀ x v, Arc (fun t => difZ (f t) x v)

  push_turn : ∀walk f, ∀ {x} {y : K → KESU}, Set.MapsTo y delta (kBall (3 * Jj) x) →
    Arc y → Arc (fun t => turn (f t) (y t))
  pop_turn : ∀walk f, ∀ {x} {y : K → KESU}, (∀ t ∈ delta, y t ∈ kBall (3 * Jj) (turn (f t) x)) →
    Arc y → Arc (fun t => turn (invFun (f t)) (y t))

  push_turnT : ∀walk f, ∀ {x} {y : K → Vec4}, x ∈ kThick 0 kTube →
    Set.MapsTo y delta (kBall (3 * Jj) x) →
    Arc y → Arc (fun t => turnT (f t) (y t))
  pop_turnT : ∀walk f, ∀ {x} {y : K → Vec4}, x ∈ kThick 0 kTube →
    (∀ t ∈ delta, y t ∈ kBall (3 * Jj) (turnT (f t) x)) →
    Arc y → Arc (fun t => turnT (invFun (f t)) (y t))
  arc_dif_turnT : ∀walk f, ∀ {x}, x ∈ kThick 0 kTube →
    ∀ v, Arc (fun t => difZ (turnT (f t)) x v)
  arc_dif_turnT_inv : ∀walk f, ∀ {x}, x ∈ kThick 0 kTube →
    ∀ v, Arc (fun t => difZ (turnT (invFun (f t))) (turnT (f t) x) v)

  push_turnW : ∀walk f, ∀ {x} {y : K → KCyl}, Set.MapsTo y delta (kBall (3 * Jj) x) →
    Arc y → Arc (fun t => turnW (f t) (y t))
  pop_turnW : ∀walk f, ∀ {x} {y : K → KCyl}, (∀ t ∈ delta, y t ∈ kBall (3 * Jj) (turnW (f t) x)) →
    Arc y → Arc (fun t => turnW (invFun (f t)) (y t))

  -- Anisotropic version
  arc_near_iff : ∀walk f, ∀ {L x}, Width L → (∀ u, Price (3 * Jj) (L u)) →
    ∀ {y}, Set.MapsTo y delta (near L x) →
    (Arc (fun t => turn (f t) (y t)) ↔ Arc y)

  -- Strip regularity
  hol_width : ∀cfg, ∀ {s : Strip} {k}, s.OK k → ∀ x,
    Hol s.L {y | High 0 ((y - x) / s.L x)}
  regularZ_width : ∀cfg, ∀ {s : Strip} {k}, s.OK k →
    RegularZ k s.L Set.univ
  arcL_small : ∀cfg, ∀ {s k f}, Strip.Slide s k f → (∀ t ∈ delta, (s t).OK k) →
    ∀ {x} {y : K → K}, (∀ t ∈ delta, High 0 ((y t - f t x) / (s 0).L x)) →
    Arc y → Arc (fun t => (s t).L (y t))

namespace Step

export StepTheory (strictMono bijective regularZ inv comp price_close price_sub price_dif
  co_turn n_turn turn_turn mirror_turn inversion_turn shift_turn z_turn_nonneg z_turn_pos
  price_χ_turn price_s_turn price_z_turn price_time_turn price_mid_turn regularZ_turn
  close_turn turn_nearby un_turnT turnT_tube turnT_thick turnT_kCylMap regularZ_turnT
  close_turnT price_dif_turnT turnT_nearby regularZ_turnW close_turnW core_turn rim_turn
  adj_turn width_comp)

end Step

namespace Walk

export StepTheory (push pop arc_dif push_turn pop_turn push_turnT pop_turnT arc_dif_turnT
  arc_dif_turnT_inv push_turnW pop_turnW arc_near_iff)

end Walk

export StepTheory (turn_id joint_inv joint_turn joint_turnT joint_turnW)

section

variable [Zoom]

theorem turnT_id [StepTheory] (x : Vec4) : turnT id x = x := by
  rw [turnT, turn_id, KESU.stereo_unstereo]

theorem turnW_id (x : KCyl) : turnW id x = x := by
  rw [turnW, id_eq, sub_add_cancel]

theorem turnW_turnW (f g : K → K) (x : KCyl) :
    turnW f (turnW g x) = turnW (f ∘ g) x := by
  rw [turnW, turnW]
  change (f (_ + _ - _) + _, x.2) = _
  rw [add_sub_cancel_right]
  rfl

end

namespace Step

variable [StepTheory] [Request] [Design] [Block] {f g : K → K}
variable (h : Step f)
include h

theorem inv_apply (x) : invFun f (f x) = x :=
  Function.leftInverse_invFun h.bijective.injective x

theorem apply_inv (x) : f (invFun f x) = x :=
  Function.rightInverse_invFun h.bijective.surjective x

theorem inv_inv : invFun (invFun f) = f := by
  funext x
  rw [← h.inv_apply x, h.inv.inv_apply, h.apply_inv]

theorem inv_comp : invFun f ∘ f = id := funext h.inv_apply

theorem comp_inv : f ∘ invFun f = id := funext h.apply_inv

theorem inv_turn (x) : turn (invFun f) (turn f x) = x := by
  rw [h.inv.turn_turn h, h.inv_comp, turn_id]

theorem turn_inv (x) : turn f (turn (invFun f) x) = x := by
  rw [h.turn_turn h.inv, h.comp_inv, turn_id]

theorem turnT_turnT (k : Step g) (x) : turnT f (turnT g x) = turnT (f ∘ g) x := by
  rw [turnT, k.un_turnT, h.turn_turn k]
  rfl

theorem inv_turnT (x) : turnT (invFun f) (turnT f x) = x := by
  rw [h.inv.turnT_turnT h, h.inv_comp, turnT_id]

theorem turnT_inv (x) : turnT f (turnT (invFun f) x) = x := by
  rw [h.turnT_turnT h.inv, h.comp_inv, turnT_id]

theorem inv_turnW (x) : turnW (invFun f) (turnW f x) = x := by
  rw [turnW_turnW, h.inv_comp, turnW_id]

theorem turnW_inv (x) : turnW f (turnW (invFun f) x) = x := by
  rw [turnW_turnW, h.comp_inv, turnW_id]

theorem turnT_maps : Set.MapsTo (turnT f) kTube kTube :=
  fun _ hx => h.turnT_tube.mpr hx

theorem kZ_turnT (x) :
    kZ (turnT f x) = KESU.z (turn f (KESU.unstereo x)) := by
  rw [← h.un_turnT, KESU.z_unstereo]

theorem hol_near {L x} (hL : Width L) (hprice : ∀ u, Price (3 * Jj) (L u)) :
    Hol (turn f) (near L x) :=
  fun _ a m => (h.walk.arc_near_iff hL hprice m).mpr a

theorem near_turn {L M} (hL : Width L) (hM : Width M)
    (hw : ∀ t, ExactPrice 0 (M (f t) / L t)) {x y} (hy : y ∈ near L x) :
    turn f y ∈ near M (turn f x) :=
  let ⟨_,hp,ha⟩ := hy
  ⟨_,hp,(h.adj_turn hL hM hw hp).mpr ha⟩

theorem maps_turn_ball (r : ℝ) (x : KESU) :
    Set.MapsTo (turn f) (kBall r x) (kBall r (turn f x)) :=
  fun _ ⟨_, hq, hy⟩ => ⟨_, hq, h.close_turn hy⟩

theorem maps_turnT_ball {r : ℝ} (hr : 0 ≤ r) {x} (hx : x ∈ kTube) :
    Set.MapsTo (turnT f) (kBall r x) (kBall r (turnT f x)) := by
  intro y hy
  have hy' : y ∈ kThick 0 kTube := ⟨_, hx, kBall_anti hr hy⟩
  obtain ⟨_, hq, hc⟩ := hy
  exact ⟨_, hq, h.close_turnT hy' (subset_kThick hx) hc⟩

theorem maps_turnW_ball (r : ℝ) (x : KCyl) :
    Set.MapsTo (turnW f) (kBall r x) (kBall r (turnW f x)) :=
  fun _ ⟨_, hq, hy⟩ => ⟨_, hq, h.close_turnW hy⟩

end Step

namespace Walk

variable [StepTheory] [Request] [Design] [Block] {f : K → K → K} (h : Walk f)
include h

theorem arc_turn (x) : Arc (fun t => turn (f t) x) :=
  h.push_turn (fun _ _ => mem_kBall) (.const _)

theorem arc_turnT {x} (hx : x ∈ kThick 0 kTube) : Arc (fun t => turnT (f t) x) :=
  h.push_turnT hx (fun _ _ => mem_kBall) (.const _)

theorem arc_turnW (x) : Arc (fun t => turnW (f t) x) :=
  h.push_turnW (fun _ _ => mem_kBall) (.const _)

end Walk

end Box

namespace Strip

open Box

namespace OK

export Box.StepTheory (hol_width regularZ_width)

variable [Request] [Design] [Block] {s : Strip} {k : ℝ} (h : s.OK k)
include h

theorem price (x) : Price (3 * Jj) (s.L x) :=
  (Price.mon _).of_abs_le (by rw [abs_of_pos (h.pos _), abs_of_pos (mon_pos _)]; exact h.bound x)

theorem low (x) : Low k (s.L x) := by
  obtain ⟨_, hex⟩ := h.width.exactAt x
  have hle := (h.floor x).le hex.inv.low
  exact hex.low.mono (neg_le_neg_iff.mp hle)

theorem cap_le : 3 * Jj ≤ k := (h.price 0).le (h.low 0)

end OK

namespace Slide

export Box.StepTheory (arcL_small)

variable [Request] [Design] [Block]
variable {s : K → Strip} {k : ℝ} {f : K → K → K} (h : Slide s k f)
include h

theorem width_exact {t} (ht : t ∈ delta) (x) :
    ExactPrice 0 ((s t).L (f t x) / (s 0).L x) :=
  ExactPrice.one.also ⟨_, by norm_num, h.width x ht⟩

theorem r_walk (hok : ∀ t ∈ delta, (s t).OK k) [StepTheory] :
    Walk (fun t => (s t).r ∘ f t) :=
  ⟨fun ht => (hok _ ht).step.comp (h.step.ok ht), h.arcR⟩

end Slide

variable [Request] [Design] [Block] [Loom]

/-- With no primary mark the customizing parameters are immaterial. -/
theorem narrow_absent {g : Grid} (h : g.u 0 = 0) (e w : K) :
    narrow g e w = base g := by
  classical
  apply ext
  case hr => rfl
  funext t
  change narrowWidth _ _ _ _ = narrowWidth _ _ _ _
  unfold narrowWidth
  split
  next h' =>
    have hi : h'.choose ≠ 0 := by
      intro hi
      exact h'.choose_spec.1 (hi.symm ▸ h)
    simp only [dipAt, level, window, ite_eq_right hi]
  · rfl

end Strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
