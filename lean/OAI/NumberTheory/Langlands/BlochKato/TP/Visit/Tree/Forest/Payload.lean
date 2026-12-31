module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest.Solution
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sunrise

/-!
# The two kinds of prefixes

To compare a prefix seen by an eye to one along the spare axis, first
extend solutions by playing on all three axes. For the spare axis we
identify the prefix vertex with a new spectator twist of paid width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest

open Gait Studio

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {J : Type} [Fintype J]
  {d : Desk K} {B : Braid D dye} {T : TanShift D.E} {r : Echo.Radar K J}
  {S : Finset (Place ℚ)}

variable (F : Forest d B T r S) {v u p : Pin}

def triple := insert F.x F.eyes

theorem sub : F.eyes ⊆ F.triple := Finset.subset_insert _ _

theorem many' : 2 ≤ F.triple.card := F.many.trans (Finset.card_le_card F.sub)

theorem inside (i) : F.eye i ∈ F.triple := F.sub (F.mem i)
theorem center : F.x ∈ F.triple := Finset.mem_insert_self _ _

abbrev room (v) := ((F.orchestra v).auditorium F.triple).tame

def forget (pos : 0 < span v) : F.room v ≃ₗ[T.target.R] (F.hall v).tame :=
  ((F.result (F.plays pos)).recovers (η := 0.06) (by norm_num) F.sub F.many).equiv
    (F.ready pos _) (F.ready pos _)

def liftHall (v) : F.sol v →ₗ[T.target.R] (F.hall v).tame :=
  Submodule.inclusion fun _ hz => (F.tame.mp hz).1

def whole (v) : F.sol v →ₗ[T.target.R] F.room v :=
  if h : 0 < span v then (F.forget h).symm.toLinearMap ∘ₗ F.liftHall v else 0

def full (v) : F.sol v →ₗ[T.target.R] F.Score v :=
  (F.room v).subtype ∘ₗ F.whole v

theorem full_ok (z) : F.full v z ∈ F.room v := (F.whole v z).property

theorem full_plays (pos : 0 < span v) (z) :
    (F.concerto v).Solution F.triple (F.tests v) (F.full v z) :=
  (F.ready pos F.triple).tame.mp (F.full_ok z)

theorem full_apply (pos : 0 < span v) (z) (i) :
    F.full v z (F.eye i) = z.val (F.eye i) := by
  have keep : (F.concerto v).keep F.eyes (F.full v z) = z.val := by
    change (F.forget pos (F.whole v z)).val = (F.liftHall v z).val
    rw [whole, dite_eq_left pos, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have e := congrFun keep (F.eye i)
  rwa [Concerto.keep_apply, ite_eq_left (F.mem i)] at e

def ray (v y) (j : J) : F.Score v →ₗ[T.target.R] (F.roll v).Ray B T y :=
  LinearMap.pi fun k => LinearMap.proj j ∘ₗ LinearMap.proj k ∘ₗ LinearMap.proj y

theorem ray_clips {A z} (hz : (F.concerto v).Solution A (F.tests v) z) (y j) :
    (F.roll v).Clips B T y (F.ray v y j z) := fun _ _ le =>
  congrFun (((F.concerto v).mem_tune.mp ((F.concerto v).stage_eval hz.1 y)).2 le) j

theorem ray_blind (z : F.sol v) (i j) :
    (F.roll v).Blind B T (F.eye i) (F.ray v (F.eye i) j z.val) :=
  (F.dark_iff _).mp (F.dark_sol z) i j

theorem full_ray (pos : 0 < span v) (z i j) :
    F.ray v (F.eye i) j (F.full v z) = F.ray v (F.eye i) j z.val := by
  change (fun k => F.full v z (F.eye i) k j) = _
  rw [F.full_apply pos]
  rfl

theorem full_blind (pos : 0 < span v) (z i j) :
    (F.roll v).Blind B T (F.eye i) (F.ray v (F.eye i) j (F.full v z)) := by
  rw [F.full_ray pos]
  exact F.ray_blind z i j

/-! Plots read in all detector components. -/

abbrev Pack (_F : Forest d B T r S) (a) := J → B.Plot T a

abbrev stock (a) : ACloud T.target (F.Pack a) := ACloud.pi fun _ => B.cloud T a

abbrev rise (a b) : F.Pack a →ₗ[T.target.R] F.Pack b :=
  LinearMap.piMap fun _ => B.rise T a b

abbrev cut (a b w : ℕ →₀ Pole K) : F.Pack a →ₗ[T.target.R] F.Pack b :=
  LinearMap.piMap fun _ => B.cut T a b w

def cast {a b} (h : a = b) : F.Pack a →ₗ[T.target.R] F.Pack b := by
  subst b
  exact LinearMap.id

theorem cast_ball {a b} (h : a = b) (x s) :
    F.cast h x ∈ (F.stock b).ball s ↔ x ∈ (F.stock a).ball s := by
  subst b; rfl

theorem cast_rise {a a' b b'} (ha : a = a') (hb : b = b') (x) :
    F.rise a' b' (F.cast ha x) = F.cast hb (F.rise a b x) := by
  subst a' b'; rfl

theorem cast_cut {a a' b b' w w'} (ha : a = a') (hb : b = b') (hw : w = w') (x) :
    F.cut a' b' w' (F.cast ha x) = F.cast hb (F.cut a b w x) := by
  subst a' b' w'; rfl

def harvest (v y h) : F.Score v →ₗ[T.target.R] F.Pack ((F.roll v).sun y h) :=
  LinearMap.pi fun j => (F.roll v).crop B T y h ∘ₗ F.ray v y j

/-! The eye prefix. -/

def look (v i h) : F.sol v →ₗ[T.target.R] F.Pack (F.beam i h v) :=
  F.harvest v (F.eye i) h ∘ₗ (F.sol v).subtype

theorem full_look (pos : 0 < span v) (i h z) :
    F.harvest v (F.eye i) h (F.full v z) = F.look v i h z :=
  funext fun j => congrArg ((F.roll v).crop B T (F.eye i) h) (F.full_ray pos z i j)

theorem look_grow (pos : 0 < span u) (le : u ≤ v) (i) {h} (hh : 0 ≤ h) (z) :
    F.look v i h (F.grow u v z) = F.rise _ _ (F.look u i h z) := by
  change F.harvest v (F.eye i) h (F.grow u v z).val = _
  rw [F.grow_val pos le]
  funext j
  have pl := F.plays pos
  exact pl.toValid.crop_rise (F.infinite _) pl.b.symm F.endorse hh
    (F.shared le i) (F.ray u (F.eye i) j z.val)

theorem seen (pos : 0 < span v) (z) (h : ∀ i (k : ℕ), 0 < k → F.look v i k z = 0) :
    z = 0 := by
  apply F.row_ext pos
  intro i k
  rw [map_zero]
  funext j
  have pl := F.plays pos
  have zero := pl.toValid.crop_zero (F.infinite _) pl.b.symm F.endorse
    (F.ray_clips (F.plays_sol pos z) (F.eye i) j) (F.ray_blind z i j)
    (fun n hn => congrFun (h i n hn) j)
  exact congrFun zero k

theorem look_eq (pos : 0 < span v) (i) {h k} (hh : 0 ≤ h) (le : h ≤ days k) (z j) :
    F.look v i h z j =
      (F.roll v).cropAt B T (F.eye i) h k (z.val (F.eye i) k j) :=
  (F.plays pos).toValid.crop_at (F.infinite _) (F.plays pos).b.symm F.endorse
    (F.ray_clips (F.plays_sol pos z) _ j) hh le

/-! The spare prefix. -/

def raw (v h) : F.sol v →ₗ[T.target.R] F.Pack ((F.roll v).sun F.x h) :=
  F.harvest v F.x h ∘ₗ F.full v

def spareLook (v h) : F.sol v →ₗ[T.target.R] F.Pack (F.trunk (F.purse.pay v h)) :=
  F.cast (F.sun_trunk v h) ∘ₗ F.raw v h

theorem raw_cut (pos : 0 < span v) {h h'} (hh : 0 ≤ h) (le : h ≤ h') (z) :
    F.cut _ _ ((F.roll v).sun F.x h' - Finsupp.single F.x (glow K h)) (F.raw v h' z)
      = F.raw v h z := by
  have pl := F.plays pos
  exact funext fun j =>
    pl.toValid.crop_cut (F.infinite _) pl.b.symm F.endorse
      (F.ray_clips (F.full_plays pos z) F.x j) hh le

abbrev X := spin B T J F.x F.trunk

abbrev Y (i h) := spin B T J F.x (F.beam i h)

theorem spare_cut (pos : 0 < span v) {h h'} (hh : 0 ≤ h) (le : h ≤ h') (z) :
    F.X.cut (F.purse.pay v h') (F.purse.pay v h) (h • Pin.H) (F.spareLook v h' z)
      = F.spareLook v h z := by
  exact (F.cast_cut (F.sun_trunk v h') (F.sun_trunk v h)
    (congrArg (· - Finsupp.single F.x (glow K h)) (F.sun_trunk v h')) _).trans
      (congrArg _ (F.raw_cut pos hh le z))

def flight : Flight T.target where
  q := F.purse
  S := F.solution
  X := F.X
  Y i n := F.Y i n
  y i n v := F.look v i n
  x v n := F.spareLook v n

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest
