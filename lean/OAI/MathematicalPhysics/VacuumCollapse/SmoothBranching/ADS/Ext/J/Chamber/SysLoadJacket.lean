module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadOrchid

/-!
# Frame conversion with widths; encoding and decoding

One argument for all of the following cases.

* Metric.
* Contravariant matrix density.
* Current (vector density).

This is for the load rules in the junction construction (ADS
jbelt, dstations). We pass between Cartesian and Penrose frames,
also extending to the sky-rotation parameter in either description.
Importantly, in Penrose coordinates we don't have to account
for even an axial tensor action: the frames already do it.

* `recv`: receive a Cartesian field in Penrose frame;
  `Decked` widths give a `Frond`.
* `launch`: go the other way (including a tail cutoff);
  `Frond` widths suffice. For global uniformity we can
  use `Orchid` widths.

This file includes checking the framing estimates in the room
geometry. The key point of the argument is that sky action on
the Cartesian side can be realized from shifts in the Penrose
variables and that the framing converting the two width tests
is just a matrix depending on the Penrose point—not on the sky.
Frame coefficients are holomorphic on chart boxes.

As applications we give:

* The low encoding (`encoder`).
* The high encoding (`wrapped`).
* The aperture statement (`yard`), with the sash tape.
* Decoding for low and high (see second part of the file).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped XPay KArith

open ZoomCalc D Rotate
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

attribute [local instance 1001] AddCommGroup.toAddCommMonoid
attribute [local instance 1001] moduleAction

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
variable [Module KC E] [TowerKC E] [Grille E] [PriceSMul KC E]
variable [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

section

/-- Coordinatewise conjugacy. -/
def Twin (x y : E) := ∀ i, conj (tap i x) = tap i y

namespace Twin
variable {x y x' y' : E}

theorem zero : Twin (0 : E) 0 := by intro i; simp

theorem add (h : Twin x y) (h' : Twin x' y') : Twin (x+x') (y+y') := by
  intro i; rw [map_add, map_add, h i, h' i, map_add]

theorem sub (h : Twin x y) (h' : Twin x' y') : Twin (x-x') (y-y') := by
  intro i; rw [map_sub, map_sub, h i, h' i, map_sub]

theorem scale (h : Twin x y) (c : K) : Twin (c • x) (c • y) := by
  intro i
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    Algebra.smul_def, map_mul, h, Algebra.smul_def]
  exact congrArg (· * _) (KC.conj_ofK c)

theorem mat {x y : KM} : Twin x y ↔ x.map conj = y :=
  ⟨fun h => Matrix.ext fun i j => h (i, j), by rintro rfl i; rfl⟩

theorem mul {x y x' y' : KM} (h : Twin x y) (h' : Twin x' y') :
    Twin (x * x') (y * y') := by rw [mat, Matrix.map_mul, mat.mp h, mat.mp h']

theorem mulVec {x y : KM} {v w : KV} (h : Twin x y) (h' : Twin v w) :
    Twin (x *ᵥ v) (y *ᵥ w) := by
  intro i
  change conj (∑ j, x i j * v j) = ∑ j, y i j * w j
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  exact congrArg₂ _ (h (i, j)) (h' j)

theorem transpose {x y : KM} (h : Twin x y) : Twin xᵀ yᵀ := fun i => h (i.2, i.1)

end Twin

/-! ## Tensor actions -/

/-- A tensor recipe between Cartesian and Penrose frames. -/
structure Jacket (c : Chamber) (s : Stage)
    (E : Type) [AddCommGroup E] [Module KC E] where
  /-- Pull by a rotation (tensor part only). -/
  turn : Sky → E →ₗ[KC] E
  /-- Cartesian to Penrose. -/
  up : K4 → E →ₗ[KC] E
  /-- Penrose to Cartesian. -/
  down : K4 → E →ₗ[KC] E

namespace Jacket

variable {c : Chamber} {s : Stage}

/-- Rules for a rotation action on the tensor. -/
structure Spool (ρ : Sky → E →ₗ[KC] E) : Prop where
  zero (x) : ρ 0 x = x
  add (a b x) : ρ (a+b) x = ρ a (ρ b x)
  price {p x} : Price p x → ∀ a, Price p (ρ a x)
  lifts : Lifts (fun z : Sky × E => ρ z.1 z.2)
  twin {x y} : Twin x y → ∀ a, Twin (ρ a x) (ρ a y)

/-- Rules for a framing operation. We don't need a fixed
holomorphic width in Penrose coordinates. -/
structure Weft (c : Chamber) (s : Stage) (L : K4 → E →ₗ[KC] E) : Prop where
  price {u p x} : u ∈ s.U → Price p x → Price (p - s.fy 5) (L u x)
  lifts : LiftsOn (fun z : K4 × E => L z.1 z.2) (s.U ×ˢ Set.univ)
  hol {q Z h} : c.Patch s Z h q →
    Hol (fun z : K4 × E => L (c.upChart s z.1) z.2) (rindBox s h q ×ˢ Set.univ)
  twin {x y} : Twin x y → ∀ u, Twin (L u x) (L u y)

/-- Working framing pair intertwining the two actions. The
sky shift covariance is phrased using the `up` framing. -/
structure Good (J : c.Jacket s E) : Prop where
  spool : Spool J.turn
  upper : Weft c s J.up
  lower : Weft c s J.down
  cancel {u} : u ∈ s.U → ∀ x, J.up u (J.down u x) = x
  back {u} : u ∈ s.U → ∀ x, J.down u (J.up u x) = x
  shift {u P a} : u ∈ s.U → Drives s P a →
    ∀ x, J.up (u+P) x = J.up u (J.turn a x)
  desc : s.Desc J.down

variable (J : c.Jacket s E)

/-- Sky extension. -/
def view (g : K4 → E) (z : Mic) := J.turn z.1 (g (z.1.turn.pos z.2))

/-- Cartesian field to Penrose. -/
def recv (g : K4 → E) (z : Mic) :=
  J.up z.2 (J.view g (z.1, c.pen s z.2))

/-- Penrose to Cartesian. -/
def launch (f : K4 → E) (X : K4) :=
  s.χtail (c.ann.level X) • c.mount s (fun u => J.down u (f u)) X

/-- Working framing for matrices. -/
structure Matric (J : c.Jacket s KM) : Prop extends J.Good where
  turn : J.turn = unframe
  up_sym {x : KM} : x.IsSymm → ∀ u, (J.up u x).IsSymm
  down_sym {x : KM} : x.IsSymm → ∀ u, (J.down u x).IsSymm

theorem Matric.view {J : c.Jacket s KM} (h : J.Matric) (g : MF) :
    J.view g = skyM g := by funext z; rw [Jacket.view, h.turn]; rfl

end Jacket

/-! ## Recipes -/

def coatG (c : Chamber) (s : Stage) : c.Jacket s KM :=
  ⟨unframe, c.toPenG s, c.fromPenG s⟩

def coatD (c : Chamber) (s : Stage) : c.Jacket s KM :=
  ⟨unframe, c.toPenD s, c.fromPenD s⟩

def unframeVec (a : Sky) : KV →ₗ[KC] KV where
  toFun x := a.turn.mcᵀ *ᵥ x
  map_add' _ _ := Matrix.mulVec_add ..
  map_smul' _ _ := Matrix.mulVec_smul ..

def coatB (c : Chamber) (s : Stage) : c.Jacket s KV :=
  ⟨unframeVec, c.toPenB s, c.fromPenB s⟩

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}

/-! ### Rotation -/

theorem turn_matrix (a : Sky) : a.turn.m = AxK.rotM (a 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem turn_twin (a : Sky) : Twin a.turn.mc a.turn.mc := fun _ => KC.conj_ofK _

section
variable {I T : Type} [Reps I T] {V : Set I} {a : I → Sky}

theorem turn_matrix_lifts (ha : LiftsOn a V) : LiftsOn (fun x => (a x).turn.m) V := by
  refine .matrix fun i j => ?_
  change LiftsOn (fun x => Iso.azMat (a x 1) i j) _
  dsimp only [Iso.azMat, Matrix.of_apply]
  split
  · exact .const _
  · exact .const _
  · exact (ha.apply _).cos
  · exact (ha.apply _).cos
  · exact (ha.apply _).sin
  · exact (ha.apply _).sin.neg
  · exact .const _

theorem turn_mc_lifts (ha : LiftsOn a V) : LiftsOn (fun x => (a x).turn.mc) V :=
  .matrix fun _ _ => ((turn_matrix_lifts ha).entry _ _).ofK

theorem turn_pos_lifts (ha : LiftsOn a V) {p : I → K4} (hp : LiftsOn p V) :
    LiftsOn (fun x => (a x).turn.pos (p x)) V := by
  refine ((turn_matrix_lifts ha).mulVec hp).add (.pi fun i => ?_)
  fin_cases i
  · exact ha.apply _
  all_goals exact .const _

private theorem lifts_transpose {f : I → KM} (hf : LiftsOn f V) :
    LiftsOn (fun x => (f x)ᵀ) V := .matrix fun _ _ => hf.entry _ _

end

private theorem spoolKM : Jacket.Spool unframe where
  zero x := by change (0 : Sky).turn.unmat x = x; simp
  add a b x := by change (a+b).turn.unmat x = _; rw [Sky.turn_add, Iso.unmat_trans]; rfl
  price h _ := unmat_price _ h
  lifts := ((lifts_transpose (turn_mc_lifts (.fst .id))).mul (.snd .id)).mul
    (turn_mc_lifts (.fst .id))
  twin h a := ((turn_twin a).transpose.mul h).mul (turn_twin a)

private theorem spoolKV : Jacket.Spool unframeVec where
  zero x := by change (0 : Sky).turn.mcᵀ *ᵥ x = x; simp
  add a b x := by
    change (a+b).turn.mcᵀ *ᵥ x = _
    rw [Sky.turn_add, Iso.mc_trans, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    rfl
  price h a := by
    simpa only [zero_add] using! (iso_mc_price a.turn.symm).mulVec h
  lifts := (lifts_transpose (turn_mc_lifts (.fst .id))).mulVec (.snd .id)
  twin h a := (turn_twin a).transpose.mulVec h

/-! ### Frame block estimates -/

section
variable {I T : Type} [Prices I] [Arcs I] [Reps I T]

/-- A coefficient of the frame. -/
structure Yarn (c : Chamber) (s : Stage) (p : ℝ) (f : K4 → I) : Prop where
  lifts : LiftsOn f s.U
  hol {q Z h} : c.Patch s Z h q → Hol (fun z => f (c.upChart s z)) (rindBox s h q)
  price {u} : u ∈ s.U → Price p (f u)

namespace Yarn

variable {p p' : ℝ}

section
variable {f : K4 → I}

theorem const {x : I} (h : Price p x) : c.Yarn s p (fun _ => x) :=
  ⟨.const _, fun _ => .const _, fun _ => h⟩

theorem mul {f g : K4 → K} (h : c.Yarn s p f) (h' : c.Yarn s p' g) :
    c.Yarn s (p+p') (fun u => f u * g u) :=
  ⟨h.lifts.mul h'.lifts, fun hq => (h.hol hq).mul (h'.hol hq),
   fun hu => (h.price hu).mul (h'.price hu)⟩

theorem transpose {A : K4 → RM} (h : c.Yarn s p A) :
    c.Yarn s p (fun u => (A u)ᵀ) :=
  ⟨.matrix fun _ _ => h.lifts.entry _ _,
   fun hq => (h.hol hq).linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap,
   fun hu i j => h.price hu j i⟩

theorem complex {A : K4 → RM} (h : c.Yarn s p A) :
    c.Yarn s p (fun u => (A u).map (algebraMap K KC)) :=
  ⟨.matrix fun _ _ => (h.lifts.entry _ _).ofK,
   fun hq => (h.hol hq).linear ((Algebra.linearMap K KC).mapMatrix),
   fun hu i j => (h.price hu i j).ofK⟩

theorem top_lifts (h : c.Yarn s p f) :
    LiftsOn (fun z : K4 × E => f z.1) (s.U ×ˢ Set.univ) :=
  h.lifts.comp (.fst .id) fun _ m => m.1

theorem top_hol (h : c.Yarn s p f) {q Z t} (hp : c.Patch s Z t q) :
    Hol (fun z : K4 × E => f (c.upChart s z.1)) (rindBox s t q ×ˢ Set.univ) :=
  (h.hol hp).comp (.fst .id) fun _ m => m.1

end

variable {A : K4 → RM} {f : K4 → K}

private theorem fixed (X : RM) : Twin (X.map (algebraMap K KC)) (X.map (algebraMap K KC)) :=
  fun _ => KC.conj_ofK _

theorem matrix (h : c.Yarn s p f) (hp : -s.fy 3 ≤ p)
    (a : c.Yarn s (-s.fy 1) A) :
    Jacket.Weft c s (fun u => Room.sandwich (f u)
      ((A u).map (algebraMap K KC)) ((A u).map (algebraMap K KC))ᵀ) where
  price hu hx := by
    refine ((h.price hu).smul
      (((a.complex.price hu).mul hx).mul (a.transpose.complex.price hu))).mono ?_
    unfold Params.fy at hp ⊢
    linarith only [hp, s.weight_pos]
  lifts := h.top_lifts.smul
    ((a.complex.top_lifts.mul (.snd .id)).mul a.transpose.complex.top_lifts)
  hol k := (h.top_hol k).smul
    (((a.complex.top_hol k).mul (.snd .id)).mul (a.transpose.complex.top_hol k))
  twin e _ := (((fixed _).mul e).mul (fixed _).transpose).scale _

private theorem hol_mulVec {X : Type} [Arcs X] {U : Set X} {f : X → KM} {g : X → KV}
    (hf : Hol f U) (hg : Hol g U) : Hol (fun z => f z *ᵥ g z) U := by
  rw [hol_pi_iff]
  intro i
  change Hol (fun z => ∑ j, f z i j * g z j) U
  exact .sum fun j _ => (tap_hol.mp hf (i, j)).mul (hg.apply j)

theorem vec (h : c.Yarn s p f) (hp : -s.fy 3 ≤ p)
    (a : c.Yarn s (-s.fy 1) A) :
    Jacket.Weft c s (fun u => Room.scaledAction (f u) ((A u).map (algebraMap K KC))) where
  price hu hx := by
    refine ((h.price hu).smul ((a.complex.price hu).mulVec hx)).mono ?_
    unfold Params.fy at hp ⊢
    linarith only [hp, s.weight_pos]
  lifts := h.top_lifts.smul (a.complex.top_lifts.mulVec (.snd .id))
  hol k := (h.top_hol k).smul (hol_mulVec (a.complex.top_hol k) (.snd .id))
  twin e _ := ((fixed _).mulVec e).scale _

end Yarn
end

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [FourierTheory] [GenericTheory]

namespace Quay
open T.Glide
variable (B : c.Quay s d G)
include B

theorem gear : c.Kit s G := B.proper.kit

private theorem yarn {I T : Type} [Prices I] [Arcs I] [Reps I T]
    {p : ℝ} {f : K4 → I}
    (hf : Adapted s.fee s.U f)
    (he : Adapted s.fee s.Y (fun y => f (dil s.α⁻¹ y)))
    (hp : ∀ u ∈ s.U, Price p (f u)) : c.Yarn s p f where
  lifts := hf.lifts
  hol k := (he.hol _ (B.proper.fold_maps k.mem)).comp (k.fold B)
    (fun _ mz => B.gear.fold_cheap.lip k.mem (by xpay s.weight_pos [])
      (disc_anti (by xpay s.weight_pos []) (k.coarse mz)))
  price := hp _

private theorem yarn_boost : c.Yarn s (-s.fy 1) (c.boost s) :=
  B.yarn B.gear.boost_adapted B.gear.boost_unscaled fun _ h =>
    (B.gear.boost_price h).mono (by xpay s.weight_pos [])

private theorem yarn_lower : c.Yarn s (-s.fy 1) (c.lower s) :=
  B.yarn B.gear.lower_adapted B.gear.lower_unscaled fun _ h =>
    (B.gear.lower_price h).mono (by xpay s.weight_pos [])

private theorem yarn_tick : c.Yarn s (-s.fy 2) (c.tick s) :=
  B.yarn B.gear.tick_adapted B.gear.tick_unscaled fun _ h =>
    (B.gear.tick_price h).mono (by xpay s.weight_pos [])

private theorem yarn_untick : c.Yarn s (-s.fy 2) (fun u => (c.tick s u)⁻¹) :=
  B.yarn B.gear.tick_inv_adapted B.gear.tick_inv_unscaled fun _ h =>
    (B.gear.tick_inv_price h).mono (by xpay s.weight_pos [])

private theorem yarn_norm : c.Yarn s (-s.fy 1) (fun _ => c.norm s) :=
  .const (B.gear.norm_price.mono (by xpay s.weight_pos []))

private theorem yarn_unnorm : c.Yarn s (-s.fy 1) (fun _ => (c.norm s)⁻¹) :=
  .const (B.gear.norm_inv_price.mono (by xpay s.weight_pos []))

/-! ### Recipe verification -/

variable {u P : K4} {a : Sky}

private theorem boost_drives (hu : u ∈ s.U) (e : Drives s P a) :
    (c.boost s (u+P)).map (algebraMap K KC) = a.turn.mc * (c.boost s u).map (algebraMap K KC) := by
  rw [B.gear.boost_shift hu e.two e.three, ← e.2.2, ← turn_matrix, Matrix.map_mul]
  rfl

private theorem lower_drives (hu : u ∈ s.U) (e : Drives s P a) :
    (c.lower s (u+P)).map (algebraMap K KC) = (c.lower s u).map (algebraMap K KC) * a.turn.mcᵀ := by
  rw [B.gear.lower_shift hu e.two e.three, ← e.2.2, ← turn_matrix, Matrix.map_mul]
  rfl

theorem frameG : (c.coatG s).Matric where
  spool := spoolKM
  upper := B.yarn_norm.matrix (by xpay s.weight_pos []) B.yarn_boost.transpose
  lower := B.yarn_unnorm.matrix (by xpay s.weight_pos []) B.yarn_lower.transpose
  cancel hu := B.gear.to_from_G hu
  back hu := B.gear.from_to_G hu
  shift {u P a} hu e x := by
    change c.toPenG s _ _ = c.toPenG s u (a.turn.unmat x)
    rw [Room.toPenG_apply, B.boost_drives hu e, Room.toPenG_apply, Iso.unmat,
      Matrix.transpose_mul]
    simp only [mul_assoc]
  desc u hu w e := by
    change c.fromPenG s _ = c.fromPenG s _
    unfold Room.fromPenG
    rw [B.gear.lower_desc u hu w e]
  turn := rfl
  up_sym hx _ := c.toPenG_symm s _ hx
  down_sym hx _ := c.fromPenG_symm s _ hx

theorem frameD : (c.coatD s).Matric where
  spool := spoolKM
  upper := B.yarn_tick.matrix (by xpay s.weight_pos []) B.yarn_lower
  lower := B.yarn_untick.matrix (by xpay s.weight_pos []) B.yarn_boost
  cancel hu := B.gear.to_from_D hu
  back hu := B.gear.from_to_D hu
  shift {u P a} hu e x := by
    change c.toPenD s _ _ = c.toPenD s u (a.turn.unmat x)
    rw [Room.toPenD_apply, B.lower_drives hu e, Room.toPenD_apply, Iso.unmat,
      B.gear.tick_shift hu e.two e.three, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [mul_assoc]
  desc u hu w e := by
    change c.fromPenD s _ = c.fromPenD s _
    unfold Room.fromPenD
    rw [B.gear.tick_desc u hu w e, B.gear.boost_desc u hu w e]
  turn := rfl
  up_sym hx _ := c.toPenD_symm s _ hx
  down_sym hx _ := c.fromPenD_symm s _ hx

theorem frameB : (c.coatB s).Good where
  spool := spoolKV
  upper := (B.yarn_norm.mul B.yarn_tick).vec (by xpay s.weight_pos []) B.yarn_lower
  lower := by
    dsimp only [coatB]
    unfold Room.fromPenB
    simp only [mul_inv_rev]
    exact (B.yarn_untick.mul B.yarn_unnorm).vec (by xpay s.weight_pos []) B.yarn_boost
  cancel hu := B.gear.to_from_B hu
  back hu := B.gear.from_to_B hu
  shift {u P a} hu e x := by
    change c.toPenB s _ _ = c.toPenB s u (a.turn.mcᵀ *ᵥ x)
    rw [Room.toPenB_apply, B.lower_drives hu e, Room.toPenB_apply,
      B.gear.tick_shift hu e.two e.three, Matrix.mulVec_mulVec]
  desc u hu w e := by
    change c.fromPenB s _ = c.fromPenB s _
    unfold Room.fromPenB
    rw [B.gear.tick_desc u hu w e, B.gear.boost_desc u hu w e]

end Quay

/-! ## General rules -/

variable {b : Book} {v : Speed b} {l : ℝ} {m : Ink b.Wave}
variable {p r : ℝ} {u : K4} {a : Sky}

section
variable {J : c.Jacket s E}

section
variable (T : J.Good)
variable (B : c.Quay s d G)
variable {f g : K4 → E}

namespace Jacket

theorem view_ne {X} (h : J.view g (a, X) ≠ 0) : g (a.turn.pos X) ≠ 0 :=
  fun h' => h (by rw [view, h', map_zero])

theorem view_sub (J : c.Jacket s E) (f g : K4 → E) (z : Mic) :
    J.view (f-g) z = J.view f z - J.view g z := map_sub ..

theorem recv_sub (J : c.Jacket s E) (f g : K4 → E) (z : Mic) :
    J.recv (f-g) z = J.recv f z - J.recv g z := by
  rw [recv, view_sub, map_sub]
  rfl

theorem recv_ne (h : J.recv g (a, u) ≠ 0) : J.view g (a, c.pen s u) ≠ 0 :=
  fun h' => h (by rw [recv, h', map_zero])

namespace Good
include T

theorem view_zero (g : K4 → E) (X) : J.view g (0, X) = g X := by
  simp [view, T.spool.zero]

theorem recv_zero (g : K4 → E) (u) : J.recv g (0, u) = J.up u (g (c.pen s u)) := by
  rw [recv, T.view_zero]

theorem view_twin (h : ∀ X, Twin (f X) (g X)) (z) : Twin (J.view f z) (J.view g z) :=
  T.spool.twin (h _) _

theorem recv_twin (h : ∀ X, Twin (f X) (g X)) (z) : Twin (J.recv f z) (J.recv g z) :=
  T.upper.twin (T.view_twin h _) _

theorem view_price (h : Price p g) : Price p (J.view g) :=
  fun _ => T.spool.price (h _) _

theorem recv_price (h : Price p g) (hu : u ∈ s.U) (a : Sky) :
    Price (p - s.fy 5) (J.recv g (a, u)) :=
  T.upper.price hu (T.view_price h _)

section
variable {I S : Type} [Reps I S]

theorem view_lifts {g : I → K4 → E} (hg : Lifts (Function.uncurry g)) :
    Lifts (fun z : I × Mic => J.view (g z.1) z.2) :=
  ((LiftsOn.fst (.snd .id)).pair (((LiftsOn.fst .id).pair
    (turn_pos_lifts (.fst (.snd .id)) (.snd (.snd .id)))).post hg)).post T.spool.lifts

include B

theorem recv_lifts {g : I → K4 → E}
    (hg : Lifts (fun z : I × Mic => J.view (g z.1) z.2)) :
    LiftsOn (fun z : I × Mic => J.recv (g z.1) z.2)
      (Set.univ ×ˢ Set.univ ×ˢ s.U) :=
  T.upper.lifts.comp
    ((LiftsOn.snd (.snd .id)).pair
      (((LiftsOn.fst .id).pair ((LiftsOn.fst (.snd .id)).pair
        (B.gear.pen_rate.lifts.comp (.snd (.snd .id)) (fun _ h => h.2.2)))).post hg))
    (fun _ h => ⟨h.2.2, trivial⟩)

end

theorem view_lifts₁ (hg : Lifts g) : Lifts (J.view g) :=
  ((LiftsOn.fst .id).pair ((turn_pos_lifts (.fst .id) (.snd .id)).post hg)).post T.spool.lifts

include B

theorem recv_lifts₁ (hg : Lifts (J.view g)) :
    LiftsOn (J.recv g) (Set.univ ×ˢ s.U) :=
  T.upper.lifts.comp
    ((LiftsOn.snd .id).pair (((LiftsOn.fst .id).pair
      (B.gear.pen_rate.lifts.comp (.snd .id) (fun _ h => h.2))).post hg))
    (fun _ h => ⟨h.2, trivial⟩)

theorem taut (g : K4 → E) : TautHere s (J.recv g) := by
  intro P a e u hu b
  dsimp only [recv, view]
  rw [B.rotate hu e, T.shift hu e, add_comm b, T.spool.add, Sky.turn_add, Iso.pos_trans]

theorem float (h : ∀ a, Period s a → ∀ X, J.view g (a, X) = g X) :
    Float s (J.recv g) :=
  ⟨T.taut B g, fun _ ha _ _ => by rw [T.recv_zero, recv, h _ ha]⟩

end Good

theorem Matric.recv_sym {J : c.Jacket s KM} (T : J.Matric) {g : MF} (hg : SymF g)
    (z) : (J.recv g z).IsSymm := by
  rw [recv, T.view]
  exact T.up_sym (unmat_sym _ (hg _)) _

end Jacket

/-! ## Receiving widths -/

section
variable (A : c.Stock s d G v l)

include T A in
theorem Jacket.Good.frond (hg : Lifts (J.view g))
    (hd : c.Decked s v l m (J.view g)) :
    c.Frond s v l m (J.recv g) where
  lifts := T.recv_lifts₁ A.toQuay hg
  taut := T.taut A.toQuay _
  edge k := by
    have p := k.patch A.toQuay
    refine (A.seal_map (fun z => J.up (c.upChart s z))
      (fun _ => (T.upper.hol p).comp (Hol.id.pair (.const _))
        (fun _ hz => ⟨hz, trivial⟩))
      (hd.edge k)).congr ?_
    intro a z mz
    dsimp only [Jacket.recv]
    rw [A.up_pos (p.move A.stage mz).mem]

end

/-! ## Launch -/

namespace Jacket

/-- Turn the launch formula into a point test. -/
theorem launch_in {X} (hx : X ∈ c.X s) :
    J.launch f X = s.χtail (c.ann.level X) • J.down (c.back s X) (f (c.back s X)) := by
  rw [launch, Room.mount, ite_eq_left hx]

theorem launch_out {X} (hx : X ∉ c.X s) : J.launch f X = 0 := by
  rw [launch, c.mount_zero _ hx, smul_zero]

theorem launch_tail {X} (hx : c.ann.level X ≤ -2*s.front) : J.launch f X = 0 := by
  rw [launch, tail_zero hx, zero_smul]

theorem launch_sub (J : c.Jacket s E) (f g : K4 → E) :
    J.launch (f-g) = J.launch f - J.launch g := by
  funext X
  rw [Pi.sub_apply]
  by_cases hx : X ∈ c.X s
  · simp only [launch_in hx, Pi.sub_apply, map_sub, smul_sub]
  · simp only [launch_out hx, sub_zero]

theorem launch_sum {I : Type} (J : c.Jacket s E) (μ : MeasureZ I) (f : I → K4 → E) (X) :
    J.launch (fun u => ∫ᶻ i, f i u ∂μ) X = ∫ᶻ i, J.launch (f i) X ∂μ := by
  by_cases hx : X ∈ c.X s
  · simp only [launch_in hx, integralZ_smul]
    exact congrArg (_ • ·) (map_integralZ μ _ ((J.down (c.back s X)).restrictScalars K))
  · simp only [launch_out hx, integralZ_zero]

theorem Matric.launch_sym {J : c.Jacket s KM} (T : J.Matric) {f : MF} (hf : SymF f) :
    SymF (J.launch f) := by
  intro X
  by_cases hx : X ∈ c.X s
  · rw [launch_in hx]; exact (T.down_sym (hf _) _).smul _
  · rw [launch_out hx]; rfl

include T in
theorem Good.launch_twin (h : ∀ u, Twin (f u) (g u)) (X) :
    Twin (J.launch f X) (J.launch g X) := by
  by_cases hx : X ∈ c.X s
  · rw [launch_in hx, launch_in hx]; exact (T.lower.twin (h _) _).scale _
  · rw [launch_out hx, launch_out hx]; exact .zero

namespace Good
include T B

theorem launch_bound
    (hf : ∀ u ∈ s.U, s.χtail (c.depth s u) ≠ 0 → Price p (f u)) :
    Price (p - s.fy 5) (J.launch f) := by
  intro X
  by_cases hx : X ∈ c.X s
  · rw [launch_in hx]
    by_cases hn : s.χtail (c.ann.level X) = 0
    · rw [hn, zero_smul]; exact .zero
    have h := B.gear.back_spec hx
    simpa only [zero_add] using ((Batten.tail s).price (c.ann.level X)).smul
      (T.lower.price h.1 (hf _ h.1 (by rw [depth, h.2]; exact hn)))
  · rw [launch_out hx]
    exact .zero

theorem launch_price (hf : Price p f) : Price (p - s.fy 5) (J.launch f) :=
  T.launch_bound B fun _ _ _ => hf _

end Good

/-! ### On sky fields

Here launch a floating sky Penrose field into Cartesian
coordinates. More precisely launch its reading with no rotation
(`J.send f`). Then when viewed with sky rotations it matches its
Penrose description, up to the change of frame and tail cutoff.
See `at_pen`. This handles descent too.

* Lifting uses enough support control after tail cutoff,
  here `Fits`. We also get the Cartesian support control.
* Thus chart widths for the sent field can be read off
  those of the Penrose field (`seal_sent`, `deck`).
-/

def send (J : c.Jacket s E) (f : Mic → E) := J.launch fun u => f (0, u)

include B in
theorem view_out {X} (hx : X ∉ c.X s) (a : Sky) {f : Mic → E} :
    J.view (J.send f) (a, X) = 0 := by
  -- uses chamber geometry
  dsimp only [view, send]
  rw [launch_out, map_zero]
  simpa only [Room.X, Set.mem_ofPred_eq, B.pitch_turn] using hx

end Jacket
end

/-- Post-tail support in a certain sleeve in depth. -/
def Fits (c : Chamber) (s : Stage) {E : Type} [Zero E] (p : ℝ) (f : Mic → E) :=
  ∀ u ∈ s.U, -2*s.front ≤ c.depth s u → ∀ a, f (a, u) ≠ 0 → c.Haze p (c.depth s u)

/-- Hypotheses for sending a field. -/
structure Port (d : Slip) (G : Rest) (J : c.Jacket s E) : Prop
    extends c.Quay s d G, J.Good where
  axial : IntK s.axial

theorem Batch.port {r} (A : c.Batch s d G v r l) (T : J.Good) : Port d G J :=
  ⟨A.toQuay, T, A.axial⟩

namespace Port
variable (P : Port d G J)
variable {f : Mic → E}
include P

theorem send (hf : Float s f) (hu : u ∈ s.U) :
    J.send f (c.pen s u) = s.χtail (c.depth s u) • J.down u (f (0, u)) := by
  rw [Jacket.send, Jacket.launch, P.gear.mount_pen _ hu]
  · rfl
  intro u hu p hp
  obtain ⟨a, ha, ha'⟩ := P.deck_drive P.axial hp
  dsimp only
  rw [P.desc u hu _ hp, hf.1 ha hu, zero_add, hf.2 ha' hu]

theorem pull (hf : Float s f) (hu : u ∈ s.U) :
    J.up u (J.send f (c.pen s u)) = s.χtail (c.depth s u) • f (0, u) := by
  rw [P.send hf hu, LinearMap.map_smul_of_tower, P.cancel hu]

/-- Sky formula. -/
theorem at_pen (hf : Float s f) (hu : u ∈ s.U) (a : Sky) :
    J.view (J.send f) (a, c.pen s u) = s.χtail (c.depth s u) • J.down u (f (a, u)) := by
  obtain ⟨p, hp⟩ := P.drives a
  rw [← P.back hu (J.view ..)]
  rw [← LinearMap.map_smul_of_tower]
  congr 1
  change J.recv (J.send f) (a, u) = _
  have t := P.taut P.toQuay (J.send f) hp hu 0
  rw [zero_add, P.recv_zero, P.pull hf (hp.here.mpr hu), P.depth_shift hu hp,
    hf.1 hp hu, zero_add] at t
  exact t.symm

theorem periodic (hf : Float s f) (ha : Period s a) (X) :
    J.view (J.send f) (a, X) = J.send f X := by
  by_cases hx : X ∈ c.X s
  · obtain ⟨u, hu, rfl⟩ := P.gear.pen_onto hx
    rw [P.at_pen hf hu, P.send hf hu, hf.2 ha hu]
  · rw [Jacket.view_out P.toQuay hx, Jacket.send, Jacket.launch_out hx]

theorem sends (hf : Float s f) {X}
    (h : J.view (J.send f) (a, X) ≠ 0) :
    ∃ u ∈ s.U, c.pen s u = X ∧ -2*s.front ≤ c.depth s u ∧ f (a, u) ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := P.gear.pen_onto (of_not_not fun hx => h (Jacket.view_out P.toQuay hx a))
  rw [P.at_pen hf hu] at h
  exact ⟨u, hu, rfl, tail_bound (fun he => h (by rw [he, zero_smul])),
    fun he => h (by rw [he, map_zero, smul_zero])⟩

theorem fits (hf : Float s f) (hs : c.Fits s p f) {X}
    (h : J.view (J.send f) (a, X) ≠ 0) :
    c.Haze p (c.ann.level X) := by
  obtain ⟨u, hu, rfl, hx, hn⟩ := P.sends hf h
  exact hs _ hu hx _ hn

theorem send_family {I S : Type} [Reps I S] {f : I → Mic → E}
    (hf : ∀ i, Float s (f i)) (hs : ∀ i, c.Fits s (garthFee s) (f i))
    (hl : LiftsOn (Function.uncurry f) (Set.univ ×ˢ Set.univ ×ˢ s.U)) :
    Lifts (fun z : I × K4 => J.send (f z.1) z.2) := by
  rw [Lifts, ← Set.univ_prod_univ]
  refine P.gear.glue_cart (P.gear.liftsOn_of_pen ?_)
    (show s.shirt < garthFee s by xpay s.weight_pos []) ?_
  · refine ((P.brooch_tail.lifts.comp (.snd .id) (fun _ m => m.2)).smul
      (P.lower.lifts.comp
        ((LiftsOn.snd .id).pair (hl.comp
          ((LiftsOn.fst .id).pair ((LiftsOn.const (0 : Sky)).pair (.snd .id)))
          (fun _ m => ⟨trivial, trivial, m.2⟩)))
        (fun _ m => ⟨m.2, trivial⟩))).congr ?_
    exact fun _ m => (P.send (hf _) m.2).symm
  · intro i _ X hn
    have h : c.Haze (garthFee s) (c.ann.level X) :=
      P.fits (a := 0) (hf i) (hs i) (by rw [P.view_zero]; exact hn)
    rw [← neg_sub]
    exact ((P.haze_pitch (by xpay s.weight_pos [])).mp h).neg

theorem view_lifts_send (hf : Float s f) (hs : c.Fits s (garthFee s) f)
    (hl : LiftsOn f (Set.univ ×ˢ s.U)) :
    Lifts (J.view (J.send f)) :=
  P.view_lifts₁ ((LiftsOn.id.pair .id).post
    (P.send_family (fun _ => hf) (fun _ => hs) (hl.comp (.snd .id) (fun _ m => m.2))))

theorem at_chart (hf : Float s f) {q : K4} (hq : q ∈ c.Q s) (a : Sky) :
    J.view (J.send f) (a, c.ann.chart q) =
      s.χtail (c.depth s (c.upChart s q)) •
        J.down (c.upChart s q) (f (a, c.upChart s q)) := by
  rw [← P.up_pos hq, P.at_pen hf (P.up_mem hq)]

/-! ### Launch widths -/

variable (A : c.Stock s d G v l)
include A

theorem seal_sent (hf : Float s f) {q : K4} {h : ℝ} (k : c.Loom s b h q)
    (hw : c.Seal s v l m h q (fun z => f (z.1, c.upChart s z.2))) :
    c.Seal s v l m h q (fun z => J.view (J.send f) (z.1, c.ann.chart z.2)) :=
  (A.seal_scale (P.brooch_tail.hol k) (A.seal_map
    (fun z => J.down (c.upChart s z))
    (fun _ => (P.lower.hol k).comp (Hol.id.pair (.const _)) (fun _ h => ⟨h, trivial⟩))
    hw)).congr fun _ _ mz => (P.at_chart hf (k.move A.stage mz).mem _).symm

theorem deck (hf : Float s f) (hw : c.Frond s v l m f) :
    c.Decked s v l m (J.view (J.send f)) :=
  A.decked fun _ _ k => P.seal_sent A hf (k.patch P.toQuay) (hw.edge k)

end Port

theorem Fits.mono {p' : ℝ} {f : Mic → E} (hs : c.Fits s p f) (le : p' ≤ p) :
    c.Fits s p' f :=
  fun _ hu hx _ hn => haze_mono (hs _ hu hx _ hn) le

theorem Port.presence (P : Port d G J) {f : Mic → E} (hf : Float s f)
    (h : J.view (J.send f) ≠ 0) : f ≠ 0 := by
  obtain ⟨⟨a, X⟩, hn⟩ := Function.ne_iff.mp h
  obtain ⟨_, _, _, _, hn'⟩ := P.sends hf hn
  exact Function.ne_iff.mpr ⟨_, hn'⟩

/-! ## Sending on tape

For bare membership of edits on tape only need the wake widths
(`Frond`). To derive uniformity too (`send_wide`), can use
the full-sleeve widths. Hence the per-ink certification
`inserted` from `Orchid` data.
-/

variable [RawTheory]

namespace Batch
variable (A : c.Batch s d G v r l) {f : Mic → E} {k : ℕ}
include A

theorem garth : garthFee s ≤ s.fy r :=
  le_trans (by xpay s.weight_pos []) A.r_slot.1

theorem floats₁ (h : c.Orchid s v r l m f) : Float s f :=
  A.floats A.garth h

theorem fits (h : c.Orchid s v r l m f) : c.Fits s (s.fy r) f :=
  fun _ hu _ _ hn => (A.haze_depth hu A.r_slot.2).mpr (h.mist _ _ hn)

theorem send_lifts (T : J.Good)
    {I S : Type} [Reps I S] {f : I → Mic → E} {M : I → Ink b.Wave}
    (hor : ∀ i, c.Orchid s v r l (M i) (f i))
    (hl : LiftsOn (Function.uncurry f) (Set.univ ×ˢ Set.univ ×ˢ s.U)) :
    Lifts (fun z : I × K4 => J.send (f z.1) z.2) :=
  (A.port T).send_family (fun _ => A.floats₁ (hor _))
    (fun _ => (A.fits (hor _)).mono A.garth) hl

theorem send_plank (T : J.Good) (hf : Float s f) (hs : c.Fits s (s.fy r) f)
    (hw : c.Frond s v l m f) (hc : f ≠ 0 → m.card ≤ k)
    (i : Grille.Pin E) :
    c.Plank s v k r l m (fun t => if t then (fun z => tap i (J.view (J.send f) z)) else 0) :=
  A.plank_change
    (fun hn => hc ((A.port T).presence hf (fun e => hn (by rw [e]; funext; exact map_zero _))))
    ⟨(A.port T).deck A.toStock hf hw i, fun _ _ hn =>
      A.haze_forest ((A.port T).fits hf hs (tap_pre hn))⟩
    (tap_lifts.mp ((A.port T).view_lifts_send hf (hs.mono A.garth) hw.lifts) i)

theorem send_wide (T : J.Good) (hor : c.Orchid s v r l m f)
    (hc : f ≠ 0 → m.card ≤ s.armCap) :
    UniformZ c.gauge (J.view (J.send f)) := by
  by_cases h : J.view (J.send f) = 0
  · rw [h]
    exact .zero
  have P := A.port T
  have hf := A.floats₁ hor
  have hs := (A.fits hor).mono A.garth
  refine (A.corn_uniform (P.view_lifts_send hf hs (A.orchid_frond hor).lifts)
    (fun _ _ => P.fits hf hs) (fun _ _ k =>
      A.seal_coarse (fun _ k => P.seal_sent A.toStock hf k (hor.patch k))
        (hc (P.presence hf h)) k)).mono A.gauge_above

end Batch

end

variable [RawTheory]
section
variable {J : c.Jacket s KM} {f : Mic → KM} {k : ℕ}

theorem Port.cut (P : Port d G J) (T : J.Matric) (hf : Float s f)
    (hw : UniformZ c.gauge (J.view (J.send f))) :
    c.Cut s (J.send f) where
  wide := by rw [T.view] at hw; exact hw
  periodic _ ha := funext fun X => by
    have h := P.periodic hf ha X
    rw [T.view] at h
    exact h
  tail := Jacket.launch_tail

theorem mask_eq (g : MF) (i j) :
    (fun (t : Bool) z => skyM (if t then g else 0) z i j) =
      (fun t => if t then (fun z => skyM g z i j) else 0) := by
  funext t
  split
  · rfl
  · funext z
    rw [skyM, turn_zero_field]
    rfl

namespace Batch
variable (A : c.Batch s d G v r l)
include A

theorem send_bundle (T : J.Matric) (hf : Float s f) (hs : c.Fits s (s.fy r) f)
    (hw : c.Frond s v l m f) (hc : f ≠ 0 → m.card ≤ k) :
    c.Bundled s v m k r l (fun t => if t then J.send f else 0) := by
  intro i j
  change c.Plank s v k r l m (fun t z => skyM (if t then _ else _) z i j)
  rw [mask_eq, ← T.view]
  exact A.send_plank T.toGood hf hs hw hc (i, j)

theorem inserted (T : J.Matric) (hk : k ≤ s.armCap)
    (hor : c.Orchid s v r l m f) (hc : f ≠ 0 → m.card ≤ k) :
    c.Inserted s v r l k m (J.send f) where
  toCut := (A.port T.toGood).cut T (A.floats₁ hor)
    (A.send_wide T.toGood hor (fun hn => (hc hn).trans hk))
  bundle := A.send_bundle T (A.floats₁ hor) (A.fits hor) (A.orchid_frond hor) hc

end Batch

theorem Inserted.plank {g : MF} (hg : c.Inserted s v r l k m g) (i j) :
    c.Plank s v k r l m (fun t => if t then (fun z => skyM g z i j) else 0) := by
  rw [← mask_eq]
  exact hg.bundle i j

theorem Inserted.copper {g : MF} (hg : c.Inserted s v r l k m g) :
    c.Cargo s v k r l g := fun i j => (hg.plank i j).armor
end

theorem twin_bar {f g : MF} : bar f = g ↔ ∀ u, Twin (f u) (g u) :=
  ⟨by rintro rfl u i; rfl, fun h => funext fun _ => Twin.mat.mp (h _)⟩

theorem scale_free {x : K} {y : E} (hx : Price 0 x) (hy : Price p y) :
    Price p (x • y) := by simpa only [zero_add] using hx.smul hy

/-! ## Low encoding -/

variable {k : ℕ}

section
variable {h : ℤˣ → Beat → MF}

/-- Pair of edits in sky, on their respective sides. -/
def pairbud (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (h : ℤˣ → Beat → MF) (z : Mic) :=
  (1 - s.hush z.2) • bloom s v m (h (-1)) z + s.hush z.2 • bloom s v m (h 1) z

theorem pairbud_zero (u) :
    pairbud s v m h (0, u) =
      (1 - s.hush u) • v.pour s m (h (-1)) u + s.hush u • v.pour s m (h 1) u := by
  rw [pairbud, bloom_zero, bloom_zero]

theorem encode_eq :
    c.encode s v m h = (c.coatG s).send (pairbud s v m h) := by
  rw [Jacket.send]
  simp only [pairbud_zero]
  rfl

theorem encode_launch :
    c.encode s v m h = (c.coatG s).launch (fun u =>
      (1 - s.hush u) • v.pour s m (h (-1)) u + s.hush u • v.pour s m (h 1) u) := rfl

theorem bloom_present {f : Beat → K4 → E} (h : bloom s v m f ≠ 0) : f ≠ 0 := by
  obtain ⟨⟨a, u⟩, hne⟩ := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := bloom_ne hne
  exact fun e => hi (by rw [e]; rfl)

theorem pairbud_present (hn : pairbud s v m h ≠ 0) : h ≠ 0 := by
  rintro rfl
  have z : bloom s v m (0 : Beat → MF) = 0 :=
    of_not_not fun e => bloom_present e rfl
  apply hn
  funext t
  simp only [pairbud, Pi.zero_apply, z, smul_zero, add_zero]

theorem pour_twin {f : Beat → MF} (hf : b.Spray s r l m f) (u) :
    Twin (v.pour s m f u) (v.pour s m.flip (fun i => bar (f (-i))) u) := by
  rw [Speed.pour, Speed.pour, ← Stage.beats_neg (f := fun i => f i u)
    ((LiftsOn.id.pair (.const u)).post hf.lifts)]
  rw [Twin.mat]
  exact Matrix.ext fun i j => by
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, ij_sum, ij_sum,
      smul_eq_mul, smul_eq_mul, map_mul, KC.conj_phase, conj_integral,
      Ink.word_flip, Speed.phase_neg]
    rfl

namespace Batch
variable (A : c.Batch s d G v r l)
include A

theorem pairbud_orchid (hk : k ≤ s.armCap) (hs : Seeds s r l k m h) :
    c.Orchid s v r l m (pairbud s v m h) := by
  have hor (e) := A.bloom_orchid (hs.1 e) (fun hn => (hs.2 (Function.ne_iff.mpr ⟨e, hn⟩)).trans hk)
  exact A.orchid_add
    (A.orchid_cut A.garth (Brooch.one.sub A.brooch_hush) (hor _))
    (A.orchid_cut A.garth A.brooch_hush (hor _))

private theorem sys_pay {g : MF} (hp : Price (p - s.fy 1) g) :
    Price (p - s.fy 10) ((c.coatG s).launch g) :=
  (A.frameG.launch_price A.toQuay hp).mono
    (by rw [sub_sub]; exact sub_le_sub_left (by xpay s.weight_pos []) _)

theorem encoder : c.Encoder s v r l where
  encode hk hs := by
    rw [encode_eq]
    exact A.inserted A.frameG hk (A.pairbud_orchid hk hs)
      (fun h => hs.2 (pairbud_present h))
  pull hk hs u hu := by
    rw [encode_eq, ← pairbud_zero]
    exact (A.port A.frameG.toGood).pull (A.floats₁ (A.pairbud_orchid hk hs)) hu
  price hs hp := by
    rw [encode_launch]
    exact A.sys_pay fun u => (scale_free (Price.one.sub (A.brooch_hush.price _))
      (pour_price (hs.1 _) (hp _) u)).add
      (scale_free (A.brooch_hush.price _) (pour_price (hs.1 _) (hp _) u))
  lip hs hp he := by
    rw [encode_launch, encode_launch, ← Jacket.launch_sub]
    refine A.sys_pay fun u => ?_
    rw [Pi.sub_apply, add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact (scale_free (Price.one.sub (A.brooch_hush.price _))
      (pour_lip (hs.1 _) (hp _) he u)).add
      (scale_free (A.brooch_hush.price _) (pour_lip (hs.1 _) (hp _) he u))
  bar _ hs := by
    rw [encode_launch, encode_launch, twin_bar]
    exact A.frameG.launch_twin fun u =>
      ((pour_twin (hs.1 _) u).scale _).add ((pour_twin (hs.1 _) u).scale _)
  sym _ h := by
    rw [encode_launch]
    exact A.frameG.launch_sym fun u =>
      ((pour_sym (h _) u).smul _).add ((pour_sym (h _) u).smul _)
  lifts {h} hs hl := by
    have hb (e) : Lifts (fun z : Ink b.Wave × Mic => bloom s v z.1 (h z.1 e) z.2) :=
      A.bloom_lifts (w := fun z : Ink b.Wave × Mic => h z.1 e) (M := Prod.fst) (z := Prod.snd)
        (((LiftsOn.fst (.fst .id)).pair (.snd .id)).post (hl e)) (.fst .id) (.snd .id)
    simp only [encode_eq]
    refine A.send_lifts (M := id) (f := fun i => pairbud s v i (h i))
      A.frameG.toGood (fun m => A.pairbud_orchid le_rfl (hs m)) ?_
    have hush : LiftsOn (fun z : Ink b.Wave × Mic => s.hush z.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ s.U) :=
      A.brooch_hush.lifts.comp (.snd (.snd .id)) (fun _ m => m.2.2)
    exact (((LiftsOn.const _).sub hush).smul ((hb (-1)).restrict _)).add
      (hush.smul ((hb 1).restrict _))

end Batch
end

/-! ## Encoding along an aperture

When hard edits are on an angle aperture, the corresponding
Cartesian terms still have, apart from the edits tape
property, also the corresponding narrow support. So they
fit the sash tape.
-/

variable {σ : K}

namespace Batch
variable (A : c.Batch s d G v r l) {f : Mic → E}
include A

theorem orchid_local (hor : c.Orchid s v r l m f)
    (hn : f (a, u) ≠ 0) : c.OnLoom s b m (c.downChart s u) := by
  have h := mist_mono (hor.mist _ _ hn) A.garth
  exact (hor.patch (A.mist_patch h)).active a
    (by rw [A.up_down (Quay.mist_pen h)]; exact hn)

theorem send_sash {J : c.Jacket s E} (T : J.Good) (hk : k ≤ s.armCap)
    (hor : c.Orchid s v r l m f) (hc : f ≠ 0 → m.card ≤ k)
    (hs : ∀ a u, f (a, u) ≠ 0 → (b.charge m.word).2 ≠ 0 ∧ Tassel s σ (u 3))
    (i : Grille.Pin E) :
    c.Sash s v k l σ (fun z => tap i (J.view (J.send f) z)) := by
  have P := A.port T
  have hf := A.floats₁ hor
  by_cases he : J.view (J.send f) = 0
  · simp only [he, Pi.zero_apply, map_zero]
    exact Hull.zero
  have count := hc (P.presence hf he)
  have axial : (b.charge m.word).2 ≠ 0 :=
    let ⟨_, hne⟩ := Function.ne_iff.mp (P.presence hf he)
    (hs _ _ hne).1
  refine Hull.mem ⟨⟨m, count, axial, P.deck A.toStock hf (A.orchid_frond hor) i⟩, ?_⟩
    (fun _ => tap_lifts.mp
      (A.send_wide T hor (fun _ => count.trans hk)).lifts i)
  intro a X hn
  obtain ⟨u, hu, rfl, _, hne⟩ := P.sends hf (tap_pre hn)
  have hl := A.orchid_local hor hne
  have near := (A.bud hl.1 (count.trans hk)).near axial hl.2
  refine ⟨c.downChart s u, ⟨near, (hs a u hne).2.of_price ?_⟩, rfl⟩
  have h : Mist s (s.fy s.w) u :=
    ((alpha_exact s).price.mul
      ((A.core_down hu).mp (near.mono (by xpay s.weight_pos [])))).mono
      (by xpay s.weight_pos [])
  exact (A.match_neck hu h (by xpay s.weight_pos [])).2

end Batch

/-! ## High encoding

Here also integrate the terms from the individual inks.
For this we will appeal to liftability of some whole families.
The count and sparsity estimates have already been used to
establish the `TrellisReport`. Here we can treat the income,
`price`, separately from e.g. the armor condition.
-/

section

variable {I S : Type} [Reps I S] {μ : MeasureZ I} [μ.Finite] {g : MF} {F : I → MF}

/-- Presented as an integral. -/
structure Stream (μ : MeasureZ I) (g : MF) (F : I → MF) : Prop where
  sum (X) : g X = ∫ᶻ i, F i X ∂μ
  flow : Lifts (fun z : I × Mic => skyM (F z.1) z.2)

namespace Stream
variable (H : Stream μ g F)
include H

theorem sky (z) : skyM g z = ∫ᶻ i, skyM (F i) z ∂μ := by
  change (unframe z.1).restrictScalars K (g _) = _
  rw [H.sum, map_integralZ]
  rfl

theorem cut (hf : ∀ i, c.Cut s (F i)) : c.Cut s g where
  wide := by
    change UniformZ _ (skyM g)
    rw [funext H.sky]
    exact
      { lifts := .integralZ_finite (((LiftsOn.snd .id).pair (.fst .id)).post H.flow)
        hol := fun _ => hol_integralZ (fun i _ => (hf i).wide.hol _)
          (fun z _ => ((LiftsOn.id.pair (.const z)).post H.flow).integrableZ) }
  periodic a ha := by
    funext X
    change skyM g (a, X) = _
    rw [H.sky, H.sum]
    exact integralZ_congr fun i _ => congrFun ((hf i).periodic a ha) X
  tail hx := by simp only [H.sum, fun i => (hf i).tail hx, integralZ_zero]

theorem test {P : SkyField → Prop}
    (hp : Hull.Stable (fun f : Unit → SkyField => P (f ())))
    {i j} (h : ∀ m, P (fun z => skyM (F m) z i j)) :
    P (fun z => skyM g z i j) := by
  simp only [H.sky, ij_sum]
  exact hp.integral (F := fun m _ z => skyM (F m) z i j)
    (fun _ => (H.flow.entry i j).restrict _) (fun m _ => h m)

end Stream
end

open scoped ZoomCalc.Tablet
variable [TrellisTheory]

namespace Stock
variable (A : c.Stock s d G v l)
include A

theorem garden : v.Garden s :=
  TrellisTheory.garden A.stage A.book A.speed A.last

theorem dc_lifts {I S : Type} [Reps I S] {M : I → Ink b.Wave} {u : I → K4}
    (hm : Lifts M) (hu : Lifts u) :
    Lifts (fun i => v.dc (M i).word * s.frame.t (u i)) :=
  ((hm.ink_word.pair (.const 0)).post A.motion.lifts_part).re.mul (frame_t_lifts s hu)

end Stock

/-- Rinsed table. -/
def tub (s : Stage) {b : Book} (v : Speed b) (h : Ink b.Wave → Beat → MF)
    (m : Ink b.Wave) (i : Beat) := v.rinse s m (h m i)

/-- One ink of the high encoding (before launch). -/
def crest (s : Stage) {b : Book} (v : Speed b) (h : Ink b.Wave → Beat → MF)
    (m : Ink b.Wave) := bloom s v m (tub s v h m)

variable {h : Ink b.Wave → Beat → MF}

theorem tub_ne {i : Beat} (hn : tub s v h m i u ≠ 0) : h m i u ≠ 0 :=
  fun e => hn (by rw [tub, Speed.rinse, e, smul_zero])

theorem tub_count (ht : v.Trellis s k r h) (hn : tub s v h m ≠ 0) : m.card ≤ k :=
  let ⟨i, hi⟩ := Function.ne_iff.mp hn
  let ⟨_, hu⟩ := Function.ne_iff.mp hi
  (ht.support m i (Function.ne_iff.mpr ⟨_, tub_ne hu⟩)).1

theorem crest_count (ht : v.Trellis s k r h) (hn : crest s v h m ≠ 0) : m.card ≤ k :=
  tub_count ht (bloom_present hn)

namespace Batch
variable (A : c.Batch s d G v r s.lastBand)
variable (hk : k ≤ s.armCap) (ht : v.Trellis s k r h)
include A

theorem full_sum (u) :
    v.sumAll s k h u = ∫ᶻ m, crest s v h m (0, u) ∂Ink.countZ b.Wave k := by
  simp only [crest, bloom_zero, Speed.sumAll]
  exact integralZ_congr fun m _ => congrFun (A.garden.rinse m _).symm u

include ht

theorem crest_lifts : Lifts (Function.uncurry (crest s v h)) :=
  A.bloom_lifts (w := fun z : Ink b.Wave × Mic => tub s v h z.1)
    (lifts_cscale (A.dc_lifts (.fst (.fst .id)) (.snd (.snd .id))).neg.phase
      (((LiftsOn.fst (.fst .id)).pair (.snd .id)).post ht.lifts))
    (.fst .id) (.snd .id)

include hk

theorem report : v.TrellisReport s k r h :=
  A.garden.trellis (le_trans (by xpay []) A.lower) (hk.trans (arm_shelves _)) ht

theorem crest_orchid (m) : c.Orchid s v r s.lastBand m (crest s v h m) :=
  A.bloom_orchid ((A.report hk ht).rinsed m) (fun hn => (tub_count ht hn).trans hk)

variable {J : c.Jacket s KM} (T : J.Matric)

include T

theorem crest_inserted (m) : c.Inserted s v r s.lastBand k m (J.send (crest s v h m)) :=
  A.inserted T hk (A.crest_orchid hk ht m) (crest_count ht)

theorem stream : Stream (Ink.countZ b.Wave k)
    (J.launch (v.sumAll s k h)) (fun m => J.send (crest s v h m)) where
  sum X := by
    rw [funext (A.full_sum (k := k) (h := h))]
    exact J.launch_sum _ (fun m u => crest s v h m (0, u)) _
  flow := by
    rw [← funext T.view]
    exact T.view_lifts (g := fun m => J.send (crest s v h m))
      (A.send_lifts T.toGood (A.crest_orchid hk ht) ((A.crest_lifts ht).restrict _))

theorem boxed : c.Boxed s v r k (J.launch (v.sumAll s k h)) where
  toCut := (A.stream hk ht T).cut (fun m => (A.crest_inserted hk ht T m).toCut)
  sym := T.launch_sym (A.report hk ht).sym
  real := twin_bar.mpr (T.launch_twin (twin_bar.mp (A.report hk ht).real))
  cargo i j :=
    (A.stream hk ht T).test (A.copper_stable k r)
      (fun m => (A.crest_inserted hk ht T m).copper i j)

theorem boxed_price (hp : Price p h) :
    Price (p - s.fy 40) (J.launch (v.sumAll s k h)) := by
  have h : Price (p - s.fy 30) (v.sumAll s k h) :=
    fun X => (A.report hk ht).price (fun m i => hp m i X)
  exact (T.launch_price A.toQuay h).mono
    (by rw [sub_sub]; exact sub_le_sub_left (by xpay s.weight_pos []) _)

theorem boxed_pull (hu : u ∈ s.U) :
    J.up u (J.launch (v.sumAll s k h) (c.pen s u)) =
      s.χtail (c.depth s u) • v.sumAll s k h u := by
  change (J.up u).restrictScalars K _ = _
  rw [(A.stream hk ht T).sum, map_integralZ, A.full_sum u, ← integralZ_smul]
  exact integralZ_congr fun m _ =>
    (A.port T.toGood).pull (A.floats₁ (A.crest_orchid hk ht m)) hu

theorem boxed_sash
    (hs : ∀ m i u, h m i u ≠ 0 → (b.charge m.word).2 ≠ 0 ∧ Tassel s σ (u 3)) (i j) :
    c.Sash s v k s.lastBand σ (fun z => skyM (J.launch (v.sumAll s k h)) z i j) := by
  refine (A.stream hk ht T).test
    (P := c.Sash s v k s.lastBand σ) ?_ (fun m => ?_)
  · exact Hull.stable
  · rw [← T.view]
    exact A.send_sash T.toGood hk (A.crest_orchid hk ht m) (crest_count ht)
      (fun _ _ hn => let ⟨_, hi⟩ := bloom_ne hn; hs _ _ _ (tub_ne hi)) (i, j)

omit T

theorem wrapped : c.Wrapped s v r k h where
  metric := A.boxed hk ht (J := c.coatG s) A.frameG
  density := A.boxed hk ht (J := c.coatD s) A.frameD
  pullG := A.boxed_pull hk ht (J := c.coatG s) A.frameG
  pullD := A.boxed_pull hk ht (J := c.coatD s) A.frameD
  priceG := A.boxed_price hk ht (J := c.coatG s) A.frameG
  priceD := A.boxed_price hk ht (J := c.coatD s) A.frameD

omit ht

theorem yard [RindTheory] (hs : c.AllowsTassel s σ) : c.Yard s v r k σ where
  sound := A.sash_sound hk hs
  star := A.sash_star
  wide := A.sash_wide hk
  copper h := A.sash_copper h A.lower A.upper
  support := A.sash_support
  pack ht hz i j := A.boxed_sash hk ht (J := c.coatD s) A.frameD hz i j

end Batch

end

/-!
# Decoding at a loaded junction

In ADS jbelt and dstations we turn fields back into profile
data with good earnings, widths and support. This is the direction
needed to correct by solving Penrose equations across the junction.
We have two kinds of decoding:

* Low examining one ink at a time; no widening expenses, e.g.,
  for use in an iterative calculation.
* High, even with mixed data.

Both work by examining fields with Cartesian width properties at a
fixed ink, viewing them as Penrose fields, then extracting beats.
We can cut off the view as necessary to have the widths covered
by the wake tests.

This file proves the low encoding's decoder counterparts; it
also finishes the high operations (`Cellar`), via decoding an
entire trellis from mixed data.
-/

/-! ## Common scan

Reading with some cutoff (a brooch).
The pricings and symmetry work broadly. When the cutoff assures
a small sleeve and we have rind widths, we also get lit profiles.
-/

variable {c : Chamber} {s : Stage}

namespace Jacket
variable (J : c.Jacket s E)

def panel (μ : K4 → K) (g : K4 → E) : Mic → E :=
  clipPen s (fun z => μ z.2 • J.recv g z)

def scan {b : Book} (v : Speed b) (m : Ink b.Wave) (μ : K4 → K) (g : K4 → E) :=
  pluck s v m (J.panel μ g)

/-- Clearance for decoding a field, given also count control.
The mask will be a brooch. -/
structure Ticketed {b : Book} (v : Speed b) (r l : ℝ)
    (m : Ink b.Wave) (μ : K4 → K) (g : K4 → E) : Prop where
  lifts : Lifts (J.view g)
  count : g ≠ 0 → m.card ≤ s.armCap
  deck : c.Decked s v l m (J.view g)
  footprint {u : K4} : u ∈ s.U → μ u ≠ 0 → ∀ a, J.view g (a, c.pen s u) ≠ 0 →
    c.Haze (s.fy r) (c.depth s u) ∧ s.front/2 ≤ c.depth s u

end Jacket

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [FourierTheory] [GenericTheory]
variable [RawTheory] [RindTheory] [TrellisTheory]

variable {d : Slip} {G : Rest} {b : Book} {v v' : Speed b} {m : Ink b.Wave}
variable {r l p q : ℝ} {u : K4} {k : ℕ}

section
variable {J : c.Jacket s E} (T : J.Good) {μ : K4 → K} (M : c.Brooch s μ) {g : K4 → E}

namespace Jacket

theorem panel_ne {a} (hn : J.panel μ g (a, u) ≠ 0) :
    u ∈ s.U ∧ μ u ≠ 0 ∧ J.view g (a, c.pen s u) ≠ 0 :=
  let ⟨hu, h⟩ := clip_pen_ne hn
  ⟨hu, left_ne_zero_of_smul h, recv_ne (right_ne_zero_of_smul h)⟩

theorem panel_present (hn : J.panel μ g ≠ 0) : g ≠ 0 := by
  intro e
  obtain ⟨⟨a, u⟩, h⟩ := Function.ne_iff.mp hn
  exact view_ne (panel_ne h).2.2 (congrFun e _)

theorem scan_present {i} (hn : J.scan v m μ g i ≠ 0) : g ≠ 0 :=
  let ⟨_, h⟩ := Function.ne_iff.mp hn
  let ⟨_, n⟩ := pluck_ne _ _ h
  panel_present (fun e => n (congrFun e _))

include T in
theorem Good.scan_twin {g' : K4 → E} (h : ∀ X, Twin (g X) (g' X)) (i u) :
    Twin (J.scan v m μ g i u) (J.scan v m.flip μ g' (-i) u) := by
  refine pluck_conj ?_ i
  intro a
  change Twin _ _
  simp only [panel, clipPen]
  split
  · exact (T.recv_twin h _).scale _
  · exact .zero

theorem Matric.scan_sym {J : c.Jacket s KM} (T : J.Matric) {g : MF}
    (h : SymF g) (i) : SymF (J.scan v m μ g i) := by
  refine pluck_sym (fun z => ?_) _
  simp only [panel, clipPen]
  split
  · exact (T.recv_sym h _).smul _
  · exact Matrix.isSymm_zero

namespace Good
include T

theorem panel_lifts (B : c.Quay s d G) (hg : Lifts (J.view g)) (u) :
    Lifts (fun a => J.panel μ g (a, u)) := by
  unfold panel clipPen
  by_cases hu : u ∈ s.U
  · simp only [ite_eq_left hu]
    exact .smul (.const _) ((T.recv_lifts₁ B hg).comp (.pair .id (.const u))
      (fun _ _ => ⟨trivial, hu⟩))
  · simp only [ite_eq_right hu]
    exact .const _

include M

theorem panel_price (hg : Price p g) : Price (p - s.fy 5) (J.panel μ g) := by
  rintro ⟨a, u⟩
  simp only [panel, clipPen]
  split
  · exact scale_free (M.price _) (T.recv_price hg ‹_› _)
  · exact .zero

end Good
end Jacket

end

variable (A : c.Batch s d G v r l)

section
variable {J : c.Jacket s E} (T : J.Good) {μ : K4 → K} (M : c.Brooch s μ) {g : K4 → E}

namespace Batch
include A T M

theorem scan_price (hl : Lifts (J.view g)) (hg : Price p g) :
    Price (p - s.fy 5) (J.scan v m μ g) :=
  A.pluck_price (T.panel_lifts A.toQuay hl) (T.panel_price M hg)

theorem scan_lip (hl : Lifts (J.view g)) (hg : Price p g)
    (hv : v'.Valid s l) (e : PhaseNear s v v' m q) :
    Price (p - s.fy 5 + q) (J.scan v m μ g - J.scan v' m μ g) :=
  A.pluck_lip (T.panel_lifts A.toQuay hl) (T.panel_price M hg) hv e

section
variable (h : J.Ticketed v r l m μ g)
include h

theorem panel_orchid : c.Orchid s v r l m (J.panel μ g) := by
  refine A.orchid_clip A.garth (A.frond_cut M (T.frond A.toStock h.lifts h.deck))
    (fun a u hu hn => ?_)
  obtain ⟨w, e⟩ := h.footprint hu (left_ne_zero_of_smul hn) _
    (Jacket.recv_ne (right_ne_zero_of_smul hn))
  exact ⟨(A.haze_depth hu A.r_slot.2).mp w,
    A.beacon (haze_mono w ((by xpay s.weight_pos [] : _ ≤ clusterFee s).trans A.r_slot.1)) e⟩

theorem scan_spray : b.Spray s r l m (J.scan v m μ g) :=
  A.pluck_spray A.garth (A.panel_orchid T M h) fun hn => h.count (Jacket.panel_present hn)

theorem scan_pour (hu : u ∈ s.U) (one : μ u = 1) :
    v.pour s m (J.scan v m μ g) u = J.up u (g (c.pen s u)) := by
  rw [Jacket.scan, A.pour_pluck (A.swell A.garth (A.panel_orchid T M h)), Jacket.panel,
    clip_pen hu, one, one_smul, T.recv_zero]

end

/-- Scanning in families. -/
theorem scan_lifts {g : Ink b.Wave → K4 → E}
    (hg : ∀ m, J.Ticketed v r l m μ (g m))
    (hl : Lifts (fun z : Ink b.Wave × Mic => J.view (g z.1) z.2)) :
    Lifts (fun z : Ink b.Wave × Beat × K4 => J.scan v z.1 μ (g z.1) z.2.1 z.2.2) := by
  let U : Set ((Ink b.Wave × Sky) × K4) := Set.univ ×ˢ s.U
  let G' (z : (Ink b.Wave × Sky) × K4) := J.panel μ (g z.1.1) (z.1.2, z.2)
  have lr := T.recv_lifts A.toQuay hl
  have la : LiftsOn (fun z => μ z.2 • J.recv (g z.1.1) (z.1.2, z.2)) U :=
    .smul (M.lifts.comp (.snd .id) (fun _ hx => hx.2)) (lr.comp
      (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      (fun _ hx => ⟨trivial, trivial, hx.2⟩))
  have lift : LiftsOn G' (Set.univ ×ˢ Set.univ) :=
    A.kit.glue_pen (la.congr fun _ hx => by symm; exact clip_pen hx.2)
      (lt_of_lt_of_le (by xpay s.weight_pos []) A.garth)
      (fun _ _ _ => (A.panel_orchid T M (hg _)).mist _ _)
  unfold Jacket.scan
  refine A.pluck_lifts ?_ (.fst .id) (.fst (.snd .id)) (.snd (.snd .id))
  have last := lift.comp (U := (Set.univ : Set ((Ink b.Wave × Beat × K4) × Mic)))
    (.pair (.pair (.fst (.fst .id)) (.fst (.snd .id))) (.snd (.snd .id)))
    (fun _ _ => ⟨trivial, trivial⟩)
  exact last

end Batch
end

/-! ## Two-side decoding (low)

* On the active side we want changes; the rear condition
  localizes these.
* On the quiet side we want the entire term, but can apply
  an additional cutoff toward the minimum depth.
* Both extractions allow a margin of overlap.
-/

def scarf (c : Chamber) (s : Stage) (e : ℤˣ) (u : K4) :=
  if e = -1 then shade (-s.overlapCoord u)
  else shade (s.overlapCoord u) * s.χ (c.depth s u)

def line (g : Bool → K4 → E) (e : ℤˣ) :=
  if e = -1 then g true - g false else g true

namespace Jacket
variable (J : c.Jacket s E)

def low (v : Speed b) (m : Ink b.Wave) (g : Bool → K4 → E) (e : ℤˣ) :=
  J.scan v m (c.scarf s e) (line g e)

/-- Pair with plank channels. -/
def Spent (v : Speed b) (k : ℕ) (r l : ℝ) (m : Ink b.Wave) (g : Bool → K4 → E) :=
  ∀ i, c.Plank s v k r l m (fun t z => tap i (J.view (g t) z))

theorem hew_eq (g : Bool → K4 → E) (e : ℤˣ) (u : K4) (a : Sky) :
    c.hew s e u (fun t => J.recv (g t) (a, u)) =
      J.panel (c.scarf s e) (line g e) (a, u) := by
  simp only [hew, line, panel, clipPen, scarf]
  split
  · split
    · rw [recv_sub]
    · rfl
  · rfl

theorem pollen_low (g : Bool → K4 → E) (e : ℤˣ) (u : K4) (i : Beat) :
    pollen s v m u (fun t => c.hew s e u (fun r => J.recv (g r) (eraSky t, u))) i =
      J.low v m g e i u := by
  simp only [hew_eq, pollen_pluck, low, scan]

end Jacket

theorem decodeD_eq : c.decodeD s v m = (c.coatD s).low v m :=
  funext fun g => funext fun _ => funext fun i => funext fun u =>
    (c.coatD s).pollen_low g _ u i

theorem decodeB_eq : c.decodeB s v m = (c.coatB s).low v m :=
  funext fun g => funext fun _ => funext fun i => funext fun u =>
    (c.coatB s).pollen_low g _ u i

theorem Quay.brooch_scarf (B : c.Quay s d G) (e) :
    c.Brooch s (c.scarf s e) := by
  unfold scarf
  split
  · exact B.brooch_overlap (Selvedge.shade_pos.neg_in)
  · exact (B.brooch_overlap .shade_pos).mul (B.brooch_depth (.low _))

theorem scarf_one (hu : u ∈ c.Cradle s (0.70 * s.front)) (e) (he : s.half e u) :
    c.scarf s e u = 1 := by
  unfold scarf
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [ite_eq_right (by decide), Selvedge.shade_hi (half_quiet he), one_mul]
    exact (screen_low s).one _ hu.2.2
  · rw [ite_eq_left rfl]
    exact Selvedge.shade_hi (by karith [half_active he])

namespace Quay
variable (B : c.Quay s d G)
include B

theorem scarf_active (hu : u ∈ s.U) (h : c.scarf s (-1) u ≠ 0) :
    s.front ≤ c.depth s u := by
  rw [scarf, ite_eq_left rfl] at h
  karith [B.active_lip hu (.shade h), B.front_small, B.center_pos]

theorem scarf_quiet (hu : u ∈ s.U) (h : c.scarf s 1 u ≠ 0) :
    c.Haze (clearFee s) (c.depth s u) ∧ s.front/2 ≤ c.depth s u := by
  rw [scarf, ite_eq_right (by decide), mul_ne_zero_iff] at h
  have d := (screen_low s).bound _ h.2
  exact ⟨B.quiet_lip hu (.shade h.1) (by karith [front_sign s, d]), by karith [front_sign s, d]⟩

end Quay

section
variable {J : c.Jacket s E} (T : J.Good) {g : Bool → K4 → E}

theorem line_price (hp : Price p g) (e) : Price p (line g e) := by
  unfold line; split
  · exact (hp _).sub (hp _)
  · exact hp _

namespace Jacket

namespace Spent
variable (h : J.Spent v k r l m g)
include h

theorem lifts (t) : Lifts (J.view (g t)) :=
  tap_lifts.mpr fun i => (h i).good t

theorem line_lifts (e) : Lifts (J.view (line g e)) := by
  unfold line; split
  · rw [show _ = (fun z => J.view (g true) z - J.view (g false) z) from
      funext (J.view_sub _ _)]
    exact (h.lifts _).sub (h.lifts _)
  · exact h.lifts _

theorem forest {a : Sky} {X : K4} (hn : J.view (line g (-1)) (a, X) ≠ 0) :
    X ∈ c.forest s r := by
  by_contra off
  apply hn
  rw [line, ite_eq_left rfl, view_sub, sub_eq_zero]
  exact agree fun i => (h i).rear a X off

include T in
theorem count (e) (hn : line g e ≠ 0) : m.card ≤ k := by
  by_contra large
  apply hn
  have all (t) : g t = 0 := by
    funext X
    rw [← T.view_zero (g t) X]
    refine agree fun i => ?_
    rw [Pi.zero_apply, map_zero]
    exact congrFun (congrFun (not_not.mp (mt (h i).count large)) t) (0, X)
  simp [line, all]

end Spent

include T in
theorem Good.low_twin {g' : Bool → K4 → E} (h : ∀ t X, Twin (g t X) (g' t X)) (e i u) :
    Twin (J.low v m g e i u) (J.low v m.flip g' e (-i) u) := by
  refine T.scan_twin ?_ i u
  unfold line; split
  · exact fun X => (h _ X).sub (h _ X)
  · exact h _

theorem Matric.low_sym {J : c.Jacket s KM} (T : J.Matric) {g : Bool → MF}
    (h : ∀ t, SymF (g t)) (e i) : SymF (J.low v m g e i) := by
  refine T.scan_sym ?_ _
  unfold line; split
  · exact fun X => (h _ X).sub (h _ X)
  · exact h _

end Jacket

namespace Batch
include A

include T in
theorem low_ticket (hk : k ≤ s.armCap) (h : J.Spent v k r l m g) (e) :
    J.Ticketed v r l m (c.scarf s e) (line g e) where
  lifts := h.line_lifts e
  count hn := (h.count T e hn).trans hk
  deck i := by
    unfold line; split
    · convert (h i).fresh using 1
      funext z; rw [J.view_sub, map_sub]; rfl
    · exact A.plank_rind A.visa (h i) hk _
  footprint hu hn _ hv := by
    rcases Int.units_eq_one_or e with rfl|rfl
    · obtain ⟨d, b⟩ := A.scarf_quiet hu hn
      exact ⟨haze_mono d A.r_slot.2, b⟩
    · have d := A.scarf_active hu hn
      exact ⟨A.forest_haze (h.forest hv) (le_trans (by karith [front_sign s]) d),
        by karith [d, front_sign s]⟩

theorem low_quiet (i) : s.Misted (0.98 * s.w) (J.low v m g 1 i) := by
  intro u hn
  obtain ⟨_, h⟩ := pluck_ne _ _ hn
  obtain ⟨hu, d, _⟩ := Jacket.panel_ne h
  exact mist_mono ((A.haze_depth hu le_rfl).mp (A.scarf_quiet hu d).1)
    (by xpay s.weight_pos [])

include T

theorem low_spray (hk : k ≤ s.armCap) (h : J.Spent v k r l m g) (e) :
    b.Spray s r l m (J.low v m g e) :=
  A.scan_spray T (A.brooch_scarf _) (A.low_ticket T hk h e)

theorem low_pour (hk : k ≤ s.armCap) (h : J.Spent v k r l m g)
    (hu : u ∈ c.Cradle s (0.70 * s.front)) (e) (he : s.half e u) :
    v.pour s m (J.low v m g e) u = J.up u (line g e (c.pen s u)) :=
  A.scan_pour T (A.brooch_scarf _) (A.low_ticket T hk h e) hu.1 (scarf_one hu e he)

theorem low_price (hl : ∀ t, Lifts (g t)) (hp : Price p g) :
    Price (p - s.fy 10) (J.low v m g) := by
  intro e
  have lift : Lifts (line g e) := by
    unfold line; split
    · exact (hl _).sub (hl _)
    · exact hl _
  exact (A.scan_price T (A.brooch_scarf _) (T.view_lifts₁ lift) (line_price hp e)).mono
    (sub_le_sub_left (by xpay s.weight_pos []) p)

theorem low_lip (h : J.Spent v k r l m g) (hp : Price p g)
    (hv : v'.Valid s l) (he : PhaseNear s v v' m q) :
    Price (p + q - s.fy 10) (J.low v m g - J.low v' m g) :=
  fun e => (A.scan_lip T (A.brooch_scarf _) (h.line_lifts e) (line_price hp e) hv he).mono
    (by linarith only [show s.fy 5 ≤ s.fy 10 by xpay s.weight_pos []])

theorem low_lifts {g : Ink b.Wave → Bool → K4 → E}
    (h : ∀ m, J.Spent v s.armCap r l m (g m))
    (hl : ∀ t, Lifts (fun z : Ink b.Wave × K4 => g z.1 t z.2)) (e) :
    Lifts (fun z : Ink b.Wave × Beat × K4 => J.low v z.1 (g z.1) e z.2.1 z.2.2) := by
  refine A.scan_lifts (g := fun m => line (g m) e) T (A.brooch_scarf e)
    (fun m => A.low_ticket T le_rfl (h m) e) (T.view_lifts (g := fun m => line (g m) e) ?_)
  change Lifts (fun z : Ink b.Wave × K4 => line (g z.1) e z.2)
  unfold line; split
  · exact (hl true).sub (hl false)
  · exact hl _

end Batch
end

theorem Bundled.spent {g : Bool → MF} (h : c.Bundled s v m k r l g) :
    (c.coatD s).Spent v k r l m g := fun i => h i.1 i.2

theorem Tied.spent {g : Bool → VF} (h : c.Tied s v m k r l g) :
    (c.coatB s).Spent v k r l m g := h

namespace Batch
include A

theorem decoderD : c.DecoderD s v r l where
  decode hk h := by
    rw [decodeD_eq]; exact A.low_spray A.frameD.toGood hk h.spent
  pull hk h := by
    rw [decodeD_eq]
    exact fun _ => A.low_pour A.frameD.toGood hk h.spent
  quiet _ _ := by rw [decodeD_eq]; exact A.low_quiet
  price hl hp := by
    rw [decodeD_eq]; exact A.low_price A.frameD.toGood hl hp
  lip h hp hv he := by
    rw [decodeD_eq, decodeD_eq]
    exact A.low_lip A.frameD.toGood h.spent hp hv he
  bar _ e i := by
    rw [decodeD_eq, decodeD_eq, twin_bar]
    exact A.frameD.low_twin (fun _ _ _ => rfl) e i
  sym _ h := by rw [decodeD_eq]; exact A.frameD.low_sym h
  lifts h hl := by
    simp only [decodeD_eq]
    exact A.low_lifts A.frameD.toGood (fun m => (h m).spent) hl

theorem decoderB : c.DecoderB s v r l where
  decode hk h := by
    rw [decodeB_eq]; exact A.low_spray A.frameB hk h.spent
  pull hk h := by
    rw [decodeB_eq]
    exact fun _ => A.low_pour A.frameB hk h.spent
  quiet _ _ := by rw [decodeB_eq]; exact A.low_quiet
  price hl hp := by
    rw [decodeB_eq]; exact A.low_price A.frameB hl hp
  lip h hp hv he := by
    rw [decodeB_eq, decodeB_eq]
    exact A.low_lip A.frameB h.spent hp hv he
  bar _ e i := by
    rw [decodeB_eq, decodeB_eq]
    funext u j
    exact A.frameB.low_twin (fun _ _ _ => rfl) e i u j
  lifts h hl := by
    simp only [decodeB_eq]
    exact A.low_lifts A.frameB (fun m => (h m).spent) hl

end Batch

/-! ## High decoding

Start with a sheaf in Cartesian coordinates. Decode each ink.
Now the trellis format uses data **with** DC included. The
modulation converting to that format also moves the temporal
frequency in the Floquet width test, and the two tests have
already been compared (`cane_rinse`).
-/

open scoped ZoomCalc.Tablet

/-- Decoded ink. -/
def fan (c : Chamber) (s : Stage) (v : Speed b) (h : Ink b.Wave → MF) (m : Ink b.Wave) :=
  (c.coatD s).scan v m (fun _ => 1) (h m)

/-- Redo table from a sheaf. -/
def fanDC (c : Chamber) (s : Stage) (v : Speed b) (h : Ink b.Wave → MF)
    (m : Ink b.Wave) (i : Beat) : MF :=
  fun u => KC.phase (v.dc m.word * s.frame.t u) • c.fan s v h m i u

variable {h : Ink b.Wave → MF} {g : MF} {i : Beat}

theorem rinse_fan :
    v.rinse s m (c.fanDC s v h m i) = c.fan s v h m i := by
  funext u
  rw [Speed.rinse, fanDC, smul_smul, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_smul]

theorem fanDC_ne (hn : c.fanDC s v h m i ≠ 0) :
    c.fan s v h m i ≠ 0 := by
  intro e
  apply hn
  funext u; rw [fanDC, e, Pi.zero_apply, smul_zero]

theorem fan_present (hn : c.fanDC s v h m i ≠ 0) : h m ≠ 0 :=
  Jacket.scan_present (fanDC_ne hn)

namespace Batch
variable (B : c.Batch s d G v r s.lastBand)
variable (hk : k ≤ s.armCap) (H : c.Sheaf s v r p k g h)
include B hk H

theorem fan_ticket (m) :
    (c.coatD s).Ticketed v r s.lastBand m (fun _ => 1) (h m) where
  lifts := by
    have z := LiftsOn.post (.pair (.const m) .id) H.lifts (U := Set.univ)
    exact z
  count hn := (H.active hn).1.trans hk
  deck i := H.stamp _ i.1 i.2
  footprint _ _ a hn :=
    let ⟨w, d⟩ := H.footprint _ a _ hn
    ⟨w, le_trans (by karith [front_sign s]) d⟩

theorem fan_spray (m) : b.Spray s r s.lastBand m (c.fan s v h m) :=
  B.scan_spray B.frameD.toGood .one (B.fan_ticket hk H m)

theorem fan_exact {u} (hu : u ∈ c.Cradle s (0.9 * s.front)) :
    v.sumAll s k (c.fanDC s v h) u = c.carry s g u := by
  have ink (m) :
      v.pourDC s m (c.fanDC s v h m) u = c.toPenD s u (h m (c.pen s u)) := by
    rw [← B.garden.rinse]
    simp only [rinse_fan]
    exact B.scan_pour B.frameD.toGood .one (B.fan_ticket hk H m) hu.1 rfl
  simp only [Speed.sumAll, ink]
  change _ = c.toPenD s u (g (c.pen s u))
  rw [← H.cover hu.2]
  exact (map_integralZ (Ink.countZ b.Wave k) (fun m => h m (c.pen s u))
    ((c.toPenD s u).restrictScalars K)).symm

theorem fan_price : Price (p - s.fy 10) (c.fanDC s v h) := by
  intro m i u
  have hp : Price (p - s.fy 1 - s.fy 5) (c.fan s v h m i u) :=
    B.scan_price B.frameD.toGood .one (B.fan_ticket hk H m).lifts (H.price m) i u
  exact ((Price.phase _).smul hp).mono (by
    rw [zero_add, sub_sub]
    exact sub_le_sub_left (by xpay s.weight_pos []) _)

theorem fan_trellis : v.Trellis s k r (c.fanDC s v h) where
  lifts := by
    have hp := B.scan_lifts B.frameD.toGood .one (B.fan_ticket hk H) H.lifts
    exact lifts_cscale (B.dc_lifts (.fst .id) (.snd (.snd .id))).phase hp
  cane m i := by
    by_cases z : c.fanDC s v h m i = 0
    · rw [z]; refine tap_cane B.bark fun j => ?_
      simp only [Pi.zero_apply, map_zero]
      exact B.bark.zero ..
    · have n := B.fan_spray hk H m
      rw [← B.garden.cane_rinse
        ((H.active (fan_present z)).1.trans (hk.trans (arm_shelves _)))
        (n.allowed i (fanDC_ne z)), rinse_fan]
      exact n.cane i
  stored m i u hn := (B.fan_spray hk H m).stored i u (right_ne_zero_of_smul hn)
  support m i hn :=
    let ⟨e, l, z⟩ := H.active (fan_present hn)
    ⟨e, l, z, (B.fan_spray hk H m).allowed i (fanDC_ne hn)⟩
  sym m i u := (B.frameD.scan_sym (H.sym m) i u).smul _
  real m i := by
    have t (u) : Twin (c.fan s v h m i u) (c.fan s v h m.flip (-i) u) :=
      B.frameD.scan_twin (twin_bar.mp (H.real m)) i u
    rw [twin_bar]
    intro u j
    rw [fanDC, fanDC, map_smul, map_smul (tap j), smul_eq_mul, smul_eq_mul, map_mul, KC.conj_phase,
      t u j, Ink.word_flip, v.dc_neg, neg_mul]
  sparse := H.sparse.mono fun m hm => funext fun i =>
    by_contra fun n => fan_present n hm

omit H

/-- High loader operations. -/
theorem cellar : c.Cellar s v r k where
  stub := B.cargo_stub
  diff h h' hw lo cap := B.cargo_diff lo cap hw h h'
  wrap := B.wrapped hk
  openBox hg hs he hp :=
    let ⟨_, H⟩ := B.sheaf hk hg hs he hp
    ⟨_, B.fan_trellis hk H, B.fan_price hk H, fun _ => B.fan_exact hk H⟩
  yard := B.yard hk
  fitting := B.fitting
  exit := B.exit_voucher

end Batch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
