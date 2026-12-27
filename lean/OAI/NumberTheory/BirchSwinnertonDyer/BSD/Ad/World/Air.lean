module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb.Neb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDBlock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Active systems

The stabilized slot spaces in finite-bottom calibration. We work over a
fixed world; both types below are aliases for `Neb` at basepoint 0.
No replica-stability condition. Metric is in D units.

* `Air` indexed by slots, with operations adjusting automatically for
  the basepoint. Embedding `S.air` of `Core` (factor μ).
* `Flight` indexed by alphabets (`fullReg`), with tensor and permutation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row CAT _root_.Filter Filter Topology RS

def Air (S : World) (A : Slot) [Live A] := S.Neb (0 : S.Space A)

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

namespace Air

instance : MetricSpace (S.Air A) := show MetricSpace (S.Neb _) from inferInstance
instance : CompleteSpace (S.Air A) := show CompleteSpace (S.Neb _) from inferInstance
instance : CAT0 (S.Air A) := show CAT0 (S.Neb _) from inferInstance
instance : WSpace (S.Air A) := show WSpace (S.Neb _) from inferInstance
instance : Zero (S.Air A) := ⟨Space.center _⟩
instance : Inhabited (S.Air A) := ⟨0⟩

def neb (x : S.Air A) : S.Neb (0 : S.Space A) := x

-- x.val is Neb.val projection

@[ext] lemma ext {x y : S.Air A} (e : x.val = y.val) : x = y :=
  Neb.ext e

lemma isometry_val : Isometry (fun x : S.Air A => x.val) :=
  fun _ _ => rfl

@[simp] lemma val_zero : (0 : S.Air A).val = 0 := rfl

def ten (x : S.Air A) (y : S.Air B) : S.Air (A*B) :=
  (x.neb ⊗ₛ y.neb).rebase (by simp)

@[simp] lemma val_ten (x : S.Air A) (y : S.Air B) :
    (x ⊗ₛ y).val = x.val ⊗ₛ y.val := rfl

end Air

/-- Constant representatives. -/
def air (S : World) {A : Slot} [Live A] (x : Core S.e A) : S.Air A :=
  ⟨S.bare (fun _ => x), S.same_bare _ (Eventually.of_forall fun _ => le_rfl)⟩

@[simp] lemma val_air (x : Core S.e A) :
    (S.air x).val = S.bare (fun _ => x) := rfl

@[simp] lemma air_zero : S.air (0 : Core S.e A) = 0 := rfl

lemma air_rep (x : Core S.e A) (w : S.Layout) :
    (S.air x).val.Rep w (fun n => x ⊗ₛ w.seat n) := S.bare_rep ..

lemma dist_air (x y : Core S.e A) :
    dist (S.air x) (S.air y) = S.μ * dist x y := by
  apply tendsto_nhds_unique ((air_rep x default).dist_lim (air_rep y _))
  simp

lemma air_ten (x : Core S.e A) (y : Core S.e B) :
    S.air (x ⊗ₛ y) = S.air x ⊗ₛ S.air y :=
  Air.ext (S.ten_bare ..).symm

namespace Air

lemma same_act (g : Gate S.e A B) :
    ((0 : S.Space A).act (fun _ => g)).Same 0 := by
  rw [←Space.bare_zero, act_bare]
  exact (S.air _).same

def act (g : Gate S.e A B) (x : S.Air A) : S.Air B :=
  (x.neb.act (fun _ => g)).rebase (same_act g)

def perm (r : Reindex A B) (x : S.Air A) : S.Air B := x.act (.perm r)

variable (g : Gate S.e A B) (r : Reindex A B) (x : S.Air A) (y : S.Air B)

@[simp] lemma val_act : (x.act g).val = x.val.act (fun _ => g) := rfl
@[simp] lemma val_perm : (r ◂ₛ x).val = r ◂ₛ x.val := rfl

lemma isometry_act : Isometry (act g) := fun _ _ => Space.edist_act ..
lemma isometry_perm : Isometry (perm (S:=S) r) := fun _ _ => Space.edist_perm ..

@[simp] lemma dist_act (x' : S.Air A) : dist (x.act g) (x'.act g) = dist x x' :=
  (isometry_act g).dist_eq ..

@[simp] lemma dist_perm (x' : S.Air A) : dist (r ◂ₛ x) (r ◂ₛ x') = dist x x' :=
  (isometry_perm r).dist_eq ..

lemma dist_sq_ten (x' : S.Air A) (y' : S.Air B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  Neb.dist_sq_ten x.neb y.neb x'.neb y'.neb

lemma isTensor : IsTensor (ten (S:=S) (A:=A) (B:=B)) := ⟨dist_sq_ten⟩

@[simp] lemma dist_ten_left (y' : S.Air B) : dist (x ⊗ₛ y) (x ⊗ₛ y') = dist y y' :=
  (isTensor.isometry_right x).dist_eq ..

@[simp] lemma dist_ten_right (x' : S.Air A) : dist (x ⊗ₛ y) (x' ⊗ₛ y) = dist x x' :=
  (isTensor.isometry_left y).dist_eq ..

@[simp] lemma act_refl : x.act (.refl A) = x := ext (Space.act_refl _)

lemma act_trans (h : Gate S.e B C) :
    x.act (g.trans h) = (x.act g).act h := ext (Space.act_trans ..)

@[simp] lemma act_symm_act : (x.act g).act g.symm = x := by simp [←act_trans]
@[simp] lemma act_act_symm : (y.act g.symm).act g = y := by simp [←act_trans]

@[simp] lemma perm_refl : (.refl A) ◂ₛ x = x := ext (Space.perm_refl _)

lemma perm_trans (s : Reindex B C) :
    r.trans s ◂ₛ x = s ◂ₛ r ◂ₛ x := ext (Space.perm_trans ..)

@[simp] lemma perm_symm_perm : r.symm ◂ₛ r ◂ₛ x = x := ext (Space.perm_symm_perm ..)
@[simp] lemma perm_perm_symm : r ◂ₛ r.symm ◂ₛ y = y := ext (Space.perm_perm_symm ..)

@[simp] lemma perm_zero : r ◂ₛ (0 : S.Air A) = 0 := ext (Space.perm_zero ..)

@[simp] lemma ten_zero_zero : (0 : S.Air A) ⊗ₛ (0 : S.Air B) = 0 :=
  ext Space.ten_zero_zero

lemma act_kron (h : Gate S.e C D) (z : S.Air C) :
    (x ⊗ₛ z).act (g.kron h) = x.act g ⊗ₛ z.act h :=
  ext (Space.act_kron ..)

lemma perm_mul (s : Reindex C D) (z : S.Air C) :
    r.mul s ◂ₛ (x ⊗ₛ z) = r ◂ₛ x ⊗ₛ s ◂ₛ z :=
  ext (Space.perm_mul ..)

lemma ten_assoc (z : S.Air C) :
    (.assoc A B C) ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (y ⊗ₛ z) :=
  ext (Space.ten_assoc ..)

lemma ten_swap : (.swap A B) ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x :=
  ext (Space.ten_swap ..)

lemma ten_unitL : (.unitL A) ◂ₛ ((0 : S.Air 1) ⊗ₛ x) = x :=
  ext (Space.ten_unitL _)

lemma ten_unitR : (.unitR A) ◂ₛ (x ⊗ₛ (0 : S.Air 1)) = x :=
  ext (Space.ten_unitR _)

instance : Subsingleton (S.Air 1) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _)⟩

/-! ### W laws -/

variable {M : Type} [MetricSpace M] [Surface M] [GoodMetric M]
  [CompactSpace M] [ConnectedSpace M]
  {ι : Type} [Finite ι] [Nonempty ι]

lemma j_act (H : Config M ι) (p : ι → S.Air A) :
    W.j H (fun i => (p i).act g) = W.j H p :=
  (Neb.j_rebase H (same_act g) _).trans (Neb.j_act H _ (fun i => (p i).neb))

lemma j_perm (H : Config M ι) (p : ι → S.Air A) :
    W.j H (fun i => r ◂ₛ p i) = W.j H p :=
  j_act ..

lemma j_ten (H : Config M ι) (p : ι → S.Air A) (q : ι → S.Air B) :
    W.j H (fun i => p i ⊗ₛ q i) = W.j H p + W.j H q :=
  (Neb.j_rebase H _ _).trans (Neb.preserves_ten.j_eq (fun _ _ _ _ => Neb.dist_sq_ten ..)
    H (fun i => (p i).neb) (fun i => (q i).neb))

lemma j_lim (H : Config M ι) (p : ι → S.Air A) {w : S.Layout} {a : ι → w.Shot A}
    (ha : ∀ i, (p i).val.Rep w (a i)) :
    Tendsto (fun n => S.μ^2 * Core.fee H (fun i => a i n)) deep (𝓝 (W.j H p)) :=
  Neb.j_lim H (x:=fun i => (p i).neb) ha

end Air

def airSystem (S : World) : Dance.System Dance.registers where
  Pt r := S.Air r.X
  ten := Air.ten
  put := Air.perm
  unit := (0 : S.Air 1)
  put_id := Air.perm_refl
  put_put _ _ _ := (Air.perm_trans ..).symm
  natural _ _ _ _ := Air.perm_mul ..
  assoc := Air.ten_assoc
  swap := Air.ten_swap
  left := Air.ten_unitL

instance : Dance.Chart (S.Air A) S.airSystem ⟨A⟩ where check := rfl

lemma air_act (g : Gate S.e A B) (x : Core S.e A) :
    S.air (x.act g) = (S.air x).act g :=
  Air.ext (S.act_bare ..).symm

lemma air_perm (r : Reindex A B) (x : Core S.e A) :
    S.air (r ◂ₛ x) = r ◂ₛ S.air x :=
  air_act ..

lemma air_injective : Function.Injective (S.air (A:=A)) := by
  intro x y h
  rw [←dist_eq_zero, dist_air, mul_eq_zero] at h
  exact dist_eq_zero.mp (h.resolve_left S.μ_pos.ne')

/-! ## Alphabet-indexed version -/

def Flight (S : World) (X : Type) [Finite X] [Nonempty X] := S.Air (S.a.reg X)

variable {X Y Z T : Type}
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] [Finite T] [Nonempty T]

namespace Flight

instance : MetricSpace (S.Flight X) := show MetricSpace (S.Air _) from inferInstance
instance : CompleteSpace (S.Flight X) := show CompleteSpace (S.Air _) from inferInstance
instance : CAT0 (S.Flight X) := show CAT0 (S.Air _) from inferInstance
instance : WSpace (S.Flight X) := show WSpace (S.Air _) from inferInstance
instance : Zero (S.Flight X) := show Zero (S.Air _) from inferInstance
instance : Inhabited (S.Flight X) := ⟨0⟩

def air (x : S.Flight X) : S.Air (S.a.reg X) := x

@[ext] lemma ext {x y : S.Flight X} (e : x.val = y.val) : x = y := Neb.ext e

def ten (x : S.Flight X) (y : S.Flight Y) : S.Flight (X × Y) :=
  Block.join S.a.lam X Y ◂ₛ (x.air ⊗ₛ y.air)

def perm (e : X ≃ Y) (x : S.Flight X) : S.Flight Y :=
  Block.letters S.a.lam e ◂ₛ x.air

lemma air_injective : Function.Injective (air (S:=S) (X:=X)) := fun _ _ h => h

lemma isometry_air : Isometry (air (S:=S) (X:=X)) := fun _ _ => rfl

lemma isometry_val : Isometry (fun x : S.Flight X => x.val) :=
  fun _ _ => rfl

variable (e : X ≃ Y) (x : S.Flight X) (y : S.Flight Y) (x' : S.Flight X) (y' : S.Flight Y)

@[simp] lemma dist_air : dist x.air x'.air = dist x x' := rfl

@[simp] lemma air_zero : (0 : S.Flight X).air = 0 := rfl
@[simp] lemma air_ten : (x ⊗ₛ y).air = Block.join S.a.lam X Y ◂ₛ (x.air ⊗ₛ y.air) := rfl
@[simp] lemma air_perm : (e ◂ₛ x).air = Block.letters S.a.lam e ◂ₛ x.air := rfl

@[simp] lemma val_zero : (0 : S.Flight X).val = 0 := rfl
@[simp] lemma val_ten : (x ⊗ₛ y).val = Block.join S.a.lam X Y ◂ₛ (x.val ⊗ₛ y.val) := rfl
@[simp] lemma val_perm : (e ◂ₛ x).val = Block.letters S.a.lam e ◂ₛ x.val := rfl
@[simp] lemma val_air : x.air.val = x.val := rfl

lemma dist_sq_ten :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [← dist_air, air_ten, air_ten, Air.dist_perm, Air.dist_sq_ten]; rfl

lemma isTensor : IsTensor (ten (S:=S) (X:=X) (Y:=Y)) := ⟨dist_sq_ten⟩

@[simp] lemma dist_ten_left : dist (x ⊗ₛ y) (x ⊗ₛ y') = dist y y' :=
  (isTensor.isometry_right x).dist_eq ..

@[simp] lemma dist_ten_right : dist (x ⊗ₛ y) (x' ⊗ₛ y) = dist x x' :=
  (isTensor.isometry_left y).dist_eq ..

lemma isometry_perm : Isometry (perm (S:=S) e) :=
  Air.isometry_perm _

@[simp] lemma dist_perm : dist (e ◂ₛ x) (e ◂ₛ x') = dist x x' :=
  (isometry_perm e).dist_eq ..

@[simp] lemma ten_zero_zero : (0 : S.Flight X) ⊗ₛ (0 : S.Flight Y) = 0 :=
  air_injective (by simp)

@[simp] lemma perm_zero : e ◂ₛ (0 : S.Flight X) = 0 := air_injective (by simp)

@[simp] lemma perm_refl : Equiv.refl X ◂ₛ x = x :=
  Air.perm_refl x.air

lemma perm_trans (f : Y ≃ Z) :
    e.trans f ◂ₛ x = f ◂ₛ e ◂ₛ x :=
  Air.perm_trans (Block.letters _ e) x.air (Block.letters _ f)

@[simp] lemma perm_symm_perm : e.symm ◂ₛ e ◂ₛ x = x := by simp [←perm_trans]

@[simp] lemma perm_perm_symm : e ◂ₛ e.symm ◂ₛ y = y := by simp [←perm_trans]

-- As for Sky:
theorem ten_eq_ten {x x' : S.Flight X} {y y' : S.Flight Y} :
    x ⊗ₛ y = x' ⊗ₛ y' ↔ x = x' ∧ y = y' :=
  ⟨isTensor.injective, fun h => by rw [h.1, h.2]⟩

theorem ten_swap :
    Equiv.prodComm X Y ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x := by
  ext
  simp only [val_perm, val_ten]
  dance
  intros; rfl

theorem ten_assoc (z : S.Flight Z) :
    Equiv.prodAssoc X Y Z ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (y ⊗ₛ z) := by
  ext
  simp only [val_perm, val_ten]
  dance
  intros; rfl

theorem perm_prodCongr (e : X ≃ Z) (f : Y ≃ T) (x : S.Flight X) (y : S.Flight Y) :
    e.prodCongr f ◂ₛ (x ⊗ₛ y) = e ◂ₛ x ⊗ₛ f ◂ₛ y := by
  ext
  simp only [val_perm, val_ten]
  dance
  intros; rfl

instance [Subsingleton X] : Subsingleton (S.Flight X) where
  allEq x y := by
    have h := x.ten_swap y
    have c : Equiv.prodComm X X = Equiv.refl _ := Equiv.ext fun _ => Subsingleton.elim ..
    rw [c, perm_refl, ten_eq_ten] at h
    exact h.1

@[simp] theorem ten_unique_left [Unique X] :
    Equiv.uniqueProd Y X ◂ₛ (x ⊗ₛ y) = y := by
  let e : Reindex (S.a.reg X) 1 :=
    fun i => Equiv.equivPUnit (S.a.Copy i → X)
  have h : x.val = e.symm ◂ₛ (0 : S.Space 1) := by
    apply (Space.isometry_perm e).injective
    exact Subsingleton.elim ..
  ext
  rw [val_perm, val_ten, h]
  dance
  intros; rfl

@[simp] theorem ten_unique_right [Unique Y] :
    Equiv.prodUnique X Y ◂ₛ (x ⊗ₛ y) = x := by
  rw [show Equiv.prodUnique X Y = (Equiv.prodComm X Y).trans (Equiv.uniqueProd X Y)
        from Equiv.ext fun _ => rfl,
      perm_trans, ten_swap, ten_unique_left]

variable {M : Type} [MetricSpace M] [Surface M] [GoodMetric M]
  [CompactSpace M] [ConnectedSpace M]
  {ι : Type} [Finite ι] [Nonempty ι]

lemma j_air (H : Config M ι) (p : ι → S.Flight X) :
    W.j H (fun i => (p i).air) = W.j H p := rfl

lemma j_perm (H : Config M ι) (p : ι → S.Flight X) :
    W.j H (fun i => e ◂ₛ p i) = W.j H p :=
  Air.j_perm _ H (fun i => (p i).air)

lemma j_ten (H : Config M ι) (p : ι → S.Flight X) (q : ι → S.Flight Y) :
    W.j H (fun i => p i ⊗ₛ q i) = W.j H p + W.j H q := by
  rw [← j_air]
  simp only [air_ten, Air.j_perm, Air.j_ten, j_air]

end Flight

def flightSystem (S : World) : Dance.System Dance.letters where
  Pt a := S.Flight a.X
  unit := (0 : S.Flight Unit)
  put := Flight.perm
  ten := Flight.ten
  put_id := Flight.perm_refl
  put_put _ _ _ := (Flight.perm_trans ..).symm
  natural _ _ _ _ := Flight.perm_prodCongr ..
  assoc := Flight.ten_assoc
  swap := Flight.ten_swap
  left x := Flight.ten_unique_left 0 x

instance : Dance.Chart (S.Flight X) S.flightSystem ⟨X⟩ where check := rfl

/-- Constant representatives as alphabet states. -/
def flight (S : World) {X : Type} [Finite X] [Nonempty X]
    (x : Core S.e (S.a.reg X)) : S.Flight X := S.air x

variable (x x' : Core S.e (S.a.reg X)) (y : Core S.e (S.a.reg Y))

@[simp] lemma air_flight : (S.flight x).air = S.air x := rfl
@[simp] lemma val_flight : (S.flight x).val = S.bare (fun _ => x) := rfl
@[simp] lemma flight_zero : S.flight (X:=X) 0 = 0 := rfl

lemma dist_flight : dist (S.flight x) (S.flight x') = S.μ * dist x x' := dist_air ..

lemma ten_flight :
    S.flight x ⊗ₛ S.flight y = S.flight (Block.join S.a.lam X Y ◂ₛ (x ⊗ₛ y)) := by
  apply Flight.air_injective
  rw [Flight.air_ten, air_flight, air_flight, air_flight, air_perm, air_ten]

lemma perm_flight (e : X ≃ Y) :
    e ◂ₛ S.flight x = S.flight (Block.letters S.a.lam e ◂ₛ x) :=
  (air_perm (Block.letters _ e) x).symm

lemma flight_injective : Function.Injective (S.flight (X:=X)) := air_injective

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
