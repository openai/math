module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Block.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Mast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Shannon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Basin of a classical wire

Base ambient Neb for the alphabet X, with its anchor line. Before imposing
parallel-set and replica conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad

open H.Row CAT _root_.Filter Filter Topology

namespace Place

variable (p : Place) (X : Type) [Finite X]

theorem tendsto_rate_reg :
    Tendsto (p.rateSeq (p.reg X)) p.u (𝓝 (Info.bits X)) := by
  rw [← one_mul (Info.bits X)]
  refine (p.tendsto_scale_card_copy.mul_const (Info.bits X)).congr (fun i => ?_)
  simp [Info.bits, rateSeq, Shape.dim, reg, Block.card_reg, Real.log_pow, mul_assoc]

theorem rated_reg : p.Rated (p.reg X) :=
  .of_tendsto (p.tendsto_rate_reg X)

@[simp] theorem rate_reg : p.rate (p.reg X) = Info.bits X :=
  rate_eq (p.tendsto_rate_reg X)

end Place

namespace World

variable (S : World) (X : Type) [Finite X]

/-- Register of copies for alphabet X. -/
abbrev fullReg := S.a.reg X

theorem rated_fullReg : S.a.Rated (S.fullReg X) :=
  S.a.rated_reg X

theorem rate_fullReg : S.a.rate (S.fullReg X) = Info.bits X :=
  S.a.rate_reg X

variable [Nonempty X]

abbrev bank := S.mast (S.fullReg X) 0

/-- Classical ambient for X (before imposing IID and parallel). -/
abbrev Basin := S.Neb (S.bank X)

/-- Classical line upstairs in the basin. -/
abbrev anchor : Axis (S.Basin X) := S.pole (S.fullReg X)

theorem val_anchor (t : ℝ) :
    (S.anchor X t).val = S.mast (S.fullReg X) t := rfl

theorem speed_anchor : (S.anchor X).speed = √(Info.bits X) := by
  rw [anchor, speed_pole, rate_fullReg]

theorem speed_anchor_sq : (S.anchor X).speed ^ 2 = Info.bits X := by
  rw [anchor, speed_pole_sq, rate_fullReg]

variable {S X} {Y : Type} [Finite Y] [Nonempty Y]

def Space.IID (x : S.Space (S.fullReg X)) : Prop :=
  ∀ k, Block.twinSwap S.a.lam X k ◂ₛ (x ⊗ₛ x) = x ⊗ₛ x

namespace Neb

variable (x : S.Basin X) (y : S.Basin Y)

/-- Tensor from X, Y into X × Y in the ambient. -/
def pairUp : S.Basin (X × Y) :=
  (x.merge (S.rated_fullReg X) (S.rated_fullReg Y) y).spin (Block.join S.a.lam X Y)

@[simp] theorem val_pairUp :
    (x.pairUp y).val = Block.join S.a.lam X Y ◂ₛ (x.val ⊗ₛ y.val) := by
  rw [pairUp, val_spin, val_merge]

theorem isTensor_pairUp : IsTensor (pairUp (S := S) (X := X) (Y := Y)) := by
  refine ⟨fun x y x' y' => ?_⟩
  rw [pairUp, pairUp, dist_spin, (isTensor_merge ..).dist_sq]

theorem pairUp_anchor (t : ℝ) :
    (S.anchor X t).pairUp (S.anchor Y t) = S.anchor (X × Y) t := by
  rw [pairUp, merge_pole, spin_pole]

theorem pairUp_par :
    x.pairUp y ∈ (S.anchor (X × Y)).par ↔ x ∈ (S.anchor X).par ∧ y ∈ (S.anchor Y).par :=
  isTensor_pairUp.par_iff pairUp_anchor x y

/-- The square, in the Port of a doubled register. -/
def mirror : S.Port (S.fullReg X * S.fullReg X) :=
  x.merge (S.rated_fullReg X) (S.rated_fullReg X) x

@[simp] theorem val_mirror : x.mirror.val = x.val ⊗ₛ x.val :=
  val_merge ..

theorem mirror_anchor (t : ℝ) : (S.anchor X t).mirror = S.pole _ t :=
  merge_pole ..

theorem mirror_mix (t : ℝ) (x' : S.Basin X) :
    (mix t x x').mirror = mix t x.mirror x'.mirror :=
  (isTensor_merge ..).map_mix ..

theorem dist_mirror (x' : S.Basin X) :
    dist x.mirror x'.mirror = √2 * dist x x' := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mirror, mirror, (isTensor_merge ..).dist_sq, mul_pow, Real.sq_sqrt (by norm_num), two_mul]

theorem lipschitz_mirror : LipschitzWith ⟨√2, by positivity⟩ (mirror (S := S) (X := X)) :=
  .of_dist_le_mul (fun _ _ => (dist_mirror ..).le)

theorem iid_iff :
    x.val.IID ↔ ∀ k, x.mirror.spin (Block.twinSwap S.a.lam X k) = x.mirror := by
  simp only [Neb.ext_iff, val_spin, val_mirror]
  rfl

end Neb

open Neb

variable (S X)

theorem anchor_iid (t : ℝ) : (S.anchor X t).val.IID := by
  rw [iid_iff, mirror_anchor]
  exact fun _ => spin_pole ..

theorem isClosed_iid :
    IsClosed {x : S.Basin X | x.val.IID} := by
  simp only [iid_iff, _root_.Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_eq
    ((isometry_spin _).continuous.comp lipschitz_mirror.continuous)
    lipschitz_mirror.continuous)

theorem mixClosed_iid :
    MixClosed {x : S.Basin X | x.val.IID} := by
  refine ⟨fun t _ x y hx hy => (iid_iff _).mpr (fun k => ?_)⟩
  rw [mirror_mix, (isometry_spin _).catMix, x.iid_iff.mp hx k, y.iid_iff.mp hy k]

end World
end BSD.Ad

/-!
# Replica squares: tensoriality

The replica condition is stable under letterwise relabeling; for product
it is necessary and sufficient that both factors satisfy it.
-/

namespace BSD.Ad.World

open H.Row CAT Block

variable {S : World} {X Y : Type} [Finite X] [Finite Y]
variable [Nonempty X] [Nonempty Y]

namespace Space

variable (x : S.Space (S.fullReg X)) (y : S.Space (S.fullReg Y))
variable (r : ∀ i, Equiv.Perm (Pos (S.a.lam i)))

theorem shuffle_letters (e : X ≃ Y) (x' : S.Space (S.fullReg X)) :
    shuffle S.a.lam Y r ◂ₛ (letters S.a.lam e ◂ₛ x ⊗ₛ letters S.a.lam e ◂ₛ x') =
      (letters S.a.lam e).mul (letters S.a.lam e) ◂ₛ shuffle S.a.lam X r ◂ₛ (x ⊗ₛ x') := by
  dance
  intro i a b
  exact shuffle_map S.a.lam r i (a,b) e

theorem IID.letters {x : S.Space (S.fullReg X)} (h : x.IID) (e : X ≃ Y) :
    (letters S.a.lam e ◂ₛ x).IID := by
  intro k
  rw [twinSwap, shuffle_letters]
  change _ ◂ₛ twinSwap S.a.lam X k ◂ₛ (x ⊗ₛ x) = _
  rw [h k, perm_mul]

theorem letters_iid_iff (e : X ≃ Y) :
    (letters S.a.lam e ◂ₛ x).IID ↔ x.IID := by
  refine ⟨fun h => ?_, fun h => h.letters _⟩
  have := h.letters e.symm
  rwa [← letters_symm, perm_symm_perm] at this

end Space

variable (S X Y) in
/-- Unjoin registers across a replica pair, then braid. -/
def unjoinPair : Reindex
    (S.fullReg (X × Y) * S.fullReg (X × Y))
    (S.fullReg X * S.fullReg X * (S.fullReg Y * S.fullReg Y)) :=
  ((join S.a.lam X Y).symm.mul (join S.a.lam X Y).symm).trans
    (braid _ _ _ _)

namespace Space

variable (x : S.Space (S.fullReg X)) (y : S.Space (S.fullReg Y))

theorem unjoinPair_pair (x' : S.Space (S.fullReg X)) (y' : S.Space (S.fullReg Y)) :
    S.unjoinPair X Y ◂ₛ (join S.a.lam X Y ◂ₛ (x ⊗ₛ y) ⊗ₛ
      join S.a.lam X Y ◂ₛ (x' ⊗ₛ y')) =
      x ⊗ₛ x' ⊗ₛ (y ⊗ₛ y') := by
  dance
  intros; rfl

theorem unjoinPair_shuffle (r : ∀ i, Equiv.Perm (Pos (S.a.lam i)))
    (z : S.Space (S.fullReg (X × Y) * S.fullReg (X × Y))) :
    S.unjoinPair X Y ◂ₛ shuffle S.a.lam (X × Y) r ◂ₛ z =
      (shuffle S.a.lam X r).mul (shuffle S.a.lam Y r) ◂ₛ S.unjoinPair X Y ◂ₛ z := by
  dance
  intro i a
  exact Prod.ext (shuffle_map S.a.lam r i a Prod.fst).symm
    (shuffle_map S.a.lam r i a Prod.snd).symm

theorem fixed_join_pair_iff (r : ∀ i, Equiv.Perm (Pos (S.a.lam i))) :
    let z := join S.a.lam X Y ◂ₛ (x ⊗ₛ y)
    shuffle S.a.lam (X × Y) r ◂ₛ (z ⊗ₛ z) = z ⊗ₛ z ↔
      shuffle S.a.lam X r ◂ₛ (x ⊗ₛ x) = x ⊗ₛ x ∧ shuffle S.a.lam Y r ◂ₛ (y ⊗ₛ y) = y ⊗ₛ y := by
  dsimp only
  rw [← (isometry_perm (S := S) (S.unjoinPair X Y)).injective.eq_iff,
    unjoinPair_shuffle, unjoinPair_pair, perm_mul, ten_eq_ten]

theorem join_iid_iff :
    (join S.a.lam X Y ◂ₛ (x ⊗ₛ y)).IID ↔ x.IID ∧ y.IID := by
  rw [IID, IID, IID, ← forall_and]
  exact forall_congr' fun _ => fixed_join_pair_iff x y _

end Space

theorem Neb.pairUp_iid_iff (x : S.Basin X) (y : S.Basin Y) :
    (x.pairUp y).val.IID ↔ x.val.IID ∧ y.val.IID := by
  rw [val_pairUp, Space.join_iid_iff]

end BSD.Ad.World


namespace BSD.Ad.World

open H.Row CAT

variable (S : World) (X : Type) [Finite X] [Nonempty X]

/-- The Sky condition: in the parallel set, and replica stable. -/
def firmament : Set (S.Basin X) :=
  (S.anchor X).par ∩ {x | x.val.IID}

theorem mem_firmament (x : S.Basin X) :
    x ∈ S.firmament X ↔ x ∈ (S.anchor X).par ∧ x.val.IID :=
  Iff.rfl

instance : IsClosed (S.firmament X) :=
  IsClosed.inter (s₁ := (S.anchor X).par) inferInstance (S.isClosed_iid X)

instance : MixClosed (S.firmament X) :=
  MixClosed.inter (s := (S.anchor X).par) inferInstance (S.mixClosed_iid X)

/-- The classical ambient over alphabet X. -/
def Sky : Type 1 := S.firmament X

namespace Sky

instance : MetricSpace (S.Sky X) := inferInstanceAs (MetricSpace (S.firmament X))

instance : CompleteSpace (S.Sky X) := inferInstanceAs (CompleteSpace (S.firmament X))

instance : CAT0 (S.Sky X) := inferInstanceAs (CAT0 (S.firmament X))

variable {S X}

/-- Forgetful map. -/
def neb (x : S.Sky X) : S.Basin X := x.val

/-- Underlying point in stabilized space. -/
abbrev space (x : S.Sky X) : S.Space (S.fullReg X) := x.neb.val

theorem mem (x : S.Sky X) : x.neb ∈ S.firmament X := x.property

theorem parallel (x : S.Sky X) : x.neb ∈ (S.anchor X).par := x.mem.1

theorem iid (x : S.Sky X) : x.space.IID := x.mem.2

/-- Construct from parallel + IID. -/
def mk (x : S.Basin X) (h : x ∈ (S.anchor X).par) (g : x.val.IID) :
    S.Sky X :=
  ⟨x,h,g⟩

@[simp] theorem neb_mk (x : S.Basin X) (h g) : (mk x h g).neb = x := rfl

theorem isometry_neb : Isometry (neb (S := S) (X := X)) :=
  fun _ _ => rfl

theorem isometry_space : Isometry (space (S := S) (X := X)) :=
  Neb.isometry_val.comp isometry_neb

@[simp] theorem dist_neb (x y : S.Sky X) : dist x.neb y.neb = dist x y := rfl

@[simp] theorem space_def (x : S.Sky X) : x.space = x.neb.val := rfl

theorem ext_neb {x y : S.Sky X} (h : x.neb = y.neb) : x = y :=
  isometry_neb.injective h

@[ext] theorem ext {x y : S.Sky X} (h : x.space = y.space) : x = y :=
  isometry_space.injective h

end Sky

/-- Line of beacons, one at each real temperature. -/
def beacon : Axis (S.Sky X) where
  atTime t := .mk _ ((S.anchor X).mem t) (S.anchor_iid X t)
  speed := (S.anchor X).speed
  dist_eq := (S.anchor X).dist_eq

@[simp] theorem neb_beacon (t : ℝ) : (S.beacon X t).neb = S.anchor X t := rfl

theorem speed_beacon : (S.beacon X).speed = √(Info.bits X) :=
  S.speed_anchor X

theorem speed_beacon_sq : (S.beacon X).speed ^ 2 = Info.bits X :=
  S.speed_anchor_sq X

instance : Nonempty (S.Sky X) := ⟨S.beacon X 0⟩

@[simp] theorem beacon_par (x : S.Sky X) : x ∈ (S.beacon X).par :=
  ((S.beacon X).isometry_par (S.anchor X) Sky.isometry_neb (S.neb_beacon X) x).mp x.parallel

/-- Specification of operations (we seal the values, to keep conversion costs low). -/
structure SkyKit where
  central (S : World) (X : Type) [Finite X] [Nonempty X] : Splitter (S.Sky X)
  central_dir (S : World) (X : Type) [Finite X] [Nonempty X] : (central S X).dir = (S.beacon X).pos
  central_rev (S : World) (X : Type) [Finite X] [Nonempty X] : (central S X).rev.dir = (S.beacon X).neg
  ten {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (x : S.Sky X) (y : S.Sky Y) : S.Sky (X × Y)
  neb_ten {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (x : S.Sky X) (y : S.Sky Y) : (ten x y).neb = x.neb.pairUp y.neb
  perm {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (e : X ≃ Y) (x : S.Sky X) : S.Sky Y
  neb_perm {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (e : X ≃ Y) (x : S.Sky X) : (perm e x).neb = x.neb.spin (Block.letters S.a.lam e)

opaque skyKit : SkyKit := {
  central S X _ _ := .ofInverse (S.beacon X).pos (S.beacon X).neg
    (fun x _ => (S.beacon X).pos_neg (S.beacon_par X x))
  central_dir _ _ _ _ := Splitter.ofInverse_dir ..
  central_rev _ _ _ _ := Splitter.ofInverse_rev_dir ..
  ten x y := .mk (x.neb.pairUp y.neb)
    ((Neb.pairUp_par ..).mpr ⟨x.parallel,y.parallel⟩)
    ((Neb.pairUp_iid_iff ..).mpr ⟨x.iid,y.iid⟩)
  neb_ten _ _ := rfl
  perm {S} {_ _} _ _ _ _ e x := .mk (x.neb.spin (Block.letters S.a.lam e))
    ((Neb.spin_par ..).mpr x.parallel) (by rw [Neb.val_spin]; exact x.iid.letters e)
  neb_perm _ _ := rfl
}

/-- The central splitting. -/
def central : Splitter (S.Sky X) := skyKit.central S X

theorem central_dir : (S.central X).dir = (S.beacon X).pos := skyKit.central_dir S X

theorem central_rev_dir : (S.central X).rev.dir = (S.beacon X).neg := skyKit.central_rev S X

namespace Sky

variable {S X} {Y : Type} [Finite Y] [Nonempty Y]

/-- Tensor of classical points. -/
def ten (x : S.Sky X) (y : S.Sky Y) : S.Sky (X × Y) :=
  skyKit.ten x y

/-- Letterwise relabeling. -/
def perm (e : X ≃ Y) (x : S.Sky X) : S.Sky Y :=
  skyKit.perm e x

@[simp] theorem neb_ten (x : S.Sky X) (y : S.Sky Y) :
    (x ⊗ₛ y).neb = x.neb.pairUp y.neb :=
  skyKit.neb_ten x y

@[simp] theorem neb_perm (e : X ≃ Y) (x : S.Sky X) :
    (e ◂ₛ x).neb = x.neb.spin (Block.letters S.a.lam e) :=
  skyKit.neb_perm e x

/-- Shift by the central splitting. -/
def shift (t : ℝ) (x : S.Sky X) : S.Sky X :=
  (S.central X).shift t x

/-- Longitudinal coordinate, or length. -/
def len (x : S.Sky X) : ℝ :=
  (S.central X).coord (S.beacon X 0) x

end Sky
end BSD.Ad.World

end OAI.NumberTheory.BirchSwinnertonDyer
