module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDTiny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H.Row CAT Block

variable {S : World} {X Y Z T : Type} [Finite X] [Nonempty X]
  [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] [Finite T] [Nonempty T]

namespace Sky

theorem space_perm (e : X ≃ Y) (x : S.Sky X) :
    (e ◂ₛ x).space = letters S.a.lam e ◂ₛ x.space := by simp

theorem space_ten (x : S.Sky X) (y : S.Sky Y) :
    (x ⊗ₛ y).space = join S.a.lam X Y ◂ₛ (x.space ⊗ₛ y.space) := by simp

theorem isometry_perm (e : X ≃ Y) : Isometry (perm (S := S) e) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [← dist_neb, neb_perm, neb_perm, Neb.dist_spin, dist_neb]

@[simp] theorem dist_perm (e : X ≃ Y) (x x' : S.Sky X) :
    dist (e ◂ₛ x) (e ◂ₛ x') = dist x x' :=
  (isometry_perm e).dist_eq ..

/-- For distance identities via coherence. -/
theorem dist_congr (e : X ≃ Y) {x x' : S.Sky X} {y y' : S.Sky Y}
    (h : e ◂ₛ x = y) (h' : e ◂ₛ x' = y') : dist x x' = dist y y' := by
  rw [← h, ← h', dist_perm]

theorem perm_inj (e : X ≃ Y) {x x' : S.Sky X} :
    e ◂ₛ x = e ◂ₛ x' ↔ x = x' :=
  (isometry_perm e).injective.eq_iff

@[simp] theorem perm_refl (x : S.Sky X) : Equiv.refl X ◂ₛ x = x := by
  ext
  rw [space_perm]
  dance
  intros; rfl

theorem perm_trans (e : X ≃ Y) (f : Y ≃ Z) (x : S.Sky X) :
    e.trans f ◂ₛ x = f ◂ₛ e ◂ₛ x := by
  ext
  simp only [space_perm]
  dance
  intros; rfl

@[simp] theorem perm_symm_perm (e : X ≃ Y) (x : S.Sky X) :
    e.symm ◂ₛ e ◂ₛ x = x := by simp [← perm_trans]

@[simp] theorem perm_perm_symm (e : X ≃ Y) (y : S.Sky Y) :
    e ◂ₛ e.symm ◂ₛ y = y := by simp [← perm_trans]

theorem perm_eq_iff (e : X ≃ Y) (x : S.Sky X) (y : S.Sky Y) :
    e ◂ₛ x = y ↔ x = e.symm ◂ₛ y := by
  constructor <;> rintro rfl <;> simp

variable (x : S.Sky X) (y : S.Sky Y)

theorem dist_sq_ten (x' : S.Sky X) (y' : S.Sky Y) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [← dist_neb, neb_ten, neb_ten, Neb.isTensor_pairUp.dist_sq, dist_neb, dist_neb]

theorem isTensor : IsTensor (ten (S := S) (X := X) (Y := Y)) := ⟨dist_sq_ten⟩

@[simp] theorem dist_ten_left (y' : S.Sky Y) :
    dist (x ⊗ₛ y) (x ⊗ₛ y') = dist y y' := (isTensor.isometry_right x).dist_eq ..

@[simp] theorem dist_ten_right (x' : S.Sky X) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y) = dist x x' := (isTensor.isometry_left y).dist_eq ..

theorem ten_eq_ten {x x' : S.Sky X} {y y' : S.Sky Y} :
    x ⊗ₛ y = x' ⊗ₛ y' ↔ x = x' ∧ y = y' :=
  ⟨isTensor.injective, fun h => by rw [h.1, h.2]⟩

theorem ten_swap :
    Equiv.prodComm X Y ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x := by
  ext
  simp only [space_perm, space_ten]
  dance
  intros; rfl

theorem ten_assoc (z : S.Sky Z) :
    Equiv.prodAssoc X Y Z ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (y ⊗ₛ z) := by
  ext
  simp only [space_perm, space_ten]
  dance
  intros; rfl

theorem perm_prodCongr (e : X ≃ Z) (f : Y ≃ T) (x : S.Sky X) (y : S.Sky Y) :
    e.prodCongr f ◂ₛ (x ⊗ₛ y) = e ◂ₛ x ⊗ₛ f ◂ₛ y := by
  ext
  simp only [space_perm, space_ten]
  dance
  intros; rfl

instance [Subsingleton X] : Subsingleton (S.Sky X) where
  allEq x y := by
    have h := x.ten_swap y
    have c : Equiv.prodComm X X = Equiv.refl _ := Equiv.ext fun _ => Subsingleton.elim ..
    rw [c, perm_refl, ten_eq_ten] at h
    exact h.1

@[simp] theorem ten_unique_left [Unique X] :
    Equiv.uniqueProd Y X ◂ₛ (x ⊗ₛ y) = y := by
  let e : Reindex (S.fullReg X) 1 :=
    fun i => Equiv.equivPUnit (S.a.Copy i → X)
  have h : x.space = e.symm ◂ₛ (0 : S.Space 1) := by
    apply (Space.isometry_perm e).injective
    exact Subsingleton.elim ..
  ext
  rw [space_perm, space_ten, h]
  dance
  intros; rfl

@[simp] theorem ten_unique_right [Unique Y] :
    Equiv.prodUnique X Y ◂ₛ (x ⊗ₛ y) = x := by
  rw [show Equiv.prodUnique X Y = (Equiv.prodComm X Y).trans (Equiv.uniqueProd X Y)
        from Equiv.ext fun _ => rfl,
      perm_trans, ten_swap, ten_unique_left]

end Sky

/-- Tensor unit. -/
def skyUnit (S : World) : S.Sky Unit := S.beacon Unit 0

def skySystem (S : World) : Dance.System Dance.letters where
  Pt a := S.Sky a.X
  unit := S.skyUnit
  put := Sky.perm
  ten := Sky.ten
  put_id := Sky.perm_refl
  put_put _ _ _ := (Sky.perm_trans ..).symm
  natural _ _ _ _ := Sky.perm_prodCongr ..
  assoc := Sky.ten_assoc
  swap := Sky.ten_swap
  left x := Sky.ten_unique_left S.skyUnit x

instance : Dance.Chart (S.Sky X) S.skySystem ⟨X⟩ where
  check := rfl

/-! ## Geometry, length, shift -/

variable (S X Y)

variable {X Y} in
@[simp] theorem perm_beacon (e : X ≃ Y) (t : ℝ) :
    e ◂ₛ S.beacon X t = S.beacon Y t := by
  apply Sky.ext_neb
  rw [Sky.neb_perm, neb_beacon, neb_beacon, Neb.spin_pole]

theorem ten_beacon (t : ℝ) :
    S.beacon X t ⊗ₛ S.beacon Y t = S.beacon (X × Y) t := by
  apply Sky.ext_neb; simp [Neb.pairUp_anchor]

theorem speed_central : (S.central X).speed = √(Info.bits X) := by
  rw [← Splitter.dir_speed, central_dir, Axis.pos_speed, speed_beacon]

theorem speed_central_sq : (S.central X).speed ^ 2 = Info.bits X := by
  rw [← Splitter.dir_speed, central_dir, Axis.pos_speed, speed_beacon_sq]

variable {S X Y}

namespace Sky

variable (e : X ≃ Y) (x : S.Sky X) (y : S.Sky Y)

theorem shift_eq (t : ℝ) : x.shift t = (S.beacon X).shift t x := by
  rcases le_total 0 t with h|h
  · rw [shift, ← Splitter.dir_flow _ _ h, central_dir, Axis.shift_pos _ h]
  · rw [shift, ← neg_neg t, ← Splitter.rev_shift, ← Splitter.dir_flow _ _ (neg_nonneg.mpr h),
      central_rev_dir, Axis.shift_neg _ (neg_nonneg.mpr h)]

@[simp] theorem neb_shift (t : ℝ) : (x.shift t).neb = (S.anchor X).shift t x.neb := by
  rw [shift_eq]
  exact ((S.beacon X).sends_isometry (S.anchor X) isometry_neb (S.neb_beacon X)).shift
    (S.beacon_par X x) t

@[simp] theorem neb_mix (x' : S.Sky X) (t : ℝ) :
    (mix t x x').neb = mix t x.neb x'.neb :=
  isometry_neb.catMix ..

theorem len_pos_bus :
    x.len = -(S.beacon X).pos.bus (S.beacon X 0) x := by
  rw [len, Splitter.coord, central_dir]

theorem len_neg_bus :
    x.len = (S.beacon X).neg.bus (S.beacon X 0) x :=
  x.len_pos_bus.trans ((S.beacon X).bus_opp (S.beacon X).zero_mem (S.beacon_par X x)).symm

theorem len_anchor :
    x.len = -(S.anchor X).pos.bus (S.anchor X 0) x.neb := by
  rw [((S.beacon X).sends_isometry (S.anchor X) isometry_neb (S.neb_beacon X)).pos_eq
    (S.beacon_par X x), len_pos_bus]

theorem central_coord (x' : S.Sky X) :
    (S.central X).coord x x' = x'.len - x.len :=
  ((S.central X).coord_sub _ _ _).symm

@[simp] theorem shift_zero : x.shift 0 = x :=
  (S.central X).shift_zero x

theorem shift_add (s t : ℝ) : x.shift (s+t) = (x.shift t).shift s :=
  (S.central X).shift_add s t x

@[simp] theorem shift_neg_shift (t : ℝ) : (x.shift t).shift (-t) = x := by simp [shift]

@[simp] theorem shift_shift_neg (t : ℝ) : (x.shift (-t)).shift t = x := by simp [shift]

@[simp] theorem dist_shift_shift (x' : S.Sky X) (t : ℝ) :
    dist (x.shift t) (x'.shift t) = dist x x' :=
  (S.central X).dist_shift_shift ..

theorem isometry_shift (t : ℝ) : Isometry (shift (S := S) (X := X) t) :=
  .of_dist_eq fun _ _ => dist_shift_shift ..

theorem dist_shift (t : ℝ) : dist x (x.shift t) = |t| * √(Info.bits X) := by
  rw [shift, Splitter.dist_shift, speed_central]

theorem dist_shift_shift_sq (x' : S.Sky X) (s t : ℝ) :
    dist (x.shift s) (x'.shift t) ^ 2 =
      dist x x' ^ 2 + 2 * (t-s) * (x'.len - x.len) + (t-s)^2 * Info.bits X := by
  rw [shift, shift, Splitter.dist_shift_shift_sq, central_coord, speed_central_sq]

@[simp] theorem len_shift (t : ℝ) : (x.shift t).len = x.len + t * Info.bits X := by
  rw [len, shift, Splitter.coord_shift, speed_central_sq]
  rfl

theorem len_mix {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x' : S.Sky X) :
    (mix t x x').len = (1-t)*x.len + t*x'.len :=
  (S.central X).coord_mix ht ..

theorem abs_len_sub (x' : S.Sky X) :
    |x.len - x'.len| ≤ √(Info.bits X) * dist x x' := by
  rw [abs_sub_comm, ← central_coord, ← speed_central S]
  exact (S.central X).coord_abs ..

theorem lipschitz_len :
    LipschitzWith ⟨√(Info.bits X), by positivity⟩ (len (S := S) (X := X)) :=
  .of_dist_le_mul fun _ _ => abs_len_sub ..

theorem perm_shift (t : ℝ) : e ◂ₛ x.shift t = (e ◂ₛ x).shift t := by
  simp only [shift_eq]
  exact ((S.beacon X).sends_isometry _ (isometry_perm e) (S.perm_beacon e)).shift
    (S.beacon_par X x) t

theorem shift_ten (t : ℝ) : (x ⊗ₛ y).shift t = x.shift t ⊗ₛ y.shift t := by
  simp only [shift_eq]
  exact (isTensor.map_shift (S.ten_beacon X Y) x y t).symm

@[simp] theorem len_perm : (e ◂ₛ x).len = x.len := by
  simp only [len_pos_bus]
  rw [((S.beacon X).sends_isometry _ (isometry_perm e) (S.perm_beacon e)).pos_eq
    (S.beacon_par X x)]

@[simp] theorem len_ten : (x ⊗ₛ y).len = x.len + y.len := by
  simp only [len_neg_bus]
  rw [← ten_beacon, isTensor.neg_bus (S.ten_beacon X Y)]

theorem perm_mix (t : ℝ) (x' : S.Sky X) :
    e ◂ₛ mix t x x' = mix t (e ◂ₛ x) (e ◂ₛ x') :=
  (isometry_perm e).catMix ..

theorem mix_ten (t : ℝ) (x' : S.Sky X) (y' : S.Sky Y) :
    mix t (x ⊗ₛ y) (x' ⊗ₛ y') = mix t x x' ⊗ₛ mix t y y' :=
  (isTensor.map_mix ..).symm

section Continuous

variable {ι : Type*} [TopologicalSpace ι] {f : ι → S.Sky X} {g : ι → S.Sky Y}

@[fun_prop] theorem continuous_neb : Continuous (neb (S := S) (X := X)) :=
  isometry_neb.continuous

@[fun_prop] theorem continuous_space : Continuous (space (S := S) (X := X)) :=
  isometry_space.continuous

@[fun_prop] theorem continuous_perm : Continuous (perm (S := S) e) :=
  (isometry_perm e).continuous

@[fun_prop] theorem continuous_ten (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => f i ⊗ₛ g i) :=
  isTensor.continuous.comp (hf.prodMk hg)

@[fun_prop] theorem continuous_len : Continuous (len (S := S) (X := X)) :=
  lipschitz_len.continuous

@[fun_prop] theorem continuous_shift {r : ι → ℝ} (hr : Continuous r) (hf : Continuous f) :
    Continuous (fun i => (f i).shift (r i)) :=
  hr.splitShift _ hf

end Continuous

end Sky

variable (S X)

@[simp] theorem shift_beacon (s t : ℝ) :
    (S.beacon X t).shift s = S.beacon X (s+t) := by
  rw [Sky.shift_eq, Axis.shift_apply]

@[simp] theorem len_beacon (t : ℝ) : (S.beacon X t).len = t * Info.bits X := by
  have h : (S.beacon X 0).len = 0 := Splitter.coord_self ..
  simpa [h] using (S.beacon X 0).len_shift t

theorem dist_beacon (s t : ℝ) :
    dist (S.beacon X s) (S.beacon X t) = |s-t| * √(Info.bits X) := by
  rw [Axis.dist_eq, speed_beacon]

variable {S X}

/-! ## Product splitting tests -/

/-- Swap first components. -/
def leftSwap (X Y : Type) : ((X × Y) × (X × Y)) ≃ ((X × Y) × (X × Y)) where
  toFun p := ((p.2.1,p.1.2), (p.1.1,p.2.2))
  invFun p := ((p.2.1,p.1.2), (p.1.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swap the first component with a fresh register. -/
def freshSwap (X Y : Type) : ((X × Y) × X) ≃ ((X × Y) × X) where
  toFun p := ((p.2,p.1.2),p.1.1)
  invFun p := ((p.2,p.1.2),p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (S X Y) in
/-- Swap X across two joined registers, leaving Y. -/
def hop : Reindex (S.fullReg (X × Y) * S.fullReg (X × Y))
    (S.fullReg (X × Y) * S.fullReg (X × Y)) :=
  let j := join S.a.lam (X × Y) (X × Y)
  (j.trans (letters S.a.lam (leftSwap X Y))).trans j.symm

namespace Neb

variable (z : S.Basin (X × Y))

/-- Reindex from X × Y to a pair of registers. -/
def flattenPair : S.Neb (S.bank X ⊗ₛ S.bank Y) :=
  (z.spin (join S.a.lam X Y).symm).rebase (by
    simp [bank, S.ten_mast (S.rated_fullReg X) (S.rated_fullReg Y)])

@[simp] theorem val_flattenPair :
    z.flattenPair.val = (join S.a.lam X Y).symm ◂ₛ z.val := by
  simp [flattenPair]

theorem of_flattenPair_eq (x : S.Basin X) (y : S.Basin Y)
    (h : z.flattenPair = x ⊗ₛ y) :
    z = x.pairUp y := by
  apply Neb.ext
  rw [val_pairUp, ← val_ten, ← h, val_flattenPair, Space.perm_perm_symm]

theorem split_pair (h : z.mirror.spin (S.hop X Y) = z.mirror) :
    ∃ (x : S.Basin X) (y : S.Basin Y), z = x.pairUp y := by
  obtain ⟨x,y,e⟩ := z.flattenPair.split (by
    have h' := congrArg Neb.val h
    rw [val_spin, val_mirror] at h'
    let j := (join S.a.lam X Y).symm
    calc
      _ = j.mul j ◂ₛ S.hop X Y ◂ₛ (z.val ⊗ₛ z.val) := by
        rw [val_flattenPair]
        dance
        intros; rfl
      _ = _ := by rw [h', Space.perm_mul, val_flattenPair])
  exact ⟨x,y,z.of_flattenPair_eq x y e⟩

theorem pairUp_mem_firmament (x : S.Basin X) (y : S.Basin Y) :
    x.pairUp y ∈ S.firmament (X × Y) ↔ x ∈ S.firmament X ∧ y ∈ S.firmament Y := by
  rw [mem_firmament, mem_firmament, mem_firmament, pairUp_par, pairUp_iid_iff]
  exact and_and_and_comm

end Neb

namespace Sky

variable (z : S.Sky (X × Y))

theorem hop_of_leftSwap (h : leftSwap X Y ◂ₛ (z ⊗ₛ z) = z ⊗ₛ z) :
    z.neb.mirror.spin (S.hop X Y) = z.neb.mirror := by
  have h' := congrArg space h
  rw [space_perm, space_ten] at h'
  apply Neb.ext
  rw [Neb.val_spin, Neb.val_mirror]
  change S.hop X Y ◂ₛ (z.space ⊗ₛ z.space) = _
  rw [hop]
  rw [Space.perm_trans, Space.perm_trans, h', Space.perm_symm_perm]

theorem split_of_neb (x : S.Basin X) (y : S.Basin Y)
    (e : z.neb = x.pairUp y) :
    ∃ (a : S.Sky X) (b : S.Sky Y), z = a ⊗ₛ b := by
  have m := z.mem
  rw [e, Neb.pairUp_mem_firmament] at m
  refine ⟨⟨x,m.1⟩,⟨y,m.2⟩,ext_neb ?_⟩
  rw [e, neb_ten]
  rfl

/-- Split test: invariance under swapping X across two copies. -/
theorem split (h : leftSwap X Y ◂ₛ (z ⊗ₛ z) = z ⊗ₛ z) :
    ∃ (x : S.Sky X) (y : S.Sky Y), z = x ⊗ₛ y := by
  obtain ⟨x,y,e⟩ := z.neb.split_pair (z.hop_of_leftSwap h)
  exact z.split_of_neb x y e

/-- Test with a fresh register. -/
theorem fresh_strip (x : S.Sky X)
    (h : freshSwap X Y ◂ₛ (z ⊗ₛ x) = z ⊗ₛ x) :
    ∃ y : S.Sky Y, z = x ⊗ₛ y := by
  have h' := congrArg space h
  rw [space_perm, space_ten, space_def z, space_def x] at h'
  obtain ⟨y,e⟩ := z.neb.flattenPair.fresh_strip x.neb (by
    let r := ((join S.a.lam X Y).mul (.refl (S.fullReg X))).trans
      (join S.a.lam (X × Y) X)
    apply (Space.isometry_perm r).injective
    rw [Neb.val_flattenPair]
    calc
      _ = letters S.a.lam (freshSwap X Y) ◂ₛ
          join S.a.lam (X × Y) X ◂ₛ (z.neb.val ⊗ₛ x.neb.val) := by
        dance
        intros; rfl
      _ = _ := by
        rw [h']
        dance
        intros; rfl)
  have e := z.neb.of_flattenPair_eq _ _ e
  have m := z.mem
  rw [e, Neb.pairUp_mem_firmament] at m
  refine ⟨⟨y,m.2⟩,ext_neb ?_⟩
  rw [e, neb_ten]
  rfl

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
