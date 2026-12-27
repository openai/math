module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Order

/-!
# Local references
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
open H2
open CategoryTheory MonoidalCategory

variable {P : Places} {R : Rig} (S : HSystem P R)
variable {A B C : R}

/-- A mark on a homogeneous array: a finitely supported family of bounded
local points. These point toward larger local volume (lower degree in the
primal orientation used for arithmetic realization). -/
@[ext]
structure Refs (A : R) where
  val (v : P) : (S.loc v).pt A
  bound (v : P) : Bound 0 (val v)
  finite : Set.Finite {v | val v ≠ 0}

namespace Refs

variable {S}

instance : CoeFun (Refs S A) (fun _ => ∀ v : P, (S.loc v).pt A) := ⟨val⟩

instance : Zero (Refs S A) := ⟨⟨fun _ => 0, fun _ => .refl _, by simp⟩⟩

@[simp] lemma zero_apply (v : P) : (0 : Refs S A) v = 0 := rfl

def support (z : Refs S A) : Finset P := z.finite.toFinset

@[simp] lemma mem_support (z : Refs S A) (v : P) : v ∈ z.support ↔ z v ≠ 0 :=
  Set.Finite.mem_toFinset _

lemma notMem_support {z : Refs S A} {v : P} (h : v ∉ z.support) : z v = 0 :=
  not_not.mp fun h' => h ((mem_support ..).mpr h')

lemma fin2 (z : Refs S A) (w : Refs S B) {p : P → Prop}
    (h : ∀ v, z v = 0 → w v = 0 → ¬ p v) : Set.Finite {v | p v} := by
  apply (z.finite.union w.finite).subset
  intro v hv
  change z v ≠ 0 ∨ w v ≠ 0
  by_contra! e
  exact h v e.1 e.2 hv

instance : Lattice (Refs S A) :=
  letI : LE (Refs S A) := ⟨fun z w => ∀ v, z v ≤ w v⟩
  letI : LT (Refs S A) := ⟨fun z w => z ≤ w ∧ ¬ w ≤ z⟩
  letI : Max (Refs S A) := ⟨fun z w =>
    ⟨fun v => z v ⊔ w v, fun v => (z.bound v).sup (w.bound v),
      fin2 z w (by intro v h k; simp [h,k])⟩⟩
  letI : Min (Refs S A) := ⟨fun z w =>
    ⟨fun v => z v ⊓ w v, fun v => (z.bound v).inf (w.bound v),
      fin2 z w (by intro v h k; simp [h,k])⟩⟩
  Function.Injective.lattice val (by intro z w h; cases z; cases w; cases h; rfl)
    (by intros; rfl) (by intro a b; rw [lt_iff_le_not_ge]; rfl)
    (by intros; rfl) (by intros; rfl)

lemma le_def {z w : Refs S A} : z ≤ w ↔ ∀ v, z v ≤ w v := Iff.rfl
@[simp] lemma sup_apply (z w : Refs S A) (v) : (z ⊔ w) v = z v ⊔ w v := rfl
@[simp] lemma inf_apply (z w : Refs S A) (v) : (z ⊓ w) v = z v ⊓ w v := rfl

def act (e : A ≅ B) (z : Refs S A) : Refs S B where
  val v := e ◃ z v
  bound v := by
    simpa using (z.bound v).map _ (Raw.act_mono _ e) (Raw.act_shift _ e)
  finite := fin2 z z (by intro v h _; simp [h])

@[simp] lemma act_apply (e : A ≅ B) (z : Refs S A) (v : P) :
    z.act e v = e ◃ z v := rfl

def blk (s : SumFrame A B C) (z : Refs S A) (w : Refs S B) : Refs S C where
  val v := s⟬z v, w v⟭
  bound v := by
    obtain ⟨t, h, k⟩ := ((z.bound v).eventually.and (w.bound v).eventually).exists
    refine Bound.of_window (a := -t) (b := t) ?_ ?_
    · simpa only [Raw.blk_shift, Raw.blk_zero] using Raw.blk_mono s h.1 k.1
    · simpa only [Raw.blk_shift, Raw.blk_zero] using Raw.blk_mono s h.2 k.2
  finite := fin2 z w (by intro v h k; simp [h,k])

@[simp] lemma blk_apply (s : SumFrame A B C) (z : Refs S A) (w : Refs S B) (v : P) :
    z.blk s w v = s⟬z v, w v⟭ := rfl

def ten (z : Refs S A) (w : Refs S B) : Refs S (A ⊗ B) where
  val v := z v ⊗ₛ w v
  bound v := by
    rw [← Raw.ten_zero_zero]
    exact ((z.bound v).map (· ⊗ₛ 0) (fun _ _ h => Raw.ten_mono h le_rfl)
      (fun _ _ => Raw.shift_ten ..)).trans
        ((w.bound v).map _ (fun _ _ h => Raw.ten_mono le_rfl h)
          (fun _ _ => Raw.ten_shift ..))
  finite := fin2 z w (by intro v h k; simp [h,k])

@[simp] lemma ten_apply (z : Refs S A) (w : Refs S B) (v : P) :
    z.ten w v = z v ⊗ₛ w v := rfl

@[simp] lemma act_zero (e : A ≅ B) : (0 : Refs S A).act e = 0 := by ext; simp

@[simp] lemma blk_zero (s : SumFrame A B C) :
    (0 : Refs S A).blk s 0 = 0 := by ext; simp

@[simp] lemma ten_zero_zero :
    (0 : Refs S A).ten (0 : Refs S B) = 0 := by ext; simp

section single
open Classical

def single (v : P) (y : (S.loc v).pt A) (h : Bound 0 y) : Refs S A where
  val := Pi.single v y
  bound v' := by
    by_cases e : v' = v
    · subst v'; simpa
    · rw [Pi.single_eq_of_ne e]
  finite := (Set.finite_singleton v).subset fun _ h' =>
    not_not.mp fun e => h' (Pi.single_eq_of_ne e _)

@[simp] lemma single_apply (v : P) (y : (S.loc v).pt A) (h : Bound 0 y) :
    single v y h v = y := by simp [single]

@[simp] lemma single_apply_of_ne {v v' : P} (e : v' ≠ v)
    (y : (S.loc v).pt A) (h : Bound 0 y) :
    single v y h v' = 0 := Pi.single_eq_of_ne e _

lemma support_single_subset (v : P) (y : (S.loc v).pt A) (h : Bound 0 y) :
    (single v y h).support ⊆ {v} :=
  fun _ h' => Finset.mem_singleton.mpr
    (not_not.mp fun e => (mem_support ..).mp h' (single_apply_of_ne e ..))

end single

/-- Total local charge. -/
def charge (z : Refs S A) (x : S.gen.pt A) : ℝ :=
  Jsum P.weight (S.solar A) z.support z x

/-- Volume offset subtracted to turn generic degree into primal degree. -/
def volume (z : Refs S A) : ℝ :=
  ∑ v ∈ z.support, P.weight v * vol (z v)

lemma charge_eq (z : Refs S A) {T : Finset P} (h : z.support ⊆ T)
    (x : S.gen.pt A) :
    z.charge x = Jsum P.weight (S.solar A) T z x :=
  Finset.sum_subset h (fun _ _ hv => by simp [notMem_support hv])

lemma volume_eq (z : Refs S A) {T : Finset P} (h : z.support ⊆ T) :
    z.volume = ∑ v ∈ T, P.weight v * vol (z v) :=
  Finset.sum_subset h (fun _ _ hv => by simp [notMem_support hv])

@[simp] lemma charge_single (v : P) (y : (S.loc v).pt A) (h : Bound 0 y)
    (x : S.gen.pt A) :
    (single v y h).charge x = P.weight v * (S.solar A v).J x y := by
  rw [charge_eq _ (support_single_subset ..)]; simp [Jsum]

@[simp] lemma volume_single (v : P) (y : (S.loc v).pt A) (h : Bound 0 y) :
    (single v y h).volume = P.weight v * vol y := by
  rw [volume_eq _ (support_single_subset ..)]; simp

@[simp] lemma volume_zero : (0 : Refs S A).volume = 0 := by simp [volume]

@[simp] lemma charge_zero (z : Refs S A) : z.charge 0 = 0 := Jsum_zero_left ..

@[simp] lemma zero_charge (x : S.gen.pt A) : (0 : Refs S A).charge x = 0 := Jsum_zero_right ..

@[simp] lemma charge_one (z : Refs S A) : z.charge (shift 1 0) = z.volume := by
  simp only [charge, Jsum_shift_left, Jsum_zero_left, one_mul, zero_add, volume]

/-! ## Predicates on references -/

def pred (S : HSystem P R) : Pred (Refs S) where
  carry z f w := ∀ v, Raw.Carry (z v) f (w v)
  carry_id := by simp [le_def]
  comp h k v := (h v).comp (k v)
  zero _ _ v := Raw.carry_zero ..
  add h k v := (h v).add (k v)
  neg h v := (h v).neg

lemma trans (e : A ≅ B) (z : Refs S A) :
    (pred S).Trans z e (z.act e) where
  hom v := (Raw.trans e (z v)).hom
  inv v := (Raw.trans e (z v)).inv

lemma split (s : SumFrame A B C) (z : Refs S A) (w : Refs S B) :
    (pred S).Split s z w (z.blk s w) where
  fst v := (Raw.split s (z v) (w v)).fst
  snd v := (Raw.split s (z v) (w v)).snd
  inl v := (Raw.split s (z v) (w v)).inl
  inr v := (Raw.split s (z v) (w v)).inr

lemma carry_zero (f : A ⟶ B) : (pred S).carry 0 f 0 :=
  fun _ => Raw.carry_origin _ _

lemma carry_ten {D : R} {z : Refs S A} {w : Refs S B} {z' : Refs S C} {w' : Refs S D} {f g}
    (h : (pred S).carry z f w) (k : (pred S).carry z' g w') :
    (pred S).carry (z.ten z') (f ⊗ₘ g) (w.ten w') :=
  fun v => (h v).tensor (k v)

lemma ten_mono {z z' : Refs S A} {w w' : Refs S B}
    (hz : z ≤ z') (hw : w ≤ w') : z.ten w ≤ z'.ten w' :=
  fun v => Raw.ten_mono (hz v) (hw v)

/-- Local boundedness gives comparability by a mark on the unit. -/
lemma exists_le_ten (z z' : Refs S A) :
    ∃ u : Refs S (𝟙_ R), z' ≤ (z.ten u).act (ρ_ A) := by
  classical
  have h (v : P) : ∃ t : ℝ, z' v ≤ shift t (z v) ∧ (z v = 0 → z' v = 0 → t = 0) := by
    by_cases hh : z v = 0 ∧ z' v = 0
    · exact ⟨0, by simp [hh], fun _ _ => rfl⟩
    obtain ⟨t, _, _, ht⟩ := (z.bound v).symm.trans (z'.bound v)
    exact ⟨t, ht, fun e e' => (hh ⟨e,e'⟩).elim⟩
  choose t ht ht' using h
  refine ⟨⟨fun v => shift (t v) 0, fun v => bound_shift .., fin2 z z' ?_⟩, ?_⟩
  · intro v e e'
    simp [ht' v e e']
  · intro v
    change _ ≤ (ρ_ A) ◃ (z v ⊗ₛ shift (t v) 0)
    rw [Raw.ten_shift, Raw.act_shift, Raw.act_rightUnitor]
    exact ht v

open _root_.Filter Filter

lemma eventually_support (z : Refs S A) :
    ∀ᶠ T in atTop, z.support ⊆ T :=
  eventually_ge_atTop _

lemma eventually_charge (z : Refs S A) :
    ∀ᶠ T in atTop, ∀ x, z.charge x = Jsum P.weight (S.solar A) T z x :=
  z.eventually_support.mono (fun _ => z.charge_eq)

lemma eventually_volume (z : Refs S A) :
    ∀ᶠ T in atTop, z.volume = ∑ v ∈ T, P.weight v * vol (z v) :=
  z.eventually_support.mono (fun _ => z.volume_eq)

lemma volume_act (e : A ≅ B) (z : Refs S A) :
    (z.act e).volume = z.volume := by
  classical
  obtain ⟨_, ha, hz⟩ := ((z.act e).eventually_volume.and z.eventually_volume).exists
  simp [ha, hz]

lemma volume_blk (s : SumFrame A B C) (z : Refs S A) (w : Refs S B) :
    wt C * (z.blk s w).volume = wt A * z.volume + wt B * w.volume := by
  classical
  obtain ⟨_, ha, hz, hw⟩ := ((z.blk s w).eventually_volume.and
    (z.eventually_volume.and w.eventually_volume)).exists
  rw [ha, hz, hw, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [mul_left_comm, blk_apply, Raw.wt_vol_blk]
  ring

lemma volume_ten (z : Refs S A) (w : Refs S B) :
    (z.ten w).volume = z.volume + w.volume := by
  classical
  obtain ⟨_, ha, hz, hw⟩ := ((z.ten w).eventually_volume.and
    (z.eventually_volume.and w.eventually_volume)).exists
  simp [ha, hz, hw, mul_add, Finset.sum_add_distrib]

lemma volume_mono : Monotone (volume : Refs S A → _) := by
  classical
  intro z w h
  obtain ⟨_, hz, hw⟩ := (z.eventually_volume.and w.eventually_volume).exists
  rw [hz, hw]
  exact Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (vol_mono (h v)) (P.pos v).le)

lemma volume_modular (z w : Refs S A) :
    (z ⊓ w).volume + (z ⊔ w).volume = z.volume + w.volume := by
  classical
  obtain ⟨_, ⟨ha,hb⟩, hz, hw⟩ := (((z ⊓ w).eventually_volume.and
    (z ⊔ w).eventually_volume).and (z.eventually_volume.and w.eventually_volume)).exists
  simp [ha, hb, hz, hw, ← Finset.sum_add_distrib, ← mul_add, vol_modular]

end Refs
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
