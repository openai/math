module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Series
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
Passing a natural operation on windows to Laurent arrays. The crop formula
works even with a clipped last cell; we also give the one-axis criterion
interpreting a kernel rule on windows as a sharp depth shift on series.
-/

@[expose] public noncomputable section

/-! ## Windows to matrices -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Prism

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM BSDSpec.Timepiece.Comb Cast Ramp
open scoped Classical
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {I : Type} {s t : I → Seg} {j k : Cell I}

abbrev Lit (s : I → Seg) (k : Cell I) := ∀ i, (s i).covers (k i)
abbrev Low (s : I → Seg) (k : Cell I) := ∀ i, (s i).lo ≤ k i

lemma Lit.low (h : Lit s k) : Low s k := fun i => (h i).1

def both (j k : Cell I) (i : I) : Seg :=
  ⟨min (j i) (k i), max ((j i : ℝ) + 1) ((k i : ℝ) + 1),
    (min_le_left ..).trans ((lt_add_one _).le.trans (le_max_left ..))⟩

lemma both_left (j k : Cell I) : Lit (both j k) j := fun _ => ⟨min_le_left .., le_max_left ..⟩
lemma both_right (j k : Cell I) : Lit (both j k) k := fun _ => ⟨min_le_right .., le_max_right ..⟩

variable {C : Type*} [Category* C] [Abelian C] {W : C} (F : Show W I)

def filters : Subring (∀ s : I → Seg, End (F.obj (screen s))) where
  carrier := {a | ∀ {s t} (h : t ≤ s), (a s).coeHom ≫ F.arr (screen_anti h) = F.arr (screen_anti h) ≫ (a t).coeHom}
  zero_mem' _ := by simp
  one_mem' _ := by simp
  add_mem' ha hb _ _ h := by simp [Preadditive.add_comp,ha h,hb h,Preadditive.comp_add]
  neg_mem' ha _ _ h := by simp [ha h]
  mul_mem' ha hb _ _ h := by
    simp only [Pi.mul_apply, End.coeHom_mul]
    rw [Category.assoc, ha h, ← Category.assoc, hb h, Category.assoc]

variable {F} [Fintype I] (a : filters F)

def negcell (s : I → Seg) (k j : Cell I) : End W :=
  F.send s j ≫ (a.val s).coeHom ≫ F.read s k

def touch (k j : Cell I) := negcell a (both j k) k j

lemma negcell_of_le (h : s ≤ t) (x : Lit t j) (y : Lit s k) :
    negcell a s k j = negcell a t k j := by
  rw [negcell, negcell, ← F.send_shift h x, Category.assoc, ← Category.assoc (F.arr _),
    ← a.prop h, Category.assoc _ (F.arr _), F.shift_read h y]

lemma touch_eq (x : Low s j) (y : Lit s k) :
    touch a k j = F.send s j ≫ (a.val s).coeHom ≫ F.read s k := by
  let u := both j k
  let t (i : I) : Seg := ⟨(u i).lo, max (u i).hi (s i).hi, (u i).le.trans (le_max_left ..)⟩
  have st : s ≤ t := fun i => ⟨le_min (x i) (y.low i), le_max_right ..⟩
  have ut : u ≤ t := fun i => ⟨le_rfl, le_max_left ..⟩
  have lit : Lit t j := fun i => ⟨(both_left j k i).1,(both_left j k i).2.trans (ut i).2⟩
  exact (negcell_of_le a ut lit (both_right j k)).trans (negcell_of_le a st lit y).symm

lemma touch_low (h : touch a k j ≠ 0) : j ≤ k := by
  intro i
  by_contra! lt
  let s (i : I) : Seg := ⟨min (j i) (k i), k i + 1, (min_le_right ..).trans (lt_add_one _).le⟩
  have x : Low s j := fun _ => min_le_left ..
  have y : Lit s k := fun _ => ⟨min_le_right .., le_rfl⟩
  have m : (s i).misses (j i) := by
    right
    change (k i : ℝ) + 1 ≤ _
    exact_mod_cast (show k i+1 ≤ j i from lt)
  apply h
  rw [touch_eq a x y, F.send_zero m, zero_comp]

def ray : LM I (End W) where
  entry := touch a
  row i b := (Set.Finite.pi' fun t => Set.finite_Icc (b t) (i t)).subset
    fun _ h t => ⟨h.1 t, touch_low _ h.2 t⟩
  orthant b := ⟨b, fun _ _ h g => h.trans (touch_low _ g)⟩

lemma ray_above {x : Series I W} (h : x.Above j) : ((ray a).act x).Above j := by
  intro k hv
  rw [LM.act_apply] at hv
  obtain ⟨l,hl⟩ := finsum_witness hv
  refine (h l ?_).trans (touch_low a ?_)
  · contrapose! hl
    rw [hl,map_zero]
  · contrapose! hl
    change ap (touch a k l).coeHom (x l) = 0
    rw [hl,End.coeHom_zero,ap_zero]

def spots (s : I → Seg) := Fintype.piFinset fun i => (s i).spots

lemma mem_spots : j ∈ spots s ↔ ∀ i, ¬ (s i).misses (j i) := by
  simp [spots, Seg.mem_spots]

variable (F)

lemma crop_finite (s) (x : Series I W) :
    Function.HasFiniteSupport (fun j => ap (F.send s j) (x j)) :=
  (spots s).finite_toSet.subset fun _ h => mem_spots.mpr fun _ m =>
    h (by beta_reduce; rw [F.send_zero m, ap_zero])

def crop (s : I → Seg) : Series I W →+ El (F.obj (screen s)) where
  toFun x := ∑ᶠ j, ap (F.send s j) (x j)
  map_zero' := by simp
  map_add' _ _ := by
    simp only [Series.add_apply, map_add]
    exact finsum_add_distrib (crop_finite ..) (crop_finite ..)

lemma crop_apply (s) (x : Series I W) :
    crop F s x = ∑ᶠ j, ap (F.send s j) (x j) := rfl

lemma crop_read (x : Series I W) (l : Lit s k) : ap (F.read s k) (crop F s x) = x k := by
  rw [crop_apply,map_finsum _ (crop_finite ..), finsum_eq_single _ k]
  · rw [← ap_comp, F.send_read l, _root_.ite_eq_left rfl, ap_id]
  · intro j ne
    have e := F.send_shift_read (le_refl s) (j:=j) (k:=k)
    rw [F.refl, Category.id_comp,_root_.ite_eq_right ne] at e
    rw [← ap_comp,e,ap_zero]

lemma shift_send (h : s ≤ t) (x : Low t j) :
    F.send t j ≫ F.arr (screen_anti h) = F.send s j := by
  let u (i : I) : Seg := ⟨j i, max (t i).hi (j i + 1), (lt_add_one _).le.trans (le_max_right ..)⟩
  have g : t ≤ u := fun i => ⟨x i, le_max_left ..⟩
  have l : Lit u j := fun _ => ⟨le_rfl,le_max_right ..⟩
  rw [← F.send_shift g l, ← F.send_shift (h.trans g) l, Category.assoc, ← F.comp]

lemma crop_shift (h : s ≤ t) {x : Series I W} (hx : x.Above j) (l : Low t j) :
    ap (F.arr (screen_anti h)) (crop F t x) = crop F s x := by
  rw [crop_apply,crop_apply,map_finsum _ (crop_finite ..)]
  refine finsum_congr fun k => ?_
  by_cases z : x k = 0
  · simp [z]
  rw [← ap_comp, shift_send F h]
  exact fun i => (l i).trans (Int.cast_le.mpr (hx k z i))

variable {F}

lemma ray_read {x : Series I W} (hx : x.Above j) (l : Low s j) (g : Lit s k) :
    (ray a).act x k = ap (F.read s k) (ap (a.val s).coeHom (crop F s x)) := by
  rw [LM.act_apply, ← ap_comp, crop_apply, map_finsum _ (crop_finite ..)]
  refine finsum_congr fun u => ?_
  by_cases z : x u = 0
  · simp [z]
  change ap (touch a k u) _ = _
  rw [touch_eq a (s:=s) _ g, ap_comp]
  exact fun i => (l i).trans (Int.cast_le.mpr (hx u z i))

lemma read_ext {u v : El (F.obj (screen s))}
    (h : ∀ j ∈ spots s, ap (F.read s j) u = ap (F.read s j) v) : u = v := by
  rw [← ap_id u, ← ap_id v,
    ← F.sum_read_send s (spots s) (fun _ => mem_spots.mpr), ap_sum,ap_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [ap_comp,ap_comp,h j hj]

omit [Fintype I] in
private lemma total (h : Low s j) : ∃ t, s ≤ t ∧ Low t j ∧
    ∀ k, (∀ i, ¬ (t i).misses (k i)) → Lit t k := by
  choose n hn using fun i => exists_int_gt (max (s i).hi (j i : ℝ))
  let t (i : I) : Seg := ⟨j i,n i,(max_lt_iff.mp (hn i)).2.le⟩
  refine ⟨t, fun i => ⟨h i,(max_lt_iff.mp (hn i)).1.le⟩, fun _ => le_rfl,fun k g i => ?_⟩
  have : ¬ ((k i : ℝ)+1 ≤ j i ∨ (n i : ℝ) ≤ k i) := g i
  norm_cast at this
  exact ⟨Int.cast_le.mpr (by omega), show _ ≤ (n i : ℝ) by exact_mod_cast (show k i+1 ≤ n i by omega)⟩

lemma ray_crop {x : Series I W} (hx : x.Above j) (l : Low s j) :
    crop F s ((ray a).act x) = ap (a.val s).coeHom (crop F s x) := by
  obtain ⟨t,h,g,b⟩ := total l
  rw [← crop_shift F h (ray_above a hx) g, ← crop_shift F h hx g,
    ← ap_comp, ← a.prop h, ap_comp]
  apply congrArg
  exact read_ext fun k hk => (crop_read _ _ (b k (mem_spots.mp hk))).trans
    (ray_read a hx g (b k (mem_spots.mp hk)))

def focus (F : Show W I) : filters F →+* LM I (End W) where
  toFun := ray
  map_zero' := by
    ext k j
    simp [ray,touch,negcell]
  map_add' _ _ := by
    ext k j
    simp [ray,touch,negcell,Preadditive.add_comp,Preadditive.comp_add]
  map_one' := by
    ext k j
    simp [ray,touch,negcell,F.send_read (both_left j k), LM.entry_one,eq_comm (a:=j) (b:=k)]
    split <;> rfl
  map_mul' a b := by
    refine LM.act_ext fun x => Series.ext fun k => ?_
    obtain ⟨j,h⟩ := x.exists_above
    have low := (both_left j k).low
    have lit := both_right j k
    rw [LM.act_mul, ray_read _ h low lit, ray_read _ (ray_above b h) low lit, ray_crop b h low]
    simp

end BSD.P3.Timepiece.Escapement.Prism

/-! ## Depth test -/

namespace BSD.P3.Timepiece.Escapement.Prism

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM BSDSpec.Timepiece.Comb Cast Ramp
open scoped Classical


attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def
variable {C : Type*} [Category* C] [Abelian C] {W : C}

variable {I : Type} [Fintype I] (F : Show W I) {x : Series I W}
  {j : Cell I} {s : I → Seg}

/-- Reading a restriction, allowing partial cells. -/
lemma read_crop_part (hx : x.Above j) (l : Low s j) (k) :
    ap (F.read s k) (crop F s x) = ap (F.shutter s k) (x k) := by
  rw [crop_apply, map_finsum _ (crop_finite ..), finsum_eq_single _ k]
  · by_cases z : x k = 0
    · simp [z]
    let t (i : I) : Seg := ⟨k i, max (s i).hi (k i + 1), (lt_add_one _).le.trans (le_max_right ..)⟩
    have h : s ≤ t := fun i => ⟨(l i).trans (Int.cast_le.mpr (hx _ z i)), le_max_left ..⟩
    have lit : Lit t k := fun _ => ⟨le_rfl,le_max_right ..⟩
    rw [← ap_comp, ← F.send_shift h lit, Category.assoc,F.send_shift_read h, _root_.ite_eq_left rfl,
      F.shutter_id lit,Category.id_comp]
  · intro u ne
    have e := F.send_shift_read (le_refl s) (j:=u) (k:=k)
    rw [F.refl, Category.id_comp,_root_.ite_eq_right ne] at e
    rw [← ap_comp,e,ap_zero]

section Line

variable (G : Show W Unit)

/-- Depth in cell units. -/
def Deep (x : Series Unit W) (t : ℝ) : Prop :=
  ∀ k, ap (G.play () (above (k ()) t)).coeHom (x k) = x k

lemma deep_iff {x : Series Unit W} {j s} (hx : x.Above j) (l : Low s j) :
    Deep G x (s ()).hi ↔ crop G s x = 0 := by
  have piece (k) : ap (G.read s k) (crop G s x) =
      x k - ap (G.play () (above (k ()) (s ()).hi)).coeHom (x k) := by
    rw [read_crop_part _ hx l]
    by_cases z : x k = 0
    · simp [z]
    have low := (l ()).trans (Int.cast_le.mpr (hx _ z ()))
    have e : G.shutter s k =
        (G.play () (band (k ()) (s ()).lo (s ()).hi)).coeHom := by
      change _ = G.run _
      exact congrArg G.run (funext fun | () => by rw [spin_here])
    have b : above (C:=C) (k ()) (s ()).lo = 1 := by
      simpa only [max_eq_right low, above_start,mul_one] using
        above_mul (C:=C) (a:=(s ()).lo) (j:=k ()) (b:=k ())
    rw [e, band_sub, max_eq_right (s ()).le, b,map_sub,map_one]
    simp
  constructor
  · intro h
    refine read_ext fun k _ => ?_
    rw [piece,h,sub_self,map_zero]
  · intro h k
    exact (sub_eq_zero.mp (by rw [← piece,h,map_zero])).symm

abbrev unary (a b : ℝ) (h : a ≤ b) : Unit → Seg := fun _ => ⟨a,b,h⟩

lemma unary_le {a b c : ℝ} (h : a ≤ b) (g : b ≤ c) : unary _ _ h ≤ unary _ _ (h.trans g) :=
  fun _ => ⟨le_rfl,g⟩

lemma sharp (f : filters G) (d : ℝ) (hd : 0 ≤ d)
    (clip : ∀ a b : ℝ, ∀ h : a ≤ b,
      kernelSubobject (f.val (unary a (b+d) (h.trans (le_add_of_nonneg_right hd)))).coeHom =
        kernelSubobject (G.arr (screen_anti (unary_le h (le_add_of_nonneg_right hd))))) (x b) :
    Deep G ((ray f).act x) (b+d) ↔ Deep G x b := by
  obtain ⟨j,hx⟩ := x.exists_above
  let a : ℝ := min b (j ())
  have h : a ≤ b := min_le_left ..
  have g : b ≤ b + d := le_add_of_nonneg_right hd
  have lx : Low (unary a b h) j := fun | () => min_le_right ..
  have ly : Low (unary a (b+d) (h.trans g)) j := lx
  rw [deep_iff G (ray_above f hx) ly, deep_iff G hx lx,
    ray_crop f hx ly, ← crop_shift G (unary_le h g) hx ly]
  rw [← mem_kernelSubobject, ← mem_kernelSubobject, clip a b h]

end Line
end BSD.P3.Timepiece.Escapement.Prism

end OAI.NumberTheory.BirchSwinnertonDyer
