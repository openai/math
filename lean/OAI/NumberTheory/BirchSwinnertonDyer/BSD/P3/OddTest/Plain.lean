module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Road
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationSystems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests

/-!
# Raw meromorphic and Laurent slots

Specialize to our test context. Variables are arrows in the actual
abelian realization (not in outer pro).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
open Raw P4 Wide _root_.CategoryTheory CategoryTheory Limits

variable {C : Context}

abbrev Actual (C : Context) := C.R.sat.RAb

/-! ## Depth on Laurent slots -/

variable {U : Actual C} {X Y : Band (Actual C)} {x y : U ⟶ X.L} {d d' : ℝ}

def At (X : Band (Actual C)) (d : ℝ) (x : U ⟶ X.L) : Prop :=
  ∃ t, t ≫ X.jetι d = x

namespace At

lemma zero : At X d (0 : U ⟶ _) := ⟨0,by simp⟩

lemma add (hx : At X d x) (hy : At X d y) : At X d (x+y) :=
  let ⟨s,hs⟩ := hx; let ⟨t,ht⟩ := hy
  ⟨s+t, by rw [Preadditive.add_comp,hs,ht]⟩

lemma sub (hx : At X d x) (hy : At X d y) : At X d (x-y) :=
  let ⟨s,hs⟩ := hx; let ⟨t,ht⟩ := hy
  ⟨s-t, by rw [Preadditive.sub_comp,hs,ht]⟩

open Subobject

lemma image_factor {C' : Type*} [Category* C'] [Abelian C']
    {A B Z : C'} (a : A ⟶ Z) (b : B ⟶ Z) [Mono b] :
    imageSubobject a ≤ imageSubobject b ↔ ∃ f, f ≫ b = a := by
  constructor
  · rw [imageSubobject_mono b, image_le_iff]
    intro h
    refine ⟨(mk b).factorThru a h ≫ (underlyingIso _).hom,?_⟩
    simp
  · rintro ⟨f,rfl⟩
    rw [image_comp]
    exact push_le_image ..

lemma iff_image : At X d x ↔ imageSubobject x ≤ X.depth d := by
  rw [Band.depth_eq_image, image_factor]
  rfl

lemma weaken (hx : At X d x) (h : d' ≤ d) : At X d' x :=
  iff_image.mpr ((iff_image.mp hx).trans (X.depth_anti h))

lemma pre {V : Actual C} (hx : At X d x) (f : V ⟶ U) : At X d (f ≫ x) :=
  let ⟨t,ht⟩ := hx
  ⟨f ≫ t,by simp [ht]⟩

lemma jet (t : U ⟶ X.J d) :
    At X d' (t ≫ X.jetι d) ↔ t ≫ X.jetπ d d' = 0 := by
  rw [iff_image,image_comp,push_le_iff_le_pull,Band.pull_depth,image_le_kernel_iff]

lemma map (hx : At X d x) {m : X ⟶ Y} (h : m.Allows d d') :
    At Y d' (x ≫ m.mapL) := by
  rw [iff_image,image_comp,push_le_iff_le_pull]
  exact (iff_image.mp hx).trans (m.mapL_depth h)

lemma app_mono {k k'} {m : X ⟶ Y}
    (reflect : ∀ {V : Actual C} (x : V ⟶ X.L), At Y k' (x ≫ m.mapL) → At X k x)
    (h : m.Allows d d') (r : m.Allows k k') :
    Mono (m.app h r) := by
  refine Preadditive.mono_of_cancel_zero _ fun a ha => ?_
  rw [← cancel_epi (pullback.fst a (X.jetπ d k)), comp_zero, pullback.condition, ← jet]
  apply reflect
  rw [Category.assoc, m.jetι_mapL h, ← Category.assoc, jet, Category.assoc,
    m.mapJ_π h r, ← pullback.condition_assoc, ha, comp_zero]

end At

namespace Trial

variable (T : Trial C)

abbrev Rep := Global T.S

abbrev atlas := rational T.S

abbrev Arc := wheel T.S C

abbrev pt (i : T.I) : T.Arc := vx T.S i

variable (M : T.Rep) (a : T.Arc) (v : Place ℚ)

abbrev raw := T.D.wide a.val M.ab

abbrev band := (T.raw M a).band v

abbrev L := (T.band M a v).L

abbrev G := (T.raw M a).M T.region

abbrev loc := (T.raw M a).loc T.region v

abbrev mer := T.D.V a

abbrev chart := a.up (Node.toLaur T.S v)

abbrev pipe := T.D.V (T.chart a v)

abbrev Pencil (U : Actual C) := ∀ i : T.I, U ⟶ T.L M (T.pt i) v

abbrev Note (U : Actual C) := ∀ i : T.I, U ⟶ T.G M (T.pt i)

variable {a} {b : T.Arc}

abbrev moveL (h : a ≤ b) : T.L M a v ⟶ T.L M b v :=
  ((T.atlas.L M v).system T.D).map
    (homOfLE (show T.chart a v ≤ T.chart b v from h))

abbrev moveG (h : a ≤ b) : T.G M a ⟶ T.G M b :=
  ((T.atlas.M M).system T.D).map (homOfLE h)

variable (a) in
lemma loc_route :
    ((T.atlas.locRoute M v).systemMap T.D).app a = T.loc M a v := by
  refine ((T.atlas.locRoute_matched M v).systemMap_jump rfl rfl T.D a).trans ?_
  exact (congrArg (_ ≫ ·) ((T.pipe a v).map_id M.ab)).trans
    ((Category.comp_id _).trans (Node.jump_laur (T.raw M a) (Node.toLaur _ _)))

@[reassoc] lemma move_loc (h : a ≤ b) :
    T.moveG M h ≫ T.loc M b v = T.loc M a v ≫ T.moveL M v h := by
  have k := ((T.atlas.locRoute M v).systemMap T.D).naturality (homOfLE h)
  rw [T.loc_route,T.loc_route] at k
  exact k

variable (a)

abbrev Lsys := (T.atlas.laur v).system T.D (T.atlas.locDial v)
abbrev Gsys := T.atlas.glob.system T.D (Atlas.globDial ℚ T.S)

variable {M} {N : T.Rep}

abbrev mapG (f : M ⟶ N) : T.G M a ⟶ T.G N a :=
  (T.mer a).map (ab f)

abbrev mapL (f : M ⟶ N) : T.L M a v ⟶ T.L N a v :=
  (T.pipe a v).map (ab f)

lemma Gsys_map (f : M ⟶ N) :
    (T.Gsys.map f).app a = T.mapG a f :=
  T.atlas.glob.system_map_app T.D (Atlas.globDial ℚ T.S) rfl f _

lemma Lsys_map (f : M ⟶ N) :
    ((T.Lsys v).map f).app (T.chart a v) = T.mapL a v f :=
  (T.atlas.laur v).system_map_app T.D (T.atlas.locDial v) rfl f _

@[reassoc] lemma ab_loc (g : M.ab ⟶ N.ab) :
    (T.mer a).map g ≫ T.loc N a v = T.loc M a v ≫ (T.pipe a v).map g :=
  (T.D.coeff a.val g).mapM_loc (S := T.region)
    ((T.D.coeff _ g).integral_of_fits _ (T.D.coeff_fits _ _) (by simp)) v

@[reassoc] lemma map_loc (f : M ⟶ N) :
    T.mapG a f ≫ T.loc N a v = T.loc M a v ≫ T.mapL a v f :=
  T.ab_loc ..

variable {a}

@[reassoc] lemma move_mapL (h : a ≤ b) (f : M ⟶ N) :
    T.moveL M v h ≫ T.mapL b v f = T.mapL a v f ≫ T.moveL N v h := by
  rw [← Lsys_map,← Lsys_map]
  exact ((T.Lsys v).map f).naturality _

@[reassoc] lemma move_mapG (h : a ≤ b) (f : M ⟶ N) :
    T.moveG M h ≫ T.mapG b f = T.mapG a f ≫ T.moveG N h := by
  rw [← Gsys_map,← Gsys_map]
  exact (T.Gsys.map f).naturality _

lemma at_coeff (g : M.ab ⟶ N.ab) {x : U ⟶ T.L M a v}
    (hx : At (T.band M a v) d x) :
    At (T.band N a v) d (x ≫ (T.pipe a v).map g) :=
  hx.map ((T.D.coeff_fits a.val g v).refl _)

variable (M)

lemma root_reflect {e : T.E} (he : e.Deep T.D) (x : U ⟶ T.L M (T.pt e.rt) v) :
    At (T.band M e.a v) d (x ≫ T.moveL M v e.le_rt) ↔
      At (T.band M (T.pt e.rt) v) d x := by
  have eq : T.moveL M v e.le_rt =
      ((T.D.shift T.D _ _ M.ab).localMap v).mapL :=
    ((T.atlas.L M v).system_map_root rfl T.D (T.chart (T.pt e.rt) v)
      (T.chart e.a v) _ e.same).trans (move_app ..)
  rw [At.iff_image, At.iff_image, Subobject.image_comp, Subobject.push_le_iff_le_pull, eq]
  exact iff_of_eq (congrArg (imageSubobject x ≤ ·)
    (T.D.depth_planted he (T.vx_valid _) e.a.valid M.ab v d))

/-! ## Variables and differences -/

abbrev writeN (x : T.Note M U) : T.Pencil M v U :=
  fun i => x i ≫ T.loc M (T.pt i) v

def diffG (x : T.Note M U) (e : T.E) : U ⟶ T.G M e.a :=
  x e.rt ≫ T.moveG M e.le_rt - x e.lf ≫ T.moveG M e.le_lf

def diff (x : T.Pencil M v U) (e : T.E) : U ⟶ T.L M e.a v :=
  x e.rt ≫ T.moveL M v e.le_rt - x e.lf ≫ T.moveL M v e.le_lf

lemma diff_loc (x : T.Note M U) (e) :
    T.diffG M x e ≫ T.loc M e.a v = T.diff M v (T.writeN M v x) e := by
  simp only [diffG,diff,writeN,Preadditive.sub_comp,Category.assoc,move_loc]

lemma diff_pre (x : T.Pencil M v U) {V : Actual C} (u : V ⟶ U) (e) :
    u ≫ T.diff M v x e = T.diff M v (fun i => u ≫ x i) e := by
  simp only [diff,Preadditive.comp_sub,Category.assoc]

variable {M}

abbrev pencilMap (f : M ⟶ N) (x : T.Pencil M v U) : T.Pencil N v U :=
  fun i => x i ≫ T.mapL (T.pt i) v f

lemma diff_map (f : M ⟶ N) (x : T.Pencil M v U) (e) :
    T.diff M v x e ≫ T.mapL e.a v f = T.diff N v (T.pencilMap v f x) e := by
  simp only [diff,pencilMap,Preadditive.sub_comp,Category.assoc,move_mapL]


/-! ## Measuring a trial -/

structure Measure where
  p : Nat.Primes
  n : ℕ
  M : T.Rep
  stamp : T.P.Stamp p n M

namespace Measure

variable {T} (m : T.Measure)

abbrev B := m.stamp.B
abbrev i := m.stamp.i

variable {v}

lemma at_i {x : U ⟶ T.L m.M a v}
    (hx : At (T.band m.M a v) d x) :
    At (T.band m.B a v) d (x ≫ T.mapL a v m.i) :=
  T.at_coeff v _ hx

end Measure
end Trial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
