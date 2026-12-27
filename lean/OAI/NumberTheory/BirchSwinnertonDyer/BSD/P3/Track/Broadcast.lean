module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Matching
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Readout

/-!
# Aerial

Sat actions compatible with the mesh events preserve the refined
decrease kernels. Application to broadcasts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat
open scoped Cut RootOrder

variable {p : Nat.Primes} {I : Type} [Finite I]

theorem Tray.sends_K {C : Type*} [Category* C] [Preadditive C]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {P : Obj C ⥤ A} [P.Additive] (F : Tray p I P) [F.E.Valid]
    {D E w : Root I} {q : Cut (Fine p I)}
    (f : Sat F.V F.V w) (le : D+w ≤ E)
    (mesh : ∀ n B,
      (F.read D n).e B ≫ f.app D E le = f.app D E le ≫ (F.read E n).e B) :
    ((F.E.K D q).fmap Tray.fold).push (P.map (f.app _ _ le)) ≤ (F.E.K E q).fmap Tray.fold := by
  let g : F.E.V.obj D ⟶ F.E.V.obj E := ObjectProperty.homMk (P.map (f.app _ _ le))
  change Subobject.push (Tray.fold.map g) _ ≤ _
  rw [← Subobject.fmap_push]
  apply Subobject.fmap_mono
  apply F.E.sends_K
  · intro x _
    have k : D - x.val + w ≤ E - x.val := by
      rw [sub_add_eq_add_sub]
      exact sub_le_sub le le_rfl
    refine ⟨ObjectProperty.homMk (P.map (f.app _ _ k)), ObjectProperty.hom_ext _ ?_⟩
    change P.map (F.down D x) ≫ P.map (f.app _ _ le) =
      P.map (f.app _ _ k) ≫ P.map (F.down E x)
    rw [← P.map_comp, ← P.map_comp]
    congr 1
    exact (f.pre ..).trans (f.post ..).symm
  · intro n B
    apply ObjectProperty.hom_ext
    change P.map ((F.read D n).e B) ≫ P.map (f.app _ _ le) =
      P.map (f.app _ _ le) ≫ P.map ((F.read E n).e B)
    rw [← P.map_comp, ← P.map_comp, mesh]

open QSlot

private theorem tint_sat {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Preadditive C] {F : T ⥤ C} {x y : Cut T}
    (h : Tint F x y) {d e w} (f : Sat F F w) (le : d+w ≤ e) :
    h.proj.app d ≫ f.app d e le = f.app d e le ≫ h.proj.app e := by
  have k (x) : ∃ g, inc F x d ≫ f.app d e le = g ≫ inc F x e := by
    refine ⟨f.app _ _ ?_,(f.pre ..).trans (f.post ..).symm⟩
    rw [sub_add_eq_add_sub]
    exact sub_le_sub le le_rfl
  exact (h.splits d).commute (h.splits e) (k x) (k y)

open Daylight
variable [LinearOrder I] (R : Realization) [R.World] {x : ℝ} {d : Pole} (f : R.OSat x d)
  (c p : Nat.Primes) (n : ℕ)

section
variable (B : AxBlock ℝ (Option I)) (i : I)

abbrev rowFan : Sat (film R c p n B) (film R c p n B) (.unary (some i) d) :=
  ((R.fan f (c.val^n) B (some i)).qslot [seat p R.b]).Γ

variable {D E : Root I} (hi : B.k (some i) = x) (le : D + Twist.unary (some i) d ≤ E)
include hi

private theorem fan_time (s : Set ℝ) (hs : MeasurableSet s) :
    (time R c p n B s).app D ≫ (rowFan R f c p n B i).app D E le =
      (rowFan R f c p n B i).app D E le ≫ (time R c p n B s).app E := by
  by_cases h : c = p
  · subst c
    rw [time_hit]
    change ((acts R p n B).eval (.time s)).app D ≫ _ =
      _ ≫ ((acts R p n B).eval (.time s)).app E
    rw [acts,WindowActions.map_eval]
    have k := (R.window_fan p n B (by simp) hi f (.time s)).app (seatLive R p p n B) D E le
    exact ((sections _ _).map_comp ..).symm.trans
      ((congrArg (sections _ _).map k.symm).trans ((sections _ _).map_comp ..))
  · rw [time_miss _ _ _ _ _ h, Events.dirac_apply _ _ hs]
    split_ifs
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (zero_comp ..).trans (comp_zero ..).symm

theorem fan_read (l) (b : PhaseBlock p l) :
    ((plate R c p n B .absolute).read D l).e b ≫ (rowFan R f c p n B i).app D E le =
      (rowFan R f c p n B i).app D E le ≫ ((plate R c p n B .absolute).read E l).e b := by
  change ((ribbon R c p n B .absolute).read D l).e b ≫ _ = _ ≫ ((ribbon R c p n B .absolute).read E l).e b
  rw [ribbon_eq]
  change ((dial R c p n B .absolute).event b).app D ≫ _ =
    _ ≫ ((dial R c p n B .absolute).event b).app E
  rw [event_eq]
  let a := tint R c p n B b.places
  let t := time R c p n B b.times
  change (a.proj.app D ≫ t.app D) ≫ _ = _ ≫ a.proj.app E ≫ t.app E
  rw [Category.assoc, fan_time R f c p n B i hi le _ b.measurableSet_times,
    ← Category.assoc, tint_sat, Category.assoc]

omit hi in
theorem fan_π :
    (filmπ R c p n B).app D ≫ (rowFan R f c p n B i).app D E le =
      (R.fan f (c.val^n) B (some i)).Γ.app D E le ≫ (filmπ R c p n B).app E := by
  have k := (R.fan f (c.val^n) B (some i)).π_qslot [seat p R.b] D E le
  exact ((sections _ _).map_comp ..).symm.trans
    ((congrArg (sections _ _).map k).trans ((sections _ _).map_comp ..))

end

open Refinement
variable {R c p} {z : ℝ} (M : Refinement R z c p)
  (B : AxBlock (Axis z) I) (i : I) (hi : (B.k i).val = x)
  {U U' : Plain I} {D D' : Fine p I}
local notation "P" => peer M n B
local notation "Q" => poolTest R c n B.booth
local notation "F" => Obj.change (M.agreeOver n B)
local notation "fo" => R.fan f (c.val^n) B.ord i
include hi

theorem curtain_fan
    (le : U + Twist.unary i d ≤ U')
    (k : hang R.ref U + Twist.unary (some i) d ≤ hang R.ref U') :
    (P).map ((F).map ((fo).Γ.app U U' le)) ≫ curtain M n B U' =
      curtain M n B U ≫ (rowFan R f c p n B.booth i).app _ _ k := by
  have h := chain_three
    ((hop M n B).hom.naturality ((fo).Γ.app U U' le))
    ((R.fan_grow f (c.val^n) (i := i) free B.sub_booth hi).comm U U' le)
    (fan_π R f c p n B.booth i k).symm
  exact h

omit hi

section
variable {C A H : Type*} [Category* C] [Category* A] [Category* H] [Abelian H]
theorem via_split {x y z : C} (g : x ⟶ z) (f : y ⟶ z) (L : C ⥤ H)
    (s : IsSplitMono f) (inj : Function.Injective (L.map (X := x) (Y := z)))
    (le : imageSubobject (L.map g) ≤ imageSubobject (L.map f)) :
    ∃ u, u ≫ f = g := by
  refine ⟨g ≫ retraction f, inj ?_⟩
  rw [Category.assoc, L.map_comp]
  refine Eq.trans ?_ (Category.comp_id _)
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← Subobject.image_le_kernel_iff]
  refine le.trans (Subobject.image_le_kernel_iff.mpr ?_)
  rw [Preadditive.comp_sub, Category.comp_id, ← L.map_comp, ← Category.assoc,
    IsSplitMono.id, Category.id_comp, sub_self]

private theorem carry (L : C ⥤ A) (N : A ⥤ H)
    {x x' y y' : C} {z z' : A}
    {a : x ⟶ y} {b : x' ⟶ y'} {r : L.obj y ⟶ z} {s : L.obj y' ⟶ z'}
    {f : y ⟶ y'} {g : z ⟶ z'}
    (iso : IsIso s) (eq : L.map f ≫ s = r ≫ g)
    (le : (imageSubobject (N.map (L.map a ≫ r))).push (N.map g) ≤
      imageSubobject (N.map (L.map b ≫ s))) :
    imageSubobject ((L ⋙ N).map (a ≫ f)) ≤ imageSubobject ((L ⋙ N).map b) := by
  change imageSubobject (N.map (L.map (a ≫ f))) ≤ imageSubobject (N.map (L.map b))
  apply (Subobject.push_le_push_iff (N.map s)).mp
  rw [← Subobject.image_comp, ← Subobject.image_comp, ← N.map_comp,
    ← N.map_comp, L.map_comp, Category.assoc, eq, ← Category.assoc,
    N.map_comp, Subobject.image_comp]
  exact le

end

local notation "S" => M.agreeTxn n B
omit [LinearOrder I] in
theorem fine_repr (g : D.Wide) : (reps _).essImage ((Γ ((M.fplus n).mat B)).obj D) :=
  ⟨_,⟨((M.fplus n).wideIso B g).symm⟩⟩

theorem plain_repr (u : U.Green) :
    (reps _).essImage ((F).obj ((Γ ((R.framem (c.val^n)).mat B.ord)).obj U)) :=
  ⟨_,⟨((M.fplus n).atIso (endLoc R B p u)).symm ≪≫ ((S).app U).symm⟩⟩

include hi
theorem by_curtain (g : D.Wide) (g' : D'.Wide) (u' : U'.Green)
    (l : D ≤ zoom p U) (l' : D' ≤ zoom p U') (eq : gap l = gap l')
    (le : U + Twist.unary i d ≤ U') :
    ∃ a, a ≫ float S l' = float S l ≫ (F).map ((fo).Γ.app U U' le) := by
  refine via_split _ _ (scan M n B) (float_split M n B g' u'.wide l')
    (scan_injective M n B (fine_repr n M B g) (plain_repr n M B u')) ?_
  have k : hang R.ref U + Twist.unary (some i) d ≤ hang R.ref U' :=
    (R.fan_grow f (c.val^n) (i := i) free B.sub_booth hi).fee le
  refine carry P Q (curtain_iso M n B u') (curtain_fan f n M B i hi le k) ?_
  rw [← aperture, ← aperture, aperture_image, aperture_image, eq]
  exact (plate R c p n B.booth .absolute).sends_K (rowFan R f c p n B.booth i) k
    (fan_read R f c p n B.booth i hi k)

theorem can_extend :
    ∃ g : Sat ((M.fplus n).mat B) ((M.fplus n).mat B) (.unary i (ordinary _ d)),
      (S).Rel S fo g := by
  refine M.install n B fo ?_
  intro D g g'
  obtain ⟨T,k⟩ : ∃ T, D ≤ zoom p T := ⟨_,(Tight.of_cap R.ref D).le⟩
  let a := (Twist.unary i d : Plain I)
  obtain ⟨V,j,hv,w⟩ := (T+a).exists_null_ge_wideWith 0
  let U := V - a
  have l : D ≤ zoom p U := k.trans (map_rel _ (le_sub_iff_add_le.mpr j))
  have h : (U+a).Green := by rw [sub_add_cancel]; exact ⟨hv,w.le_width⟩
  apply CanFit.at_one (M.controls n B).rigid l
  refine by_curtain f n M B i hi g g' h l _ ?_ le_rfl
  apply Subtype.ext
  change _ - D = zoom p (_ + _) - _
  rw [map_add, show zoom p a = _ from ordTw_unary .., add_sub_add_right_eq_sub]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
