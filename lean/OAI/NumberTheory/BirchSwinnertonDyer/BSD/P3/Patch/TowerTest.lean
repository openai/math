module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Cofinal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestWindow

/-!
# Testing joint towers

For a slot of the patch space at an exact test, on which the window
cuts act nilpotently, the joint tower acts naturally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
open SharedCat _root_.CategoryTheory CategoryTheory Limits Function
open QSlot
open scoped SharedCat.Cut

universe u v w
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type} [Preorder C] {cs ps qs : List (Cut T)}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}

def Truncated (X : Space C T) (ps : List (Cut T)) : Prop :=
  ∀ a ∈ ps, X.shift a = 0

def NilAlong (X : Space C T) (cs : List (Cut T)) : Prop :=
  ∀ a ∈ cs, X.IsNil a

lemma NilAlong.truncated (h : X.NilAlong cs) : ∃ n : ℕ, X.Truncated (level cs n) := by
  induction cs with
  | nil => exact ⟨0,by simp [Truncated, level]⟩
  | cons a cs ih =>
    obtain ⟨n,hn⟩ := h a (by simp)
    obtain ⟨m,hm⟩ := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    refine ⟨max n m, fun _ hr => ?_⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    rcases List.mem_cons.mp hb with rfl | hb
    · exact shift_zero_larger hn (nsmul_le_nsmul_left b.2 (le_max_left ..))
    · exact shift_zero_larger (hm _ (List.mem_map_of_mem hb))
        (nsmul_le_nsmul_left b.2 (le_max_right ..))

lemma Truncated.map (h : X.Truncated ps) (f : Map X Y) (hf : Surjective f) :
    Y.Truncated ps := fun a ha => f.shift_zero_of_surjective hf (h a ha)

lemma Truncated.slot {f : Map X Y} (h : IsSlot ps f) : Y.Truncated ps :=
  fun _ ha => h.shift ha

lemma IsSlot.enlarge {f : Map X Y} (h : IsSlot ps f) (hq : Y.Truncated qs) :
    IsSlot (qs ++ ps) f := by
  suffices k : IsSlot qs (Map.id Y) from k.comp h
  refine ⟨?_, surjective_id, fun y => ⟨fun e => ?_,fun hy => ?_⟩⟩
  · exact Map.degree_id ..
  · rw [show y = 0 from e]; exact Subspace.zero_mem _
  · exact rel_induction (p := fun y => y = 0) hy rfl (fun a ha y => by rw [hq a ha]; rfl)
      (fun {_ _} e f => by rw [e,f,zero_add])


def IsSlot.conj {f : Map X Y} {g : Map X Z} (hf : IsSlot ps f) (hg : IsSlot ps g) :
    Map Y Y →+* Map Z Z where
  toFun a := (hf.compare hg).comp (a.comp (hg.compare hf))
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

end Space

open Space

variable {D : Type*} [Category* D] [Abelian D]
variable {F : T ⥤ C ⥤ D} {r : D ⥤ AddCommGrpCat.{u}}
variable [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
variable {Y : Space.{v} C T} {Z : Space.{w} C T} {f : Map (test F r) Y}

omit [r.Additive] in
lemma exists_from_test (hf : IsSlot ps f) (hq : Y.Truncated qs) :
    ∃ g : Map (test (QSlot F qs) r) Y, Surjective g ∧
      ∀ x, g (testNat (QSlot.π F qs) r x) = f x := by
  have hk : ∀ a ∈ qs, ∀ x, f ((test F r).shift a x) = 0 :=
    fun a ha x => by rw [f.map_shift, hq a ha]; rfl
  refine ⟨(test_isSlot F r qs).desc f hk, ?_, (test_isSlot ..).desc_apply f hk⟩
  intro y
  obtain ⟨x,rfl⟩ := hf.surjective y
  exact ⟨_,(test_isSlot ..).desc_apply ..⟩

omit [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] in
lemma exists_live_slot (hf : IsSlot ps f) (hn : Y.NilAlong cs) :
    ∃ qs, IsSlot qs f ∧ Live F cs qs := by
  obtain ⟨n,h⟩ := hn.truncated
  exact ⟨_,hf.enlarge h,(Live.level _ _ _).res (killed_of_subset _ (List.subset_append_left _ _))⟩

private lemma exists_tower_live (hf : IsSlot ps f) (l : Live F cs ps) :
    ∃ act : TowerEnd F cs →+* Map Y Y, (∀ a, (act a).Degree 0) ∧
      ∀ a x, (test_isSlot F r ps).compare hf (testNat (TowerEnd.slot ps l a) r x)
        = act a ((test_isSlot F r ps).compare hf x) := by
  let P := test_isSlot F r ps
  let act := (P.conj hf).comp ((testEnd _ r).comp (TowerEnd.slot ps l))
  refine ⟨act, fun a => ?_, fun a x => ?_⟩
  · exact (P.degree_compare hf).zero_comp ((degree_testNat _ _).zero_comp (hf.degree_compare P))
  · change _ = (P.compare hf) (testNat (TowerEnd.slot ps l a) r (hf.compare P (P.compare hf x)))
    rw [IsSlot.compare_compare]

omit [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] in
private lemma slot_level
    (l : Live F cs ps) (lr : Live F cs qs) (h : Restr F qs ps)
    (a : TowerEnd F cs) (x) :
    testNat (TowerEnd.slot ps l a) r (testNat (QSlot.res F _ _ h) r x) =
      testNat (QSlot.res F _ _ h) r (testNat (TowerEnd.slot qs lr a) r x) := by
  rw [← Map.comp_apply, ← testNat_comp, TowerEnd.res_slot, testNat_comp, Map.comp_apply]

private lemma exists_tower (hf : IsSlot ps f) (hn : Y.NilAlong cs) :
    ∃ act : TowerEnd F cs →+* Map Y Y, (∀ a, (act a).Degree 0) ∧
      ∀ {qs} (l : Live F cs qs) (g : Map (test (QSlot F qs) r) Y),
        (∀ x, g (testNat (QSlot.π F qs) r x) = f x) →
        ∀ a x, g (testNat (TowerEnd.slot qs l a) r x) = act a (g x) := by
  obtain ⟨ps,hp,lp⟩ := exists_live_slot hf hn
  obtain ⟨act,hd,ha⟩ := exists_tower_live hp lp
  refine ⟨act,hd,?_⟩
  intro qs l g hg a x
  obtain ⟨n,hn⟩ := lp.exists_level
  obtain ⟨m,hm⟩ := l.exists_level
  let ls := Live.level F cs (max n m)
  have ep := (Restr.level F cs (le_max_left n m)).trans hn
  have eq := (Restr.level F cs (le_max_right n m)).trans hm
  have e (z) : g (testNat (QSlot.res F _ _ eq) r z) =
      (test_isSlot ..).compare hp (testNat (QSlot.res F _ _ ep) r z) := by
    obtain ⟨z,rfl⟩ := (test_isSlot F r _).surjective z
    simp [← Map.comp_apply, ← testNat_comp]
    simp [hg]
  obtain ⟨z,rfl⟩ := surjective_testNat (QSlot.res F _ _ eq) r x
  rw [slot_level l ls, e, ← slot_level lp ls, ha, e]

/-- Testing operators on any slot where the tower directions
become nilpotent. -/
@[no_expose] def towerOn (hf : IsSlot ps f) (hn : Y.NilAlong cs) : TowerEnd F cs →+* Map Y Y :=
  (exists_tower hf hn).choose

lemma degree_towerOn (hf : IsSlot ps f) (hn : Y.NilAlong cs) (a) :
    (towerOn hf hn a).Degree 0 :=
  (exists_tower hf hn).choose_spec.1 a

lemma towerOn_from (hf : IsSlot ps f) (hn : Y.NilAlong cs)
    (l : Live F cs qs) (g : Map (test (QSlot F qs) r) Y)
    (he : ∀ x, g (testNat (QSlot.π F qs) r x) = f x) (a x) :
    g (testNat (TowerEnd.slot qs l a) r x) = towerOn hf hn a (g x) :=
  (exists_tower hf hn).choose_spec.2 l g he a x

lemma towerOn_zero (hf : IsSlot ps f) (hn : Y.NilAlong cs)
    (l : Live F cs qs) (h : Y.Truncated qs) (a) (ha : TowerEnd.slot qs l a = 0) :
    towerOn hf hn a = 0 := by
  obtain ⟨g,hg,he⟩ := exists_from_test hf h
  ext y
  obtain ⟨x,rfl⟩ := hg y
  rw [← towerOn_from _ _ l _ he, ha]
  erw [testNat_zero]
  simp

lemma towerOn_test (l : Live F cs ps) (a) (hn) :
    towerOn (test_isSlot F r ps) hn a = testNat (TowerEnd.slot ps l a) r := by
  ext
  exact (towerOn_from _ _ _ (Map.id _) (fun _ => rfl) _ _).symm

lemma towerOn_factor (hf : IsSlot ps f) (hn : Y.NilAlong cs)
    {g : Map (test F r) Z} (hg : IsSlot qs g) (hn' : Z.NilAlong cs)
    (k : Map Y Z) (he : ∀ x, k (f x) = g x) (a x) :
    k (towerOn hf hn a x) = towerOn hg hn' a (k x) := by
  obtain ⟨us,hu,l⟩ := exists_live_slot hf hn
  obtain ⟨m,hm,hme⟩ := exists_from_test hf (Truncated.slot hu)
  obtain ⟨z,rfl⟩ := hm x
  rw [← towerOn_from _ _ l m hme]
  exact towerOn_from hg hn' l (k.comp m) (by intro t; rw [Map.comp_apply,hme,he]) a z

lemma towerOn_testTower (hf : IsSlot ps f) (hn : Y.NilAlong cs)
    {c : Cut T} (h : [c] ⊆ cs) (hc : Y.Complete c) (a : TowerEnd F [c]) :
    towerOn hf hn (TowerEnd.widen h a) = hf.eval hc (testTower F r c a) := by
  obtain ⟨us,hu,l⟩ := exists_live_slot hf hn
  obtain ⟨m,hm,hme⟩ := exists_from_test hf (Truncated.slot hu)
  ext y
  obtain ⟨x,rfl⟩ := hm y
  have hc' := testSlot_complete _ r (l.subset h)
  rw [← towerOn_from _ _ l _ hme, ← (test_isSlot ..).eval_factor hf hc' hc _ hme,
    eval_testTower _ _ (l.subset h)]
  rfl

lemma towerOn_testWAct (hf : IsSlot ps f) (hn : Y.NilAlong cs)
    {c : Cut T} (h : [c] ⊆ cs) (hc : Y.Complete c)
    {R : Type*} [Semiring R] (ρ : R →+* TowerEnd F [c]) (a : R) :
    towerOn hf hn (TowerEnd.widen h (ρ a)) =
      (testWAct ρ r).atSlot hf hc a :=
  towerOn_testTower hf hn h hc (ρ a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
