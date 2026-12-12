import OAI.CategoryTheory.DG.SplitRestriction

/-!
The strict fixed subcategory of a slot-preserving endofunctor inherits projections.
-/

/-! ## Symmetric slots -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {R : J ⥤ J} {h : PreservesSlots R}

@[ext (flat := false)] structure FixedSubcategory {R : J ⥤ J} (_h : PreservesSlots R) where
  val : J
  fixed : R.obj val = val

namespace FixedSubcategory

@[ext (flat := false)] structure Hom (x y : FixedSubcategory h) where
  val : x.val ⟶ y.val
  fixed : eqToHom x.fixed ≫ val = R.map val ≫ eqToHom y.fixed

attribute [reassoc] Hom.fixed

instance : Category.{v} (FixedSubcategory h) where
  Hom := Hom
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by rw [f.fixed_assoc, g.fixed, R.map_comp, assoc]⟩
  id_comp _ := Hom.ext (id_comp _)
  comp_id _ := Hom.ext (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..)

def into (h : PreservesSlots R) : FixedSubcategory h ⥤ J where
  obj := val
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : Faithful (into h) where
  map_injective eq := Hom.ext eq

def slotEquiv (h : PreservesSlots R) (a : J) : Slot a ≃ Slot (R.obj a) := h.slots.choose a

def perm (x : FixedSubcategory h) : Equiv.Perm (Slot x.val) :=
  (slotEquiv h _).trans (Equiv.cast (congrArg Slot x.fixed))

variable {x y z : FixedSubcategory h}

private theorem cast_slotMap {a b : J} (e : a = b) (s) :
    slotMap (eqToHom e) s = some (cast (congrArg Slot e) s) := by
  subst e
  exact slotMap_id s

theorem slotMap_perm (f : x ⟶ y) (s) :
    slotMap f.val (x.perm s) = (slotMap f.val s).map y.perm := by
  have a := congrArg (fun g => slotMap g (slotEquiv h _ s)) f.fixed
  simp only [slotMap_comp, cast_slotMap, slotEquiv, h.slots.choose_spec] at a
  refine a.trans ?_
  cases slotMap f.val s <;> rfl

abbrev Orbit (x : FixedSubcategory h) : Type :=
  Quot (fun a b : Slot x.val => x.perm a = b)

def orbitClass (x : FixedSubcategory h) : Slot x.val → x.Orbit := Quot.mk _

theorem orbitClass_surj (x : FixedSubcategory h) : Function.Surjective x.orbitClass :=
  Quot.ind (fun _ => ⟨_, rfl⟩)

theorem orbitClass_perm (x : FixedSubcategory h) (s) : x.orbitClass (x.perm s) = x.orbitClass s :=
  (@Quot.sound _ (fun a b => x.perm a = b) s (x.perm s) rfl).symm

def orbitSlotMap (f : x ⟶ y) (q : x.Orbit) : Option y.Orbit :=
  Quot.lift (fun s => (slotMap f.val s).map y.orbitClass) (by
    rintro s _ rfl
    rw [slotMap_perm]
    cases slotMap f.val s <;> simp only [Option.map_none, Option.map_some, y.orbitClass_perm]) q

theorem slotMap_orbit (f : x ⟶ y) (s) :
    orbitSlotMap f (x.orbitClass s) = (slotMap f.val s).map y.orbitClass :=
  rfl

instance hasSlots : HasSlots (FixedSubcategory h) where
  Slot := Orbit
  finite x := Finite.of_surjective x.orbitClass x.orbitClass_surj
  slotMap := orbitSlotMap
  slotMap_id {x} q := by
    obtain ⟨s, rfl⟩ := x.orbitClass_surj q
    rw [slotMap_orbit]
    change (slotMap (𝟙 _) _).map _ = _
    rw [slotMap_id, Option.map_some]
  slotMap_comp {x y z} f g q := by
    obtain ⟨s, rfl⟩ := x.orbitClass_surj q
    rw [slotMap_orbit, slotMap_orbit]
    change (slotMap (f.val ≫ g.val) _).map _ = _
    rw [slotMap_comp]
    cases slotMap f.val s <;> rfl

theorem slotMap_orbitClass (f : x ⟶ y) (s) :
    slotMap f (x.orbitClass s) = (slotMap f.val s).map y.orbitClass :=
  rfl

theorem orbitClass_live (f : x ⟶ y) (s) :
    x.orbitClass s ∈ live f ↔ s ∈ live f.val := by
  rw [mem_live, mem_live, slotMap_orbitClass]
  cases slotMap f.val s <;> simp

theorem active (f : x ⟶ y) : Active f ↔ Active f.val :=
  ⟨fun a s => (orbitClass_live f s).mp (a _),
    fun a q => by obtain ⟨s,rfl⟩ := x.orbitClass_surj q; exact (orbitClass_live f s).mpr (a _)⟩

theorem inert (f : x ⟶ y) (a : Inert f.val) : Inert f := by
  choose b back unique using a
  dsimp only at back unique
  have q (t) : x.orbitClass (b t) = x.orbitClass (b (y.perm t)) := by
    rw [← orbitClass_perm x (b t)]
    exact congrArg x.orbitClass (unique _ _ (by rw [slotMap_perm, back, Option.map_some]))
  let inv : y.Orbit → x.Orbit :=
    Quot.lift (fun t => x.orbitClass (b t)) (by rintro _ _ rfl; exact q _)
  intro k
  refine ⟨inv k, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := y.orbitClass_surj k
    exact show slotMap f (x.orbitClass (b t)) = _ by rw [slotMap_orbitClass,back,Option.map_some]
  intro u hu
  obtain ⟨s, rfl⟩ := x.orbitClass_surj u
  rw [slotMap_orbitClass] at hu
  cases e : slotMap f.val s
  · rw [e] at hu; cases hu
  next t =>
    rw [e] at hu
    cases hu
    exact congrArg x.orbitClass (unique t s e)

private theorem proj_eqToHom {a b : J} (e : a = b) : Projects (eqToHom e) := by
  subst e; exact proj_id _

/-- An invariant projection has fixed target. -/
theorem fixed_proj {a : J} (p : x.val ⟶ a) (hp : Projects p)
    (e : ∀ s, x.perm s ∈ live p ↔ s ∈ live p) :
    ∃ h : R.obj a = a, eqToHom x.fixed ≫ p = R.map p ≫ eqToHom h := by
  have same : live (R.map p) = live (eqToHom x.fixed ≫ p) := by
    ext t
    obtain ⟨s, rfl⟩ := (slotEquiv h x.val).surjective t
    rw [mem_live_comp (cast_slotMap _ _) p]
    change _ ↔ x.perm s ∈ live p
    rw [e, mem_live, mem_live, slotEquiv, h.slots.choose_spec]
    cases slotMap p s <;> simp
  obtain ⟨w, g⟩ := HasProjections.proj_unique (h.projects hp) (proj_comp (proj_eqToHom _) hp) same
  exact ⟨w, g.symm⟩

instance : HasProjections (FixedSubcategory h) where
  toHasSlots := hasSlots
  Projects _ _ p := Projects p.val
  proj_mult := {
    id_mem _ := proj_id _
    comp_mem _ _ := proj_comp }
  proj_inert hp := inert _ (HasProjections.proj_inert hp)
  proj_exists x s := by
    obtain ⟨a, p, hp, l⟩ := HasProjections.proj_exists x.val (x.orbitClass ⁻¹' s)
    obtain ⟨e, w⟩ := fixed_proj p hp (fun t => by simp only [l, Set.mem_preimage, orbitClass_perm])
    refine ⟨⟨a, e⟩, ⟨p, w⟩, hp, ?_⟩
    ext t; obtain ⟨u, rfl⟩ := x.orbitClass_surj t
    rw [orbitClass_live]
    exact (l ▸ Iff.rfl)
  proj_unique {x y z p q} hp hq w := by
    obtain ⟨e, b⟩ := HasProjections.proj_unique hp hq (by
      ext u; rw [← orbitClass_live, ← orbitClass_live, w])
    cases FixedSubcategory.ext e
    exact ⟨rfl, Hom.ext b⟩
  proj_epi {x y p} hp := by
    have := HasProjections.proj_epi hp
    exact ⟨fun _ _ w => Hom.ext ((cancel_epi p.val).mp (congrArg Hom.val w))⟩
  factor {x y} f := by
    obtain ⟨a, p, g, hp, hg, e⟩ := HasProjections.factor f.val
    obtain ⟨wa, w⟩ := fixed_proj p hp (by
      intro u
      rw [← hg.live_comp p, e, ← orbitClass_live, ← orbitClass_live, orbitClass_perm])
    have tail : eqToHom wa ≫ g = R.map g ≫ eqToHom y.fixed := by
      have := HasProjections.proj_epi (h.projects hp)
      rw [← cancel_epi (R.map p), ← assoc, ← w, assoc, e, f.fixed, ← assoc, ← R.map_comp, e]
    exact ⟨⟨a, wa⟩, ⟨p, w⟩, ⟨g, tail⟩, hp, (active _).mpr hg, Hom.ext e⟩

theorem preservesCuts (h : PreservesSlots R) : PreservesCuts (into h) where
  active := (active _).mp
  blank x e := ⟨fun s => e.false (x.orbitClass s)⟩
  projects hp := hp
  cuts {x a b p q} c := ⟨c.fst, c.snd, by
    ext s
    change s ∈ live q.val ↔ s ∉ live p.val
    rw [← orbitClass_live, ← orbitClass_live, c.compl]
    exact Iff.rfl⟩

theorem cuts_iff_underlying {p : x ⟶ y} {q : x ⟶ z} : Cuts p q ↔ Cuts p.val q.val := by
  refine ⟨(preservesCuts h).cuts, fun c => ⟨c.fst, c.snd, ?_⟩⟩
  ext s; obtain ⟨u, rfl⟩ := x.orbitClass_surj s
  rw [orbitClass_live, Set.mem_compl_iff, orbitClass_live, c.compl]
  exact Iff.rfl

theorem from_preservesCuts {K : Type*} [Category* K] [HasProjections K] {F : K ⥤ FixedSubcategory h}
    (t : PreservesCuts (F ⋙ into h)) : PreservesCuts F where
  active f := (active _).mpr (t.active f)
  blank x e := ⟨fun s => by
    obtain ⟨u, rfl⟩ := (F.obj x).orbitClass_surj s
    exact (t.blank x e).false u⟩
  projects p := t.projects p
  cuts c := cuts_iff_underlying.mpr (t.cuts c)

end FixedSubcategory

end

end OAI.CategoryTheory.DG
