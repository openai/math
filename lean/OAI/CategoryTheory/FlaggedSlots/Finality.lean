import OAI.Geometry.Skein.CylinderSubstitution

/-!
A factorization through compatible flags contracts the comma categories used to prove finality of
the functor on pairs of slots.
-/

namespace OAI.CategoryTheory.FlaggedSlots

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category

variable {B : Type} [SmallCategory B] [HasProjections B] {x y z : B}

abbrev SlotPair (x : B) := Slot x × Slot x

def Diagonal (a : SlotPair x) : Prop := a.1 = a.2

structure MapsPair (f : x ⟶ y) (a : SlotPair x) (b : SlotPair y) : Prop where
  fst : slotMap f a.1 = some b.1
  snd : slotMap f a.2 = some b.2

namespace MapsPair
variable {f : x ⟶ y} {g : y ⟶ z} {a : SlotPair x} {b : SlotPair y} {c : SlotPair z}

lemma id (a : SlotPair x) : MapsPair (𝟙 x) a a := ⟨slotMap_id _, slotMap_id _⟩

lemma of_id {b : SlotPair x} (l : MapsPair (𝟙 x) a b) : a = b :=
  Prod.ext (by simpa using l.fst) (by simpa using l.snd)

lemma comp (lf : MapsPair f a b) (lg : MapsPair g b c) : MapsPair (f ≫ g) a c :=
  ⟨by rw [slotMap_comp, lf.fst]; exact lg.fst, by rw [slotMap_comp, lf.snd]; exact lg.snd⟩

lemma split (l : MapsPair (f ≫ g) a c) : ∃ b, MapsPair f a b ∧ MapsPair g b c := by
  obtain ⟨l, r⟩ := l
  rw [slotMap_comp, Option.bind_eq_some_iff] at l r
  obtain ⟨i, w, t⟩ := l
  obtain ⟨j, v, s⟩ := r
  exact ⟨(i, j), ⟨w, v⟩, ⟨t, s⟩⟩

lemma exits (h : Active f) (a : SlotPair x) : ∃ b, MapsPair f a b := by
  obtain ⟨i, w⟩ := h a.1
  obtain ⟨j, t⟩ := h a.2
  exact ⟨(i, j), w, t⟩

lemma enters (h : Inert f) (b : SlotPair y) : ∃ a, MapsPair f a b := by
  obtain ⟨i, w, _⟩ := h b.1
  obtain ⟨j, t, _⟩ := h b.2
  exact ⟨(i, j), w, t⟩

lemma diagonal_out (l : MapsPair f a b) (ha : Diagonal a) : Diagonal b :=
  Option.some.inj (by rw [← l.fst, ← l.snd, show a.1 = a.2 from ha])

lemma diagonal_in (l : MapsPair f a b) (h : Inert f) (hb : Diagonal b) : Diagonal a :=
  (h b.2).unique (l.fst.trans (congrArg _ hb)) l.snd

end MapsPair

structure FlagSystem (B : Type) [SmallCategory B] [HasProjections B] where
  vert : MorphismProperty B
  [mult : vert.IsMultiplicative]
  compatible {x : B} (a : SlotPair x) : Prop
  agrees {x y : B} {f : x ⟶ y} {a b} (l : MapsPair f a b) : Prop
  self {x y : B} {f : x ⟶ y} {a b} (l : MapsPair f a b) : Diagonal a → agrees l
  shape {x y : B} {f : x ⟶ y} {a b} (l : MapsPair f a b) :
    agrees l → compatible a ∧ compatible b
  past {x y : B} {f : x ⟶ y} {a b} (l : MapsPair f a b) :
    vert f → compatible b → agrees l
  pair {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {a b c}
    (l : MapsPair f a b) (m : MapsPair g b c) : agrees l → agrees m → agrees (l.comp m)
  agrees_of_comp {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {a b c}
    (l : MapsPair f a b) (m : MapsPair g b c) :
    (Projects f ∨ vert g) → agrees (l.comp m) → agrees l ∧ agrees m

attribute [instance] FlagSystem.mult

namespace FlagSystem

@[ext] structure Flag (p : FlagSystem B) (x : B) where
  mark : Set (SlotPair x)
  diagonal {a} : Diagonal a → a ∈ mark
  fit {a} : a ∈ mark → p.compatible a

variable {p : FlagSystem B} {f : x ⟶ y} {g : y ⟶ z}

lemma compatible_diagonal {a : SlotPair x} (h : Diagonal a) : p.compatible a :=
  (p.shape _ (p.self (MapsPair.id a) h)).1

def discrete (p : FlagSystem B) (x : B) : p.Flag x where
  mark a := Diagonal a
  diagonal h := h
  fit := compatible_diagonal

variable {R R' : p.Flag x} {S S' : p.Flag y} {T : p.Flag z}

def Flag.meet (R R' : p.Flag x) : p.Flag x where
  mark := R.mark ∩ R'.mark
  diagonal h := ⟨R.diagonal h, R'.diagonal h⟩
  fit h := R.fit h.1

def PreservesFlag (f : x ⟶ y) (R : p.Flag x) (S : p.Flag y) : Prop :=
  ∀ ⦃a b⦄ (l : MapsPair f a b), b ∈ S.mark → p.agrees l ∧ a ∈ R.mark

namespace PreservesFlag

theorem mono (h : PreservesFlag f R S) (r : R.mark ⊆ R'.mark)
    (s : S'.mark ⊆ S.mark) : PreservesFlag f R' S' :=
  fun _ _ l hs => (h l (s hs)).imp (fun t => t) (fun t => r t)

theorem meet (h : PreservesFlag f R S) (k : PreservesFlag f R' S') :
    PreservesFlag f (R.meet R') (S.meet S') :=
  fun _ _ l hs => ⟨(h l hs.1).1, (h l hs.1).2, (k l hs.2).2⟩

theorem id_iff : PreservesFlag (𝟙 x) R R' ↔ R'.mark ⊆ R.mark :=
  ⟨fun h a ha => (h (MapsPair.id a) ha).2,
   fun h _ _ l hs => ⟨p.past l (p.vert.id_mem _) (R'.fit hs), l.of_id.symm ▸ h hs⟩⟩

theorem id (R : p.Flag x) : PreservesFlag (𝟙 x) R R := id_iff.mpr (fun _ a => a)

theorem comp (h : PreservesFlag f R S) (k : PreservesFlag g S T) : PreservesFlag (f ≫ g) R T := by
  intro a c l t
  obtain ⟨b, m, n⟩ := l.split
  obtain ⟨e, r⟩ := k n t
  obtain ⟨d, s⟩ := h m r
  exact ⟨p.pair m n d e, s⟩

end PreservesFlag

/-- Minimal source flag mapping to a target flag by a vertical active map. -/
def Flag.pull (S : p.Flag y) (ha : Active f) (hv : p.vert f) : p.Flag x where
  mark a := ∃ b, MapsPair f a b ∧ b ∈ S.mark
  diagonal {a} h := by
    obtain ⟨b, l⟩ := MapsPair.exits ha a
    exact ⟨b, l, S.diagonal (l.diagonal_out h)⟩
  fit := by
    rintro _ ⟨b, l, h⟩
    exact (p.shape _ (p.past l hv (S.fit h))).1

theorem PreservesFlag.pull (S : p.Flag y) (ha : Active f) (hv : p.vert f) :
    PreservesFlag f (S.pull ha hv) S :=
  fun _ b l h => ⟨p.past l hv (S.fit h), b, l, h⟩

theorem PreservesFlag.to_pull (h : PreservesFlag (f ≫ g) R T) (ha : Active g) (hv : p.vert g) :
    PreservesFlag f R (T.pull ha hv) := by
  rintro a b l ⟨c, m, hc⟩
  obtain ⟨t, r⟩ := h (l.comp m) hc
  exact ⟨(p.agrees_of_comp l m (.inr hv) t).1, r⟩

/-- Maximal target flag for an inert map. -/
def Flag.push (R : p.Flag x) (hf : Inert f) : p.Flag y where
  mark b := ∀ ⦃a⦄ (l : MapsPair f a b), p.agrees l ∧ a ∈ R.mark
  diagonal h _ l := ⟨p.self l (l.diagonal_in hf h), R.diagonal (l.diagonal_in hf h)⟩
  fit {b} h := by
    obtain ⟨a, l⟩ := MapsPair.enters hf b
    exact (p.shape l (h l).1).2

theorem PreservesFlag.push (R : p.Flag x) (hf : Inert f) :
    PreservesFlag f R (R.push hf) := fun _ _ l h => h l

theorem PreservesFlag.from_push (h : PreservesFlag (f ≫ g) R T) (hf : Inert f)
    (hc : Projects f ∨ p.vert g) :
    PreservesFlag g (R.push hf) T := by
  intro b c m t
  constructor
  · obtain ⟨a, l⟩ := MapsPair.enters hf b
    exact (p.agrees_of_comp l m hc (h (l.comp m) t).1).2
  intro a l
  obtain ⟨s, r⟩ := h (l.comp m) t
  exact ⟨(p.agrees_of_comp l m hc s).1, r⟩

structure Cocartesian (f : x ⟶ y) (R : p.Flag x) (S : p.Flag y) : Prop where
  preservesFlag : PreservesFlag f R S
  reflect {z : B} {g : y ⟶ z} {T : p.Flag z} :
    PreservesFlag (f ≫ g) R T → PreservesFlag g S T

theorem Cocartesian.push (R : p.Flag x) (hf : Projects f) :
    Cocartesian f R (R.push (HasProjections.proj_inert hf)) :=
  ⟨PreservesFlag.push _ _, fun h => h.from_push _ (.inl hf)⟩

theorem Cocartesian.comp (h : Cocartesian f R S) (k : Cocartesian g S T) :
    Cocartesian (f ≫ g) R T where
  preservesFlag := h.preservesFlag.comp k.preservesFlag
  reflect l := k.reflect (h.reflect (by rw [← assoc]; exact l))

theorem Cocartesian.id (R : p.Flag x) : Cocartesian (𝟙 x) R R where
  preservesFlag := PreservesFlag.id _
  reflect l := by rwa [id_comp] at l

theorem Cocartesian.maximal (h : Cocartesian f R S) (k : PreservesFlag f R S') :
    S'.mark ⊆ S.mark :=
  PreservesFlag.id_iff.mp (h.reflect (by rw [comp_id]; exact k))

theorem Cocartesian.unique (h : Cocartesian f R S) (k : Cocartesian f R S') :
    S = S' :=
  Flag.ext (Set.Subset.antisymm (k.maximal h.preservesFlag) (h.maximal k.preservesFlag))

structure FlaggedObj (p : FlagSystem B) where
  obj : B
  flag : p.Flag obj

namespace FlaggedObj

@[ext] structure Arrow (x y : p.FlaggedObj) where
  base : x.obj ⟶ y.obj
  preservesFlag : PreservesFlag base x.flag y.flag

instance : SmallCategory p.FlaggedObj where
  Hom := Arrow
  id x := ⟨𝟙 x.obj, PreservesFlag.id _⟩
  comp f g := ⟨f.base ≫ g.base, f.preservesFlag.comp g.preservesFlag⟩
  id_comp _ := Arrow.ext (id_comp _)
  comp_id _ := Arrow.ext (comp_id _)
  assoc _ _ _ := Arrow.ext (assoc ..)

instance : HasSlots p.FlaggedObj where
  Slot x := Slot x.obj
  slotMap f := slotMap f.base
  slotMap_id {x} s := slotMap_id (x := x.obj) s
  slotMap_comp f g := slotMap_comp f.base g.base

def admissibleMaps (p : FlagSystem B) : MorphismProperty p.FlaggedObj :=
  fun x y f => Projects f.base ∧ Cocartesian f.base x.flag y.flag

instance : HasProjections p.FlaggedObj where
  Projects := admissibleMaps p
  proj_mult := {
    id_mem := fun _ => ⟨Projects.id_mem _, Cocartesian.id _⟩
    comp_mem := fun _ _ h k => ⟨Projects.comp_mem _ _ h.1 k.1, h.2.comp k.2⟩
  }
  proj_inert h := HasProjections.proj_inert h.1
  proj_exists x s := by
    obtain ⟨y, f, h, e⟩ := HasProjections.proj_exists x.obj s
    have q := Cocartesian.push x.flag h
    exact ⟨⟨y, _⟩, ⟨f, q.preservesFlag⟩, ⟨h, q⟩, e⟩
  proj_unique := by
    rintro x ⟨y, S⟩ ⟨z, T⟩ ⟨f, hf⟩ ⟨g, hg⟩ ⟨h, k⟩ ⟨l, m⟩ w
    obtain ⟨e, t⟩ := HasProjections.proj_unique h l w
    cases show y = z from e
    cases show f = g from (comp_id _).symm.trans t
    cases show S = T from k.unique m
    exact ⟨rfl, comp_id _⟩
  proj_epi {x y f} h := by
    have := HasProjections.proj_epi h.1
    exact ⟨fun _ _ e => Arrow.ext ((cancel_epi f.base).mp (congrArg Arrow.base e))⟩
  factor {x y} f := by
    obtain ⟨z, g, l, h, a, e⟩ := HasProjections.factor f.base
    have q := Cocartesian.push x.flag h
    exact ⟨⟨z, _⟩, ⟨g, q.preservesFlag⟩, ⟨l, q.reflect (e.symm ▸ f.preservesFlag)⟩, ⟨h, q⟩, a,
        Arrow.ext e⟩

end FlaggedObj

def forget (p : FlagSystem B) : p.FlaggedObj ⥤ B where
  obj := FlaggedObj.obj
  map := FlaggedObj.Arrow.base

theorem tight (p : FlagSystem B) : PreservesSlots p.forget where
  active h := h
  blank _ h := h
  projects h := h.1
  cuts h := ⟨h.fst.1, h.snd.1, h.compl⟩
  slots := ⟨fun _ => Equiv.refl _, fun f s => (congrFun Option.map_id (slotMap f s)).symm⟩

theorem onto (p : FlagSystem B) : Function.Surjective p.forget.obj :=
  fun x => ⟨⟨x, p.discrete x⟩, rfl⟩

theorem blank_ff (p : FlagSystem B) (x y : p.FlaggedObj) (hx : IsEmpty (Slot x)) :
    Function.Bijective (p.forget.map : (x ⟶ y) → _) :=
  ⟨fun _ _ => FlaggedObj.Arrow.ext, fun f => ⟨⟨f, fun a => (hx.false a.1).elim⟩, rfl⟩⟩

end FlagSystem

/-! ## A strict factorization system for slice transport -/

structure Factorization (p : FlagSystem B) (hor : MorphismProperty B) (f : x ⟶ y) where
  mid : B
  first : x ⟶ mid
  second : mid ⟶ y
  total : first ≫ second = f
  horizontal : hor first
  vertical : p.vert second
  inert : Inert first
  source : Active first
  target : Active second

structure UniqueFactorization (p : FlagSystem B) where
  hor : MorphismProperty B
  unique {x y : B} (f : x ⟶ y) : Subsingleton (Factorization p hor f)
  factors_active {x y : B} {f : x ⟶ y} : Active f → Nonempty (Factorization p hor f)

namespace UniqueFactorization

variable {p : FlagSystem B} (s : UniqueFactorization p)
variable {f : x ⟶ y}

/-- Horizontal arrows cancel into vertical arrows. -/
theorem cancel (a : Factorization p s.hor f) {g h : a.mid ⟶ z}
    (ga : Active g) (gv : p.vert g)
    (ha : Active h) (hv : p.vert h)
    (w : a.first ≫ g = a.first ≫ h) : g = h := by
  have e := (s.unique (a.first ≫ h)).allEq
    ⟨_,a.first,g,w,a.horizontal,gv,a.inert,a.source,ga⟩
    ⟨_,a.first,h,rfl,a.horizontal,hv,a.inert,a.source,ha⟩
  cases e
  rfl

theorem shift (a : Factorization p s.hor f)
    {g : z ⟶ y} (b : Factorization p s.hor g)
    {m : x ⟶ z} (hm : Active m) (w : m ≫ g = f) :
    ∃ d : a.mid ⟶ b.mid, Active d ∧ p.vert d ∧
      a.first ≫ d = m ≫ b.first ∧ d ≫ b.second = a.second := by

  obtain ⟨c⟩ := s.factors_active (hm.comp b.source)
  rw [(s.unique f).allEq a
    ⟨_,c.first,c.second ≫ b.second,by rw [← assoc,c.total,assoc,b.total,w],
      c.horizontal, p.vert.comp_mem _ _ c.vertical b.vertical, c.inert, c.source,
      c.target.comp b.target⟩]
  exact ⟨c.second, c.target, c.vertical, c.total, rfl⟩

/-!
## Slice contraction

For a fixed envelope object, factor each arrow into it as a horizontal push followed by a
vertical cap, functorially. The same middle object then admits two intermediate flags.
-/

open FlagSystem

abbrev Slice (p : FlagSystem B) (t : ActiveCat B) :=
  CostructuredArrow p.tight.toPreservesCuts.activeCat t

variable {t : ActiveCat B} {a b c : Slice p t}

def arrow (g : a.left.underlying.obj ⟶ b.left.underlying.obj) (hg : Active g)
    (h : PreservesFlag g a.left.underlying.flag b.left.underlying.flag)
    (w : g ≫ b.hom.underlying = a.hom.underlying) : a ⟶ b :=
  CostructuredArrow.homMk ⟨⟨g, h⟩, hg⟩ (ActiveCat.Hom.ext w)

theorem same (m n : a ⟶ b) (e : m.left.underlying.base = n.left.underlying.base) :
    m = n :=
  CostructuredArrow.hom_ext _ _ (ActiveCat.Hom.ext (FlaggedObj.Arrow.ext e))

def split (a : Slice p t) : Factorization p s.hor a.hom.underlying :=
  Classical.choice (s.factors_active a.hom.active)

structure FactorMap (m : a ⟶ b) where
  midMap : (s.split a).mid ⟶ (s.split b).mid
  active : Active midMap
  vertical : p.vert midMap
  square : (s.split a).first ≫ midMap = m.left.underlying.base ≫ (s.split b).first
  triangle : midMap ≫ (s.split b).second = (s.split a).second

def factorMap (m : a ⟶ b) : s.FactorMap m :=
  Classical.choice (by
    obtain ⟨d, u, v, w, e⟩ := s.shift (s.split a) (s.split b) (m := m.left.underlying.base)
      m.left.active (congrArg ActiveCat.Hom.underlying (CostructuredArrow.w m))
    exact ⟨⟨d, u, v, w, e⟩⟩)

theorem midMap_id (a : Slice p t) :
    (s.factorMap (𝟙 a)).midMap = 𝟙 _ := by
  refine s.cancel (s.split a) (s.factorMap _).active (s.factorMap _).vertical
    (Active.id _) (p.vert.id_mem _) ?_
  rw [FactorMap.square, comp_id]
  exact id_comp _

theorem midMap_comp (m : a ⟶ b) (n : b ⟶ c) :
    (s.factorMap (m ≫ n)).midMap = (s.factorMap m).midMap ≫ (s.factorMap n).midMap := by
  refine s.cancel (s.split a) (s.factorMap _).active (s.factorMap _).vertical
    ((s.factorMap m).active.comp (s.factorMap n).active)
    (p.vert.comp_mem _ _ (s.factorMap m).vertical (s.factorMap n).vertical) ?_
  symm
  rw [← assoc, FactorMap.square, assoc, FactorMap.square, ← assoc, FactorMap.square]
  rfl

def via (a : Slice p t) (R : p.Flag (s.split a).mid) : Slice p t :=
  CostructuredArrow.mk (Y := (⟨⟨_, R⟩⟩ : ActiveCat p.FlaggedObj)) ⟨(s.split a).second,
      (s.split a).target⟩

def root (p : FlagSystem B) (t : ActiveCat B) : Slice p t :=
  CostructuredArrow.mk (Y := (⟨⟨_, p.discrete t.underlying⟩⟩ : ActiveCat p.FlaggedObj)) (𝟙 t)

def high (a : Slice p t) : p.Flag (s.split a).mid :=
  (p.discrete t.underlying).pull (s.split a).target (s.split a).vertical

def forward (a : Slice p t) : p.Flag (s.split a).mid :=
  a.left.underlying.flag.push (s.split a).inert

def low (a : Slice p t) : p.Flag (s.split a).mid :=
  (s.high a).meet (s.forward a)

theorem legalHigh (m : a ⟶ b) :
    PreservesFlag (s.factorMap m).midMap (s.high a) (s.high b) := by
  apply PreservesFlag.to_pull
  rw [FactorMap.triangle]
  exact PreservesFlag.pull ..

theorem legalForward (m : a ⟶ b) :
    PreservesFlag (s.factorMap m).midMap (s.forward a) (s.forward b) := by
  refine PreservesFlag.from_push ?_ _ (.inr (s.factorMap m).vertical)
  rw [FactorMap.square]
  exact m.left.underlying.preservesFlag.comp (PreservesFlag.push ..)

def top (t : ActiveCat B) : Slice p t ⥤ Slice p t where
  obj a := s.via a (s.high a)
  map m := arrow _ (s.factorMap m).active (s.legalHigh m) (s.factorMap m).triangle
  map_id a := same _ _ (s.midMap_id a)
  map_comp m n := same _ _ (s.midMap_comp m n)

def bottom (t : ActiveCat B) : Slice p t ⥤ Slice p t where
  obj a := s.via a (s.low a)
  map m := arrow _ (s.factorMap m).active
    ((s.legalHigh m).meet (s.legalForward m)) (s.factorMap m).triangle
  map_id a := same _ _ (s.midMap_id a)
  map_comp m n := same _ _ (s.midMap_comp m n)

def toBottom (t : ActiveCat B) : 𝟭 _ ⟶ s.bottom t where
  app a := arrow (s.split a).first (s.split a).source
    ((PreservesFlag.push _ (s.split a).inert).mono (Set.Subset.refl _)
      (fun _ h => h.2)) (s.split a).total
  naturality _ _ m := same _ _ (s.factorMap m).square.symm

def topToBottom (t : ActiveCat B) : s.top t ⟶ s.bottom t where
  app a := arrow (𝟙 (s.split a).mid) (Active.id _)
    (PreservesFlag.id_iff.mpr fun _ h => h.1) (id_comp _)
  naturality _ _ m := same _ _ ((comp_id (s.factorMap m).midMap).trans (id_comp _).symm)

def toRoot (t : ActiveCat B) : s.top t ⟶ (Functor.const _).obj (root p t) where
  app a := arrow (s.split a).second (s.split a).target
    (PreservesFlag.pull _ (s.split a).target (s.split a).vertical) (comp_id _)
  naturality _ _ m := same _ _ ((s.factorMap m).triangle.trans (comp_id _).symm)

def contraction (t : ActiveCat B) :
    Geometry.Skein.DiskDescent.CommaContraction p.tight.toPreservesCuts.activeCat t where
  root := root p t
  iso := show IsIso (𝟙 t) by infer_instance
  S := s.bottom t
  T := s.top t
  go := s.toBottom t
  cut := s.topToBottom t
  close := s.toRoot t
  sharp a := show IsIso (𝟙 (⟨(s.split a).mid⟩ : ActiveCat B)) by infer_instance

def finality : Geometry.Skein.DiskDescent.ConnectedCover p.forget where
  toPreservesSlots := p.tight
  onto := p.onto
  blank_fullyFaithful := p.blank_ff
  contraction := s.contraction

end UniqueFactorization

end

end OAI.CategoryTheory.FlaggedSlots
