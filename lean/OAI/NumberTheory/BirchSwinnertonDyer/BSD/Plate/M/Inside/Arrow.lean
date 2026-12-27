module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Cover

/-!
# Effective arrows

Good roofs as local relations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Red

variable {A X Y Z W : Obj}

abbrev Pairs (X Y : Obj) := ∀ ⦃A : Obj⦄, Red A X → Red A Y → Prop

/-- A presentation by pairs (`a,c` saying "the composite after `a` is `c`"). -/
structure Describes (b : H Y ⇒ᶜ H X) (P : Pairs X Y) : Prop where
  pre {A : Obj} {s t} : P s t → ∀ {W : Obj} (u : Red W A), P (u ≫ʳ s) (u ≫ʳ t)
  unique {A : Obj} {s : Red A X} {t t'} : P s t → P s t' → t = t'
  rep : ∃ A, ∃ s : Red A X, ∃ t, s.Cover ∧ P s t
  sound {A : Obj} {s : Red A X} {t} : P s t → Sound b s t

/-- Effective arrow. -/
structure Eff (X Y : Obj) where
  b : H Y ⇒ᶜ H X
  On : Pairs X Y
  spec : Describes b On
  glue {A : Obj} {s : Red A X} {t} {W : Obj} {u : Red W A} :
    u.Cover → On (u ≫ʳ s) (u ≫ʳ t) → On s t

namespace Eff

variable {f : Eff X Y} {s : Red A X} {t : Red A Y}

lemma On.pre (h : f.On s t) (u : Red W A) : f.On (u ≫ʳ s) (u ≫ʳ t) := f.spec.pre h _

lemma On.unique {t'} (h : f.On s t) (k : f.On s t') : t = t' := f.spec.unique h k

lemma On.sound (h : f.On s t) : Sound f.b s t := f.spec.sound h

lemma On.good (h : f.On s t) : Good f.b s t :=
  fun a => (h.pre a).sound

lemma rep (f : Eff X Y) : ∃ A, ∃ s : Red A X, ∃ t, s.Cover ∧ f.On s t := f.spec.rep

lemma On.relates (h : f.On s t) {a : Red W X} {c} (k : f.On a c)
    {B} {u : Red B A} {v : Red B W} (p : u ≫ʳ s = v ≫ʳ a) :
    u ≫ʳ t = v ≫ʳ c :=
  (h.pre u).unique (p.symm ▸ k.pre v)

lemma lift (f : Eff X Y) (a : Red W X) :
    ∃ B, ∃ u : Red B W, ∃ c, u.Cover ∧ f.On (u ≫ʳ a) c := by
  obtain ⟨A,s,t,hs,p⟩ := f.rep
  obtain ⟨B,u,v,hu,k⟩ := hs.ore a
  exact ⟨B,u,v ≫ʳ t,hu,k.symm ▸ p.pre v⟩
lemma On.local_iff (h : f.On s t) (hs : s.Cover) (a : Red W X) (c : Red W Y) :
    f.On a c ↔ ∃ B, ∃ u : Red B W, ∃ v : Red B A,
      u.Cover ∧ u ≫ʳ a = v ≫ʳ s ∧ u ≫ʳ c = v ≫ʳ t := by
  constructor
  · intro k
    obtain ⟨B,u,v,hu,e⟩ := hs.ore a
    exact ⟨B,u,v,hu,e,k.relates h e⟩
  · rintro ⟨_,_,v,hu,e,d⟩
    exact f.glue hu (by rw [e,d]; exact h.pre v)

lemma ext {g : Eff X Y} (hs : s.Cover) (p : f.On s t) (q : g.On s t) : f = g := by
  have e : f.On = g.On := by
    funext B a c
    rw [p.local_iff hs,q.local_iff hs]
  have d : f.b = g.b := hs.sect.cancel (p.sound.beta.symm.trans q.sound.beta)
  cases f; cases g; cases d; cases e; rfl

end Eff

namespace Describes

variable {P : Pairs X Y} {b : CM (H Y) (H X)}

opaque realization (d : Describes b P) :
    {f : Eff X Y // f.b = b ∧ ∀ {A} {s : Red A X} {t}, P s t → f.On s t} := by
  -- Saturate: locally belonging to P.
  let R : Pairs X Y := fun ⦃A⦄ s t =>
    ∃ W, ∃ u : Red W A, u.Cover ∧ P (u ≫ʳ s) (u ≫ʳ t)
  have include_p {A} {s : Red A X} {t} (h : P s t) : R s t :=
    ⟨_,_,cover_id A,d.pre h _⟩
  refine ⟨{ b, On := R, spec := ⟨?_,?_,?_,?_⟩, glue := ?_ },rfl,include_p⟩
  · rintro A s t ⟨W,u,hu,p⟩ Z a
    obtain ⟨_,i,j,hi,e⟩ := hu.ore a
    exact ⟨_,i,hi,by rw [← assoc,← assoc,e,assoc,assoc]; exact d.pre p j⟩
  · rintro A s t k ⟨W,u,hu,p⟩ ⟨Z,v,hv,q⟩
    obtain ⟨_,i,j,hi,e⟩ := hv.ore u
    apply (hi.comp hu).cancel
    have m := d.pre q j
    rw [← assoc,← assoc,← e,assoc,assoc] at m
    rw [assoc,assoc]
    exact d.unique (d.pre p i) m
  · obtain ⟨A,s,t,h,p⟩ := d.rep
    exact ⟨A,s,t,h,include_p p⟩
  · rintro A s t ⟨_,_,hu,p⟩
    exact Sound.reflect hu (d.sound p)
  · rintro A s t W u hu ⟨_,_,hv,p⟩
    exact ⟨_,_,hv.comp hu,by rwa [assoc,assoc]⟩

def eff (d : Describes b P) := d.realization.1

lemma beta (d : Describes b P) : d.eff.b = b := d.realization.2.1

lemma pair (d : Describes b P) {s : Red A X} {t} (h : P s t) : d.eff.On s t :=
  d.realization.2.2 h

end Describes

namespace Eff

/-- Make an arrow from a good roof. -/
lemma of_good {b : H Y ⇒ᶜ H X} {s : Red A X} {t : Red A Y}
    (hs : s.Cover) (h : Good b s t) :
    ∃ f : Eff X Y, f.On s t ∧ f.b = b := by
  let P : Pairs X Y := fun ⦃_⦄ x y => ∃ u, x = u ≫ʳ s ∧ y = u ≫ʳ t
  have i : P s t := ⟨Red.id A,by simp⟩
  have d : Describes b P := by
    constructor
    · rintro _ _ _ ⟨u,rfl,rfl⟩ _ a
      exact ⟨a ≫ʳ u,(assoc ..).symm,(assoc ..).symm⟩
    · rintro _ _ _ _ ⟨u,rfl,rfl⟩ ⟨v,e,rfl⟩
      exact h.unique e
    · exact ⟨_,_,_,hs,i⟩
    · rintro _ _ _ ⟨u,rfl,rfl⟩
      exact h u
  exact ⟨d.eff,d.pair i,d.beta⟩

/-- From reduced. -/
@[no_expose] def of (a : Red X Y) : Eff X Y where
  b := a.b
  On _ s t := t = s ≫ʳ a
  spec := by
    constructor
    · rintro _ s _ rfl
      exact fun u => (assoc u s a).symm
    · exact fun p q => p.trans q.symm
    · exact ⟨_,_,_,cover_id X,rfl⟩
    · rintro _ s _ rfl
      exact ⟨b_comp ..,fun h => edge_left h a⟩
  glue hu p := hu.cancel (p.trans (assoc ..))

@[simp] lemma b_of (a : Red X Y) : (of a).b = a.b := by rfl

lemma on_of (a : Red X Y) (s : Red A X) (t) :
    (of a).On s t ↔ t = s ≫ʳ a := Iff.rfl

lemma on_of_id (a : Red X Y) : (of a).On (Red.id X) a := by simp [on_of]

lemma of_inj : Function.Injective (@of X Y) := fun a c e =>
  (on_of_id a).unique (e.symm ▸ on_of_id c)

def id (X : Obj) : Eff X X := of (Red.id X)

lemma on_id (s : Red A X) : (id X).On s s := by simp [id,on_of]

@[simp] lemma b_id (X) : (id X).b = CM.id _ := by simp [id]

lemma chain (f : Eff X Y) (g : Eff Y Z) :
    ∃ A, ∃ s : Red A X, ∃ t v, s.Cover ∧ f.On s t ∧ g.On t v := by
  obtain ⟨_,_,t,h,p⟩ := f.rep
  obtain ⟨_,u,_,k,q⟩ := g.lift t
  exact ⟨_,_,_,_,k.comp h,p.pre u,q⟩

lemma comp_rel (f : Eff X Y) (g : Eff Y Z) :
    Describes (f.b ⊚ g.b) (fun ⦃_⦄ s v => ∃ t, f.On s t ∧ g.On t v) where
  pre
    | ⟨_,p,q⟩ => fun u => ⟨_,p.pre u,q.pre u⟩
  unique
    | ⟨_,p,q⟩, ⟨_,r,s⟩ => q.unique ((p.unique r).symm ▸ s)
  rep := by
    obtain ⟨_,_,_,_,h,p,q⟩ := chain f g
    exact ⟨_,_,_,h,_,p,q⟩
  sound := by
    rintro _ s v ⟨t,p,q⟩
    exact ⟨by rw [q.sound.beta,p.sound.beta,CM.assoc],
      fun z => by rw [q.sound.jet (p.sound.ghost z),p.sound.jet z,CM.pull_pull]⟩

@[no_expose] def comp (f : Eff X Y) (g : Eff Y Z) := (comp_rel f g).eff

end Eff

scoped infixr:80 " ≫ᵉ " => Eff.comp
namespace Eff

@[simp] lemma b_comp (f : Eff X Y) (g : Eff Y Z) : (f ≫ᵉ g).b = f.b ⊚ g.b :=
  (comp_rel f g).beta

lemma On.comp {f : Eff X Y} {g : Eff Y Z} {s : Red A X} {t v}
    (p : f.On s t) (q : g.On t v) :
    (f ≫ᵉ g).On s v :=
  (comp_rel f g).pair ⟨_,p,q⟩

@[simp] lemma id_comp (f : Eff X Y) : id X ≫ᵉ f = f := by
  obtain ⟨_,_,_,h,p⟩ := f.rep
  exact ext h ((on_id _).comp p) p

@[simp] lemma comp_id (f : Eff X Y) : f ≫ᵉ id Y = f := by
  obtain ⟨_,_,_,h,p⟩ := f.rep
  exact ext h (p.comp (on_id _)) p

lemma assoc (f : Eff X Y) (g : Eff Y Z) (k : Eff Z W) :
    (f ≫ᵉ g) ≫ᵉ k = f ≫ᵉ g ≫ᵉ k := by
  obtain ⟨_,_,_,v,h,p,q⟩ := chain f g
  obtain ⟨_,u,_,i,r⟩ := k.lift v
  exact ext (i.comp h) (((p.pre u).comp (q.pre u)).comp r)
    ((p.pre u).comp ((q.pre u).comp r))

lemma On.eq {f : Eff X Y} {s : Red A X} {t} (p : f.On s t) :
    of s ≫ᵉ f = of t :=
  ext (cover_id A) ((on_of_id s).comp p) (on_of_id t)

lemma of_comp (s : Red A X) (a : Red X Y) : of s ≫ᵉ of a = of (s ≫ʳ a) :=
  ((on_of ..).mpr rfl).eq

lemma on_of_eq {f : Eff X Y} {s : Red A X} {t} (h : of s ≫ᵉ f = of t) :
    f.On s t := by
  obtain ⟨_,u,v,k,p⟩ := f.lift s
  have e : v = u ≫ʳ t := by
    apply of_inj
    rw [← p.eq,← of_comp, assoc,h,of_comp]
  exact f.glue k (e ▸ p)

lemma cover_cancel {s : Red A X} (h : s.Cover) {f g : Eff X Y}
    (e : of s ≫ᵉ f = of s ≫ᵉ g) : f = g := by
  obtain ⟨_,u,v,k,p⟩ := f.lift s
  apply ext (k.comp h) p
  exact on_of_eq (by rw [← of_comp,assoc,← e,← assoc,of_comp,p.eq])

/-- Betti detects iso (reverse a roof). -/
lemma iso {f : Eff X Y} (h : Function.Bijective f.b) :
    ∃ g, f ≫ᵉ g = id X ∧ g ≫ᵉ f = id Y := by
  obtain ⟨_,s,t,k,p⟩ := f.rep
  obtain ⟨b,hb,-⟩ := CM.inv_exists h
  have ht : t.Cover := by
    rw [Cover,p.sound.beta]
    exact k.sect.comp (CM.sect_bij h)
  obtain ⟨g,q,-⟩ := of_good ht (t := s) (fun a => (p.pre a).sound.flip hb)
  exact ⟨g,ext k (p.comp q) (on_id _),ext ht (q.comp p) (on_id _)⟩

lemma degree (f : Eff X Y) (i) : proj X i ⊚ f.b = f.b ⊚ proj Y i := by
  obtain ⟨_,s,t,k,p⟩ := f.rep
  apply k.sect.cancel
  rw [← CM.assoc,← s.degree,CM.assoc,← p.sound.beta,t.degree,p.sound.beta,CM.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff
