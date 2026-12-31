module

public import OAI.NumberTheory.Langlands.AF.Span
public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.ATBasic
import Mathlib.Tactic.Choose

/-!
# Extending trifunctor isomorphisms and associators
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.AF

variable {A B C A' B' C' D : Ac}

/-- Triadditive functor. -/
structure Triple (A B C D : Ac) where
  obj : A → B → C → D
  map : ∀ {x x' y y' z z'}, Mor x x' → Mor y y' → Mor z z' → Mor (obj x y z) (obj x' y' z')
  map_aid : ∀ x y z, map (aid x) (aid y) (aid z) = aid _
  map_seq : ∀ {x x' x'' y y' y'' z z' z''}
    (f : Mor x x') (f' : Mor x' x'') (g : Mor y y') (g' : Mor y' y'') (h : Mor z z') (h' : Mor z' z''),
    map (f ≫ₐ f') (g ≫ₐ g') (h ≫ₐ h') = map f g h ≫ₐ map f' g' h'
  add1 : ∀ {x x' y y' z z'} (f f' : Mor x x') (g : Mor y y') (h : Mor z z'),
    map (f + f') g h = map f g h + map f' g h
  add2 : ∀ {x x' y y' z z'} (f : Mor x x') (g g' : Mor y y') (h : Mor z z'),
    map f (g + g') h = map f g h + map f g' h
  add3 : ∀ {x x' y y' z z'} (f : Mor x x') (g : Mor y y') (h h' : Mor z z'),
    map f g (h + h') = map f g h + map f g h'

namespace Triple

@[instance_reducible] def rotate (T : Triple A B C D) : Triple B C A D where
  obj y z x := T.obj x y z
  map g h f := T.map f g h
  map_aid _ _ _ := T.map_aid ..
  map_seq _ _ _ _ _ _ := T.map_seq ..
  add1 _ _ _ _ := T.add2 ..
  add2 _ _ _ _ := T.add3 ..
  add3 _ _ _ _ := T.add1 ..

@[instance_reducible] def focus (T : Triple A B C D) (y : B) (z : C) : AF A D where
  obj x := T.obj x y z
  map f := T.map f (aid y) (aid z)
  map_aid _ := T.map_aid ..
  map_seq _ _ := by rw [← T.map_seq, Mor.aid_seq, Mor.aid_seq]
  map_add _ _ := T.add1 ..

def param (T : Triple A B C D) {y y' z z'} (g : Mor y y') (h : Mor z z') :
    AT (T.focus y z) (T.focus y' z') where
  app x := T.map (aid x) g h
  natural f := by dsimp [focus]; simp [← T.map_seq]

theorem split (T : Triple A B C D) {x x' y y' z z'}
    (f : Mor x x') (g : Mor y y') (h : Mor z z') :
    T.map f g h = (T.focus y z).map f ≫ₐ (T.param g h).app x' := by
  simp [focus, param, ← T.map_seq]

/-- Natural isomorphism between restrictions. -/
structure On (S T : Triple A' B' C' D) (i : AF A A') (j : AF B B') (k : AF C C') where
  app : ∀ x y z, IsoA (S.obj (i x) (j y) (k z)) (T.obj (i x) (j y) (k z))
  natural : ∀ {x x' y y' z z'} (f : Mor x x') (g : Mor y y') (h : Mor z z'),
    S.map (i.map f) (j.map g) (k.map h) ≫ₐ (app _ _ _).hom =
      (app _ _ _).hom ≫ₐ T.map (i.map f) (j.map g) (k.map h)

variable {S T : Triple A' B' C' D} {i : AF A A'} {j : AF B B'} {k : AF C C'}
    {P : AF A' D → Prop} {Q : AF B' D → Prop} {R : AF C' D → Prop}

@[instance_reducible] def On.rotate (e : S.On T i j k) :
    S.rotate.On T.rotate j k i where
  app y z x := e.app x y z
  natural _ _ _ := e.natural ..

theorem On.lift₁ (e : S.On T i j k) (hi : i.ExtendsNaturals P)
    (hs : ∀ y z, P (S.focus y z)) (ht : ∀ y z, P (T.focus y z)) :
    ∃ a : S.On T (id A') j k, ∀ x y z, a.app (i x) y z = e.app x y z := by
  let u y z : AI (i.seq (S.focus (j y) (k z))) (i.seq (T.focus (j y) (k z))) :=
    ⟨fun x => e.app x y z, fun f => by simpa only [AF.map_aid] using! e.natural f (aid y) (aid z)⟩
  choose v hv using fun y z => hi.lift_iso (hs _ _) (ht _ _) (u y z)
  refine ⟨⟨fun x y z => (v y z).app x, ?_⟩, fun x y z => hv y z x⟩
  intro x x' y y' z z' f g h
  have r : (S.param (j.map g) (k.map h)).app x' ≫ₐ ((v y' z').app x').hom =
      ((v y z).app x').hom ≫ₐ (T.param (j.map g) (k.map h)).app x' := by
    refine hi.eq (hs _ _) (ht _ _)
      ((S.param (j.map g) (k.map h)).seq (v y' z').hom)
      ((v y z).hom.seq (T.param (j.map g) (k.map h))) (fun X => ?_) x'
    rw [AT.seq_app, AT.seq_app, AI.hom_app, AI.hom_app, hv, hv]
    simpa only [AF.map_aid] using! e.natural (aid X) g h
  change S.map f _ _ ≫ₐ _ = _ ≫ₐ T.map f _ _
  rw [S.split, T.split, Mor.seq_assoc, r, AI.natural_seq]

def Sections (T : Triple A' B' C' D) (P : AF A' D → Prop)
    (Q : AF B' D → Prop) (R : AF C' D → Prop) : Prop :=
  (∀ y z, P (T.focus y z)) ∧ (∀ z x, Q (T.rotate.focus z x)) ∧
    (∀ x y, R (T.rotate.rotate.focus x y))

/-- Fully faithful restriction in each variable extends natural isomorphisms
of trifunctors. -/
theorem On.lift (e : S.On T i j k)
    (hi : i.ExtendsNaturals P) (hj : j.ExtendsNaturals Q) (hk : k.ExtendsNaturals R)
    (hs : S.Sections P Q R) (ht : T.Sections P Q R) :
    ∃ a : S.On T (id A') (id B') (id C'),
      ∀ x y z, a.app (i x) (j y) (k z) = e.app x y z := by
  obtain ⟨b, hb⟩ := e.lift₁ hi hs.1 ht.1
  obtain ⟨c, hc⟩ := b.rotate.lift₁ hj hs.2.1 ht.2.1
  obtain ⟨d, hd⟩ := c.rotate.lift₁ hk hs.2.2 ht.2.2
  exact ⟨d.rotate, fun x y z => (hd z _ _).trans ((hc y _ _).trans (hb x y z))⟩

end Triple
end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AF.BiLink

variable {A B C D E : Ac}

def Scalable [Abel A] [Measured A] [Abel B] [Measured B] (i : AF A B) : Prop :=
  ∃ r, i.Scales r

theorem Scalable.seq [Abel A] [Measured A] [Abel B] [Measured B] [Abel C] [Measured C]
    {i : AF A B} {j : AF B C} : Scalable i → Scalable j → Scalable (i.seq j)
  | ⟨_, hi⟩, ⟨_, hj⟩ => ⟨_, hi.seq hj⟩

def BiScalable [Abel A] [Measured A] [Abel B] [Measured B] [Abel D] [Measured D]
    (F : BiAF A B D) : Prop :=
  (∀ x, Scalable (F.left x)) ∧ (∀ y, Scalable (F.right y))

@[instance_reducible] private def graft (F : BiAF A B D) (G : BiAF D C E) : Triple A B C E where
  obj x y z := G (F x y) z
  map f g h := G.map (F.map f g) h
  map_aid _ _ _ := by rw [F.map_aid, G.map_aid]
  map_seq _ _ _ _ _ _ := by rw [F.map_seq, G.map_seq]
  add1 _ _ _ _ := by rw [F.add_map, G.add_map]
  add2 _ _ _ _ := by rw [F.map_add, G.add_map]
  add3 _ _ _ _ := G.map_add ..

private theorem graft_sections [Abel A] [Measured A] [Abel B] [Measured B]
    [Abel C] [Measured C] [Abel D] [Measured D] [Abel E] [Measured E]
    {F : BiAF A B D} {G : BiAF D C E} (hf : BiScalable F) (hg : BiScalable G) :
    (graft F G).Sections Scalable Scalable Scalable := by
  refine ⟨fun y z => (hf.2 y).seq (hg.2 z), fun z x => (hf.1 x).seq (hg.2 z), fun x y => ?_⟩
  have h : (graft F G).rotate.rotate.focus x y = G.left (F x y) := by
    dsimp [graft, Triple.rotate, Triple.focus, BiAF.left]
    congr 1
    funext _ _ f
    rw [F.map_aid]
  rw [h]
  exact hg.1 _

section
variable {A' B' C' D' E' : Ac} [Abel A'] [Abel B'] [Abel C'] [Abel D'] [Abel E']
    {i : AF A A'} {j : AF B B'} {k : AF C C'} {s : AF D D'} {t : AF E E'}
    {F : BiAF A B D} {G : BiAF D C E} {F' : BiAF A' B' D'} {G' : BiAF D' C' E'}
    (m : BiLink i j s F F') (n : BiLink s k t G G')

private def graftIso (x : A) (y : B) (z : C) :
    IsoA (G' (F' (i x) (j y)) (k z)) (t (G (F x y) z)) :=
  (G'.iso (m.app x y) (IsoA.refl _)).trans (n.app _ _)

private theorem graft_nat {x x' y y' z z'}
    (f : Mor x x') (g : Mor y y') (h : Mor z z') :
    G'.map (F'.map (i.map f) (j.map g)) (k.map h) ≫ₐ (graftIso m n x' y' z').hom =
      (graftIso m n x y z).hom ≫ₐ t.map (G.map (F.map f g) h) := by
  dsimp only [graftIso, IsoA.trans, BiAF.iso, IsoA.refl]
  rw [Mor.seq_assoc, ← n.natural, ← Mor.seq_assoc, ← G'.map_seq, m.natural, Mor.seq_aid,
    ← Mor.seq_assoc _ _ (n.app ..).hom, ← G'.map_seq, Mor.aid_seq]

end

private theorem conjugate_nat {i : AF A B}
    {x y x' y' p q p' q'} (f : Mor x x') (g : Mor y y') (h : Mor p p') (k : Mor q q')
    {a : IsoA x y} {a' : IsoA x' y'}
    {l : IsoA p (i x)} {l' : IsoA p' (i x')} {r : IsoA q (i y)} {r' : IsoA q' (i y')}
    (L : h ≫ₐ l'.hom = l.hom ≫ₐ i.map f) (R : k ≫ₐ r'.hom = r.hom ≫ₐ i.map g)
    (H : f ≫ₐ a'.hom = a.hom ≫ₐ g) :
    h ≫ₐ (l'.trans ((i.iso a').trans r'.symm)).hom =
      (l.trans ((i.iso a).trans r.symm)).hom ≫ₐ k := by
  apply r'.hom_isIso.cancel_right.mp
  simp only [IsoA.trans, IsoA.symm, AF.iso, Mor.seq_assoc, R]
  rw [IsoA.inv_hom, Mor.seq_aid, ← Mor.seq_assoc, L, Mor.seq_assoc, ← i.map_seq,
      H, i.map_seq, IsoA.inv_hom_seq]

variable {A' B' : Ac} [Abel A'] [Abel B'] {i : AF A A'} {j : AF B B'}
  {F : BiAF A B A} {G : BiAF B B B} {F' : BiAF A' B' A'} {G' : BiAF B' B' B'}
  (w : BiLink i j i F F') (t : BiLink j j j G G')
  [Measured A'] [Measured B']

theorem lift_assoc (hi : i.ExtendsNaturals (E := A') Scalable)
    (hj : j.ExtendsNaturals (E := A') Scalable)
    (hf : BiScalable F') (hg : BiScalable G') (a : Assoc F G) :
    ∃ a' : Assoc F' G', w.Compatible t a a' := by
  let S := graft F' F'
  let T := (graft G' F'.flip).rotate.rotate
  let e : S.On T i j j := {
    app := fun x y z => (graftIso w w x y z).trans
      ((i.iso (a.app x y z)).trans (graftIso t w.flip y z x).symm)
    natural := fun f g h => conjugate_nat _ _ _ _
      (graft_nat w w f g h) (graft_nat t w.flip g h f) (a.natural f g h)
  }
  have ht : T.Sections Scalable Scalable Scalable := by
    obtain ⟨r, s, p⟩ := graft_sections hg (G := F'.flip) ⟨hf.2, hf.1⟩
    exact ⟨p, r, s⟩
  obtain ⟨u, hu⟩ := e.lift hi hj hj (graft_sections hf hf) ht
  refine ⟨⟨u.app, u.natural⟩, ?_⟩
  intro x y z
  change _ = (u.app (i x) (j y) (j z)).hom ≫ₐ (graftIso t w.flip y z x).hom
  rw [hu]
  dsimp only [e, IsoA.trans, IsoA.symm]
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, ← Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.AF.BiLink
