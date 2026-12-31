module

public import OAI.NumberTheory.Langlands.Fock.Rack
public import OAI.NumberTheory.Langlands.Fock.DisplayLift
public import OAI.NumberTheory.Langlands.Fock.Positive

/-!
# Display coherence from positive atoms

Follows the tracking method of Positive.
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

public structure Spot where
  u : Grade
  b : ℕ
  mem : .inr b ∈ u

@[expose] public def Spot.add {v w : Grade} (s : Spot) (p : PCut v s.u w) : Spot :=
  ⟨w, s.b, p.right s.mem⟩

public abbrev spotted (M : Grade → ℕ → Ac.{0}) (s : Spot) := M s.u s.b

variable {C D : Ac.{0}} {P : Grade → Ac.{0}} {M : Grade → ℕ → Ac.{0}}
  {m : BiAF C C C} {o : C} {n : BiAF C D D} {F : AF D C}
  {J : ∀ u, AF (P u) C} {K : ∀ s, AF (spotted M s) D}
  {T : Trunk P M}

/-- Compatibility on positive action atoms. -/
public structure Dressing (T : Trunk P M) (n : BiAF C D D) (F : AF D C)
    (J : ∀ u, AF (P u) C) (K : ∀ s, AF (spotted M s) D) where
  see (s : Spot) : AI ((K s).seq F) ((T.see s.mem).seq (J s.u))
  fit {u} {s : Spot} {w} (p : PCut u s.u w) :
    BiAI (n.pre (J u) (K s)) ((T.act p s.mem).post (K (s.add p)))
  live {u s} {x : P u} {y : spotted M s} :
    ¬ IsZeroA (n (J u x) (K s y)) → ∃ w, PCut u s.u w

namespace Dressing

variable (l : Dressing T n F J K) (r : Shell T.prod m J)
    {s : Spot} {u v : Grade} {x : P u} {y : spotted M s} {X : C} {Y : D}

private def showAt (j : Token (K s) y Y) :
    Token (J s.u) (T.see s.mem y) (F Y) :=
  ⟨(F.iso j.via).trans ((l.see s).app y)⟩

private lemma show_maps {y' Y'} {j : Token (K s) y Y} {j' : Token (K s) y' Y'} {a f}
    (h : j.Maps j' a f) :
    (l.showAt j).Maps (l.showAt j') (F.map a) ((T.see s.mem).map f) := by
  unfold Token.Maps at *
  change F.map a ≫ₐ F.map j'.via.hom ≫ₐ ((l.see s).app y').hom =
    (F.map j.via.hom ≫ₐ ((l.see s).app y).hom) ≫ₐ _
  rw [← Mor.seq_assoc, ← F.map_seq, h, F.map_seq, Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact (l.see s).natural f

private abbrev castProd (p : PCut u s.u v) (i : Token (J u) x X) (j : Token (K s) y Y) :
    Token (K (s.add p)) (T.act p s.mem x y) (n X Y) :=
  Token.prod (l.fit p) i j

include l in
private lemma cut (i : Token (J u) x X) (j : Token (K s) y Y) (h : ¬ IsZeroA (n X Y)) :
    ∃ v, PCut u s.u v :=
  l.live (liveIso (n.iso i.via j.via) h)

private def Over (i : Token (J u) x X) (j : Token (K s) y Y)
    (c : IsoA (F (n X Y)) (m X (F Y))) : Prop :=
  ∀ {v} (p : PCut u s.u v),
    (l.showAt (l.castProd p i j)).Maps (r.castProd p i (l.showAt j))
      c.hom (T.over p s.mem x y).hom

private lemma over (i : Token (J u) x X) (j : Token (K s) y Y) : ∃ c, l.Over r i j c := by
  by_cases h : ∃ v, PCut u s.u v
  · obtain ⟨v,p⟩ := h
    obtain ⟨c,hc⟩ := Token.exists_lift (l.showAt (l.castProd p i j))
      (r.castProd p i (l.showAt j)) (T.over p s.mem x y)
    exact ⟨c, fun p' => by cases p.unique p'.toCut; exact hc⟩
  · have a : IsZeroA (n X Y) := by
      by_contra ha
      exact h (l.cut i j ha)
    have b : IsZeroA (m X (F Y)) := by
      by_contra hb
      exact h (r.cut i (l.showAt j) hb)
    exact ⟨(F.map_isZero a).iso b, fun p => (h ⟨_,p⟩).elim⟩

variable (d : Half m o)
private abbrev Comp := BiAI (n.post F) (m.pre (.id C) F)

private def Tracks (δ : Comp (m := m) (n := n) (F := F)) : Prop :=
  ∀ {s u x y X Y} (i : Token (J u) x X) (j : Token (K s) y Y),
    l.Over r i j (δ.app X Y)

private lemma exists_tracks [QLinear C] (coh : T.Valid)
    (base : Basis (extra o (cells J)) (Extra o (cells J) (Cell J)))
    (spots : Basis (cells K) (Cell K)) (unit : AI (n.left o) (.id D)) :
    ∃ δ, l.Tracks r δ ∧ ∀ Z,
      F.map (unit.app Z).hom = (δ.app o Z).hom ≫ₐ (d.L _).hom := by
  choose c hc using fun (x : (u : Grade) × (P u)) (y : (s : Spot) × (spotted M s)) =>
    l.over r (.plain (J x.1) x.2) (.plain (K y.1) y.2)
  let a := extra o (cells J)
  let b := cells K
  let j : ∀ x y, IsoA (F (n (a x) (b y))) (m (a x) (F (b y)))
    | none, y => (F.iso (unit.app (b y))).trans (d.L _).symm
    | some x, y => c x y
  have ju (y) : (j none y).hom ≫ₐ (d.L _).hom = F.map (unit.app (b y)).hom := by
    change (F.map _ ≫ₐ (d.L _).inv) ≫ₐ _ = _
    erw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  have tile {X Y} (f : Mor X Y) :
      Tiles (F.map (n.map (aid o) f)) (F.map f)
        (F.map (unit.app X).hom) (F.map (unit.app Y).hom) := by
    unfold Tiles
    rw [← F.map_seq, ← F.map_seq]
    exact congrArg F.map (unit.natural f)
  obtain ⟨δ,hδ⟩ := base.lift2 spots (n.post F) (m.pre (.id C) F) j (by
    intro x x' y y' f g hf hg
    cases hf with
    | unit => exact (tile g).cancel (d.left _) (ju _) (ju _) (d.L _).hom_isIso
    | pos hf =>
      obtain @⟨u,x,x',f⟩ := hf
      obtain @⟨s,y,y',g⟩ := hg
      apply eq_live
      intro live
      obtain ⟨v,p⟩ := l.live (fun e => live (F.map_isZero e))
      exact ((l.show_maps ((Token.basic _ f).prod (l.fit p) (Token.basic _ g))).seq
        (hc ⟨u,x'⟩ ⟨s,y'⟩ p)).ext
        ((hc _ _ p).seq ((Token.basic _ f).prod (r.fit p) (l.show_maps (Token.basic _ g))))
        (coh.natural ..))
  refine ⟨δ, ?_, ?_⟩
  · intro s u x y X Y i j v p
    have hh := hc ⟨u,x⟩ ⟨s,y⟩ p
    have hm : δ.app ((J u) x) ((K s) y) = c ⟨u,x⟩ ⟨s,y⟩ := hδ (some ⟨u,x⟩) ⟨s,y⟩
    rw [← hm] at hh
    have g := l.show_maps (i.compare.prod_id (l.fit p) j.compare)
    have k := l.show_maps j.compare
    erw [AF.map_aid] at g k
    exact hh.back g (i.compare.prod_id (r.fit p) k) (δ.natural ..)
  · intro Z
    apply spots.gen.test ((n.left o).seq F)
    intro y f
    exact Tiles.test (tile f) ((DisplayLift.tile δ (aid o) f).seq (d.left _))
      ((ju y).symm.trans (by
        have e : δ.app o (cells K y) = j none y := hδ none y
        rw [e]; rfl))

private lemma positive (coh : T.Valid) (fit : r.Fit T.sym d)
    {δ} (t : l.Tracks r δ)
    {z : P v} {Z} (i : Token (J u) x X) (j : Token (J v) z Z) (k : Token (K s) y Y) :
    DisplayLift d δ X Z Y := by
  by_cases h : ∃ a b, PCut u v a ∧ PCut a s.u b
  · obtain ⟨_,_,p,q⟩ := h
    obtain ⟨_,c,g⟩ := p.assoc q
    obtain ⟨e,he⟩ := coh.assoc p q c g s.mem x z y
    obtain ⟨a,ha⟩ := Token.exists_lift (l.castProd q (r.castProd p i j) k)
      (l.castProd (s := s.add c) g i (l.castProd c j k)) e
    refine ⟨a, ?_⟩
    exact ((l.show_maps ha).seq ((t i (l.castProd c j k) g).seq
      (i.id.prod (r.fit g) (t j k c)))).ext
      ((t (r.castProd p i j) k q).seq (fit.twist i j (l.showAt k) p q c g)) he
  · apply DisplayLift.zero
    · by_contra live
      obtain ⟨_,p⟩ := r.cut i j (liveL live)
      obtain ⟨_,q⟩ := l.cut (r.castProd p i j) k live
      exact h ⟨_,_,p,q⟩
    · by_contra live
      obtain ⟨_,c⟩ := l.cut j k (liveR live)
      obtain ⟨_,g⟩ := l.cut i (l.castProd c j k) live
      obtain ⟨_,p,q⟩ := c.unassoc g
      exact h ⟨_,_,p,q⟩

include l r

/-- Build compatible coherent passive and action data. -/
public lemma coherent [QLinear C] (coh : T.Valid)
    (base : Basis (extra o (cells J)) (Extra o (cells J) (Cell J)))
    (spots : Basis (cells K) (Cell K))
    (one : Once m o) (unit : AI (n.left o) (.id D)) :
    ∃ d : Half m o, d.Full ∧
      ∃ δ : BiAI (n.post F) (m.pre (.id C) F),
      (∀ X Y Z, DisplayLift d δ X Y Z) ∧
      ∀ Z, F.map (unit.app Z).hom = (δ.app o Z).hom ≫ₐ (d.L _).hom := by
  obtain ⟨d,_,fit⟩ := r.exists_fit T.sym coh.coherent base one
  obtain ⟨δ,t,k⟩ := l.exists_tracks r d coh base spots unit
  refine ⟨d, fit.full coh.coherent base.gen, δ, ?_, k⟩
  exact DisplayLift.extend d δ (fun Z => ⟨_, k Z⟩) base.gen spots.gen
    (fun _ _ _ => positive l r d coh fit t (.plain ..) (.plain ..) (.plain ..))

end Dressing
end OAI.NumberTheory.Langlands.Fock
