module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BoxCell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kunneth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Crest

/-!
# Boxing a cell realization with a filtered model

Let a cellular complex have coefficients X with cohomology
in a single row p, and let Y be equipped with a filtration
whose graded pieces are pure. Let X ⊠ Y = Z cellwise,
filtered by residual level
  F_n at cell i = X_i ⊠ (F_b Y),  b = n−deg(i)−p.
For a model of X with leading symbols, boxed with a filtered model
of Y, the map into the total of Z realizes symbols given by cup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

section

variable {Y : CochainComplex B ℤ} [CochainLower Y] (T : Tail Y)

instance (b) : CochainLower (T.F b) := by
  obtain ⟨k,h⟩ := CochainLower.bound (X := Y)
  refine ⟨k, (CochainComplex.isStrictlyGE_iff _ k).mpr (fun n hn => ?_)⟩
  exact .of_mono_eq_zero ((T.inc b).f n)
    ((Y.isZero_of_isStrictlyGE k n hn).eq_of_tgt _ _)

instance (b) : CochainLower (T.G b) := by
  obtain ⟨k,h⟩ := CochainLower.bound (X := T.F b)
  refine ⟨k, (CochainComplex.isStrictlyGE_iff _ k).mpr (fun n hn => ?_)⟩
  exact .of_epi_eq_zero ((T.proj b).f n)
    (((T.F b).isZero_of_isStrictlyGE k n hn).eq_of_src _ _)

end

namespace BiAdd

variable {I : Type*} [Preorder I]
  {F : BiAdd A B C} {c : Cell I}
  {X : ChDiagram I A} {Y : CochainComplex B ℤ}
  {Z : ChDiagram I C}
  [∀ i, CochainLower (X.obj i)] [CochainLower Y]

/-- Multiplication at cell i and compatible levels b→n. -/
structure Thread (e : F.CellBox c X Y Z) (T : Tail Y) (R : Tail Z)
    (i : I) (b n : ℤ) where
  level : F.box (X.obj i) (T.F b) ⟶ (R.F n).obj i
  gr : F.box (X.obj i) (T.G b) ⟶ (R.G n).obj i
  inc : level ≫ (R.inc n).app i =
    F.boxMap (𝟙 _) (T.inc b) ≫ (e.localIso i).hom
  proj : level ≫ (R.proj n).app i =
    F.boxMap (𝟙 _) (T.proj b) ≫ gr

/-- Also the cup identification. -/
structure Hue (e : F.CellBox c X Y Z) (T : Tail Y) (R : Tail Z)
    (p : ℤ) (i : I) (b n : ℤ) extends Thread e T R i b n where
  color : F.obj ((X.obj i).homology p) (T.term b) ≅
    ((R.G n).obj i).homology (p+b)
  cup : Cup gr p b (p+b) rfl color.hom
  pure : ThinH ((R.G n).obj i) (p+b)

/-- A box identification upgraded to the diagonal filtration,
with pure graded pieces and cup isomorphisms. -/
structure Weave (e : F.CellBox c X Y Z) (T : Tail Y) (R : Tail Z)
    (p : ℤ) where
  hue (i) (b n) (h : c.deg i + p + b = n) : Hue e T R p i b n
  quiet : R.Quiet c
  finite : R.Finite

variable {e : F.CellBox c X Y Z} {T : Tail Y} {R : Tail Z}
  {p : ℤ}

section

variable {i : I} {b n : ℤ} (t : Thread e T R i b n)

/-- Existence with the same thread. -/
lemma Thread.exists_hue
    [Projective ((X.obj i).homology p)] [Projective (T.term b)]
    (hx : ThinH (X.obj i) p) (hy : ThinH (T.G b) b)
    (k : F.KFlat (X.obj i) (T.G b) p b) (q : QuasiIso t.gr) :
    ∃ s : Hue e T R p i b n, s.toThread = t := by
  obtain ⟨pure,iso⟩ := F.kunneth hx hy k t.gr rfl
  obtain ⟨μ,hμ⟩ := Cup.exists_cup t.gr (Eq.refl (p+b))
  have := iso _ hμ
  exact ⟨⟨t,asIso μ,hμ,pure⟩,rfl⟩

variable {P : A} {Q : B} {a j q : ℤ}

lemma Thread.prod (x : P ⟶ (X.obj i).X a) (y : Q ⟶ (T.F b).X j) (h : a+j=q)
    (z : F.obj P Q ⟶ ((R.G n).obj i).homology q)
    (hz : IsClass
      (F.map x (y ≫ (T.proj b).f j) ≫ F.boxι _ _ a j q h ≫ t.gr.f q) z) :
    R.Local n q i
      (F.map x (y ≫ (T.inc b).f j) ≫ e.ι i a j q h) z := by
  refine ⟨F.map x y ≫ F.boxι _ _ a j q h ≫ t.level.f q, ?_, ?_⟩
  · rw [assoc, assoc, ← comp_f, t.inc, comp_f, boxι_map_assoc, comp_map_assoc,
      id_f, comp_id]
    rfl
  · rw [assoc, assoc, ← comp_f, t.proj, comp_f, boxι_map_assoc, comp_map_assoc,
      id_f, comp_id]
    exact hz

include t in
lemma Thread.off (x : P ⟶ (X.obj i).X a) {y : Q ⟶ Y.X j} {d}
    (hy : T.Symbol y d) (h : a+j=q) (lt : b < j) :
    R.Local n q i (F.map x y ≫ e.ι i a j q h) 0 := by
  obtain ⟨w,rfl,-⟩ := hy
  rw [← T.weak_inc lt.le, comp_f, ← assoc]
  apply t.prod
  rw [assoc, ← comp_f, T.weak_proj lt, zero_f, comp_zero, map_zero₂, zero_comp]
  exact IsClass.zero ..

lemma Hue.prod [Projective P] [Projective Q]
    (s : Hue e T R p i b n)
    {x : P ⟶ (X.obj i).X p} {y : Q ⟶ Y.X b} {v w}
    (hx : IsClass x v) (hy : T.Symbol y w) :
    R.Local n (p+b) i
      (F.map x y ≫ e.ι i p b _ rfl)
      (F.map v w ≫ s.color.hom) := by
  obtain ⟨z,rfl,hz⟩ := hy
  exact s.toThread.prod x z rfl _ (s.cup.rep hx hz)

end

namespace Weave

variable (w : Weave e T R p)

def key (c : Cell I) (p n : ℤ) :
    (Σ x : Bichain.Ind n, c.Spots p x.1.1) ≃ c.Term n where
  toFun
    | ⟨⟨(m,b),h⟩,⟨i,hi⟩⟩ => ⟨i,p+b,by dsimp at *; omega⟩
  invFun
    | ⟨i,q,h⟩ => ⟨⟨(c.deg i+p,q-p),by dsimp; omega⟩,⟨i,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨m,b⟩,h⟩,⟨i,hi⟩⟩
    obtain rfl : c.deg i + p = m := hi
    suffices ∀ b' (hb : c.deg i + p + b' = n), b' = b →
       (⟨⟨(c.deg i+p,b'),hb⟩,⟨i,rfl⟩⟩ : (Σ x : Bichain.Ind n, c.Spots p x.1.1)) =
         ⟨⟨(c.deg i+p,b),h⟩,⟨i,rfl⟩⟩ from
      this (p+b-p) (by dsimp at h; omega) (by omega)
    rintro _ _ rfl; rfl
  right_inv := by
    rintro ⟨i,q,h⟩
    exact Cell.Term.ext rfl (by dsimp; omega)

variable [Finite I]

include w in
lemma pure : (R.total c).Pure :=
  w.quiet.pure w.finite (fun n q i h =>
    (w.hue i (n - (c.deg i+p)) n (by omega)).pure q (by omega))

variable {V : CochainComplex A ℤ} {L : CochainComplex B ℤ}
  [CochainLower V] [CochainLower L]
  (s : c.Crest X p V) (u : ∀ b, L.X b ≅ T.term b)

/-- On associated graded. -/
def symbol (n : ℤ) : (F.box V L).X n ≅ (R.total c).term n :=
  ((F.boxParts V L n).nest (fun x => (s.parts x.1.1).map (F.right _))).diagIso
    ((w.quiet.parts n).reindex (key c p n)) (fun o =>
      F.iso (Iso.refl _) (u _) ≪≫
        (w.hue o.2 o.1.1.2 n (by rw [o.2.prop,o.1.prop])).color)

@[reassoc]
lemma symbol_π (m b n : ℤ) (h : m+b=n) (i : c.Spots p m) :
    (w.symbol s u n).hom ≫ w.quiet.π n (p+b) i (by have := i.prop; omega) =
      F.boxπ V L m b n h ≫
      F.map ((s.parts m).π i) (u b).hom ≫
      (w.hue i b n (by rw [i.prop,h])).color.hom := by
  unfold symbol
  rw [Parts.diagIso_hom]
  change _ ≫ ((w.quiet.parts n).reindex (key c p n)).π ⟨⟨(m,b),h⟩,i⟩ = _
  rw [Parts.diag_π]
  change
    (F.boxπ V L m b n h ≫ F.map ((s.parts m).π i) (𝟙 _)) ≫
    F.map (𝟙 _) (u b).hom ≫ (w.hue i b n (by rw [i.prop,h])).color.hom = _
  rw [assoc, comp_map_assoc, id_comp, comp_id]

@[reassoc]
lemma ι_symbol (m b n : ℤ) (h : m+b=n) (i : c.Spots p m) :
    w.quiet.ι n (p+b) i (by have := i.prop; omega) ≫ (w.symbol s u n).inv =
      (w.hue i b n (by rw [i.prop,h])).color.inv ≫
      F.map ((s.parts m).ι i) (u b).inv ≫
      F.boxι V L m b n h := by
  unfold symbol
  rw [Parts.diagIso_inv]
  change ((w.quiet.parts n).reindex (key c p n)).ι ⟨⟨(m,b),h⟩,i⟩ ≫ _ = _
  rw [Parts.ι_diag]
  change
    ((w.hue i b n (by rw [i.prop,h])).color.inv ≫ F.map (𝟙 _) (u b).inv) ≫
    F.map ((s.parts m).ι i) (𝟙 _) ≫ F.boxι V L m b n h = _
  rw [assoc, comp_map_assoc, id_comp, comp_id]

theorem hasSymbol [∀ m, Projective (V.X m)] [∀ j, Projective (L.X j)]
    {f : V ⟶ c.total X} {g : L ⟶ Y} (hf : s.Realizes f)
    (hg : T.HasSymbol g (fun b => (u b).hom)) :
    (R.total c).HasSymbol
      (F.boxMap f g ≫ e.interchange.hom)
      (fun n => (w.symbol s u n).hom) := by
  intro n
  refine Tail.Symbol.of_parts (F.boxParts ..) ?_
  rintro ⟨⟨m,j⟩,hm⟩
  rw [w.quiet.symbol_iff, boxParts_ι]
  change m+j=n at hm
  intro q i hi
  dsimp only
  obtain ⟨a,ha⟩ : ∃ a, a+j=q := ⟨q-j,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=p+b := ⟨q-p,by omega⟩
  rw [comp_f, boxι_map_assoc, assoc, assoc,
    e.boxι_interchange_totalπ _ _ _ _ _ _ _ ha, comp_map_assoc, comp_id, assoc]
  by_cases hm' : c.deg i + p = m
  · obtain rfl : a=p := by omega
    obtain rfl : b=j := by omega
    rw [w.symbol_π _ _ _ _ _ hm ⟨i,hm'⟩, boxι_π_assoc]
    exact (w.hue i b n (by omega)).prod ((hf m).top ⟨i,hm'⟩) (hg b)
  rw [w.symbol_π s u (c.deg i+p) b n (by omega) ⟨i,rfl⟩,
    boxι_π_ne_assoc _ _ _ _ _ _ _ _ (Ne.symm hm'), zero_comp]
  by_cases lt : b < j
  · exact (w.hue i b n (by omega)).off _ (hg j) ha lt
  rw [(hf m).low i a (by omega), map_zero₁, zero_comp]
  exact ⟨0, zero_comp .., ⟨by simp⟩⟩

end Weave

/-- The simpler case with a single-degree spectator, leading-symbol
criterion. Checking in the column (m,b) alone suffices since the
spectator model is zero outside b. -/
lemma CellBox.leading [Finite I] (e : F.CellBox c X Y Z)
    {V : CochainComplex A ℤ} {U : CochainComplex B ℤ}
    [CochainLower V] [CochainLower U]
    {m b n} (h : m+b=n)
    (tu : Thin U b)
    [Projective (V.X m)] [Projective (U.X b)]
    {f : V ⟶ c.total X} {g : U ⟶ Y}
    {a} (hf : c.Leading X p m (f.f m) a)
    {d} (hg : IsClass (g.f b) d)
    {μ : ∀ i, F.obj ((X.obj i).homology p) (Y.homology b) ⟶ (Z.obj i).homology (p+b)}
    (hc : ∀ i, Cup (e.localIso i).hom p b (p+b) rfl (μ i)) :
    c.Leading Z (p+b) n ((F.boxMap f g ≫ e.interchange.hom).f n)
      (fun i => F.boxπ V U m b n h ≫ F.map (a ⟨i, by have := i.prop; omega⟩) d ≫ μ i) := by
  have r (i q t) (ht : t+b=q) :
      (F.boxMap f g ≫ e.interchange.hom).f n ≫ c.totalπ Z n q i =
        F.boxπ V U m b n h ≫ F.map (f.f m ≫ c.totalπ X m t i) (g.f b) ≫
          e.ι i t b q ht := by
    rw [← cancel_epi (F.boxιIso (X := V) h (.inr tu)).hom, boxιIso_hom,
      comp_f, assoc, boxι_map_assoc, e.boxι_interchange_totalπ _ _ _ _ _ _ _ ht,
      comp_map_assoc, comp_id, boxι_π_assoc]
  constructor
  · intro i q hq
    rw [r i q (q-b) (by omega), hf.low i (q-b) (by omega),
      map_zero₁, zero_comp, comp_zero]
  · intro i
    rw [r _ _ p rfl]
    exact ((hc i).rep (hf.top ⟨i, by have := i.prop; omega⟩) hg).pre _

end BiAdd
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
