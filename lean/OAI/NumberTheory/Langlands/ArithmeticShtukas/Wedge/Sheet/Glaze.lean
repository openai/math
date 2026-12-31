module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet.Window

/-!
# Descending a positive grid across coefficients

If a positive grid is realized by an observation after change of
coefficients, then (under detection conditions) it was realized already.

1. Functoriality in each column and naturality in each horizontal
   stroke can be reflected across a map faithful on positive Hom.
2. A quiet column's realization is tested by null conditions; thus it
   is reflected by an object detector preserving quiet.
3. Column realizations assemble by fullness at intersections.

For (2) we spell out the single-detector cpx argument, also used in
`LatticeModifications.Rees.Positive` for detecting families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications

namespace Sheet
open DG.Graph.Rep

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
  {K : Shape} (p : Sheet G T) (r : Rees.Curtain T K)
  {C D : DGCat.{0}}

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false


section Detect

open Limits

variable [Linear ℚ T] [Stable C] [Stable D] [MoritaLaw]

private lemma single_detector {P : T → Prop} (high : r.Resolves P)
    (f : FullDom P ⥤ C.Obj) [f.Additive]
    (quiet : ∀ t u, C.NoNeg (f.obj t) (f.obj u))
    (F : Enh C D) (post : ∀ t u, D.NoNeg (F.ob (f.obj t)) (F.ob (f.obj u)))
    (detect : ∀ Z, IsZero (F.ob Z) → IsZero Z)
    (Y : Diag K D) (i : (r.on P D).obj Y ≅ f ⋙ F.h) :
    ∃ X, Nonempty ((r.on P C).obj X ≅ f) := by
  obtain ⟨neg,spec⟩ := high
  obtain ⟨Q,⟨a⟩,zero⟩ := ((spec D).realize _).mp ⟨Y,⟨i⟩⟩
  obtain ⟨L,h⟩ := cpx.enhance f quiet
  let b : cpx.ι _ ⋙ (F.comp L).h ≅ f ⋙ F.h := eqToIso (by
    rw [DGCat.Obj.comp_h, ← h]
    rfl)
  have n (t u) : D.NoNeg ((F.comp L).ob ((cpx.ι _).obj t))
      (Q.ob ((cpx.ι _).obj u)) :=
    (post t u).of_iso (b.symm.app t) (a.symm.app u)
  obtain ⟨e,_⟩ := (cpx.control D).lift_iso n (b ≪≫ a.symm)
  refine ((spec C).realize _).mpr ⟨L,⟨eqToIso h⟩, fun Z hz => detect _ ?_⟩
  exact (zero Z hz).of_iso ((vert D Z).h.mapIso e)

end Detect

variable {p}

-- Column isomorphism data before assuming functoriality on the grid.
private structure Tile (z : p.grid.Rep D.Obj) (i) (Y : Diag K D) where
  iso (t) (ht : p.live i t) : ((r.view D).obj Y).obj t ≅ z.obj ⟨i,t,ht⟩
  test {t u} (k : t ⟶ u) (ht hu) :
    ((r.view D).obj Y).map k ≫ (iso u hu).hom =
      (iso t ht).hom ≫ z.map (.test i k ht hu)

variable {r}

private def tile {z : p.grid.Rep D.Obj} {y : G.Rep (Diag K D)}
    (a : (p.window r D).obj y ≅ z) (i) : Tile r z i (y.obj i) where
  iso t ht := isoAt a ⟨i,t,ht⟩
  test k ht hu := a.hom.naturality (.test i k ht hu)

section Tile

variable {S : Type} [SmallCategory S] [Preadditive S]
    {A B : Type} [SmallCategory A] [SmallCategory B] [Preadditive A] [Preadditive B]
    (view : S ⥤ B) [view.Additive] (F : A ⥤ B) [F.Additive]
    (g : S → A) (m : ∀ {t u : S}, (t ⟶ u) → (g t ⟶ g u))
    (e : ∀ t, view.obj t ≅ F.obj (g t))
    (nat : ∀ {t u} (k : t ⟶ u), view.map k ≫ (e u).hom = (e t).hom ≫ F.map (m k))
    (faith : ∀ t u, Function.Injective (F.map (X := g t) (Y := g u)))

include e nat faith

omit [Preadditive S] [Preadditive A] [Preadditive B] [view.Additive] [F.Additive] in
private def liftColumn : S ⥤ A where
  obj := g
  map := m
  map_id t := by
    apply faith
    rw [← cancel_epi (e t).hom, ← nat, view.map_id, F.map_id]
    simp
  map_comp {t u v} k l := by
    apply faith
    rw [← cancel_epi (e t).hom, ← nat, view.map_comp, F.map_comp,
      Category.assoc, nat, ← Category.assoc, nat, Category.assoc]

private lemma liftColumn_add :
    (liftColumn view F g m e nat faith).Additive where
  map_add {t u} k l := by
    change m _ = m k + m l
    apply faith
    rw [← cancel_epi (e t).hom, ← nat, view.map_add, F.map_add,
      Preadditive.comp_add, Preadditive.add_comp, nat, nat]

end Tile

/-- Detection conditions on the grid and map. -/
structure Detects (F : Enh C D) (z : p.grid.Rep C.Obj) : Prop where
  quiet : Quiet z z
  post : Quiet (z.post F.h) (z.post F.h)
  faith (v w) : Function.Injective (F.h.map (X := z.obj v) (Y := z.obj w))
  zero (Z) : Limits.IsZero (F.ob Z) → Limits.IsZero Z

private lemma tile_descends [Linear ℚ T] [Stable C] [Stable D] [MoritaLaw]
    {F : Enh C D} {z : p.grid.Rep C.Obj}
    (h : Detects F z) {i} (high : r.Resolves (p.live i))
    {Y : Diag K D} (b : Tile r (z.post F.h) i Y) :
    ∃ X, Nonempty (Tile r z i X) := by
  let V : FullDom (p.live i) ⥤ D.Obj := (r.on (p.live i) D).obj Y
  have : V.Additive := by
    change (FullDom.inc _ ⋙ (r.view D).obj Y).Additive
    infer_instance
  let node (t : FullDom (p.live i)) : p.Node := ⟨i,t.val,t.ok⟩
  let f := liftColumn V F.h (fun t => z.obj (node t))
    (fun {t u} k => z.map (.test (t := t.val) (u := u.val) i k t.ok u.ok))
    (fun t => b.iso _ t.ok) (fun {t u} k => b.test k t.ok u.ok)
    (fun t u => h.faith (node t) (node u))
  have : f.Additive := liftColumn_add ..
  let e : V ≅ f ⋙ F.h := NatIso.ofComponents
    (fun t => b.iso _ t.ok) (by intro t u k; exact b.test k t.ok u.ok)
  obtain ⟨X,⟨a⟩⟩ := single_detector r high f
    (fun t u => h.quiet (node t) (node u)) F
    (fun t u => h.post (node t) (node u)) h.zero Y e
  exact ⟨X,⟨⟨fun t ht => a.app ⟨t,ht⟩,
    fun {t u} k ht hu => a.hom.naturality (X := ⟨t,ht⟩) (Y := ⟨u,hu⟩) k⟩⟩⟩

omit [Preadditive T] in
private def Square (z : p.grid.Rep D.Obj) : Prop :=
  ∀ {i j} (e : G.edge i j) {t u} (k : t ⟶ u) (hit hiu hjt hju),
    z.map (.test i k hit hiu) ≫ z.map (.stroke e u hiu hju) =
    z.map (.stroke e t hit hjt) ≫ z.map (.test j k hjt hju)

private lemma square_window (y : G.Rep (Diag K D)) :
    Square ((p.window r D).obj y) :=
  fun {_ _} e {_ _} k _ _ _ _ => ((r.view D).map (y.map e)).naturality k

omit [Preadditive T] in
private lemma Square.iso {z w : p.grid.Rep D.Obj} (h : Square z)
    (a : z ≅ w) : Square w := by
  intro i j e t u k hit hiu hjt hju
  rw [← cancel_epi (a.hom.app ⟨i,t,hit⟩)]
  simp only [← Category.assoc, ← a.hom.naturality]
  rw [Category.assoc, ← a.hom.naturality, ← Category.assoc,
    h e k hit hiu hjt hju, Category.assoc, a.hom.naturality, ← Category.assoc]

omit [Preadditive T] in
private lemma Detects.square {z : p.grid.Rep C.Obj} {F : Enh C D} (h : Detects F z)
    (sq : Square (z.post F.h)) : Square z := by
  intro i j e t u k hit hiu hjt hju
  apply h.faith
  rw [Functor.map_comp, Functor.map_comp]
  exact sq e k hit hiu hjt hju

attribute [reassoc] Tile.test

variable [Linear ℚ T] [Stable C]

private lemma horizontal {z : p.grid.Rep C.Obj}
    (quiet : Quiet z z) (sq : Square z)
    (c : p.Clear r) {i j} {X Y} (a : Tile r z i X) (b : Tile r z j Y)
    (e : G.edge i j) :
    ∃ f : X ⟶ Y, ∀ t hi hj,
      ((r.view C).map f).app t ≫ (b.iso t hj).hom =
        (a.iso t hi).hom ≫ z.map (.stroke e t hi hj) := by
  have q : r.Confined (fun t => p.live i t ∧ p.live j t) X Y := fun t u ht hu =>
    (quiet ⟨i,t,ht.1⟩ ⟨j,u,hu.2⟩).of_iso (a.iso _ ht.1).symm (b.iso _ hu.2).symm
  obtain ⟨f, hf⟩ := on_full (c.both i j) q
    (fun t h => (a.iso t h.1).hom ≫ z.map (.stroke e t h.1 h.2) ≫ (b.iso t h.2).inv)
    (by
      intro t u k ht hu
      rw [← cancel_mono (b.iso u hu.2).hom]
      simp [a.test_assoc k ht.1 hu.1, b.test k ht.2 hu.2, sq e k ht.1 hu.1 ht.2 hu.2])
  exact ⟨f, fun t hi hj => by rw [hf t ⟨hi,hj⟩]; simp⟩

/-- Descend column realizability and assemble on pairwise domains. -/
lemma Clear.descend [Stable D] [MoritaLaw]
    (c : p.Clear r) {z : p.grid.Rep C.Obj}
    {F : Enh C D} (h : Detects F z) {y : G.Rep (Diag K D)}
    (i : (p.window r D).obj y ≅ z.post F.h) :
    ∃ x, Nonempty ((p.window r C).obj x ≅ z) := by
  choose X u using fun v => tile_descends h (c.single v) (tile i v)
  let a v := (u v).some
  have sq : Square z := h.square (Square.iso (square_window (p := p) (r := r) y) i)
  choose f hf using fun v w (e : G.edge v w) =>
    horizontal h.quiet sq c (a v) (a w) e
  refine ⟨⟨X,fun e => f _ _ e⟩, ⟨isoMk (fun v => (a v.i).iso _ v.ok) ?_⟩⟩
  rintro _ _ (⟨v,k,ht,hu⟩|⟨e,t,hv,hw⟩)
  · exact (a v).test k ht hu
  · exact hf _ _ e t hv hw

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
