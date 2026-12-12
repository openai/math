import OAI.CategoryTheory.HorizontalBar.BarPresentation

/-!
Universal cut maps define a functorial two-sided bar diagram for a composable pair of bimodules.
-/

/-!
## Universal bar

A functorial simplicial bimodule for every pair M,N, built on their universal graft provided
by `HasUniversalBars`.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho
open Limits

variable {A B C A' B' C' : BarAlgebra}
variable {M : Bimodule A B} {N : Bimodule B.rev C} {Y : SimplexOp ⥤ Bimodule A C}
variable {M' : Bimodule A' B'} {N' : Bimodule B'.rev C'} {Y' : SimplexOp ⥤ Bimodule A' C'}
variable {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}

namespace BarPresentation.Universal

variable {g : BarPresentation M N Y} (hg : g.Universal)
  {n l r : ℕ} {Z : BigradedDG.Morita.DGAlgebra}

include hg

theorem extF (F : BigradedDG.Morita.DGAlgebra ⥤ BigradedDG.Morita.DGAlgebra)
    [PreservesFiniteLimits F]
    {f f' : Z ⟶ F.obj ((Y.obj (simplex n)).obj l r)}
    (h : ∀ i j t, f ≫ F.map (g.cut l r i j t) = f' ≫ F.map (g.cut l r i j t)) :
    f = f' := by
  apply (hg F n l r Z (fun i j t => f' ≫ F.map (g.cut l r i j t)) ?_).unique h
      (fun _ _ _ => rfl)
  intro i t j a b ha hb h k
  rw [assoc, assoc, ← F.map_comp, ← F.map_comp, g.match_cut l r i t j a b ha hb h k]

variable {S T : BigradedDG.Morita.DGAlgebra}

theorem ext {f f' : Z ⟶ (Y.obj (simplex n)).obj l r}
    (h : ∀ i j t,
      f ≫ g.cut l r i j t = f' ≫ g.cut l r i j t) :
    f = f' :=
  hg.extF (𝟭 _) h

theorem extL {f f' : Z ⟶ S ⊗ (Y.obj (simplex n)).obj l r}
    (h : ∀ i j t,
      f ≫ S ◁ₘ g.cut l r i j t = f' ≫ S ◁ₘ g.cut l r i j t) :
    f = f' :=
  hg.extF (tensorLeft S) h

theorem extR {f f' : Z ⟶ (Y.obj (simplex n)).obj l r ⊗ S}
    (h : ∀ i j t,
      f ≫ g.cut l r i j t ▷ₘ S = f' ≫ g.cut l r i j t ▷ₘ S) :
    f = f' :=
  hg.extF (tensorRight S) h

theorem extRL {f f' : Z ⟶ (S ⊗ (Y.obj (simplex n)).obj l r) ⊗ T}
    (h : ∀ i j t,
      f ≫ (S ◁ₘ g.cut l r i j t) ▷ₘ T = f' ≫ (S ◁ₘ g.cut l r i j t) ▷ₘ T) :
    f = f' :=
  hg.extF (tensorLeft S ⋙ tensorRight T) h

/-- At length zero no compatibility constraints. -/
lemma iso_zero (l r) : IsIso (g.cut l r 0 0 rfl) := by
  let z := M.obj l 0 ⊗ N.obj 0 r
  let q : ∀ i j, i+j = 0 → (z ⟶ M.obj l i ⊗ N.obj j r) := fun
    | 0, 0, _ => 𝟙 _
    | 0, _+1, e => by omega
    | _+1, _, e => by omega
  obtain ⟨f, hf, -⟩ := hg (𝟭 _) 0 l r z q (by
    intro i t j a b ha hb h k
    obtain rfl : i=0 := by omega
    obtain rfl : t=0 := by omega
    obtain rfl : j=0 := by omega
    subst a b
    rw [Functor.id_map, Functor.id_map, ModuleAction.split_zero, ModuleAction.split_zero]
    monoidal_diagram +full)
  have e : f ≫ g.cut l r 0 0 rfl = 𝟙 _ := hf 0 0 rfl
  refine ⟨⟨f, hg.ext ?_, e⟩⟩
  intro i j h
  obtain rfl : i=0 := by omega
  obtain rfl : j=0 := by omega
  rw [assoc, e, id_comp, comp_id]

def base (hg : g.Universal) (l r) :
    (Y.obj (simplex 0)).obj l r ≅ M.obj l 0 ⊗ N.obj 0 r :=
  @asIso _ _ _ _ _ (hg.iso_zero l r)

end BarPresentation.Universal

namespace BarPresentation

/-- Compatibility of a route on bars with given vertex maps. -/
structure PreservesCuts (g : BarPresentation M N Y) (g' : BarPresentation M' N' Y')
    (u : M.HomOver M' a b) (v : N.HomOver N' (BarAlgebra.reverse.map b) c)
    (w : DiagramMapOver Y Y' a c) : Prop where
  cut {n : ℕ} (l r i j : ℕ) (h : i+j = n) :
    (w.app (simplex n)).app l r ≫ g'.cut l r i j h =
      g.cut l r i j h ≫ (u.app l i ⊗ₘ v.app j r)

variable {u : M.HomOver M' a b} {v : N.HomOver N' (BarAlgebra.reverse.map b) c}

namespace Universal

/-- Lifting just at fixed exterior coordinates. -/
theorem exists_row (g : BarPresentation M N Y) {g' : BarPresentation M' N' Y'}
    (hg : g'.Universal) (l r)
    {u : ∀ i, M.obj l i ⟶ M'.obj l i} {v : ∀ j, N.obj j r ⟶ N'.obj j r}
    (hu : (M.rightAction l).RespectsAction (M'.rightAction l) b u)
    (hv : (N.leftAction r).RespectsAction (N'.leftAction r) (BarAlgebra.reverse.map b) v) :
    ∃ w : Y ⋙ Bimodule.eval _ _ l r ⟶ Y' ⋙ Bimodule.eval _ _ l r,
      ∀ n i j h,
        w.app (simplex n) ≫ g'.cut l r i j h = g.cut l r i j h ≫ (u i ⊗ₘ v j) := by
  have ex (n : ℕ) :
      ∃ k : (Y.obj (simplex n)).obj l r ⟶ (Y'.obj (simplex n)).obj l r,
      ∀ i j h, k ≫ g'.cut l r i j h = g.cut l r i j h ≫ (u i ⊗ₘ v j) := by
    apply (hg (𝟭 _) n l r _ (fun i j h => g.cut l r i j h ≫ _) ?_).exists
    intro i t j a b ha hb h k
    rw [Functor.id_map, Functor.id_map]
    monoidal_diagram +full [hu.split i t ha, hv.split j t hb, g.match_cut l r i t j a b ha hb h k]
  choose k hk using ex
  refine ⟨simplicialMap k ?_, hk⟩
  intro n m f
  change (Y.map _).app l r ≫ _ = _ ≫ (Y'.map _).app l r
  apply hg.ext
  intro i j h
  obtain ⟨d, e, p, q, s⟩ := f.twins h
  monoidal_diagram [hk, g.move l r s, g'.move l r s, hu.act p, hv.act q]

theorem exists_lift (g : BarPresentation M N Y) {g' : BarPresentation M' N' Y'}
    (hg : g'.Universal) (u : M.HomOver M' a b) (v : N.HomOver N' (BarAlgebra.reverse.map b) c) :
    ∃ w, g.PreservesCuts g' u v w := by
  choose k hk using fun l r => hg.exists_row g l r (u.right l) (v.left r)
  let w (n : ℕ) : (Y.obj (simplex n)).HomOver (Y'.obj (simplex n)) a c := {
    app l r := (k l r).app (simplex n)
    left r := {
      act := fun f => hg.ext fun i j h => by
        monoidal_diagram [g.actL f r i j h, g'.actL f r i j h, hk, (u.left i).act f]
      split := fun d e hd => hg.extR fun i j h => by
        monoidal_diagram [hk, g.splitL d e r i j hd h, g'.splitL d e r i j hd h, (u.left i).split d e hd] }

    right l := {
      act := fun f => hg.ext fun i j h => by
        monoidal_diagram [g.actR f l i j h, g'.actR f l i j h, hk, (v.right j).act f]
      split := fun d e hd => hg.extR fun i j h => by
        monoidal_diagram [hk, g.splitR l d e i j hd h, g'.splitR l d e i j hd h, (v.right j).split d e hd] } }
  refine ⟨simplicialMapOver w ?_, ⟨fun l r => hk l r _⟩⟩
  exact fun f l r => (k l r).naturality f.toHom

def lift {g' : BarPresentation M' N' Y'} (hg : g'.Universal) (g : BarPresentation M N Y)
    (u : M.HomOver M' a b) (v : N.HomOver N' (BarAlgebra.reverse.map b) c) :
    DiagramMapOver Y Y' a c :=
  (hg.exists_lift g u v).choose

theorem preservesCuts_lift {g' : BarPresentation M' N' Y'} (hg : g'.Universal)
    (g : BarPresentation M N Y)
    (u : M.HomOver M' a b) (v : N.HomOver N' (BarAlgebra.reverse.map b) c) :
    g.PreservesCuts g' u v (hg.lift g u v) :=
  (hg.exists_lift g u v).choose_spec

end Universal

lemma PreservesCuts.vertical_weakEq {g : BarPresentation M N Y} {g' : BarPresentation M' N' Y'}
    {w : DiagramMapOver Y Y' a c}
    (s : g.PreservesCuts g' u v w) (wb : WeakEq b)
    (wu : WeakEq (u.app 0 0)) (wv : WeakEq (v.app 0 0)) (i : SimplexOp) :
    WeakEq ((w.app i).app 0 0) := by
  let n := i.unop.len
  change WeakEq ((w.app (simplex n)).app 0 0)
  apply (g'.weakEq 0 0 n 0 rfl).left.mp
  rw [s.cut]
  exact (g.weakEq _ _ _ _ _).comp (((u.right 0).weakEq_app wb wu n).tensor wv)

end BarPresentation

/-! ## Bar functor -/

variable [HasUniversalBars]

def bar (M : Bimodule A B) (N : Bimodule B.rev C) : SimplexOp ⥤ Bimodule A C :=
  (HasUniversalBars.exists_universalBar M N).choose

namespace bar

def barPresentation (M : Bimodule A B) (N : Bimodule B.rev C) :
    BarPresentation M N (bar M N) :=
  (HasUniversalBars.exists_universalBar M N).choose_spec.choose

lemma universal (M : Bimodule A B) (N : Bimodule B.rev C) :
    (barPresentation M N).Universal :=
  (HasUniversalBars.exists_universalBar M N).choose_spec.choose_spec

def diagramMapOver (u : M.HomOver M' a b) (v : N.HomOver N' (BarAlgebra.reverse.map b) c) :
    DiagramMapOver (bar M N) (bar M' N') a c :=
  (universal M' N').lift (barPresentation M N) u v

lemma preservesCuts (u : M.HomOver M' a b) (v : N.HomOver N' (BarAlgebra.reverse.map b) c) :
    (barPresentation M N).PreservesCuts (barPresentation M' N') u v (diagramMapOver u v) :=
  (universal _ _).preservesCuts_lift _ u v

def map {M' : Bimodule A B} {N' : Bimodule B.rev C} (u : M ⟶ M') (v : N ⟶ N') :
    bar M N ⟶ bar M' N' :=
  (diagramMapOver u v).toNat

lemma id_map (M : Bimodule A B) (N : Bimodule B.rev C) :
    map (𝟙 M) (𝟙 N) = 𝟙 _ := by
  apply NatTrans.ext
  apply funext
  rintro ⟨⟨n⟩⟩
  apply Bimodule.HomOver.ext
  intro l r
  apply (universal M N).ext
  intro i j h
  erw [(preservesCuts (𝟙 M) (𝟙 N)).cut]
  change _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ _
  rw [id_tensorHom_id, comp_id, id_comp]

lemma comp_diagramMapOver_app
    {A'' B'' C'' : BarAlgebra} {M'' : Bimodule A'' B''} {N'' : Bimodule B''.rev C''}
    {a' : A' ⟶ A''} {b' : B' ⟶ B''} {c' : C' ⟶ C''}
    {a'' : A ⟶ A''} {b'' : B ⟶ B''} {c'' : C ⟶ C''}
    {u : M.HomOver M' a b} {v : N.HomOver N' (BarAlgebra.reverse.map b) c}
    {u' : M'.HomOver M'' a' b'} {v' : N'.HomOver N'' (BarAlgebra.reverse.map b') c'}
    {u'' : M.HomOver M'' a'' b''} {v'' : N.HomOver N'' (BarAlgebra.reverse.map b'') c''}
    (hu : ∀ l r, u.app l r ≫ u'.app l r = u''.app l r)
    (hv : ∀ l r, v.app l r ≫ v'.app l r = v''.app l r)
    (n : SimplexOp) (l r) :
    ((diagramMapOver u v).app n).app l r ≫ ((diagramMapOver u' v').app n).app l r =
      ((diagramMapOver u'' v'').app n).app l r := by
  obtain ⟨⟨n⟩⟩ := n
  change ((diagramMapOver u v).app (simplex n)).app l r ≫
      ((diagramMapOver u' v').app (simplex n)).app l r = ((diagramMapOver u'' v'').app (simplex n)).app l r
  apply (universal _ _).ext
  intro i j h
  rw [assoc, (preservesCuts u' v').cut, ←assoc, (preservesCuts u v).cut, assoc,
    tensorHom_comp_tensorHom, hu, hv, (preservesCuts u'' v'').cut]

lemma comp_map {M' M'' : Bimodule A B} {N' N'' : Bimodule B.rev C}
    (u : M ⟶ M') (u' : M' ⟶ M'') (v : N ⟶ N') (v' : N' ⟶ N'') :
    map (u ≫ u') (v ≫ v') = map u v ≫ map u' v' := by
  symm
  apply NatTrans.ext
  apply funext
  intro n
  exact Bimodule.HomOver.ext fun _ _ => comp_diagramMapOver_app (u := u) (u' := u') (v := v)
    (v' := v') (u'' := u ≫ u') (v'' := v ≫ v') (fun _ _ => rfl) (fun _ _ => rfl) _ _ _

def left (N : Bimodule B.rev C) (A : BarAlgebra) :
    Bimodule A B ⥤ (SimplexOp ⥤ Bimodule A C) where
  obj M := bar M N
  map f := map f (𝟙 N)
  map_id M := id_map ..
  map_comp f g := by rw [←comp_map,id_comp]

end bar

namespace bar

/-! ## Vertex placement -/

abbrev base (M : Bimodule A B) (N : Bimodule B.rev C) (l r) :=
  (universal M N).base l r

variable (M N)

def placeL (l r) :
    M.obj l 0 ⟶ ((bar M N).obj (simplex 0)).obj l r :=
  inLeft _ _ ≫ (base M N l r).inv

def placeR (l r) :
    N.obj 0 r ⟶ ((bar M N).obj (simplex 0)).obj l r :=
  inRight _ _ ≫ (base M N l r).inv

lemma placeL_cut (l r) :
    placeL M N l r ≫ (barPresentation M N).cut l r 0 0 rfl = inLeft _ _ := by
  change _ ≫ (base M N l r).hom = _
  rw [placeL, assoc, Iso.inv_hom_id, comp_id]

lemma placeR_cut (l r) :
    placeR M N l r ≫ (barPresentation M N).cut l r 0 0 rfl = inRight _ _ := by
  change _ ≫ (base M N l r).hom = _
  rw [placeR, assoc, Iso.inv_hom_id, comp_id]

lemma placeL_respectsAction (r) :
    (M.leftAction 0).RespectsAction (((bar M N).obj (simplex 0)).leftAction r) (𝟙 _)
      (fun l => placeL M N l r) := by
  have cut := fun l => placeL_cut M N l r
  unfold inLeft at cut
  constructor
  · intro i j f
    have := (universal M N).iso_zero j r
    rw [← cancel_mono ((barPresentation M N).cut j r 0 0 rfl)]
    monoidal_diagram [cut, (barPresentation M N).actL f r 0 0 rfl]
  · intro l i j h
    have := (universal M N).iso_zero i r
    rw [BarAlgebra.Map.id_app,
      ← cancel_mono ((barPresentation M N).cut i r 0 0 rfl ▷ₘ _)]
    monoidal_diagram [cut, (barPresentation M N).splitL i j r 0 0 h rfl]

lemma placeR_respectsAction (l) :
    (N.rightAction 0).RespectsAction (((bar M N).obj (simplex 0)).rightAction l) (𝟙 _)
      (placeR M N l) := by
  have cut := placeR_cut M N l
  unfold inRight at cut
  constructor
  · intro i j f
    have := (universal M N).iso_zero l j
    rw [← cancel_mono ((barPresentation M N).cut l j 0 0 rfl)]
    monoidal_diagram [cut, (barPresentation M N).actR f l 0 0 rfl]
  · intro r i j h
    have := (universal M N).iso_zero l i
    rw [BarAlgebra.Map.id_app,
      ← cancel_mono ((barPresentation M N).cut l i 0 0 rfl ▷ₘ _)]
    monoidal_diagram [cut, (barPresentation M N).splitR l i j 0 0 h rfl]

end bar

/-- The unique map from simplicial degree 0 (degeneracy). -/
def fromZero (i : SimplexOp) : simplex 0 ⟶ i :=
  (LastPreserving.empty i.unop.len).toSimplexMap.toHom

omit [HasUniversalBars] in
lemma fromZero_unique {i : SimplexOp} (f : simplex 0 ⟶ i) :
    f = fromZero i := by
  rw [← SimplexMap.toHom_of f]
  exact congrArg SimplexMap.toHom <|
    SimplexMap.ext fun _ _ => Nat.eq_zero_of_le_zero ((SimplexMap.ofToHom f).le _)

omit [HasUniversalBars] in
lemma BarPresentation.fromZero_cut (g : BarPresentation M N Y)
    {n} (l r i j) (h : i+j = n) :
    (Y.map (fromZero (simplex n))).app l r ≫ g.cut l r i j h =
      g.cut l r 0 0 rfl ≫
        ((M.rightAction l).act (.empty i) ⊗ₘ (N.leftAction r).act (.empty j)) :=
  g.move l r (p := .empty i) (q := .empty j) (f := (LastPreserving.empty n).toSimplexMap)
    { src := rfl
      tgt := h
      fst := fun _ _ => rfl
      snd := fun _ _ => rfl }

namespace bar
variable (M N)

lemma placeL_fromZero (n l r) :
    placeL M N l r ≫ ((bar M N).map (fromZero (simplex n))).app l r ≫
      (barPresentation M N).cut l r 0 n (Nat.zero_add n) = inLeft _ _ := by
  rw [BarPresentation.fromZero_cut, ← assoc, placeL_cut, inLeft_to,
    ←LastPreserving.eq_empty (LastPreserving.id 0), ModuleAction.act_id, id_comp]

lemma placeR_fromZero (n l r) :
    placeR M N l r ≫ ((bar M N).map (fromZero (simplex n))).app l r ≫
      (barPresentation M N).cut l r n 0 rfl = inRight _ _ := by
  rw [BarPresentation.fromZero_cut, ← assoc, placeR_cut, inRight_to,
    ←LastPreserving.eq_empty (LastPreserving.id 0), ModuleAction.act_id, id_comp]

end bar

end

end OAI.CategoryTheory.HorizontalBar
