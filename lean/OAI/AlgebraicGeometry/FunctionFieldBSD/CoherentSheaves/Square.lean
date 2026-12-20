module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial

/-!
# Filling squares of module maps

Over a commutative square
```
      a
 X' ----> X
 g|       |f
  v       v
 Y' ----> Y
      b
```
consider modules `M : Y.Mod`, `N : X.Mod`, `M' : Y'.Mod`, `N' : X'.Mod`.
The module maps:

- c : M → N over f
- d : M' → N' over g
- u : M → M' over b
- v : N → N' over a.

To express commutation use `∀ s, d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s)`.

Here are constructors:

- `d.IsPush` gives unique u = `squarePush` from c and v.
- `u.IsBC` gives unique d = `squarePull` from c and v.
- Combining these gives the usual base-change morphism.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh.Map

variable {X X' Y Y' : Scheme.{0}}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  {M : Y.Mod} {M' : Y'.Mod} {N : X.Mod} {N' : X'.Mod}
  {d : Map g.map𝒪 M' N'} {u : Map b.map𝒪 M M'}

lemma squareGeo (w : a ≫ f = g ≫ b) :
    (TopSite.map f.cts).comp (TopSite.map a.cts) =
      (TopSite.map b.cts).comp (TopSite.map g.cts) := by
  rw [← TopSite.map_comp, ← TopSite.map_comp]
  exact congrArg (fun h => TopSite.map (Scheme.Hom.cts h)) w

lemma squareRaw (w : a ≫ f = g ≫ b) (s) :
    a.map𝒪.rawMap (f.map𝒪.rawMap s) = g.map𝒪.rawMap (b.map𝒪.rawMap s) := by
  change (a.rawMap.comp f.rawMap) s = (g.rawMap.comp b.rawMap) s
  rw [← Scheme.Hom.comp_rawMap,w,Scheme.Hom.comp_rawMap]

def IsPush.squarePush (hd : d.IsPush) (c : Map f.map𝒪 M N) (v : Map a.map𝒪 N N')
    (w : a ≫ f = g ≫ b) : Map b.map𝒪 M M' :=
  hd.liftMap (v.compAs c (g.map𝒪.comp b.map𝒪) (squareGeo w) (fun t => (squareRaw w t).symm))

lemma IsPush.squarePush_raw (hd : d.IsPush) (c : Map f.map𝒪 M N) (v : Map a.map𝒪 N N')
    (w : a ≫ f = g ≫ b) (s) :
    d.rawMap ((hd.squarePush c v w).rawMap s) = v.rawMap (c.rawMap s) := by
  rw [← v.compAs_rawMap_apply c (g.map𝒪.comp b.map𝒪) (squareGeo w) (fun t => (squareRaw w t).symm)]
  funext x; exact hd.liftMap_apply _ _ _

lemma IsPush.ext_raw (hd : d.IsPush) {u' : Map b.map𝒪 M M'}
    (h : ∀ s, d.rawMap (u.rawMap s) = d.rawMap (u'.rawMap s)) : u = u' := by
  have e : d.comp u = d.comp u' := Map.ext_raw h
  exact hd.ext (fun x s => congrArg (fun v => Map.stalk v x s) e)

def IsBC.squarePull (hu : u.IsBC) (c : Map f.map𝒪 M N) (v : Map a.map𝒪 N N')
    (w : a ≫ f = g ≫ b) : Map g.map𝒪 M' N' :=
  hu.baseChangeMap v g.map𝒪 c (squareGeo w).symm (fun t => (squareRaw w t).symm)

lemma IsBC.squarePull_raw (hu : u.IsBC) (c : Map f.map𝒪 M N) (v : Map a.map𝒪 N N')
    (w : a ≫ f = g ≫ b) (s) :
    (hu.squarePull c v w).rawMap (u.rawMap s) = v.rawMap (c.rawMap s) :=
  hu.baseChangeMap_rawMap ..

lemma square_appLE {c : Map f.map𝒪 M N} {v : Map a.map𝒪 N N'}
    (comm : ∀ s, d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s))
    {U : Y.Opens} {V : Y'.Opens} {W : X.Opens} {T : X'.Opens}
    (i : W ≤ f ⁻¹ᵁ U) (j : T ≤ g ⁻¹ᵁ V)
    (k : T ≤ a ⁻¹ᵁ W) (l : V ≤ b ⁻¹ᵁ U) (s : M.Sec U) :
    d.appLE j (u.appLE l s) = v.appLE k (c.appLE i s) := by
  ext x hx
  have e := congrFun (comm s.extend) x
  change d x (u (g x) (s.extend (b (g x)))) =
    v x (c (a x) (s.extend (f (a x)))) at e
  rw [s.extend_of_mem (show b (g x) ∈ U from l (j hx.down)),
      s.extend_of_mem (show f (a x) ∈ U from i (k hx.down))] at e
  exact e

end OAI.NumberTheory.Transcendence.ModSh.Map
