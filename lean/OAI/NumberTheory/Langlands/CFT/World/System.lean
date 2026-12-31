module

public import OAI.NumberTheory.Langlands.CFT.World.Basic
public import OAI.NumberTheory.Langlands.CFT.H2.Map

/-! Coefficient systems and base change of classes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.World

open Function

/-- The coefficients of a class formation as a functor; injective with
Galois invariants. -/
structure System (W : World) where
  C : W.Obj → Type
  [group : ∀ K, CommGroup (C K)]
  map {K L : W.Obj} (f : Emb K L) : C K →* C L
  map_id {K} (x : C K) : map (.id K) x = x
  map_comp {K L M} (f : Emb K L) (g : Emb L M) (x : C K) :
    map (g.comp f) x = map g (map f x)
  injective {K L} (f : Emb K L) : Injective (map f)
  descent {K L} (f : Emb K L) (hf : f.IsGalois) (a : C L)
    (ha : ∀ g, map (f.auto g) a = a) : a ∈ (map f).range

namespace System

attribute [instance] group

variable {W : World} {K L K' L' K'' L'' : W.Obj}
  (A : System W)

/-- Galois module. -/
def act (f : Emb K L) : Act f.Gal (A.C L) where
  toFun g := A.map (f.auto g)
  map_one' := MonoidHom.ext fun _ => A.map_id _
  map_mul' g h := MonoidHom.ext fun _ => A.map_comp (f.auto h) (f.auto g) _

theorem act_map (f : Emb K L) (g : f.Gal) (x : A.C K) :
    A.act f g (A.map f x) = A.map f x := by
  change A.map (f.auto g) _ = _
  rw [← A.map_comp, Emb.auto_comp]

abbrev H (f : Emb K L) := H2 (A.act f)

variable {f : Emb K L} (hf : f.IsGalois)
  (f' : Emb K' L') (i : Emb K K') (j : Emb L L')
  (sq : j.comp f = f'.comp i)

abbrev rGal : f'.Gal →* f.Gal :=
  hf.restrict f'.hom i.hom j.hom (congrArg Emb.hom sq)

theorem equivariant :
    Equivariant (A.act f) (A.act f') (rGal hf f' i j sq) (A.map j) := by
  intro g x
  change A.map j (A.map (f.auto _) x) = A.map (f'.auto g) (A.map j x)
  rw [← A.map_comp, ← A.map_comp]
  exact congrArg (A.map · x) (Emb.ext (RingHom.ext
    (hf.map_restrict _ _ _ (congrArg Emb.hom sq) g)))

/-- Restriction along a square. -/
def res : A.H f →* A.H f' :=
  H2.map _ _ _ _ (A.equivariant hf f' i j sq)

theorem res_id (x : A.H f) :
    A.res hf f (.id _) (.id _) rfl x = x := by
  refine Eq.trans ?_ (H2.map_id (A.act f) x)
  exact DFunLike.congr_fun (H2.map_congr _ _
    (fun g => RingHom.Gal.ext (hf.map_restrict f.hom (.id _) (.id _) rfl g))
    (fun x => A.map_id x) _ _) x

theorem ssq (f'' : Emb K'' L'') (i' : Emb K' K'') (j' : Emb L' L'')
    (sq : j.comp f = f'.comp i) (sq' : j'.comp f' = f''.comp i') :
    (j'.comp j).comp f = f''.comp (i'.comp i) := by
  rw [Emb.comp_assoc, sq, ← Emb.comp_assoc, sq', Emb.comp_assoc]

theorem res_res (hf' : f'.IsGalois)
    (f'' : Emb K'' L'') (i' : Emb K' K'') (j' : Emb L' L'')
    (sq' : j'.comp f' = f''.comp i') (x : A.H f) :
    A.res hf' f'' i' j' sq' (A.res hf f' i j sq x) =
      A.res hf f'' (i'.comp i) (j'.comp j) (ssq _ _ _ _ _ _ sq sq') x := by
  unfold res
  rw [H2.map_comp]
  refine DFunLike.congr_fun (H2.map_congr _ _ (fun g => ?_)
    (fun y => (A.map_comp _ _ y).symm) _ _) x
  ext y
  apply (j'.comp j).hom.injective
  change j'.hom (j.hom (rGal hf _ _ _ sq (rGal hf' _ _ _ sq' g) y)) = _
  unfold rGal
  rw [RingHom.IsGalois.map_restrict, RingHom.IsGalois.map_restrict,
      RingHom.IsGalois.map_restrict]
  rfl

/-- Inflation as the special case of restriction. -/
abbrev infl (u : Emb K L') (j : Emb L L') (e : j.comp f = u) :
    A.H f →* A.H u :=
  A.res hf u (.id K) j e

end System

end OAI.NumberTheory.Langlands.CFT.World
