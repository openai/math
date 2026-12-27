module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.TameSys

/-! ## Functors preserving tameness -/

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Functor preserves controlled objects and arrows
(the latter on controlled objects). -/
structure Preserves (T : TameSys C) (S : TameSys D) (F : C ⥤ D) : Prop where
  obj {I : Type} {u : I → ℝ} {X : I → C} (hX : T.GoodObj u X) :
    S.GoodObj u (fun i => F.obj (X i))
  map {I : Type} {u : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (hX : T.GoodObj u X) (hY : T.GoodObj u Y) (h : T.GoodMap u f) :
    S.GoodMap u (fun i => F.map (f i))

/-- Stronger variant not requiring good endpoints. -/
structure PreservesAll (T : TameSys C) (S : TameSys D) (F : C ⥤ D) : Prop extends Preserves T S F where
  map_all {I : Type} {u : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : T.GoodMap u f) :
    S.GoodMap u (fun i => F.map (f i))
  map _ _ := map_all

variable {T : TameSys C} {S : TameSys D} {U : TameSys E}
  {F : C ⥤ D} {G : D ⥤ E}

theorem PreservesAll.id (T : TameSys C) : T.PreservesAll T (𝟭 C) where
  obj h := h
  map_all h := h

theorem Preserves.id (T : TameSys C) : T.Preserves T (𝟭 C) :=
  (PreservesAll.id T).toPreserves

theorem Preserves.comp (h : T.Preserves S F) (k : S.Preserves U G) :
    T.Preserves U (F ⋙ G) where
  obj hX := k.obj (h.obj hX)
  map hX hY hf := k.map (h.obj hX) (h.obj hY) (h.map hX hY hf)

theorem PreservesAll.comp (h : T.PreservesAll S F) (k : S.PreservesAll U G) :
    T.PreservesAll U (F ⋙ G) where
  obj hX := k.obj (h.obj hX)
  map_all hf := k.map_all (h.map_all hf)

/-- Pull back a tameness system. -/
def pull (S : TameSys D) (F : C ⥤ D) : TameSys C where
  GoodObj u X := S.GoodObj u (fun i => F.obj (X i))
  GoodMap u _ _ f := S.GoodMap u (fun i => F.map (f i))

theorem PreservesAll.pull (S : TameSys D) (F : C ⥤ D) :
    (S.pull F).PreservesAll S F where
  obj h := h
  map_all h := h

variable [Preadditive C] [Preadditive D]

instance (S : TameSys D) (F : C ⥤ D) [F.Additive] [S.Law] :
    (S.pull F).Law where
  obj_reindex h e := Law.obj_reindex (T:=S) h e
  obj_mono h hu := Law.obj_mono (T:=S) h hu
  obj_empty := Law.obj_empty (T:=S)
  obj_glue p h k := Law.obj_glue (T:=S) p h k
  reindex h e := Law.reindex (T:=S) h e
  mono h hu := Law.mono (T:=S) h hu
  glue p h k := Law.glue (T:=S) p h k
  zero := GoodMap.congr (T:=S) Law.zero (fun _ => (F.map_zero ..).symm)
  id h := (Law.id (T:=S) h).congr fun _ => (F.map_id ..).symm
  neg h := (Law.neg (T:=S) h).congr fun _ => (F.map_neg ..).symm
  add h k := (Law.add (T:=S) h k).congr fun _ => (F.map_add ..).symm
  comp h k := (Law.comp (T:=S) h k).congr fun _ => (F.map_comp ..).symm
  sum {_ _ _ _ _ _ f} hc h :=
    (Law.sum (T:=S) (f:=fun i j => F.map (f i j)) hc h).congr fun _ => (F.map_sum ..).symm
  chain_pos {_ _ _ X f} hn hp h :=
    (Law.chain_pos (T:=S) (X:=fun i j => F.obj (X i j)) (f:=fun i j => F.map (f i j))
      hn hp h).congr fun i => (map_chain (X:=X i) (f i) F).symm

end BSD.TameSys

end OAI.NumberTheory.BirchSwinnertonDyer
