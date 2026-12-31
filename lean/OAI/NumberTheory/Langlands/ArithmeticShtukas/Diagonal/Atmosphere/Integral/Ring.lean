module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Inner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Rel
import OAI.NumberTheory.Langlands.AF.Image
import OAI.NumberTheory.Langlands.WideA.AbelWide

/-!
# The integral desk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Integral

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H}
  {X Y Z : K}

variable (cl : Closed t.res)

include cl in
private theorem basic (f : Mor X Y) : t.Integral (G.F.map f) :=
  ⟨_, cl.map f⟩

include cl in
private theorem seq {f : G.arr X Y} {g : G.arr Y Z}
    (hf : t.Integral f) (hg : t.Integral g) : t.Integral (f ≫ₐ g) := by
  obtain ⟨_, e⟩ := hf
  obtain ⟨_, k⟩ := hg
  exact ⟨_, cl.seq e k⟩

include cl in
private theorem neg {f : G.arr X Y} (hf : t.Integral f) : t.Integral (-f) := by
  simpa using seq cl hf (basic cl (-(aid Y)))

set_option backward.isDefEq.respectTransparency.types false in
private def wide (cl : Closed t.res) : WideA G.F.Image where
  allows := t.Integral
  zero X Y := by
    change t.Integral (0 : G.arr X Y)
    simpa using basic cl (0 : Mor (C := K) X Y)
  add := by
    intro X Y f g hf hg
    obtain ⟨_, e⟩ := hf
    obtain ⟨_, k⟩ := hg
    exact ⟨_, cl.add e k⟩
  neg := by intro X Y f hf; exact neg cl hf
  seq := by intro X Y Z f g hf hg; exact seq cl hf hg
  id X := by
    change t.Integral (aid (G.F X))
    rw [← G.F.map_aid]
    exact basic cl _
  fst _ _ := basic cl _
  snd _ _ := basic cl _
  inl _ _ := basic cl _
  inr _ _ := basic cl _

private def ob (cl : Closed t.res) : AF K (wide cl).cat :=
  (wide cl).lift G.F.toImage (by intro X Y f; exact basic cl f)

private abbrev arr (cl : Closed t.res) (X Y : K) := Mor (ob cl X) (ob cl Y)

private def val (f : arr cl X Y) : G.arr X Y := f.1

private theorem ext {f g : arr cl X Y} (e : val cl f = val cl g) : f = g :=
  Subtype.ext e

private theorem integral (f : arr cl X Y) : t.Integral (val cl f) := f.2

private def residue (f : arr cl X Y) : H.arr X Y := (integral cl f).choose

private theorem spec (f : arr cl X Y) : Rel t.res (val cl f) (residue cl f) :=
  (integral cl f).choose_spec

private def res : Transform (ob cl) H.F where
  map := residue cl
  map_map f := (spec cl _).unique (cl.map f)
  map_seq f g := (spec cl _).unique (cl.seq (spec cl f) (spec cl g))
  map_add f g := (spec cl _).unique (cl.add (spec cl f) (spec cl g))

private def active : Active (ob cl) where
  wr f Z := ⟨G.A.wr (val cl f) Z, _, cl.wr Z (spec cl f)⟩
  wr_seq f g Z := ext cl (G.A.wr_seq (val cl f) (val cl g) Z)
  wr_add f g Z := ext cl (G.A.wr_add (val cl f) (val cl g) Z)
  wr_passive f Z := ext cl (G.A.wr_passive f Z)
  wr_natural f g := ext cl (G.A.wr_natural (val cl f) g)
  wr_unit f := ext cl (G.A.wr_unit (val cl f))
  wr_assoc f Y Z := ext cl (G.A.wr_assoc (val cl f) Y Z)

variable (ht : t.Laws)

private def ho (ht : t.Laws) : Transform H.F (ob cl) where
  map f := ⟨t.inc.map f, f, by
    change t.res.sb (G.F.graphSb (t.inc.map f)) = H.F.graphSb f
    rw [← t.inc.graph, ht.res_inc]⟩
  map_map f := ext cl ((inclusion t).map_map f)
  map_seq f g := ext cl ((inclusion t).map_seq f g)
  map_add f g := ext cl ((inclusion t).map_add f g)

include ht in
private theorem moved (f : arr cl X Y) (m) :
    t.Integral (G.stored.move m (val cl f)) := by
  have e := ht.move_res m (G.F.graphSb (val cl f))
  have k := spec cl f
  unfold Rel at k
  rw [G.ctrl.move_graph, k, H.ctrl.move_graph] at e
  exact ⟨_, e⟩

private def stored (ht : t.Laws) (gen : Generated t) : Stored S (active cl) where
  move m _ _ f := ⟨_, moved cl ht f m⟩
  move_one f := ext cl (G.stored.move_one (val cl f))
  move_mul m n _ _ f := ext cl (G.stored.move_mul m n (val cl f))
  move_passive m _ _ f := ext cl (G.stored.move_passive m f)
  move_seq m _ _ _ f g := ext cl (G.stored.move_seq m (val cl f) (val cl g))
  move_add m _ _ f g := ext cl (G.stored.move_add m (val cl f) (val cl g))
  move_wr m _ _ f Z := ext cl (G.stored.move_wr m (val cl f) Z)
  exists_tiny' f := by
    obtain ⟨r,hr,h⟩ := G.stored.exists_tiny (val cl f)
    exact ⟨r, hr, fun e => ext cl (h e)⟩
  commute_move hd _ _ _ _ f g := by
    apply ext cl
    exact G.stored.commute_move hd (val cl f) (val cl g)
  inner' hr _ hm := by
    obtain ⟨u,hu,e⟩ := H.stored.exists_induces hr hm
    refine ⟨(ho cl ht).iso u, fun h => ext cl (inc_supports ht hu h), fun f => ?_⟩
    exact ext cl (inc_induces ht gen e (val cl f))

include cl ht in
theorem exists_desk (gen : Generated t) (hand : t.Handles) : Nonempty (Desk t) := by
  exact ⟨{
    D := (wide cl).cat
    ob := ob cl
    A := active cl
    stored := stored cl ht gen
    ink := { map := val cl
             map_map := fun _ => rfl
             map_seq := fun _ _ => rfl
             map_add := fun _ _ => rfl }
    res := res cl
    ho := ho cl ht
    inj := ext cl
    wr := fun _ _ => rfl
    move := fun _ _ => rfl
    spec := spec cl
    horiz := fun _ => rfl
    fill := fun f h => ⟨⟨f, h⟩, rfl⟩
    laws := ht
    handles := hand
  }⟩

end Integral

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
