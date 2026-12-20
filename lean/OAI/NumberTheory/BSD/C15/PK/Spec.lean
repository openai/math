module

import OAI.NumberTheory.BSD.Central.Arith.Selector
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.C03.Regular
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint

/-!
# Specialization at points and spots

Glue lemmas converting place synchronization to point synchronization,
and comparing whole-place specialization of arrows to specialization
to one chosen sector. For instance, this will let us calculate the
whole-place action of integral literal multipliers on a sector, given
particularly good budget control on that sector.
-/

public section
namespace OAI.NumberTheory.BSD.AC.Place
open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor]
variable {v x : A.Place} {t : ℝ} {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
  {g : v.R t B ⟶ₒ v.R t D} {j : x.R t B ⟶ₒ x.R t D}

section
variable [BarePlace.EvalGap] [A.TorsionComplete]

theorem point_sync_iff (ht : 0 < t) :
    (v.point t ht).Sync B D f (v.wrapRKHom t B D g) ↔ v.Sync t B D f g := by
  unfold Point.Sync Sync SyncChart.Sync
  rw [Cut.ext_iff, Cut.ext_iff]
  rfl

theorem point_regular_iff (ht : 0 < t) :
    (v.point t ht).Regular B D f ↔ ∃ g, v.Sync t B D f g := by
  rw [Point.Regular]
  exact ((v.wrapRKHom t B D).toEquiv.exists_congr (fun _ => (point_sync_iff ht).symm)).symm

theorem Sync.point (h : v.Sync t B D f g) (ht : 0 < t) :
    (v.point t ht).Sync B D f (v.wrapRKHom t B D g) :=
  (point_sync_iff ht).mpr h

theorem Regular.point (h : v.Regular B D f) (ht : 0 < t) :
    (v.point t ht).Regular B D f :=
  (point_regular_iff ht).mpr (h t)

theorem point_rhom (v : A.Place) (ht : 0 < t) (B D) (f) :
    (v.point t ht).rhom B D f = v.wrapRKHom t B D (v.rhom t B D f) := by
  by_cases h : ∃ g, v.Sync t B D f g
  · obtain ⟨g,hg⟩ := h
    rw [hg.rhom_eq, (hg.point ht).rhom_eq]
  · unfold Point.rhom rhom
    rw [SyncChart.rhom, dite_eq_right, SyncChart.rhom, dite_eq_right, map_zero]
    · exact h
    · exact mt (point_regular_iff ht).mp h

end

-- Compare BSD.C03.Regular shorter_comm.
theorem Sync.down_comp (h : v.Sync t B D f g) (k : x.Sync t B D f j)
    (hx : v.Each x)
    (hd : ∀ (B : A.Bundle) U,
      (v.down x t B.obj).map (v.spec t B U) = x.spec t B U) :
    v.down x t D.obj ∘ₒ g = j ∘ₒ v.down x t B.obj := by
  have nat : (v.down x t B.obj).prodMap (v.down x t D.obj) ∘ₒ
      ((v.red t).prodIso B.obj D.obj).hom =
    ((x.red t).prodIso B.obj D.obj).hom ∘ₒ v.down x t (B ×ᵦ D).obj :=
    Hom.ext fun z => Prod.ext
      (DFunLike.congr_fun (hx.down_natural t (B.obj.fst D.obj)) z)
      (DFunLike.congr_fun (hx.down_natural t (B.obj.snd D.obj)) z)
  ext z
  have hz := ((v.down x t B.obj).prodMap (v.down x t D.obj)).map_mem (g.graph_mem z)
  rw [← h.graph, ← Hom.comp_map, nat, Hom.comp_map, hd, k.graph] at hz
  exact (Hom.mem_graph.mp hz).symm

theorem Sync.sel_comp (h : v.Sync t B D f g) (k : x.Sync t B D f j)
    (hx : v.Branch x)
    (hd : ∀ (B : A.Bundle) U,
      (v.down x t B.obj).map (v.spec t B U) = x.spec t B U) :
    x.sel _ ∘ₒ g = v.into x t D.obj ∘ₒ j ∘ₒ v.down x t B.obj := by
  rw [← hx.into_down, Hom.assoc, h.down_comp k hx.each hd]

end OAI.NumberTheory.BSD.AC.Place

namespace OAI.NumberTheory.BSD.ArithSys
open ShaFiniteness Stage Obj AC Lit

variable (S : ArithSys)
variable {F : Amb} [NumberField F] {q : Option Nat.Primes} {t : ℝ}
  {B D : S.A.Bundle} {f : B.fiber ⟶ₒ D.fiber}

theorem spot_sel_point_rhom_zero [BarePlace.EvalGap] (w : Spot F q)
    (ht : 0 < t)
    (h : (S.rat q).Regular B D f)
    (k : (S.spot w).Sync t B D f 0) :
    (S.rat q).wrapRKHom t D D ((S.spot w).sel _) ∘ₒ
      ((S.rat q).point t ht).rhom B D f = 0 := by
  rw [Place.point_rhom, ← BarePlace.wrapRKHom_comp,
    (h.sync t).sel_comp k (S.branch w) (S.down_spec w t)]
  simp

end OAI.NumberTheory.BSD.ArithSys

namespace OAI.NumberTheory.BSD.C15.PK

open AC

/-- Points where q-integral maps specialize.
If q is `none`, we use the generic point; no condition locally.
-/
@[expose]
def PlaceOK (S : ArithSys) (P : S.A.Point) (q : Option Nat.Primes) : Prop :=
  P.Good (fun p : {p : Nat.Primes // q = some p} => S.place p.val)

theorem PlaceOK.good {S : ArithSys} {P : S.A.Point} {q}
    (h : PlaceOK S P q) :
    P.Good (fun p : {p : Nat.Primes // q = some p} => S.place p.val) := h

lemma placeOK_gen (S : ArithSys) : PlaceOK S S.A.genPoint none :=
  genPoint_good _ _

lemma placeOK_local [BarePlace.EvalGap]
    (S : ArithSys) (q : Nat.Primes) {t : ℝ} (ht : 0 < t) :
    PlaceOK S ((S.place q).point t ht) (some q) :=
  Place.point_good
    (fun p : {p : Nat.Primes // some q = some p} => S.place p.val) ⟨q, rfl⟩ t ht

end OAI.NumberTheory.BSD.C15.PK
