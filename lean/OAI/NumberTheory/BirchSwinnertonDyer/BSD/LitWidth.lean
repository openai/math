module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-!
# Width of lit models

Slenderness and caliber in static depth realizations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Log
open scoped ENNReal

variable {I : Type} {v n : I → ℝ} {P : Probe} [P.Saturated]

namespace P4.OpenPort

lemma lit_rank (W : Lat P) (A : Raw W.A) :
    ((Ban.evalRaw W.actArchA).obj A).rank = objRank A := by
  rw [objRank,W.rk_A,W.evalA.map_id,Lat.rank_id]
  let X := W.evalA.obj A
  change X.arch.rank = ENNReal.ofReal X.arch.dim
  exact X.finite.ofReal_dim.symm

end P4.OpenPort

namespace Depth.Slender

open P4.OpenPort

variable {W : Lat P} {X : I → RCat W.tameA .L}
    {Y : I → PropCat (Ban ℝ P)}

lemma light (h : Slender objRank v n (fun i => (X i).seq)) :
    Slender Ban.rank v n (fun i => ((lit W).obj (X i)).seq) :=
  h.map (Ban.evalRaw W.actArchA).obj (fun _ _ => (lit_rank ..).le)

lemma lightCount (h : Slender (fun A => 1 + objRank A) v n (fun i => (X i).seq)) :
    Slender (fun A => 1 + A.rank) v n (fun i => ((lit W).obj (X i)).seq) :=
  h.map (Ban.evalRaw W.actArchA).obj (fun _ _ => add_le_add le_rfl (lit_rank ..).le)

lemma complexify (h : Slender Ban.rank v n (fun i => (Y i).seq)) :
    Slender Ban.rank v n (fun i => ((PropCat.complexify P).obj (Y i)).seq) :=
  h.map_double Ban.complex (fun _ _ => Ban.rank_complex.le)

lemma complexifyCount (h : Slender (fun A => 1 + A.rank) v n (fun i => (Y i).seq)) :
    Slender (fun A => 1 + A.rank) v n (fun i => ((PropCat.complexify P).obj (Y i)).seq) := by
  refine h.map_double Ban.complex (fun _ _ => ?_)
  rw [mul_add,mul_one,Ban.rank_complex]
  exact add_le_add (by norm_num) le_rfl

end Depth.Slender

namespace P4.Wide.Lithe

open OpenPort

local notation "Places" => Place ℚ
local notation "∞ₚ" => (Place.infinite () : Places)

variable {W : Lat P} {A : I → Ocean W} {s : I → Finset Places} {a : I → Pole Places}
    (h : Lithe v n (fun i => (A i).wide))

include h

lemma lightL (p : I → Places) :
    Slender Ban.rank v n (fun i => (litL (A i) (p i)).seq) :=
  Slender.light (h.localLA p)

lemma lightLCount (p : I → Places) :
    Slender (fun x => 1 + x.rank) v 0 (fun i => (litL (A i) (p i)).seq) :=
  Slender.lightCount ((Band.count ..).add (h.localLA p).no_decay)

lemma lightY (ms : ExpLin v (fun i => (s i).card)) (ma : PoleCtrl v a)
    (hs : ∀ i, ∞ₚ ∈ s i) :
    Slender Ban.rank v n (fun i => (litY (A i) (s i) (a i) (hs i)).seq) :=
  Slender.light (h.Y ms ma hs)

lemma lightYCount (ms : ExpLin v (fun i => (s i).card)) (ma : PoleCtrl v a)
    (hs : ∀ i, ∞ₚ ∈ s i) :
    Slender (fun x => 1 + x.rank) v 0 (fun i => (litY (A i) (s i) (a i) (hs i)).seq) :=
  Slender.lightCount ((Atlantic.countY ms ..).add (h.Y ms ma hs).no_decay)

end P4.Wide.Lithe
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
