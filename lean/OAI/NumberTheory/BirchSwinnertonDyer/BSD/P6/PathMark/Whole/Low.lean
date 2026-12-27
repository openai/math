module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathAlgebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Handle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Weight bounds on the two ends
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

namespace Whole

open Function Cord
open Module (finrank finrank_fintype_fun_eq_card)

variable {X Y U : Cord meshQ}

variable (E : EC ℚ) (m : ℕ)

local notation "H" => E.qp.cordOne.twist m

theorem unit_W (w) :
    (unit meshQ).hodge.W w = if 0 ≤ w then ⊤ else ⊥ := by
  rw [(mh_unit placeQ ()).eq]
  simp only [Hodge.tate,Hodge.spot,neg_zero,add_zero]

theorem one_dual_honest (C : QP ℚ) : C.cordOne.dual.Honest :=
  (C.cordNQ_honest 1).dual

theorem one_dual_W (C : QP ℚ) :
    C.cordOne.dual.hodge.W (-1) = ⊤ := by
  rw [((C.cordNQ_honest 1).mh.dual).eq]
  dsimp only [Hodge.comap,Hodge.dual]
  rw [(Dia.of C).cordNQ_hodge, C.realizeN_w_eq_bot _ (by decide)]
  simp

theorem one_dual_F (C : QP ℚ) :
    C.cordOne.dual.hodge.F (-1) = ⊤ := by
  rw [((C.cordNQ_honest 1).mh.dual).eq]
  dsimp only [Hodge.comap,Hodge.dual]
  rw [(Dia.of C).cordNQ_hodge, show (((Dia.of C).realizeN (placeQ ()) 1).H.F (1 - -1)) = ⊥
    from C.realizeN_f_eq_bot _ (by decide)]
  simp

theorem honest : (H).Honest := (E.qp.cordNQ_honest 1).twist _

theorem dim : finrank ℚ (H).space = 2 := by
  have t : (H).space ≃ₗ[ℚ] (E.cofShape → ℚ) :=
    E.fetchEquiv (arch (placeQ ())) ℚ
  rw [t.finrank_eq, finrank_fintype_fun_eq_card]
  exact E.card_cof

theorem pureH : (H).hodge.IsPure (1-2*m) := by
  rw [((E.qp.cordNQ_honest 1).mh.twist m).eq]
  intro w
  dsimp only [Hodge.twist]
  rw [(Dia.of E.qp).cordNQ_hodge, E.qp.realizeN_isPure _ 1 E.qp_proj]
  split_ifs <;> first | omega | rfl

theorem simple : Simple (H) := by
  apply simple_of_two (honest ..) (dim ..) (1-m)
  · rw [pureH,_root_.ite_eq_left (by omega)]
  · rw [pureH,_root_.ite_eq_right (by omega)]

/-- Target weight lower bound. -/
theorem ticket_W {i p} (hm : 2 ≤ m)
    (seq : (H).SeqQ U (unit meshQ) i p) (hu : U.Honest) :
    U.hodge.W (-((2*m-1:ℕ) + 1:ℕ)) = ⊥ := by
  apply seq_weight (honest ..) honest_unit hu seq
  · rw [pureH,_root_.ite_eq_right (by omega)]
  · rw [unit_W,_root_.ite_eq_right (by omega)]

/-- Cut to the prescribed depth by weight. -/
theorem resized {p} {d : ℕ} (hu : U.Honest)
    (T : Ticket U p d) (onto : Surjective T.t)
    (n : ℕ) (bound : U.hodge.W (-(n+1:ℕ)) = ⊥)
    (wt : (TruncPath.length (n+1)).baseChange ℂ ≤ (T.X.pathQ d T.x T.y).hodge.W (-(n+1:ℕ))) :
    ∃ S : Ticket U p n, Surjective S.t := by
  rcases le_total d n with h|h
  · refine ⟨⟨T.X,T.x,T.y,T.apart,T.t ∘ₗ trunc h,
      T.hom.comp (T.X.path_trunc placeQ n T.x T.y h),?_⟩,
      onto.comp (trunc_surjective h)⟩
    intro z
    rw [LinearMap.comp_apply,T.lift,aug_trunc]
  · have small := killed (T.X.pathQ_honest ..) hu wt bound T.hom
    obtain ⟨t,ht,e⟩ := descend
      (X:=T.X.pathQ d T.x T.y) (Y:=T.X.pathQ n T.x T.y)
      (T.X.path_trunc placeQ d T.x T.y h) (trunc_surjective h) T.hom
      (fun x hx => small ((mem_length_succ h _).mpr hx))
    refine ⟨⟨T.X,T.x,T.y,T.apart,t,ht,?_⟩,show Surjective t from ?_⟩
    · intro z
      obtain ⟨a,rfl⟩ := trunc_surjective h z
      rw [e,T.lift,aug_trunc]
    · intro u
      obtain ⟨a,rfl⟩ := onto u
      exact ⟨_,e a⟩


section
open Sing

variable (C : QP ℚ) [C.AffCurve] (d : ℕ) (x y : C.Seat)

private theorem base : Floats (X:=C.pathQ d x y) length 0 := by
  refine floats_via (f := aug) (C.pathQ_honest d x y) honest_unit _ _
    (C.path_length placeQ d x y _) (C.path_aug placeQ d x y) ?_ ?_ ?_
  · rw [unit_W, _root_.ite_eq_left (by decide)]
  · rw [(mh_unit placeQ ()).eq]; rfl
  · intro z _ h
    rw [length_one]; exact h

private theorem one : Floats (X:=C.pathQ d x x) length 1 := by
  by_cases hd : 1 ≤ d
  · refine floats_via (f := head (x.tip (arch (placeQ ()))) hd)
      (C.pathQ_honest d x x) (one_dual_honest C) _ _
      (C.path_length placeQ d x x _) ((C.path_head placeQ x hd).curry) (one_dual_W C)
      (one_dual_F C) ?_
    intro z hz h
    rw [length_one] at hz
    exact ((C.exact_head _ _ hd).2 z hz).mp h
  rw [Floats,length_of_gt (by omega : d < 1),Submodule.baseChange_bot]
  exact bot_le

private theorem path_weightAux (n : ℕ) :
    (length n).baseChange ℂ ≤
      (C.pathQ d x y).hodge.W (-n) ⊓ (C.pathQ d x y).hodge.F (-d) := by
  have pair : (C.pathQ d x x).PairQ (C.pathQ d x y) (C.pathQ d x y) comp := by
    exact C.path_comp placeQ d x x y
  refine weight_of_floats (C.pathQ_honest d x y) length
    d (fun _ h => length_of_gt h) ?_ n
  refine float (C.pathQ_honest d x x) (C.pathQ_honest d x y)
    length_anti pair ?_ ?_ (base C d x y) (one C d x)
  · exact fun _ _ _ hx _ hy => comp_length hx hy
  · exact fun _ B => (length_succ_le_iff' B).mpr

theorem path_weight (n : ℕ) :
    (length n).baseChange ℂ ≤ (C.pathQ d x y).hodge.W (-n) :=
  (path_weightAux C d x y n).trans inf_le_left

theorem path_lower (i : ℤ) (hi : i < -2 * d) :
    (C.pathQ d x y).hodge.W i = ⊥ := by
  have := (path_weightAux C d x y 0).trans inf_le_right
  rw [length_zero, Submodule.baseChange_top] at this
  exact lower (C.pathQ_honest d x y) _ (top_unique this) _ (by omega)

end

theorem tighten {i p} (hm : 2 ≤ m)
    (seq : (H).SeqQ U (unit meshQ) i p) (hu : U.Honest)
    {d} (T : Ticket U p d) (hb : Sings (H) m True) :
    ∃ S : Ticket U p (2*m-1), Surjective S.t := by
  obtain ⟨e,S,onto⟩ := raise (simple E m) seq T hb
  exact resized hu S onto _ (ticket_W E m hm seq hu)
    (path_weight S.X e S.x S.y _)

theorem shortest {i p}
    (seq : (H).SeqQ U (unit meshQ) i p) (hu : U.Honest)
    {d} (T : Ticket U p d) (onto : Surjective T.t) : m ≤ d := by
  by_contra! short
  have pos : Nontrivial (H).space :=
    (Module.finrank_pos_iff (R:=ℚ)).mp (by rw [dim]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : (H).space)
  obtain ⟨y,hy⟩ := onto (i x)
  have hs := T.X.pathQ_honest d T.x T.y
  let a : ℤ := 1-2*m
  have low : T.t.baseChange ℂ (ExtQ.emb ℂ y) ∈ U.hodge.W a := by
    rw [ExtQ.baseChange_emb,hy,← ExtQ.baseChange_emb]
    exact (seq.left.filteredQ (honest ..) hu).w _ (by rw [pureH,_root_.ite_eq_left le_rfl]; trivial)
  obtain ⟨z,hz,e⟩ := ((T.hom.filteredQ hs hu).strict hs.good hu.good).lifts_w _ _ low
  rw [path_lower _ _ _ _ _ (by dsimp [a]; omega),Submodule.mem_bot] at hz
  rw [hz,map_zero,ExtQ.baseChange_emb,hy] at e
  exact hx (seq.inj () (ExtQ.emb_injective ℂ (by rw [map_zero,map_zero,e])))

end Whole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
