module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sailor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Frozen.Frost

/-! # Cost of the twining correction -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4
open SharedCat SplitCube Rec _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore Rope Rect
variable {ι : Type} {u : ι → ℝ}
namespace Rec.Prism

variable {C : Type*} [Category C] [Preadditive C]
    {L B : Face ⥤ C} {J} (P : Prism L J)

def string (w : FaceMap L B) (K : Face) (j : K) : L.obj K ⟶ B.obj K :=
  let a := Adds.of_mem j.prop
  P.join.app _ ≫ P.cut.zip j K ≫ P.cut.rm a ≫ P.drop _ ≫ w _ ≫ B.map a.hom

lemma roll (w : FaceMap L B) (K : Face) :
    P.twine w K = ∑ j : K, P.string w K j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  erw [coeff,cube_inc (Adds.of_mem j.prop),SplitCube.coeff]
  simp only [zsmul_comp,comp_zsmul,smul_smul,sign_self,one_smul,string,assoc]

end Rec.Prism


namespace Rec.Prism
variable {C : Type*} [Category C] [Preadditive C]
    {L B : Face ⥤ C} {J} (P : Prism L J)

def link (K : Face) (i : ℕ) : P.aug.obj K ⟶ P.aug.obj K :=
  if i = 0 then 𝟙 _ else P.cut.button (i-1) K

lemma chain_link (K : Face) (j : ℕ) :
    chain (X := fun _ => P.aug.obj K) (fun i : Fin (j+1) => P.link K i) =
      P.cut.zip j K := by
  induction j with
  | zero =>
    rw [chain_snoc,chain_nil,P.cut.zip_zero,P.unit,id_comp]
    exact ite_eq_left rfl
  | succ j ih =>
    erw [chain_snoc,ih,P.cut.zip_succ]
    congr 1

end Rec.Prism

namespace Rec
abbrev ThinCard (u : ι → ℝ) (K : ι → Face) :=
  Poly u (fun i => ((K i).card : ℝ))

lemma thin_card {n : ι → ℤ} (h : Poly u (intParam ∘ n)) :
    ThinCard u (fun i => front (n i)) := by
  refine h.abs.of_le' fun i => ?_
  simp [front,intParam]
  exact_mod_cast show ((n i).toNat : ℤ) ≤ |n i| by have := abs_nonneg (n i); have := le_abs_self (n i); omega


lemma ThinCard.mono {K L : ι → Face} (h : ThinCard u K) (l : ∀ i, L i ⊆ K i) :
    ThinCard u L :=
  h.of_le' fun i => by simpa using Finset.card_le_card (l i)

end Rec
namespace Basin

variable (B : Basin) (Y : Primary) {K M : ι → Face} {I : Slab}

lemma sail_frozen (h : ThinCard u K) (I) :
    Plate.Frozen B.toContext u (fun i => B.sail I (K i)) where
  here i := (B.anchor_park _).trans B.park_axes
  card := by
    refine (h.add (Poly.const u 1)).of_le' fun i => ?_
    simp only [sail,anchor, Nat.abs_cast]
    split <;> simp
  range := by
    refine ⟨{I,⟨100*T₀,100*T₀⟩}, Set.toFinite _, ?_⟩
    intro i j _
    simp only [sail,liftSlab]
    split <;> simp

lemma bench_frozen (h : ThinCard u K) (I) :
    Seat.Frozen B.toContext u (fun i => B.bench I (K i)) := by
  refine ((B.sail_frozen h I).seat).sub (fun i => (B.bench_sail I _).1) (fun i j hj => ?_)
  unfold bench at *
  split at hj
  · rename_i x
    rw [ite_eq_left x]
  exact False.elim (Finset.notMem_empty _ hj)

local notation "P" => (B.prism Y lake_iris)
local notation "H" => (hard B.toContext)

lemma kite_cost (h : ThinCard u K) (I) :
    (H).GoodObj u (fun i => (B.kite Y I).obj (K i)) :=
  (Backdrop.Frozen.nominal u _).cell Y (B.sail_frozen h I)

lemma kite_map_cost (h : ThinCard u M) (I) (f : ∀ i, K i ⟶ M i) :
    (H).GoodMap u (fun i => (B.kite Y I).map (f i)) := by
  refine .glue (fun i => (K i).Nonempty) ?_ ?_
  · let s := {i // (K i).Nonempty}
    let p : s → ι := Subtype.val
    refine ((Backdrop.Frozen.nominal (u ∘ p) _).act Y
      (B.sail_frozen ((h.mono fun i => (f i).le).comp p) I)
      (B.sail_frozen (h.comp p) I) (fun i => B.sail_grow I i.2 (f i).le)).congr
      (fun i => (B.kite_map Y I i.2 (f i)).symm)
  · exact (TameSys.GoodMap.zero).congr fun i => by symm; exact dite_eq_right i.2

lemma tuck_cost (h : ThinCard u K) {J} (l : I ≤ J) :
    (H).GoodMap u (fun i => B.tuck Y l (K i)) :=
  (Backdrop.Frozen.nominal u _).inset Y
    (B.sail_frozen h I) (B.sail_frozen h J) _ _

lemma drop_cost (h : ThinCard u K) :
    (H).GoodMap u (fun i => (P).drop (K i)) :=
  (B.bench_frozen h lakeBed).up (B.sail_frozen h lakeBed).seat _ _ _
    (fun _ => (B.sail_berthed lakeBed _).aloft)

lemma join_cost (h : ThinCard u K) (n : ∀ i, (K i).Nonempty) :
    (H).GoodMap u (fun i => (P).join.app (K i)) :=
  ((B.sail_frozen h lakeBed).seat.up (B.bench_frozen h lakeBed) B.pool Y
    (fun i => (B.bench_eq lakeBed (n i)).ge) (fun _ => (B.bench_berthed ..).aloft)).congr
      (fun i => (B.walk_eq Y lakeBed (n i)).symm)

lemma aug_cost (h : ThinCard u K) :
    (H).GoodObj u (fun i => (P).aug.obj (K i)) :=
  (B.bench_frozen h lakeBed).seat _ _

variable {j : ι → ℕ}

lemma rm_cost (h : ThinCard u M) (a : ∀ i, Adds (j i) (K i) (M i)) :
    (H).GoodMap u (fun i => (P).cut.rm (a i)) :=
  (B.bench_frozen h lakeBed).undo _ _ _ Set.finite_range_const
    (fun i => B.bench_drop lake_iris (a i)) (fun _ => (B.bench_berthed ..).span _)

lemma ins_cost (h : ThinCard u M) (a : ∀ i, Adds (j i) (K i) (M i)) :
    (H).GoodMap u (fun i => (P).cut.ins (a i)) :=
  (B.bench_frozen (h.mono fun i => (a i).subset) lakeBed).up (B.bench_frozen h lakeBed)
    _ _ _ (fun _ => (B.bench_berthed ..).aloft)

lemma button_cost (h : ThinCard u M) (hj : ∀ i, j i ∈ M i) :
    (H).GoodMap u (fun i => (P).cut.button (j i) (M i)) :=
  let a i := Adds.of_mem (hj i)
  ((B.aug_cost Y h).id.sub ((B.rm_cost Y h a).comp (B.ins_cost Y h a))).congr
    (fun i => ((P).cut.button_eq (a i)).symm)

lemma link_cost (h : ThinCard u M) (hj : ∀ i, j i - 1 ∈ M i) :
    (H).GoodMap u (fun i => (P).link (M i) (j i)) := by
  refine .glue (fun i => j i = 0) ?_ ?_
  · exact (B.aug_cost Y (h.comp Subtype.val)).id.congr (fun i => by symm; exact ite_eq_left i.2)
  · exact (B.button_cost Y (h.comp Subtype.val) (fun i => hj i)).congr
      (fun i => by symm; exact ite_eq_right i.2)

variable {n : ι → ℤ}

lemma zip_cost (h : ThinCard u (front ∘ n)) (hj : ∀ i, j i ∈ front (n i)) :
    (H).GoodMap u (fun i => (P).cut.zip (j i) (front (n i))) := by
  simp_rw [← (P).chain_link]
  have l i := Finset.mem_range.mp (hj i)
  refine .chain_pos (X:=fun i _ => (P).aug.obj (front (n i)))
    (f:=fun i (k : Fin (j i + 1)) => (P).link _ k.val) (h.of_le' (fun i => ?_)) (fun _ => Nat.zero_lt_succ _) ?_
  · simp only [Nat.abs_cast,Nat.cast_le,Function.comp,front,Finset.card_range]
    exact l i
  · exact B.link_cost Y (h.comp Sigma.fst)
      (fun p => Finset.mem_range.mpr
        (lt_of_le_of_lt ((Nat.sub_le ..).trans (Nat.le_of_lt_succ p.2.isLt)) (l p.1)))

lemma string_cost (h : ThinCard u (front ∘ n)) (j : ∀ i, Center (n i)) :
    (H).GoodMap u (fun i => (P).string (B.tuck Y sounder_lake) (front (n i)) (j i)) :=
  let a i := Adds.of_mem (j i).prop
  let m := h.mono (fun i => (a i).subset)
  (B.join_cost Y h (fun i => ⟨_,(j i).prop⟩)).comp
    ((B.zip_cost Y h (fun i => (j i).prop)).comp
      ((B.rm_cost Y h a).comp ((B.drop_cost Y m).comp
        ((B.tuck_cost Y m _).comp (B.kite_map_cost Y h _ (fun i => (a i).hom))))))

lemma eddy_cost :
    (H).GoodMap intParam (B.eddy Y) := by
  unfold eddy
  simp_rw [Prism.roll]
  have h : ThinCard intParam front := thin_card (n:=id) (.refl _)
  refine .sum ?_ (B.string_cost Y (h.comp Sigma.fst) Sigma.snd)
  simpa using h.moderate

end Basin
end BSD.P4

namespace BSD.P4.Basin
open SharedCat SplitCube Rec _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore Rope Rect
variable (B : Basin) (Y : Primary)
       {ι : Type} {u : ι → ℝ}

lemma eye_cost (u : ι → ℝ) :
    (hard B.toContext).GoodMap u (fun _ => (B.prism Y lake_iris).eye) := by
  let p := B.prism Y lake_iris
  let a : Adds 0 ∅ {0} := Adds.of_notMem (by simp)
  have h : ThinCard u (fun _ => {0}) := Poly.const ..
  have n (_ : ι) := Finset.singleton_nonempty (0:ℕ)
  have e : p.eye = p.join.app _ ≫ p.cut.rm a :=
    congrArg (_ ≫ ·) (comp_id (p.cut.rm a))
  exact ((B.join_cost Y h n).comp (B.rm_cost Y h (fun _ => a))).congr (fun _ => e.symm)

lemma flag_frozen {n} (h : ThinCard u (front ∘ n)) (j : ∀ i, Center (n i)) (I J) :
    Plate.Frozen B.toContext u (fun i => B.flagPlate (n i) (j i) I J) where
  here := (B.sail_frozen h J).here
  card := (B.sail_frozen h J).card
  range := by
    refine ⟨{I,J}, Set.toFinite _, fun i k _ => ?_⟩
    by_cases e : k = (B.tent _ (j i)).root
    · rw [e,flagPlate_root]; simp
    rw [flagPlate_leaf _ _ _ _ _ e];simp

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
