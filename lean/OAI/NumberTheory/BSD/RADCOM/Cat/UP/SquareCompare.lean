module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SquareModel
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Natural

/-!
# Comparison transformation for a square

Converse to `Square.viaModel`, when all functors are total and the
source family is regular.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
open Filter Arr

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}



variable (q : Square φ F G S T)
variable [F.Total]

def cmpArr (x : (UP U C).Ob) := (q.send (F.upLink (fits_rep x))).iso

lemma iso_cmpArr (x) : (q.cmpArr x).Iso :=
  (q.send _).isIso

variable {R : (UP U C).Map (UP V C')}
variable (M : Model φ S R)
include M

lemma on_cmpArr (x) : q.cmpArr x :ₒ (G.comp R).ob x ⟶ (T.comp F).ob x := by
  have a := (q.send (F.upLink (fits_rep x))).iso_on
  simp only [src_send, tgt_send, Map.UPLink.src_upLink, Map.UPLink.tgt_upLink,
    ← M.ob (fits_rep x), ob_rep] at a
  exact a

variable [G.Total] [R.Total]

lemma iso_send (l : F.UPLink) :
    (q.send l).iso = T.arr l.iso ⊚ q.cmpArr (ob U l.src) := by
  have t := l.iso_on
  have a : (F.upLink (fits_rep (ob U l.src))).Arr l
      (fun i => (l.src i).id) l.iso := by
    apply Map.UPLink.arr_of_square
    · simp only [Map.UPLink.src_upLink]
      exact (rep_ob l.fits).mono fun _ e => ⟨e.symm, rfl⟩
    · rw [Map.UPLink.tgt_upLink, ob_rep]
      exact t.src
    · rw [Map.UPLink.iso_upLink, ob_rep, arr_id l.fits, F.arr_idT]
  unfold cmpArr
  rw [(q.arr a).square, ← M.arr l.fits.id, arr_id l.fits, R.arr_idT, G.arr_idT,
    comp_id]
  rw [M.ob l.fits, ← q.src_send]
  exact (q.send l).iso_on.src

variable [T.Total]

lemma cmpArr_ob {X} (h : Fits U X) :
    q.cmpArr (ob U X) = (q.send (F.upLink h)).iso := by
  rw [q.iso_send M, Map.UPLink.iso_upLink, T.arr_idT, Map.UPLink.src_upLink,
    id_comp]
  exact (q.on_cmpArr M (ob U X)).tgt

variable [∀ i, (C i).Reg]

def compare : (G.comp R).Trans (T.comp F) where
  dom _ := Map.Total.all _
  app := q.cmpArr
  on := q.on_cmpArr M
  natural' a _ _ := by
    refine natural_extend _ _ _ (q.on_cmpArr M) ?_ a
    intro f hf
    have b : (F.upLink hf.src).Arr (F.upLink hf.tgt) f (F.arr (UP.arr U f)) := by
      refine Map.UPLink.arr_of_square (Eventually.of_forall fun _ => ⟨rfl,rfl⟩) ?_ ?_
      · rw [Map.UPLink.tgt_upLink, F.src_arr, src_arr]
      · rw [Map.UPLink.iso_upLink, Map.UPLink.iso_upLink, id_comp, comp_id]
        · rw [F.src_arr, src_arr]
        · rw [F.tgt_arr, tgt_arr]
    rw [src_arr, tgt_arr, q.cmpArr_ob M hf.src, q.cmpArr_ob M hf.tgt,
      Map.comp_arr, (q.arr b).square, ← M.arr hf, Map.comp_arr]

lemma iso_compare : (q.compare M).IsIso :=
  fun x _ => q.iso_cmpArr x

lemma compare_app_ob {X} (h : Fits U X) :
    (q.compare M).app (ob U X) = (q.send (F.upLink h)).iso :=
  q.cmpArr_ob M h

lemma natural_canonical {X Y} (hx : Fits U X) (hy : Fits U Y)
    {a} (t : a :ₒ ob U X ⟶ ob U Y) :
    T.arr (F.arr a) ⊚ (q.send (F.upLink hx)).iso =
      (q.send (F.upLink hy)).iso ⊚ G.arr (R.arr a) := by
  rw [← q.compare_app_ob M hx, ← q.compare_app_ob M hy]
  exact (q.compare M).natural_on t (Map.Total.all _) (Map.Total.all _)

lemma viaModel_compare : viaModel M (q.compare M) (q.iso_compare M) = q :=
  ext fun l => Map.UPLink.ext rfl (q.iso_send M l).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
