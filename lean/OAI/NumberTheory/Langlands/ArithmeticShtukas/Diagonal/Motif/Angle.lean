module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif
public import OAI.NumberTheory.Langlands.UFrame.SpoolMap
public import OAI.NumberTheory.Langlands.Brew

/-!
# The spooled ("angle") motif
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {I : Type} (M : Motif σ S) (U : UFrame I)

local notation "K'" => U.spool (fun _ => σ)
local notation "cell" => U.spoolEval (fun _ => σ)

abbrev Line (X Y : K') :=
  ∀ i, M.Word (cell i X) (cell i Y)

@[instance_reducible]
def angle : Motif (U.spoolMass (fun _ => σ)) (U.store fun _ => S) where
  Word := M.Line U
  cost w d := limUnder U.f (fun i => M.cost (w i) d)
  map f i := M.map ((cell i).map f)
  seq w x i := M.seq (w i) (x i)
  add w x i := M.add (w i) (x i)
  wr w Z i := M.wr (w i) (cell i Z)
  move m w i := M.move ((U.cls_surjective m).choose i) (w i)

namespace Voice
variable {M} [Serre.Available.{0}] [Brew]
variable {B : Cloud} {F : TFun K B.N} (v : M.Voice B F)
local notation "P" => (fun _ : I => B)
local notation "B'" => U.brew P

@[instance_reducible]
def angleWire : TFun K' (B').N :=
  U.spoolMap _ (fun _ => B.wireMass) (fun _ => F) (fun _ => v.mass)

def run (X Y : K') (f : M.Line U X Y) :
    (B').W.Mat (v.angleWire U X) (v.angleWire U Y) :=
  U.bmat P _ _ fun i => v.play (f i)

theorem tendsto_run (X Y : K') (f : M.Line U X Y) (d : ℝ) :
    Tendsto (fun i => M.cost (f i) d) U.f (𝓝 ((B').W.crk d (v.run U X Y f))) :=
  (U.tendsto_crk_bmat P (v.angleWire U X) (v.angleWire U Y)
    (fun i => v.play (f i)) d).congr fun _ => v.cost ..

def angle : (M.angle U).Voice (B') (v.angleWire U) where
  play := v.run U _ _
  mass X := tendsto_nhds_unique (U.tendsto_brew_rank P _)
    ((U.tendsto_spoolMass _ X).congr fun i => (v.mass (cell i X)).symm)
  cost f d := (v.tendsto_run U _ _ f d).limUnder_eq.symm
  map f := by
    rw [run, ← U.bmat_wire]
    exact U.bmat_congr P _ _ _ _ (fun i => v.map ((cell i).map f))
  seq f g := by
    rw [run, run, run, ← U.bmat_seq]
    exact U.bmat_congr P _ _ _ _ (fun i => v.seq (f i) (g i))
  add f g := by
    rw [run, run, run, ← U.bmat_add]
    exact U.bmat_congr P _ _ _ _ (fun i => v.add (f i) (g i))
  wr f Z := by
    rw [run, run, ← U.bmat_wr, ← U.bmat_wire, ← U.bmat_wire,
        ← U.bmat_seq, ← U.bmat_seq]
    exact U.bmat_congr P _ _ _ _ (fun i => v.wr (f i) (cell i Z))

theorem run_move (X Y : K') (f : M.Line U X Y)
    (m : I → S.Move) (n : I → B.S.Move)
    (h : ∀ᶠ i in U.f, v.Move (m i) (n i)) :
    v.run U X Y (fun i => M.move (m i) (f i)) =
      (B').R.stored.move (U.bmove P n) (v.run U X Y f) := by
  rw [run, run, UFrame.bmove, ← U.bmat_move]
  exact U.bmat_congr_ae P _ _ _ _ (h.mono fun i hi => hi (f i))

theorem angle_move (m : I → S.Move) (n : I → B.S.Move)
    (h : ∀ᶠ i in U.f, v.Move (m i) (n i)) :
    (v.angle U).Move (U.cls m) (U.bmove P n) := by
  have e := U.cls_eq.mp (U.cls_surjective (U.cls m)).choose_spec
  exact fun X Y f => v.run_move U X Y f _ n
    ((e.and h).mono fun i hi => hi.1.symm ▸ hi.2)

end Voice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif
