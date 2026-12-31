module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score.ScoreVoice

/-!
# Echo in a family of voices

Dependent-family counterpart of `Angle` and `ScoreVoice`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  {G H : Stock K S} {t : Tie G H} {O : Orchestra σ G H} {s : Stage σ S}
variable [Serre.Available.{0}] [Brew]
variable (p : s.Score O.motif)
variable {B : s.I → Cloud} {F : ∀ i, TFun K (B i).N}
  (v : ∀ i, O.motif.Voice (B i) (F i))
open Stage.Score

local notation "U" => s.U
local notation "D" => s.D
local notation "C" => s.U.brew B
local notation "bF" => far v
local notation "line" => s.Line O.motif

def run (X Y : s.D.N) (f : line X Y) : (C).W.Mat (bF X) (bF Y) :=
  s.U.bmat B _ _ fun i => (v i).play (f i)

theorem tendsto_run (X Y : s.D.N) (f : line X Y) (d : ℝ) :
    Tendsto (fun i => O.motif.cost (f i) d) s.U.f (𝓝 ((C).W.crk d (run v X Y f))) :=
  (s.U.tendsto_crk_bmat B (bF X) (bF Y) (fun i => (v i).play (f i)) d).congr fun i =>
    (v i).cost ..

def choir : (O.motif.angle U).Voice C bF where
  play := run v _ _
  mass X := tendsto_nhds_unique (s.U.tendsto_brew_rank B _)
    ((s.U.tendsto_spoolMass _ X).congr fun i => ((v i).mass (s.atAngle i X)).symm)
  cost f d := (tendsto_run v _ _ f d).limUnder_eq.symm
  map f := by
    rw [run, ← s.U.bmat_wire]
    exact s.U.bmat_congr B _ _ _ _ (fun i => (v i).map ((s.atAngle i).map f))
  seq f g := by
    rw [run, run, run, ← s.U.bmat_seq]
    exact s.U.bmat_congr B _ _ _ _ (fun i => (v i).seq (f i) (g i))
  add f g := by
    rw [run, run, run, ← s.U.bmat_add]
    exact s.U.bmat_congr B _ _ _ _ (fun i => (v i).add (f i) (g i))
  wr f Z := by
    rw [run, run, ← s.U.bmat_wr, ← s.U.bmat_wire, ← s.U.bmat_wire,
      ← s.U.bmat_seq, ← s.U.bmat_seq]
    exact s.U.bmat_congr B _ _ _ _ (fun i => (v i).wr (f i) (s.atAngle i Z))

theorem choir_move (m : s.I → S.Move) (n : ∀ i, (B i).S.Move)
    (h : ∀ i, (v i).Move (m i) (n i)) :
    (choir v).Move (s.U.cls m) (s.U.cls n) := by
  intro X Y f
  have e := s.U.cls_eq.mp (s.U.cls_surjective (s.U.cls m)).choose_spec
  let m' := (s.U.cls_surjective (s.U.cls m)).choose
  change run v X Y (fun i => O.motif.move (m' i) (f i)) = (C).R.stored.move _ (run v X Y f)
  rw [run, run, ← s.U.bmat_move]
  apply s.U.bmat_congr_ae
  filter_upwards [e] with i hi
  change m' i = m i at hi
  rw [hi]
  exact h i (f i)

def echo : s.D.EmbOver C bF := (p.complete.toEmb (choir v)).over

theorem echo_mat (X Y : s.D.N) (f : line X Y) :
    (echo p v).emb.mat (p.play X Y f) =
      s.U.bmat B (bF X) (bF Y) fun i => (v i).play (f i) :=
  p.complete.mat (choir v) (X := X) (Y := Y) f

theorem echo_move (m : s.I → S.Move) (n : ∀ i, (B i).S.Move)
    (h : ∀ i, (v i).Move (m i) (n i)) :
    (echo p v).emb.Move (s.U.cls m) (s.U.cls n) :=
  p.complete.move (choir v) (p.voice_move _) (choir_move v m n h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
