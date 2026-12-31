module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif.Angle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif.Voice.MotifMap

/-!
# Echoing the score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score

open scoped Ac
open Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
variable {s : Stage σ S} {M : Motif σ S} (p : s.Score M)

def voice : (M.angle s.U).Voice s.D (TFun.id s.D.N) where
  play := p.play _ _
  mass := s.weight
  cost {X Y} f d := (p.crk X Y f d).limUnder_eq.symm
  map := p.map
  seq := p.seq _ _ _
  add := p.add _ _
  wr {X Y} f Z := by
    change _ = s.D.W.wire.map (aid _) ≫ₐ _ ≫ₐ s.D.W.wire.map (aid _)
    rw [AF.map_aid,AF.map_aid,Mor.aid_seq,Mor.seq_aid]
    exact p.wr X Y f Z

theorem voice_move (m : s.D.S.Move) : p.voice.Move m m := by
  intro X Y f
  exact (p.move X Y f (s.U.cls_surjective m).choose).trans (by
    rw [(s.U.cls_surjective m).choose_spec]
    rfl)

theorem complete : Motif.Voice.Complete (D := s.D) p.voice := by
  intro X Y f
  obtain ⟨a,b,e,k⟩ := p.fraction X Y f
  exact ⟨_,e,⟨a,rfl⟩,b,k.symm⟩

variable [Serre.Available.{0}] [Brew]

section
variable {B : Cloud} {F : TFun K B.N} (v : M.Voice B F)

/-- Echo the score in a voice. -/
@[instance_reducible]
def echo : s.D.Emb (s.U.brew fun _ => B) :=
  p.complete.toEmb (v.angle s.U)

theorem echo_mat (X Y : s.D.N) (f : s.Line M X Y) :
    (p.echo v).mat (p.play X Y f) =
      s.U.bmat (fun _ => B) ((p.echo v).F X) ((p.echo v).F Y) fun i => v.play (f i) :=
  p.complete.mat (v.angle s.U) (X := X) (Y := Y) f

theorem echo_move (m : s.I → S.Move) (n : s.I → B.S.Move)
    (h : ∀ᶠ i in s.U.f, v.Move (m i) (n i)) :
    (p.echo v).Move (s.U.cls m) (s.U.bmove (fun _ => B) n) :=
  p.complete.move (v.angle s.U) (p.voice_move _) (v.angle_move s.U m n h)

end

/-- Repeat the stage in itself. -/
def replay : s.Repeat where
  over := Cloud.Over.ofEmb (p.echo p.base)
  move m := p.echo_move p.base m _ (.of_forall fun i => p.base_move (m i))

theorem replay_mat (X Y : s.D.N) (f : s.Line M X Y) :
    p.replay.ex.mat (p.play X Y f) =
      s.U.bmat (fun _ => s.D) (s.spread X) (s.spread Y) fun i => p.fixed (f i) :=
  p.echo_mat p.base X Y f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score
