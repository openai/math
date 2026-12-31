module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Audition
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
import OAI.NumberTheory.Langlands.BlochKato.SR.Render.Vacant
import OAI.NumberTheory.Langlands.BlochKato.SR.DuetTorch.DualMic
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.NumberTheory.Langlands.BlochKato.SR.Fasten

/-!
# Single-note audition via dark cancellation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Venue.Good
private lemma seating (A : Venue T) (o : Bool) (i) (u x f y k) :
    (A.render o (.single u x f y : Edit T a) k).engage i =
      (A.render o (0 : Edit T a) k).engage i := by
  let s := A.render o (0 : Edit T a) k
  let t := A.render o (.single u x f y : Edit T a) k
  have m : t.meter = s.meter := by
    funext d; rcases d with ⟨_,_⟩|_|_ <;> rfl
  funext z
  exact (t.ins_batch i z).trans ((congrArg (fun q : s.Tag → Meter T.top =>
    z ⊗ₑ (T.batch i).list q) m).trans (s.ins_batch i z).symm)
variable {A : Venue T} (h : A.Good) (o : Bool)
  {W : Window A} (v : W.Valid) {r : ℝ} (hr : 0 < r)

@[instance_reducible] private def amp (h : A.Good) (v : W.Valid) (hr : 0 < r) (i) :
    DuetTorch (T.surface i) A.p where
  event := W.event i
  meas := v.event i
  pos := (v.mass i).symm ▸ v.pos
  r := r
  hr := hr
  good := h.good

variable {N : Note T a} {L} (g : N.Limited L) (u : W.Opens N)
include g u

private lemma on (i k) :
    let s := A.render o N.edit k
    (amp h v hr i).Lights (s.plan i) (s.engage i) (W.obs o r N i) L := by
  have q := g.valid
  cases N with
  | axis t =>
    let s := A.render o (Note.axis t).edit k
    exact Render.lights_axis (r := s) i h q (inferInstanceAs (IsEmpty Empty)) _ rfl rfl g
  | rel f t =>
    let s := A.render o (Note.rel f t).edit k
    obtain ⟨-,-,σ,b,w⟩ := g
    exact Render.lights_rel (r := s) i h q (inferInstanceAs (IsEmpty Empty)) _
      b rfl w (W.idx i) (v.idx i) (u i)

omit g u

private lemma off (a : T.R) (i k) :
    let s := A.render o (0 : Edit T a) k
    (amp h v hr i).Hears (s.plan i) (s.engage i) (fun _ _ => 0) := by
  let N : Note T a := .rel 0 0
  have g : N.Limited 0 :=
    ⟨le_rfl,zero_short,0,Brush.limited_zero, fun _ => (mul_zero _).le⟩
  have u : W.Opens N := fun _ _ _ _ _ => rfl
  have e := (on h o v hr g u i k).toHears
  have hz : W.obs o r N i = fun _ _ => 0 := by
    funext y z
    dsimp only [N,Window.obs]
    rw [show (0 : Brush T _ ) i = 0 from rfl,Pi.zero_apply,smul_zero,smul_zero,
      ((h.sound o i).toCoreLaw.ray h.good hr).zero_right,
      (h.sound o i).toCoreLaw.rel.zero_right,mul_zero,sub_zero]
  rw [hz] at e
  exact e

include h v hr g u


omit g u in
private lemma range (N : Note T a) (i) :
    W.echo o r N i = (amp h v hr i).range (W.obs o r N i) := by
  funext y z
  rw [Window.echo,DuetTorch.range,show (amp h v hr i).mass = W.mass from v.mass i]
  rfl

theorem audible : Audition o r W N L where
  int i y z := by
    have z₁ := on h o v hr g u i 1
    exact ((z₁.int y).sub (z₁.int z)).restrict
  whispers i := by
    rw [range h _ v hr]
    exact (on h o v hr g u i 1).whispers
  paid i k := by
    have hi := on h o v hr g u i k
    have lo := off h o v hr a i k
    intro α β χ
    dsimp only
    rw [range h _ v hr,← show (amp h v hr i).mass = W.mass from v.mass i]
    cases N <;> intro ha hb q p y z hy hz x x' <;>
      exact hi.compare lo (h.sound _ _).energy q p ha hb hy hz
        (seating A o i _ _ _ _ k) x x'

end Venue.Good
end OAI.NumberTheory.Langlands.BlochKato.SR
