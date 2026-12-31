module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Carousel
import OAI.NumberTheory.Langlands.BlochKato.SW.Dial

/-!
# Channel polynomials

Build projection keys by adding/multiplying links. A link commutes on
the physical side with a designated operation (the rotor) and the
associated matrix action. We don't need any adjoint compatibility of
physical operations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} [NeZero n] {W : Wave B} {p : Nat.Primes} {w : W.Dot p}

lemma Channel.id (w : W.Dot p) (i : Bool) : Channel w i i 1 1 := by
  simpa only [Channel,Pi.one_apply,opPin_one] using! (W.circuit w).id (raw B i)

lemma Key.Wired.one (w : W.Dot p) (i) : Key.Wired 1 w i :=
  ⟨Channel.id w _,fun _ => .const 1⟩

structure Spoke (w : W.Dot p) (R : W.Op p) (F : Box n)
    (S : W.Op p) (X : Box n) : Prop where
  channel : Channel w false false S X
  crisp (i) : Crisp (Y:=Matrix (Fin n) (Fin n) (B.D.W (W.k i))) (fun z => S ⟨i,z⟩)
  commute : Commute R S
  commute' : Commute F X

namespace Spoke

variable {R S T : W.Op p} {F X Y : Box n}

lemma one : Spoke w R F 1 1 :=
  ⟨Channel.id w _,fun _ => .const 1,Commute.one_right _, Commute.one_right _⟩

lemma scalar (a : ℝ) :
    Spoke w R F (fun z => W.pick z.1 a • 1) (a • 1) where
  channel := by
    simpa only [Channel,opPin_smul,opPin_one] using Wave.round w false a
  crisp i := .const (W.pick i a • (1 : Matrix (Fin n) (Fin n) (B.D.W (W.k i))))
  commute := by unfold Commute SemiconjBy; funext; simp
  commute' := by simp [Commute,SemiconjBy]

lemma add (s : Spoke w R F S X) (t : Spoke w R F T Y) :
    Spoke w R F (S+T) (X+Y) where
  channel := by
    unfold Channel
    simp only [Pi.add_apply,pin_add]
    exact (W.circuit w).add s.channel t.channel
  crisp i := ((s.crisp i).pair (t.crisp i)).comp (fun z => z.1 + z.2)
  commute := s.commute.add_right t.commute
  commute' := s.commute'.add_right t.commute'

lemma sub (s : Spoke w R F S X) (t : Spoke w R F T Y) :
    Spoke w R F (S-T) (X-Y) where
  channel := by
    unfold Channel
    simp only [Pi.sub_apply,pin_sub]
    exact (W.circuit w).sub s.channel t.channel
  crisp i := ((s.crisp i).pair (t.crisp i)).comp (fun z => z.1 - z.2)
  commute := s.commute.sub_right t.commute
  commute' := s.commute'.sub_right t.commute'

lemma mul (s : Spoke w R F S X) (t : Spoke w R F T Y) :
    Spoke w R F (S*T) (X*Y) where
  channel := by
    unfold Channel
    simp only [Pi.mul_apply,opPin_mul]
    exact (W.circuit w).mul s.channel t.channel
  crisp i := ((s.crisp i).pair (t.crisp i)).comp (fun z => z.1 * z.2)
  commute := s.commute.mul_right t.commute
  commute' := s.commute'.mul_right t.commute'

lemma blend (h : Spoke w R F S X) (b : Blend X Y) :
    ∃ T, Spoke w R F T Y := by
  induction b with
  | self => exact ⟨_,h⟩
  | const => exact ⟨_,scalar _⟩
  | add _ _ c d => exact ⟨_, c.choose_spec.add d.choose_spec⟩
  | mul _ _ c d => exact ⟨_, c.choose_spec.mul d.choose_spec⟩

lemma key (h : Spoke w R F R F) (a : Spoke w R F S Fᴴ) (b : Blend (detune F) X) :
    ∃ k : Key W p, k.Wired w false ∧ k.proj = X ∧
      Commute R k.op ∧ Commute F X := by
  rw [detune,conjTranspose_sub,conjTranspose_one] at b
  obtain ⟨T,t⟩ := ((one.sub a).mul (one.sub h)).blend b
  exact ⟨⟨X,T⟩,⟨t.channel,t.crisp⟩,rfl,t.commute,t.commute'⟩

end Spoke

end OAI.NumberTheory.Langlands.BlochKato.SW
