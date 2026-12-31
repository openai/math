module

public import OAI.ArithmeticGeometry.Langlands.Quot
public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
public import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Completion after revaluation
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

instance {X : Type*} [Lattice X] (P : PreBT X) : MetricSpace P.Q := BT.metricSpace P.Q

namespace PreLMS

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] (S : PreLMS C)

def q {A} (x : S.Pt A) : S.quot A := (S.val A).q x

structure Completion where
  space : LMS C
  send {A} : S.Pt A → space A
  send_zero (A) : send (0 : S.Pt A) = 0
  send_sup {A} (x y : S.Pt A) : send (x ⊔ y) = send x ⊔ send y
  send_inf {A} (x y : S.Pt A) : send (x ⊓ y) = send x ⊓ send y
  send_sh {A} (x : S.Pt A) (t : ℝ) : send ((S.val A).sh x t) = shift (send x) t
  send_act {A B} (e : Row.Iso A B) (x : S.Pt A) : send (S.act e x) = space.act e (send x)
  send_sum {A B} (h : Row.Same A B) (x : S.Pt A) (y : S.Pt B) :
    send (S.sum h x y) = space.sum h (send x) (send y)
  send_mul {A B} (x : S.Pt A) (y : S.Pt B) :
    send (S.mul x y) = space.mul (send x) (send y)
  rk_send {A} (x : S.Pt A) : rk (send x) = (S.val A).rk x
  dist_send {A} (x y : S.Pt A) : dist (send x) (send y) = dist (S.q x) (S.q y)
  dense (A) : DenseRange (send (A := A))

theorem exists_completion [LMS.CompletionTheory.{u}] : Nonempty S.Completion := by
  obtain ⟨K⟩ := LMS.CompletionTheory.exists_completion S.quot
  refine ⟨{
    space := K.space
    send x := K.emb (S.q x)
    send_zero A := K.emb.map_zero A
    send_sup x y := K.emb.map_sup (S.q x) (S.q y)
    send_inf x y := K.emb.map_inf (S.q x) (S.q y)
    send_sh x t := K.emb.map_shift (S.q x) t
    send_act e x := K.emb.map_act e (S.q x)
    send_sum h x y := K.emb.map_sum h (S.q x) (S.q y)
    send_mul x y := K.emb.map_mul (S.q x) (S.q y)
    rk_send x := K.emb.rk_map (S.q x)
    dist_send x y := K.emb.dist_map (S.q x) (S.q y)
    dense A := ?_
  }⟩
  apply (K.dense A).mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := (S.val A).q_surjective x
  exact ⟨y, rfl⟩

end PreLMS
end OAI.ArithmeticGeometry.Langlands
