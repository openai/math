module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.Base.Returning

/-!
# Actual limits for simultaneous stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

namespace Actual

variable {B D E : Base} {I : Type} {u : UFrame I}

/-- Same notion of literal trimmed power as stages use, at other ultrafilters. -/
def Trim (r : Base.Relay u (fun _ => B) D) : Prop :=
  ∃ L, ∃ s : Map D.R L, ∃ p : ALim u (fun _ => B.R) s, r.p = p.pass

theorem trim [LimitsAPI] [DiagonalAPI]
    (B : Base) [Full B.R] [B.R.Trimmed] (u : UFrame I) [u.CI] :
    ∃ D : Base, Full D.R ∧ D.R.Trimmed ∧
      ∃ r : Base.Relay u (fun _ => B) D, Trim r := by
  obtain ⟨T,L,s,p,hf,ht,_⟩ := LimitsAPI.trim u (fun _ => B.R)
  obtain ⟨m,⟨g⟩⟩ := DiagonalAPI.diag p.pass
  exact ⟨B.push m,hf,ht,(B.preserves_push m).toRelay g,L,s,p,rfl⟩

theorem two_step [PlaceBridgeAPI] [DiagonalAPI]
    [Full B.R] [B.R.Trimmed] [Full D.R] [D.R.Trimmed]
    (r : Base.Relay u (fun _ => B) D)
    {J : Type} {v : UFrame J} (s : Base.Relay v (fun _ => D) E) :
    ∃ m n, Nonempty (Diagonal r.p m) ∧ Nonempty (Diagonal s.p n) ∧
      (m.seq n).Strong ∧ B.Preserves E (m.seq n) := by
  obtain ⟨m,⟨g⟩⟩ := DiagonalAPI.diag r.p
  obtain ⟨n,⟨h⟩⟩ := DiagonalAPI.diag s.p
  exact ⟨m,n,⟨g⟩,⟨h⟩,g.strong.seq h.strong,(r.preserves g).seq (s.preserves h)⟩

end Actual

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
