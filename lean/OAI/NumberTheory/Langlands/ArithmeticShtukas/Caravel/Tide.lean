module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.StorageBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-! # Tide table for the vertical sample -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open Filter UFrame

structure Tide where
  Y : Type
  y : UFrame Y
  M : Type
  m : UFrame M
  A : Type
  a : UFrame A
  N : Type
  n : UFrame N
  G : Type
  g : UFrame G

abbrev tide {Y M A N G : Type} (y : UFrame Y) (m : UFrame M)
    (a : UFrame A) (n : UFrame N) (g : UFrame G) : Tide :=
  ⟨_, y, _, m, _, a, _, n, _, g⟩

namespace Tide

variable (t : Tide)

abbrev Slow := Σ _ : t.Y, t.M
abbrev Replay := Σ _ : t.A, Σ _ : t.N, t.G
abbrev Tail := Σ _ : t.M, t.Replay
abbrev Late := Σ _ : t.Y, t.Tail
abbrev Horizon := Σ _ : t.Tail, t.A
abbrev Rows := Σ _ : t.Y, Σ _ : t.M, Σ _ : t.A, t.N

abbrev slow : UFrame t.Slow := t.y.bind fun _ => t.m
abbrev expansion : UFrame t.Replay := t.a.bind fun _ => t.n.bind fun _ => t.g
abbrev tail : UFrame t.Tail := t.m.bind fun _ => t.expansion
abbrev late : UFrame t.Late := t.y.bind fun _ => t.tail
abbrev horizon : UFrame t.Horizon := t.tail.bind fun _ => t.a
abbrev rows : UFrame t.Rows := t.y.bind fun _ => t.m.bind fun _ => t.a.bind fun _ => t.n

abbrev expand (b : t.Slow) (z : t.Replay) : t.Late := ⟨b.1, b.2, z⟩
abbrev scan (b : t.Rows) (g : t.G) : t.Late := ⟨b.1, b.2.1, b.2.2.1, b.2.2.2, g⟩

abbrev thin : t.y.Branch t.slow := .left _ _
abbrev blade : t.y.Branch t.late := .left _ _
abbrev replay : t.slow.Branch t.late where
  base b := ⟨b.1, b.2.1⟩
  over b := ⟨t.expansion.ultra.map (t.expand b)⟩
  back b := show ∀ᶠ _ in t.expansion.f, b=b from Eventually.of_forall fun _ => rfl
  eventually_iff := .rfl

theorem thin_trans_replay : t.thin.trans t.replay = t.blade := rfl

theorem replay_over (b) (p : t.Late → Prop) :
    (∀ᶠ j in (t.replay.over b).f, p j) ↔ ∀ᶠ z in t.expansion.f, p (t.expand b z) :=
  Iff.rfl

abbrev sampler : (t.rows.bind (fun _ => t.g)).Reindex t.late where
  toFun b := t.scan b.1 b.2
  tendsto' := fun _ h => h

abbrev fold (b : t.Late) : Σ _ : t.Rows, t.G :=
  ⟨⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1⟩, b.2.2.2.2⟩

theorem bijective : Function.Bijective t.sampler :=
  ⟨fun _ _ h => congrArg t.fold h, fun b => ⟨t.fold b, rfl⟩⟩

end Tide
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Tide
open UFrame Filter
variable (t : Tide)

abbrev angle (b : t.Late) := b.2.2.1

abbrev fork (b : t.Slow) : t.a.Branch (t.replay.over b) where
  base := t.angle
  over z := ⟨(t.n.bind fun _ => t.g).ultra.map fun u => t.expand b ⟨z, u⟩⟩
  back z := show ∀ᶠ _ in (t.n.bind fun _ => t.g).f, z = z from Eventually.of_forall fun _ => rfl
  eventually_iff := .rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Tide

/-! # Taking a cofinal ultrafilter on tiny regions -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open Filter

variable (S : Store.{0})

def Quorum {N : Type} (U : UFrame N) : Prop :=
  ∃ tag : N → S.Region, (∀ i, S.Tiny (tag i)) ∧
    ∀ r, S.Tiny r → ∀ᶠ i in U.f, r ≤ tag i

theorem exists_quorum : ∃ (N : Type) (U : UFrame N), Quorum S U := by
  let N := {r // S.Tiny r}
  have : Nonempty N := ⟨⟨_, S.tiny_bot⟩⟩
  have : IsDirectedOrder N :=
    ⟨fun r t => ⟨⟨_, S.tiny_sup r.2 t.2⟩, show r.1 ≤ _ from le_sup_left,
        show t.1 ≤ _ from le_sup_right⟩⟩
  let U := Ultrafilter.of (atTop (α := N))
  have h := Ultrafilter.of_le (atTop (α := N))
  exact ⟨N, ⟨U⟩, Subtype.val, Subtype.property, fun r hr =>
    h (eventually_ge_atTop (⟨r, hr⟩ : N))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
