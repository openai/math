module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# A rational subquotient frame

Two successive short exact sequences. Transport of cuts of the subquotient
to lifted cuts, also after left tensoring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

/-- A rational subquotient frame: T a quotient of a subbundle of S. -/
structure SubFrame (S T : R.Bundle) where
  mid : R.Bundle
  incl : Mor mid.gen S.gen
  proj : Mor mid.gen T.gen
  sub : ∃ Q : R.Bundle, ∃ f, SES mid S Q incl f
  quot : ∃ K : R.Bundle, ∃ g, SES K mid T g proj

namespace SubFrame

open CategoryTheory.Langlands

variable {S T : R.Bundle} (F : SubFrame S T) (C : R.Bundle)

def up (x : T.Cut) : S.Cut := F.incl.push (F.proj.pull x)

def left : SubFrame (C.tensor S) (C.tensor T) where
  mid := C.tensor F.mid
  incl := C.gen ◁ₐ F.incl
  proj := C.gen ◁ₐ F.proj
  sub := let ⟨_, _, h⟩ := F.sub; ⟨_, _, h.left C⟩
  quot := let ⟨_, _, h⟩ := F.quot; ⟨_, _, h.left C⟩

theorem monic : F.incl.Monic := let ⟨_, _, h⟩ := F.sub; h.short.monic

theorem epic : F.proj.Epic := let ⟨_, _, h⟩ := F.quot; h.short.epic

theorem up_mono : Monotone F.up := F.incl.push_mono.comp F.proj.pull_mono

theorem up_inf (x y) : F.up (x ⊓ y) = F.up x ⊓ F.up y := by
  simp only [up, Mor.pull_inf, F.monic.push_inf]

theorem up_top : F.up ⊤ = F.incl.range := by rw [up, Mor.pull_top, Mor.push_top]

theorem up_bot : F.up ⊥ = F.incl.push F.proj.ker := by rw [up, Mor.pull_bot]

theorem exists_up {X : S.Cut} (hl : F.up ⊥ ≤ X) (hr : X ≤ F.up ⊤) : ∃ x, F.up x = X := by
  refine ⟨F.proj.push (F.incl.pull X), ?_⟩
  rw [up, Mor.pull_push, Mor.push_sup, Mor.push_pull, ← F.up_bot, ← F.up_top,
    inf_eq_left.mpr hr, sup_eq_left.mpr hl]

theorem gap_up (x y) : gap (F.up x) (F.up y) = gap x y := by
  rw [up, up, Mor.gap_gc, F.monic.pull_push, ← Mor.gap_gc, F.epic.push_pull]

theorem dist_up (x y) : dist (F.up x) (F.up y) = dist x y :=
  congrArg₂ (·+·) (F.gap_up ..) (F.gap_up ..)

theorem rk_sub (x) : rk (F.up x) - rk (F.up ⊥) = rk x := by
  simpa only [gap, inf_eq_right.mpr (F.up_mono bot_le), inf_bot_eq, Sb.rk_bot, sub_zero]
    using F.gap_up x ⊥

theorem d_sub (x) : S.d (F.up x) - S.d (F.up ⊥) = T.d x := by
  obtain ⟨_, _, h⟩ := F.sub
  obtain ⟨_, _, k⟩ := F.quot
  rw [up, up, h.d_push, h.d_push, k.d_pull, k.d_pull, d_bot, add_zero,
    EReal.add_sub_cancel_left]

theorem deg_sub : (S.d (F.up ⊤)).toReal - (S.d (F.up ⊥)).toReal = T.deg := by
  obtain ⟨_, _, h⟩ := F.sub
  obtain ⟨_, _, k⟩ := F.quot
  rw [up, up, h.d_push, h.d_push, k.d_pull, k.d_pull, d_bot, d_top, add_zero, ← EReal.coe_add,
    EReal.toReal_coe, EReal.toReal_coe, add_sub_cancel_left]

theorem left_up (x) :
    (F.left C).up ((tLeft C.gen).sub x) = (tLeft C.gen).sub (F.up x) := by
  rw [up, up, (tLeft_exact _).sub_push, (tLeft_exact _).sub_pull]
  rfl

theorem left_bot : (F.left C).up ⊥ = (tLeft C.gen).sub (F.up ⊥) := by
  rw [← F.left_up, AF.sub_bot]

theorem left_top : (F.left C).up ⊤ = (tLeft C.gen).sub (F.up ⊤) := by
  rw [← F.left_up, AF.sub_top]

theorem left_cyl (Y : C.Cut) :
    (F.left C).up ((tRight T.gen).sub Y) = Y.grCol (F.up ⊥) (F.up ⊤) := by
  have e : (C.gen ◁ₐ F.proj).push (Y.tensor ⊤) = (tRight T.gen).sub Y := by
    rw [Sb.push_tensor, Mor.aid_push, Mor.push_top, F.epic.range, Sb.tensor_top]
  change (C.gen ◁ₐ F.incl).push ((C.gen ◁ₐ F.proj).pull _) = _
  rw [← e, Mor.pull_push, Mor.push_sup, Sb.push_tensor, Mor.aid_push, Mor.push_top,
    Sb.grCol_tensor, F.up_top, ← F.left_bot, up_bot]
  rfl

theorem exists_subFrame {p q : S.Cut} (hp : S.Rational p) (hq : S.Rational q) (hpq : p ≤ q) :
    ∃ (T : R.Bundle) (F : SubFrame S T), F.up ⊥ = p ∧ F.up ⊤ = q := by
  have h : hq.subbundle.Rational (q.incl.pull p) := by
    rw [← hq.subbundle_map]
    exact hp.pull ..
  let E : SubFrame S h.quotBundle :=
    ⟨_, _, _, ⟨_, _, hq.ses⟩, ⟨_, _, h.ses⟩⟩
  refine ⟨_, E, ?_, ?_⟩
  · rw [E.up_bot]
    change q.incl.push (q.incl.pull p).proj.ker = _
    rw [Sb.ker_proj, Mor.push_pull, Sb.range_incl, inf_eq_left.mpr hpq]
  · rw [E.up_top]
    exact Sb.range_incl _

end SubFrame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
