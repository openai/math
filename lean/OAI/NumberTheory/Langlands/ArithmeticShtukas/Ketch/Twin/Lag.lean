module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.VPath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Twin

/-!
# Lag crossing

Both lags are drawn before width. Choose a roomy annulus and thick staggered slots for this width.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace Ketch.Twin

open Filter ArcRY Nub Cyc

variable {I J : Type} {U : UFrame I} {V : UFrame J}

section

variable {N : ℕ} {s : Stage N}
    (t : Twin s U V) (p : Nat.Primes)

abbrev trip : Passage p t.y U (Draw.frame V) :=
  ⟨t.leg, fun j => ⟨t.k false j.1, fun e => ⟨_,good_base p (t.k e j.1 t.y)⟩,
    .broad (t.W j)⟩⟩

variable {t}

lemma Good.trip (h : t.Good) : (t.trip p).Valid := by
  refine ArcRY.Passage.Sprawls.broad ?_ (fun _ => rfl)
  have esc (e) := (h.fresh e).trans (Draw.after V)
  exact {
    escape := .of_forall fun i => Pulse.PartialEscape.of_escapes (esc false i) _
    deep := fun e => .of_forall fun i =>
      ⟨fun x _ => (esc false i).high x, (tendsto_v_base p).comp ((esc e i).high _)⟩
    pos := Draw.width_pos _
    wide := .of_forall fun i =>
      (Draw.after (t.b.over i)).limits (.of_forall (Draw.tendsto V _))
  }

end

open Supply

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {t : Twin s U V} (X : Col → g.clock.Color)

lemma Good.horizontal (h : t.Good) (j) (e : Bool) :
    ((t.trip p).isle g l X j).T e = g.plainLag l (t.k e j.1 ∘ s.pack) X :=
  (t.trip p).eq_horizontal g l X _ _ rfl (by cases e; exact fun _ _ => rfl; exact fun _ => h.agree j.1)

end Ketch.Twin
end OAI.NumberTheory.Langlands.ArithmeticShtukas
