module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
public import OAI.NumberTheory.Langlands.Rack.Signed

/-! Probe Jensen estimate. The background and padding are positive;
the variable point moves *approximately* with the Jensen test. Cost
depends only on the variable in units of its row, even if the probe is
on a much larger row. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
open Rack
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {Ω : Type*}

/-- A Jensen fee budget for all probes at once. -/
def Hush (J : JensenTest Ω) (g : Gens S Ω) (x : Ω → S A) (e : ℝ) : Prop :=
  ∀ {B} (h : A.Same B) {l : Ω → S B} {z : Ω → S h.sum},
    Signed J S g .pos l → Signed J S g .pos z →
    hum h (l J.center) (z J.center) (x J.center) ≤
      J.source (fun i => hum h (l i) (z i) (x i)) + e

lemma Hush.mono {J : JensenTest Ω} {g : Gens S Ω} {x : Ω → S A} {e e' : ℝ}
    (h : Hush J g x e) (he : e ≤ e') : Hush J g x e' :=
  fun k _ _ l z => le_trans (h k l z) (by gcongr)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
