module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated.ColorLocalLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
# Cluster splitting and sending
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter


variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "t" => s.complete A.P r
local notation "col" => s.color A.P r


open Price

variable [ApertureTheory] [Grouping R] (h : s.Seated A S r)
  (hf : F ∈ S) (v : FinPlace F) {a b : ℝ}

include h hf

omit [Grouping R] in
lemma cluster (hw : 0 ≤ w) :
    ClusterLaw (A F) (s.X w) w (s.slot w F) v :=
  ((h.valid.holds hw).active hf).cluster (h.good.good hf) v

omit [ApertureTheory] in
lemma away {q : Nat.Primes} (ne : q ≠ v.p) :
    (A.P.place q).Coprime ((A F).place v) :=
  let gp := (h.good.prime hf v.p).1
  ((gp.api.coprime_iff _).mp (h.tape.places.coprime trivial trivial ne.symm) ⟨v,rfl⟩).symm

lemma span_sector (Z : Set F.G) (hZ : ∀ g ∈ Z, ∀ i ∈ v.inertia ℚ, g * i ∈ Z) :
    (A F).sp v a b _ ((col F).cell B w Z) ⊔ (A F).sp v a b _ ((col F).cell B w Zᶜ) = ⊤ := by
  obtain ⟨q,ne⟩ := exists_ne v.p
  have := h.good.spec hf v
  refine h.spans_of_carrier hf ((A F).spec v) a b (h.away hf v ne) ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop B.mass] with x hw hm
  exact (h.cluster hf v hw).spans B Z hZ
    (B.band.len_le.trans (tapeBandwidth_lt_logPrime _).le) hm

variable (hc : (s.color A.P r F).Valid) {j : ℤ}
include hc

lemma send_sector (le : a ≤ b) {Z W : Set F.G}
    (k : ClusterCross v j B C Z W (b-a)) :
    ((col F).lane B Z).Sends ((col F).lane C W) ((A F).place v) a b := by
  obtain ⟨q,ne⟩ := exists_ne v.p
  have := h.good.spec hf v
  refine h.sends_of_carrier hf ((A F).spec v) a b hc (h.away hf v ne) le ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (B.colored Z).mass,
    eventually_ge_atTop (C.colored W).mass] with x hw hm hn
  exact (h.cluster hf v hw).cluster k (B.band.len_le.trans (tapeBandwidth_lt_logPrime _).le) hm hn

lemma send_unram (hu : v.ramIdx ℚ = 1) (k : Cross v.p j B C a b) (Z : Set F.G) :
    ((col F).lane C Z).Sends ((col F).lane B ((· * v.arFrob ℚ ^ j) ⁻¹' Z))
      ((A F).place v) a b := by
  obtain ⟨q,ne⟩ := exists_ne v.p
  have := h.good.spec hf v
  refine h.sends_of_carrier hf ((A F).spec v) a b hc (h.away hf v ne) k.le ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop B.mass] with x hw hm
  exact (h.cluster hf v hw).cross_unram hu k
    (C.band.len_le.trans (tapeBandwidth_lt_logPrime _).le) hm Z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated
