module
public import OAI.NumberTheory.EllipticRank.Apex.Leak.Tray
public import OAI.NumberTheory.EllipticRank.Apex.Leak.Break

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}
local notation "B" => A.repeatOn R (I × Fin k)

namespace Pack
open Ping (Tray)
variable (P : Pack E A R I k) {a b M claim : ℝ}

/-- Stagger depth for bit index `j` (two extra per index lower). -/
def time (j : Fin k) : ℝ := 2*k - 2*j.val

lemma time_lower (j : Fin k) : 0 ≤ time j := sub_nonneg.mpr (by gcongr; exact j.isLt.le)
lemma time_upper (j : Fin k) : time j ≤ 2*k := sub_le_self _ (by positivity)

def before : (B).Wire → ℝ :=
  Sum.elim (fun x => time x.2.1.2) (fun _ => 0)

section
variable {S : Realm E} (h : ∀ i, S.Held (P.bit i) (before i))
include h

private lemma y : S.Held P.g 0 :=
  .pi fun r => .pi fun y => h (.inr (r,y))

private lemma low_input (j : Fin k) : S.Held (P.atX (low j)) (time j + 2) := by
  refine .pi fun r => .pi fun s => .pi fun x => ?_
  unfold atX low
  rw [← Finset.sum_fn]
  refine .sum fun i _ => ?_
  by_cases l : i < j
  · simp only [ite_eq_left l]
    apply ((h (.inl (r,(s,i),x))).map
      (fun b => (b.val : Bits k) * 2 ^ i.val * scale j)).down
    change time j + 2 ≤ time i
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ _ from l)
    unfold time
    linarith
  · simp only [ite_eq_right l]
    exact .constant _

private lemma raise_input (j : Fin k) : S.Held (P.atX (raise j)) (time j) := by
  rw [show P.atX (raise j) = P.atX (low j) + P.atX (loft j) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => peel ..]
  refine ((P.low_input h j).down (by linarith)).add
    (.pi fun r => .pi fun s => .pi fun x => ?_)
  exact (h (.inl (r,(s,j),x))).map (lift j)

end

private lemma onward {S : Realm E} (r : A.Range a b)
    {s z} {c d e : ℝ} (x : S.Held (P.atX s) d) (y : S.Held P.g e)
    (le : ∀ q ∈ Set.Icc a b, c ≤ d*(1-q) + e*q) :
    S.Held (P.view s z) c :=
  (output_held (P.type_at _) P.ty r le x y).map (fun v => v z.1 z.2.1.1 z.2.2)

/-- Movement from staggering X bits, for output on shifted inputs
(`b` = upper share endpoint for lower bound). -/
def front (b : ℝ) (z : (B).Z) := (1-b)*time (tick z)
def peak (z) := P.view (loft (tick z)) z

variable (ready : Ready A k a b M claim) (live : τ.Live G P.all) (good : τ.Good G)
include ready live good

/-- Read isolated digit terms. Stitch output taps with stagger offsets
to read shifted outputs, also read the parts from lower bits alone
(deeper enough to cover the one-unit bump), so read the isolated terms. -/
lemma crest : Tray τ G P.bit P.peak before (fun z => 1 + front b z)
    (τ.H G (output A P.f P.g)) := by
  have meal : Tray τ G P.bit P.raised (fun _ => 0) (fun _ => 1)
      (τ.H G (output A P.f P.g)) := by
    refine Tray.toast (P.live live) good
      (output_live P.tx P.ty (live.map Prod.fst) (live.map Prod.snd))
      fun S h z => (P.raised_agree z).symm.holds ?_
    exact h.map (fun v => scale (tick z) * v z.1 z.2.1.1 z.2.2)
  have offset : Tray τ G P.bit P.raised before (front b) 0 := by
    refine Tray.serve P.typed (P.live live) good
      (Sum.rec (fun _ => time_lower _) (fun _ => le_rfl))
      fun S h z => P.onward ready.range (P.raise_input h _) (P.y h) ?_
    intro q k
    unfold front
    nlinarith only [k.2,time_lower (tick z)]
  refine (meal.carry offset (fun _ => (zero_add _).symm) (fun _ => le_rfl)).replace ?_
  intro S h z o
  have low : S.Held (P.view (low (tick z)) z) (1 + front b z) := by
    apply P.onward ready.range (P.low_input h _) (P.y h)
    intro q k
    unfold front
    nlinarith only [ready.b_le,k.2,time_lower (tick z)]
  simpa [peak] using ((P.raised_peel z).holds o).sub low

/-- Read binary outputs with bump above uniform depth on input bits.
Stitch to move out of stagger depths (uses lower share endpoint for lower bound). -/
lemma release :
    Tray τ G P.bit (Ping.sum P.bit) (fun _ => 2*k)
      (fun _ => 2*k + (1-(b-a)*(2*k))) (τ.H G (output A P.f P.g)) := by
  have offset : Tray τ G P.bit P.peak (fun i => 2*k - before i)
      (fun z => 2*k - front a z) 0 := by
    refine Tray.serve P.typed (P.live live) good ?_ ?_
    · rintro (x|y)
      · exact sub_nonneg.mpr (time_upper _)
      · exact sub_nonneg.mpr (show 0 ≤ _ by positivity)
    intro S h z
    refine P.onward ready.range (d := 2*k - time (tick z)) (e := 2*k - 0) ?_ ?_ ?_
    · exact .pi fun r => .pi fun i => .pi fun x =>
        (h (.inl (r,(i,tick z),x))).map (lift (tick z))
    · exact .pi fun r => .pi fun y => h (.inr (r,y))
    · intro q l
      unfold front
      nlinarith only [l.1,time_lower (tick z)]
  refine ((P.crest ready live good).carry offset (fun _ => by ring) ?_).replace ?_
  · intro z
    unfold front
    nlinarith only [time_upper (tick z),ready.a_le]
  · intro S _ z h
    exact ((P.loft_agree z).holds h).by_eq (fun _ _ e => inj (tick z) e)

end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
