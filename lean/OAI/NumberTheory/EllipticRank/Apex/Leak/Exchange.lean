module
public import OAI.NumberTheory.EllipticRank.Apex.Leak.Cross
public import OAI.NumberTheory.EllipticRank.LEX.Skim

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

namespace Ping
variable {f g : A.Wire → E.Ω → Dig} {d ρ a : ℝ}

/-- Input bits `d`, gate bits bumped above by `ρ` (with foot at zero). -/
def strike (G : Exact E.Ω) (f : A.Wire → E.Ω → Dig) (d ρ : ℝ) :=
  G.stamp 0 + tap (wire f) d + tap (gate f) (d+ρ)

/-- Walk from `strike` to costly taps with a fresh system, giving
a lower bound on any such bid (`cost` includes any fees paid for inputs).

In the enlargement:

* `prep`, `half`: also buy fresh inputs at `d`, then climb with difference bits.
  Recover fresh gate with bump.
* `hang`: offset `D` on fresh inputs/gate, zero on differences.
* `hunt`: stitch with it, then recover original inputs; read off the price. -/
lemma exchange {cost : ℝ} (hf : Typed f) (live : τ.Live G (wire f)) (good : τ.Good G)
    (bid : τ.Bid none (strike G f d ρ) cost)
    (pos : 0 < a) (r : A.Range a (1-a)) (low : 0 ≤ ρ) (le : ρ ≤ 1) (nn : 0 ≤ d)
    (P : Crowd E A) (apart : Disjoint τ.roots P.roots) :
    ρ * activation P ≤ cost + (1/a) * cap E A - (d+1/a) * τ.H G (wire f) := by
  have meal (t) : τ.Good (G.stamp 0 + tap (wire f) t) :=
    (good.stamp 0).tap (Knows.stamp_r.mpr live) _
  have hot : τ.Good (strike G f d ρ) :=
    (meal d).tap ((Knows.stamp_r.mpr (hf.live live)).up Test.fst_le) _
  let σ := τ.enlarge P.roots
  have prep : σ.Bid none (strike G f d ρ + tap P.sym d) (cost + d * cap E A) :=
    (hot.enlarge (P.good d) apart).bid.mono (by
      rw [hot.enlarge_p (P.good d) apart,base]
      exact add_le_add (bid.cold hot) le_rfl)
  let D := 1/a
  have dn : 0 ≤ D := by unfold D; positivity
  have pay : σ.May (tap (wire f - P.sym) (d+D)) (tap (wire f - P.sym) d)
      (((d+D)-d) * cap E A) :=
    (hf.sub (typed P)).pack.climb σ (le_add_of_nonneg_right dn)
  unfold strike at prep
  have half := (prep.use pay (Test.tap_sub (by skim) (by skim))).free
    (recover hf (typed P) pos r le (d := d)) (by
      rw [show wire (crew P) = P.sym from rfl]
      skim)
  have late : σ.Bid none (G.stamp 0 + tap (wire f) + tap P.sym D) (D * cap E A) :=
    ((meal 0).enlarge (P.good D) apart).bid.mono (by
      rw [(meal 0).enlarge_p (P.good D) apart,base,good.H_at live le_rfl,zero_mul,zero_add])
  have bell := late.free ((gate_live P σ D).at_depth D) Test.snd_le
  have hang := bell.free
    (May.le (A := tap (wire f - P.sym)) (B := tap (wire f) + tap P.sym D)
      (Test.tap_sub Test.fst_le ((Test.exact_mono dn).trans Test.snd_le))) (by skim)

  have hunt : σ.Bid none (G.stamp 0 + (tap (wire f - P.sym) (d+D) + high P (d+D) ρ)) _ :=
    half.stitch hang (.add
      (.retain_plain (by skim) (by rw [Test.stamp_stamp]; skim))
      (by unfold high; skim <;> linarith only))
  have result := (hunt.down ?_).cold
    ((meal (d+D)).enlarge (high_good P (d+D) ρ) apart)
  · rw [(meal (d+D)).enlarge_p (high_good P (d+D) ρ) apart,
      good.H_at live (add_nonneg nn dn)] at result
    change _ ≤ cost + D * _ - (d+D)*_
    linarith only [result,high_bound P (d+D) ρ low]
  · exact Test.both (Test.both Test.fst_le
      (Test.tap_of_sub P.sym (by skim) (by unfold high; skim))) (by skim)

end Ping
end OAI.NumberTheory.EllipticRank.Apex
