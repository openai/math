module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Airtight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Sustain

/-!
# Criterion for `Ear.Reach`

A song is a trajectory for each tuple of disk arguments. Compatible
calls must yield the same signal. Also, boundedness of one qualifying call
implies boundedness throughout the song. This suffices for the transfer
from jump + seed estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Compression FundamentalCurve Pulse Recording Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {J : Type}

namespace Audition.Ear
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
variable {K : LabelKit} {R : RateAtlas K} {A : Audition S L R}
variable {M : Lab finiteKit}
variable (d : A.Ear) (m : Micro) (k : ℝ) (w : PosReal) (z : Msg S.Main Unit M)

def Range
    (b : S.Ledger J) (P : d.l.Stop J) (c : S.Dial) (j : ℝ)
    (song : (J → Cyc.Pt d.p) → Traj d.p S.Main) : Prop :=
  ∀ u (q : d.l.Quake) (y : q.Pair), b.Call P (arguments u) q y →
    let t : Traj d.p S.Main := ((y.site P.s).traj c none).shift j
    t.Sane → t.Bounded k →
    d.signal m w z (song u) = d.signal m w z t ∧
    ∀ u', (song u').Bounded k

/-- Seed and jump hypotheses for this run with compatible loss budgets. -/
def Plays [Fintype J] [DecidableEq J] (song : (J → Cyc.Pt d.p) → Traj d.p S.Main)
    (a : J → T.Z) (x : (L.prod (Option J)).Flag (A.wire (R w M))) : Prop :=
  let f := d.signal m w z ∘ song
  ∃ (loss loss' : ℝ → ℝ) (V : UFrame ℤ) (js : List J) (e : ℝ),
    d.r.Jumps a f x loss ∧
    Hierarchical (d.r.Recovered a f x) V js e ∧
    V.f ≤ atTop ∧ js.Nodup ∧ (∀ c, loss c < loss' c) ∧
    loss'^[js.length] e ≤ tolerance m * √w ∧
    loss (loss'^[js.length] e) ≤ tolerance m * √w

variable {d m k w z}
variable {b : S.Ledger J} {P : d.l.Stop J} {c : S.Dial} {j : ℝ}
variable {song : (J → Cyc.Pt d.p) → Traj d.p S.Main}

lemma range [Finite J] (h : Airtight b P c j song)
    (he : ∀ {x y : Traj d.p S.Main}, x.Sane → y.Sane → x.Fully y 1 →
      d.signal m w z x = d.signal m w z y) :
    d.Range m k w z b P c j song := by
  intro u q y hc t hs hb
  exact ⟨he (h.sane _) hs (h.call hc), h.bounded_call hc hb⟩

lemma Range.close (hr : d.Range m k w z b P c j song)
    {u x} (hx : dist x (d.signal m w z (song u)) ≤ tolerance m * √w) :
    d.Close m k w z b P c j (arguments u) x := by
  intro q y hc t hs ht
  have he : _ = d.signal m w z t := (hr u q y hc hs ht).1
  rwa [← he]

lemma Range.empty (hr : d.Range m k w z b P c j song)
    (h : ¬∀ u, (song u).Bounded k) (u x) :
    d.Close m k w z b P c j (arguments u) x :=
  fun q y hc hs ht => (h (hr u q y hc hs ht).2).elim


theorem Range.reach [Fintype J] [DecidableEq J]
    [L.CanFold] [RankQuotients.{0}] [T.SecantLaws]
    (hr : d.Range m k w z b P c j song) {a x}
    (h : (∀ u, (song u).Bounded k) → d.Plays m w z song a x) :
    d.Reach m k w z b P c j a x := by
  have eq (l : J → ℤ) (y : J) (ξ : Cyc.Pt d.p) :
      Function.update (fun u => Cyc.base _ (l u)) y ξ.val =
      arguments (run y l ξ) := by
    funext i
    by_cases hi : i = y
    · simp [hi, arguments, run]
    · simp [hi, arguments, run, lagPt]
  by_cases hb : ∀ u, (song u).Bounded k
  · obtain ⟨loss, loss', V, js, e, hj, he, hv, hnd, hl, hle, hle'⟩ := h hb
    have hall : Every (d.r.Recovered a (d.signal m w z ∘ song) x) _ := hj.propagate hv loss' hl hnd he
    constructor
    · intro I U l hl
      filter_upwards [hall U l hl] with i hi g hg
      exact hr.close ((hi g hg).trans hle)
    · intro I U l y hl
      filter_upwards [hj.disk hv hall hl] with i hi g hg
      filter_upwards [(hi g hg).2] with ξ hξ
      rw [eq]
      exact hr.close (hξ.trans hle')
    · intro I U l y hl
      filter_upwards [hj.disk hv hall hl] with i hi g hg n g' hg'
      have hclose := (hi g hg).1 n g' hg'
      rw [run_lag] at hclose
      exact hr.close (hclose.trans hle')
  constructor
  · intro I U l _
    exact Eventually.of_forall fun i _ _ => hr.empty hb (lagPt _ ∘ l i) _
  · intro I U l y _
    refine Eventually.of_forall fun i g _ => Eventually.of_forall fun ξ => ?_
    rw [eq]
    exact hr.empty hb _ _
  · intro I U l y _
    exact Eventually.of_forall fun i _ _ n _ _ =>
      hr.empty hb (lagPt _ ∘ Function.update (l i) y n) _

end Audition.Ear
end OAI.NumberTheory.Langlands.ArithmeticShtukas
