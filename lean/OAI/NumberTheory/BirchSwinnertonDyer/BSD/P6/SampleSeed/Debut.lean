module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.WholeLoop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Gala
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.PathCert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

/-!
# Debut of integral columns at a gala

Record the BK-backed symbols by markings after clearing.
Test fullness at the actual calls.
Also extract the general independence and readiness statements;
the same tests suffice even with auxiliary quorums.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open P4 Graph

variable [HighOn] {Y : SampleSeed} {n : ℕ} {κ : Type}

/-- A list cleared to integral marks with exact echoes. -/
structure Recording (xs : κ → Symbol (Y.obj n)) where
  d : κ → ℕ
  pos (i) : 0 < d i
  retain (i) : ((xs i).IntegralLoop ∨ Nonempty (xs i).Whole) → d i = 1
  ms : κ → Marking (Y.primary n)
  echoes (i) : Echo ((d i : ℚ) • xs i) (ms i)

namespace Recording
variable {xs : κ → Symbol (Y.obj n)}

lemma nonempty (hn : 0 < n) (hb : ∀ i, (xs i).Backed) (hk : ∀ i, (xs i).BK) :
    Nonempty (Recording xs) := by
  choose d hd hw h1 using fun i => (hb i).prepare
  choose ms hz ha using fun i => Y.pathCert n hn (hw i).some ((hk i).smul _)
  exact ⟨d,hd,h1,ms,fun i => ⟨fun p => (ms i).z_eq (hz i p), ha i⟩⟩

variable (r : Recording xs)

def weight (i : κ) : ℚ := r.d i

lemma ne (i : κ) : r.weight i ≠ 0 := by
  unfold weight
  exact_mod_cast (r.pos i).ne'

def scaled (i : κ) := r.weight i • xs i

end Recording

variable {xs : Y.coeff.ι → Symbol (Y.obj n)}

def Recording.gala (r : Recording xs) (hn : 0 < n) (B : Basin) : Gala Y n :=
  ⟨hn, B, r.ms⟩

/-- Fullness in the quorum used for the sample argument. -/
lemma Recording.full (r : Recording xs) {hn : 0 < n} {B : Basin}
    {s : Soundings} {S : Finset Nat.Primes} {h : (r.gala hn B).q.Call s S}
    (hs : (r.gala hn B).Clear s) (k : h.Load)
    (hb : ∀ i, (xs i).Backed) (hd : Y.period n xs ≠ 0)
    (hf : (∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (xs i).z p)) → ∃ p, Y.ready n p) :
    Fills r.scaled ∧ ∀ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (xs i).z p) := by
  have hi := ((hs.rectangle k xs r.ms r.weight r.ne hb r.echoes).2 (Y.period_li n xs hd)).2
  obtain ⟨q, hq⟩ := hf hi
  have fills : Fills r.scaled := ⟨q, hq, (hi q).group_smul (fun i => Units.mk0 _ (r.ne i))⟩
  exact ⟨fills, fun p => ⟨(hs.conducts k r.echoes fills p).2.1, hi p⟩⟩

namespace Gala

lemma nonempty (Y : SampleSeed) (n : ℕ) (hn : 0 < n) : Nonempty (Gala Y n) := by
  obtain ⟨r⟩ : Nonempty (Recording (fun _ : Y.coeff.ι => (0 : Symbol (Y.obj n)))) :=
    Recording.nonempty hn (fun _ => Symbol.backed_zero _) (fun _ => .zero)
  exact ⟨r.gala hn Basin.chosen⟩

lemma sync (hn : 0 < n) (hf : ∃ p, Y.ready n p) (p : Nat.Primes) : Y.ready n p := by
  obtain ⟨q, hq⟩ := hf
  obtain ⟨g⟩ := nonempty Y n hn
  obtain ⟨_, _, hs, h⟩ := g.some_call
  exact (hs.smoke h h.defaultLoad).sync q p hq

lemma rectangular [Fintype κ] (xs : κ → Symbol (Y.obj n))
    (hn : 0 < n) (hb : ∀ i, (xs i).Backed) (hk : ∀ i, (xs i).BK) :
    CommonRelations (fun p i => (xs i).z p) (fun i => (xs i).arch) ∧
    (LinearIndependent ℝ (fun i => (xs i).arch) →
      ∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (xs i).z p)) := by
  obtain ⟨g⟩ := nonempty Y n hn
  obtain ⟨_, _, hs, h⟩ := g.some_call
  obtain ⟨r⟩ := Recording.nonempty hn hb hk
  obtain ⟨a, b⟩ := hs.rectangle h.defaultLoad xs r.ms r.weight r.ne hb r.echoes
  exact ⟨a, fun hi => (b hi).2⟩

lemma ready_marked (hn : 0 < n) (hb : ∀ i, (xs i).Backed) (hk : ∀ i, (xs i).BK)
    (hd : Y.period n xs ≠ 0)
    (hf : (∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (xs i).z p)) → ∃ p, Y.ready n p)
    (p : Nat.Primes) : Y.ready n p := by
  obtain ⟨r⟩ := Recording.nonempty hn hb hk
  obtain ⟨_, _, hs, h⟩ := (r.gala hn Basin.chosen).some_call
  exact ((r.full hs h.defaultLoad hb hd hf).2 p).1

end Gala
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
