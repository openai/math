module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Debut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RawComputes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Award
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.ChargeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame.ValueAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open P4 Graph SampleFrames Real Interpolation _root_.CategoryTheory CategoryTheory

variable [HighOn] {Y : SampleSeed} {n : ℕ}
    {xs : Y.coeff.ι → Symbol (Y.obj n)}

namespace Gala

variable {g : Gala Y n} {s : Soundings} {S : Finset Nat.Primes} {h : g.q.Call s S}

/-- Global fullness and the shifts, given integral echoing columns
with finite fullness. No archimedean nondegeneracy needed. -/
theorem Clear.anchor (hs : g.Clear s) (k : h.Load)
    (he : ∀ i, Echo (xs i) (g.ms i)) (hf : Fills xs) :
    k.verse.Sonorous ∧
    (∀ p : Nat.Primes, (k.whistle p).shift = -(Y.bill n xs S p : ℝ) * log p) ∧
    Lambda.Key.entry (Lambda.both (fun p => (k.whistle p).shift) k.listen.shift) =
      (panel g.B.pool Y n).frame.key := by
  have heard p := (hs.conducts k he hf p).1
  have localShifts (p : Nat.Primes) :
      (k.whistle p).shift = -(Y.bill n xs S p : ℝ) * log p := by
    rw [(hs.smoke h k).wage p (heard p),
      show (fun i => (g.q.ms i).z p) = fun i => (xs i).z p from funext (fun i => (he i).z p),
      show ⇑(g.bases p) = _ from funext (g.bases_eq p)]
    rfl
  have song := k.sonorous default (heard _)
  exact ⟨song,localShifts,(k.volume song).trans g.key⟩

end Gala

abbrev foldZero (B : Basin) (X : Primary) (S : Finset Nat.Primes)
    (hs : Guarded S) (hx : Entry S X) :=
  Relative.centerPair ((OpenPort.analytic B S hs).obj ⟨X,hx⟩)

/-- At the guarded entry: acyclicity at zero; thus also the
approximate limit of the potential there is this torsion. And
that value and the finite exponents encode the displacement class.
Use `RawComputes.divide_pair` for the ratio result. -/
@[expose] def Scored (B : Basin) (xs : Y.coeff.ι → Symbol (Y.obj n))
    (S : Finset Nat.Primes) : Prop :=
  ∀ (hs : Guarded S) (hy : Entry S (Y.primary n)),
    let Q := foldZero B (Y.primary n) S hs hy
    P3.Dyad.Acyclic Q ∧
      RawComputes (Y.charge B n) 1 (exp (P3.Dyad.τ Q / 2)) (Y.period n xs) (Y.bill n xs S)

theorem Gala.Clear.scored {g : Gala Y n} {s : Soundings} (hs : g.Clear s)
    {S : Finset Nat.Primes} {h : g.q.Call s S} (k : h.Load) (he : ∀ i, Echo (xs i) (g.ms i))
    (hf : Fills xs) (hb : ∀ i, (xs i).Backed) (hd : Y.period n xs ≠ 0) :
    Scored g.B xs S := by
  obtain ⟨M,hM⟩ := Y.renders n xs fun i => (hb i).arch_real
  have nz : M.det ≠ 0 := abs_ne_zero.mp (hM.period.symm ▸ hd)
  have hr : g.q.Readout M := fun i => g.read (he i) _ (hM i)
  intro guard entry Q
  obtain ⟨song, wage, vol⟩ := hs.anchor k he hf
  obtain ⟨acyc,tor⟩ := k.torsion song nz hr Relative.gauge
  rw [hM.period] at tor
  change P3.Dyad.τ Q = _ at tor
  refine ⟨acyc, .of_shifts zero_lt_one (exp_pos _)
    ((Y.period_nonneg n xs).lt_of_ne hd.symm) wage (t := k.listen.shift) ?_ ?_⟩
  · rw [log_exp, log_one, sub_zero, tor]
    ring
  · rw [charge_eq, Lambda.Frame.val_eq_reduce, ← vol, Lambda.reduce_entry]

/-- Clear and run the gala. -/
theorem score
    (hn : 0 < n) (hb : ∀ i, (xs i).Backed) (hk : ∀ i, (xs i).BK)
    (hd : Y.period n xs ≠ 0)
    (hf : (∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (xs i).z p)) → ∃ p, Y.ready n p)
    {S : Finset Nat.Primes} (here : Y.Here S) (B : Basin) :
    (∀ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (xs i).z p)) ∧ Scored B xs S := by
  obtain ⟨r⟩ := Recording.nonempty hn hb hk
  obtain ⟨_, hs⟩ := (r.gala hn B).clear.exists
  let k := (hs.call S here.1 here.2).defaultLoad
  obtain ⟨fills, all⟩ := r.full hs k hb hd hf
  refine ⟨all,?_⟩
  let D := ∏ i, r.weight i
  have pos : 0 < D := Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (r.pos i))
  have per : Y.period n r.scaled = Y.period n xs * D :=
    (Y.period_smul n xs r.weight).trans (congrArg _ (abs_of_pos (Rat.cast_pos.mpr pos)))
  have c : Scored B r.scaled S :=
    hs.scored k r.echoes fills (fun i => (hb i).smul _)
      (by rw [per]; exact mul_ne_zero hd (Rat.cast_pos.mpr pos).ne')
  intro guard entry
  have hS := here.2
  obtain ⟨acyc, raw⟩ := c guard entry
  refine ⟨acyc, raw.rescale D pos per (fun p => ?_)⟩
  have hz (i) : (r.scaled i).z p = (r.weight i : ℚ_[p]) • (xs i).z p :=
    (Rat.cast_smul_eq_qsmul ..).symm
  unfold bill
  rw [funext hz, (Y.flow n hn).thaw_scale ((hS.falls n).small p) (all p).1
    (by rw [Nat.card_eq_fintype_card, Y.tangent_rank n hn p])
    (fun i => (hb i).mem_pool (hk i) p)
    (all p).2 _ (fun i => Rat.cast_ne_zero.mpr (r.ne i)),
    ← Rat.cast_prod, Padic.valuation_ratCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
