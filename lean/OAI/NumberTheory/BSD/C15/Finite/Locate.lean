module

public import OAI.NumberTheory.BSD.C15.Window
public import OAI.NumberTheory.BSD.C15.Independent.Detection
public import OAI.NumberTheory.BSD.C15.PK.Fermat
public import OAI.NumberTheory.BSD.C13.Change.Weight
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C15.Mixed.Weight
import OAI.NumberTheory.BSD.C15.Finite.Search
import OAI.NumberTheory.BSD.C15.Pencil.Transfer
import OAI.NumberTheory.BSD.Good

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15

noncomputable section

open Search PK Mixed AC
open RankCircuits.EC (Pt)
open HeckeWeil.AR ShaFiniteness Stage Obj Filter
open scoped HeckeWeil.AR.DualLen

variable {X : Case} {S : ArithSys} {F : Bank X S}
variable {i : Fin X.a} {c : ℚ} {R : ℝ}

private lemma Beam.unaryHere {k : ℕ} (B : Beam F i c k) :
    B.shape.Unary (slot X i k).z B.m := (slot_valid ..).unary ..

namespace Window
variable (A : Window F R i c)

private def rate : Rate := ⟨A.n, A.ρ, A.npos, A.pos, A.lt⟩

private def receiver (N : ℕ) (P : ShaFiniteness.Algebraic X.E) : Prop :=
  F.Support (A.d N).shape (slot X i 4).z (A.d N).cut P 2

private def trail (N : ℕ) (W : Net) : Trail F where
  W := W
  p := slot X i 3
  valid := slot_valid ..
  c := c
  m := (A.b N).m
  start := (A.b N).cut

variable [MarkAPI] [TestAPI] [SplitAPI]

-- Propagate alignments from beam b to trail images.
private theorem align_left {N : ℕ} {s : Shape} {z : Axis} {V : (F.obj s).DCut} {e : ℚ}
    (h : F.Aligned (A.b N).shape s (slot X i 3).z z (A.b N).cut V e)
    (hs : s.Valid) (ha : (A.b N).shape.Apart s) (W : Net) (j : ℕ) :
    F.Aligned ((A.trail N W).rung j) s (slot X i 3).z z ((A.trail N W).J j) V e :=
  let T := A.trail N W
  h.shorten_left ((A.b N).unaryHere.toValid.join hs ha) (T.step 0 j)
    (W.sec_gen (T.unary 0).mem) (T.nonneg (Nat.zero_le _))

private theorem align_right {N : ℕ} {k : ℕ} {m : ℚ}
    {U : (F.obj ((slot X i k).line c m)).DCut} {e : ℚ}
    (h : F.Aligned ((slot X i k).line c m) (A.b N).shape
      (slot X i k).z (slot X i 3).z U (A.b N).cut e)
    (hk : k ≠ 3) (W : Net) (j : ℕ) :
    F.Aligned ((slot X i k).line c m) ((A.trail N W).rung j)
      (slot X i k).z (slot X i 3).z U ((A.trail N W).J j) e :=
  let T := A.trail N W
  h.shorten_right (((slot_valid ..).line c m).join (A.b N).unaryHere.toValid
      (slot_apart_n hk))
    (T.step 0 j) (W.sec_gen (T.unary 0).mem) (T.nonneg (Nat.zero_le _))

variable [BarePlace.EvalGap] [FermatAPI]

private def Prepared (q : Nat.Primes) (N : ℕ) : Prop :=
  Tested F A.rate q (A.d N).shape (slot X i 4).z (A.d N).cut ∧
  ∀ W j, Tested F A.rate q
    ((A.trail N W).rung j) (slot X i 3).z ((A.trail N W).J j)

private theorem prepare :
    ∀ᶠ q in cofinite, X.E.Good q ∧ ∀ᶠ N in atTop, A.Prepared q N := by
  have good : ∀ᶠ q in cofinite, X.E.Good q := goodPrimes_cofinite X.E
  filter_upwards [good, A.compare] with q hq hc
  refine ⟨hq, ?_⟩
  filter_upwards [hc] with N hh
  obtain ⟨_, _, m⟩ := hh
  constructor
  · exact FermatAPI.primeField m.test A.npos (A.rate.dpos q) A.lt hq m.neT m.neU
      (A.d N).unaryHere.toValid (A.d N).unaryHere.mem
      (slot_apart_n (by decide)) (slot_apart_n (by decide)) m.dT m.dU
  · intro W j
    exact FermatAPI.primeField m.test A.npos (A.rate.dpos q) A.lt hq m.neT m.neU
      ((A.trail N W).unary j).toValid ((A.trail N W).unary j).mem
      (slot_apart_n (by decide)) (slot_apart_n (by decide))
      (A.align_right m.bT (by decide) W j) (A.align_right m.bU (by decide) W j)

variable [SupOrdAPI] [SectionsAPI] [DetectionAPI]

private theorem rational {P : ShaFiniteness.Algebraic X.E} (h : ∃ᶠ N in atTop, A.receiver N P) :
    (P : Pt) ∈ ShaFiniteness.Defined X.E ⊥ := by
  apply coordRat_of
  filter_upwards [A.prepare] with q hq k
  -- Now choose N large depending on this further prime.
  have wide : ∀ᶠ N : ℕ in atTop, A.rate.obstruction q ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N, hr, hg, hp, hn⟩ := (h.and_eventually (A.good.and (hq.2.and wide))).exists
  exact hp.1.not_detect hq.1 (A.d N).unaryHere
    (hn.trans_lt (by exact_mod_cast hg.2.1.lo)) hg.2.1.ne k P (hr k)

variable [Horiz.OKAPI] [MulAPI] [PureAPI] [LexLength] [Horiz.PlainAPI] [C13.CenterLaw]

include A

private theorem finite (hR : 0 < R) :
    ∃ pts : Finset (ShaFiniteness.Algebraic X.E), ∀ᶠ N in atTop, ∃ P ∈ pts, A.receiver N P := by
  have tend : Tendsto (fun N => (A.b N).m) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [A.good] with N hg
    exact hg.1.lo.le
  -- Choose the net and finite list without fixing N.
  obtain ⟨W, hw, hrich⟩ := Net.exists_rich A.prepare A.npos
    (show 0 < (A.ρ : ℝ) by exact_mod_cast A.pos) hR.le (sq_nonneg (c : ℝ)) (Net.budget X.E).degree
  obtain ⟨pts, hpts⟩ := Bank.finiteSupport X W.nz W.degree W.pos
  -- Now fix N sufficiently large for all selected primes.
  have prepared : ∀ᶠ N in atTop, ∀ q ∈ W.ps, A.Prepared q N :=
    (eventually_all_finset _).mpr fun q hq => (hw q hq).2
  refine ⟨pts, ?_⟩
  filter_upwards [prepared, tend.eventually hrich, A.good,
    tend.eventually (eventually_ge_atTop 2000)] with N hp hr hg hm
  let T := A.trail N W
  have hm : 2000 ≤ T.m := hm
  -- Generic failure on trail; transfer to d.
  obtain ⟨j, hj, U, hu, hne, hk⟩ := T.failure A.rate R hr (by omega)
    (fun h => F.semi_center h) hg.1.ne hg.1.good hg.1.fee (fun q hq => (hw q hq).1)
    (fun q hq j => (hp q hq).2 W j)
  have wide : 1000 ≤ (T.m : ℚ) - j := by
    rw [le_sub_iff_add_le]
    exact_mod_cast show 1000 + j ≤ T.m by omega
  have hd := (A.d N).unaryHere
  have ha : (A.b N).shape.Apart (A.d N).shape := slot_apart_n (by decide)
  have hall := A.align_left hg.2.2 hd.toValid ha W j
  exact hpts (hall.mono hu le_rfl) (T.unary j) hd.toValid ha hd.mem wide hne hk

private theorem locate (hR : 0 < R) :
    ∃ pts : Finset (ShaFiniteness.Algebraic X.E), ∀ᶠ N in atTop, ∃ P ∈ pts,
      (P : Pt) ∈ ShaFiniteness.Defined X.E ⊥ ∧ Found F R N i c P := by
  obtain ⟨pts, h⟩ := A.finite hR
  have recurs : ∀ᶠ N in atTop, ∀ P ∈ pts, A.receiver N P → ∃ᶠ M in atTop, A.receiver M P := by
    refine (eventually_all_finset _).mpr fun P _ => ?_
    by_cases hrec : ∃ᶠ M in atTop, A.receiver M P
    · exact Eventually.of_forall fun _ _ => hrec
    · filter_upwards [not_frequently.mp hrec] with N hn hr using (hn hr).elim
  refine ⟨pts, ?_⟩
  filter_upwards [A.good, h, recurs] with N hg hh hf
  obtain ⟨P, hP, hr⟩ := hh
  exact ⟨P, hP, A.rational (hf P hP hr), A.d N, hg.2.1, hr⟩

omit A

public theorem fillLocate : Locate where
  run h A := A.locate h

end Window
end
end OAI.NumberTheory.BSD.C15
