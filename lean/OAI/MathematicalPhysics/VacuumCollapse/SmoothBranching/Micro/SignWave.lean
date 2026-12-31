module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEg

/-!
# Wave sign calculus

Main diagonalization theorem for waves and parawaves with possibly
limited regularity.

Contracts `SignStaticAPI` and (`SignChoice`, `SignAPI`). Typical
parameters, in addition to `[QuantAPI] [EgAPI]`:

    variable [SignStaticAPI] [SignChoice] [SignAPI]

## Typical use

* Choose depth k. For principal diagonalization (`Signed.principal`),
  k=0 suffices. For subprincipal (`Signed.multi`), k=3. For off-diagonal
  bounds choose accordingly.
* Verify `WaveJetOK b k w` for the snapshot time jets
  (e.g. `w := timeJet wc t`). Requires jets through k+1.
* Choose wave level s and use `.model s` (the main diagonalization).
  Its conclusion `WaveModel` includes
  - `GoodFrame` (bounds and symbols for the frame at that level);
  - `DeepSigned` (the generator claims) for the **model**
    wave equation using regularized Weyl quantization.
* For actual equations: `WaveModel.paraGen` (or `trueGen` with
  more regularity) gives `Signed`. The signed generator differs from
  that for the model equation by order ≤ −10.
* For extra accelerations: use `.boost` instead with `ExtraJetOK`
  for each extra symbol jet.
* Use `WaveJetOn`, `ExtraJetOn` on an interval. Get
  `FrameRegular`, including derivation rules for frame maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith

open Ultra Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Regularity assumptions -/

section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stencil fixed, scale b-limited. -/
def ParaCfg.SignLimited (b : Budget) (c : Hy (ParaCfg n)) : Prop :=
  (∃ st : Stencil n, Ev (c.stencil = st)) ∧ c.scale ≲[b] 1

/-- Assumptions enabling standard quantization to gain 2.
No homogeneity required. -/
structure CleanSym (b : Budget) (m : ℝ) (a : Hy (PS n → E)) : Prop where
  ext : ExteriorSym b m a
  jet : HighJet b 1 0 m 1000 a

lemma CleanSym.quant [RequantAPI] [QuantBaseAPI]
    {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {a : Hy (MSym n I J)} (ha : CleanSym b m a) :
    Quant b m 2 a (requant a) true :=
  quant_requant ha.ext ha.jet

variable {I : Type} [Fintype I]

structure SignBase (b : Budget) (w : Hy (WC n I)) : Prop where
  dim : n ≤ 4
  tor : w ≲g[b, torGauge (sob 50000)] 1
  hyp : ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (w.Hyp M)

/-- Regularity on wave coefficients and their time jets at an instant. -/
structure WaveJetOK (b : Budget) (k : ℕ) (w : Hy (ℕ → WC n I)) : Prop where
  base : SignBase b (w 0)
  tor (j : ℕ) (hj : j ≤ k + 1) : w j ≲g[b, torGauge (sob 50000)] 1

/-- Regularity for an extra symbol jet. Use m=1 for displacement and
m=0 for velocity. As in `WC.addRate`, we write the symbol for
displacement as **i** times the given symbol. -/
def ExtraJetOK (b : Budget) (k : ℕ) (m : ℝ) (a : Hy (ℕ → MSym n I I)) : Prop :=
  ∀ j : ℕ, j ≤ k + 1 → CleanSym b m (a j)

structure WaveJetOn (b : Budget) (k : ℕ) (T : Hy (Set ℝ)) (w : Hy (ℝ → ℕ → WC n I)) :
    Prop where
  conn : Ev (IsPreconnected T)
  ok {t : Hy ℝ} (ht : Ev (t ∈ T)) : WaveJetOK b k (w t)
  cont (j : ℕ) (hj : j ≤ k + 1) : Ev (∀ x, ContinuousOn (fun t => w t j x) T)
  deriv (j : ℕ) (hj : j ≤ k) :
    Ev (∀ t ∈ T, ∀ x, HasDerivWithinAt (fun s => w s j x) (w t (j+1) x) T t)

structure ExtraJetOn (b : Budget) (k : ℕ) (m : ℝ) (T : Hy (Set ℝ))
    (a : Hy (ℝ → ℕ → MSym n I I)) : Prop where
  ok {t : Hy ℝ} (ht : Ev (t ∈ T)) : ExtraJetOK b k m (a t)
  cont (j : ℕ) (hj : j ≤ k + 1) :
    Ev (ContinuousOn (fun x => a x.1 j x.2) (T ×ˢ freqExterior n))
  deriv (j : ℕ) (hj : j ≤ k) :
    Ev (∀ t ∈ T, ∀ z ∈ freqExterior n,
      HasDerivWithinAt (fun s => a s j z) (a t (j+1) z) T t)

end

/-! ## Encoder and decoder -/

section
variable {n : ℕ} {I : Type}

/-- Level for one of the two blocks. -/
def signLevel (s : ℝ) (v : Bool) : ℝ := if v then s-1 else s

lemma signLevel_false (s : ℝ) : signLevel s false = s := rfl

lemma signLevel_true (s : ℝ) : signLevel s true = s-1 := rfl

namespace WC
variable (w : WC n I) (s : ℝ)

/-- Encoding symbol (block entry acts as scalar). `v=false` for displacement. -/
def encSym (σ v : Bool) (z : PS n) : ℂ :=
  (freqRad (s - 1/2) z * pol σ / (2 * Real.sqrt (w.H z)) : ℝ) *
    if v then -Complex.I else (w.p (!σ) z : ℂ)

/-- Decoding symbol. -/
def decSym (v σ : Bool) (z : PS n) : ℂ :=
  (freqRad (1/2 - s) z / Real.sqrt (w.H z) : ℝ) *
    if v then -Complex.I * w.p σ z else 1

end WC

variable [Fintype I] [DecidableEq I]

structure GoodFrame (b : Budget) (s : ℝ) (w : Hy (WC n I)) (F : Hy (SignFrame n I)) :
    Prop where
  base : SignBase b w
  qD (σ v : Bool) : Quant b (signLevel s v) 1 (fun z => w.encSym s σ v z • 1)
    (bentry F.D σ v) true
  qE (v σ : Bool) : Quant b (-signLevel s v) 1 (fun z => w.decSym s v σ z • 1)
    (bentry F.E v σ) true
  psDdot (σ v : Bool) : Ps b (signLevel s v) (bentry F.Ddot σ v)
  psEdot (v σ : Bool) : Ps b (-signLevel s v) (bentry F.Edot v σ)

end

/-- Time regularity for both encoder and decoder. -/
structure FrameRegular {n : ℕ} {I : Type} (T : Set ℝ) (F : ℝ → SignFrame n I) : Prop where
  derivD : EntryDerivOn T (fun t => (F t).D) (fun t => (F t).Ddot)
  contDdot : EntryContinuousOn T (fun t => (F t).Ddot)
  derivE : EntryDerivOn T (fun t => (F t).E) (fun t => (F t).Edot)
  contEdot : EntryContinuousOn T (fun t => (F t).Edot)

/-! ## Model generator -/

def rmult {n : ℕ} {I J : Type} [Fintype I] :
    (V n → Matrix J I ℂ) →ₗ[ℂ] FOp n I J :=
  requant ∘ₗ LinearMap.pi (fun z => LinearMap.proj z.1)

namespace WC

variable {n : ℕ} {I : Type} [Fintype I]

/-- Wave generator with regularized Weyl for multiplications. -/
irreducible_def modelGen (w : WC n I) : FOp n (Bool × I) (Bool × I) :=
  gen rmult rmult w

def boostedModel (w : WC n I) (m0 m1 : MSym n I I) : FOp n (Bool × I) (Bool × I) :=
  w.modelGen + accelBoost (requant (Complex.I • m0)) (requant m1)

lemma boostedModel_zero (w : WC n I) : w.boostedModel 0 0 = w.modelGen := by
  simp [boostedModel, accelBoost_zero]

end WC

/-! ## Conclusions -/

section

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- Property of a generator in signed variables. -/
structure Signed (b : Budget) (k : ℕ) (w : Hy (WC n I)) (l : Hy (Bool → MSym n I I))
    (G : Hy (FOp n (Bool × I) (Bool × I))) (full : Bool := false) : Prop where
  jp (σ : Bool) : HighJet b 1 0 1 3 (w.p σ)
  principal : Quant b 1 1 (sdiag fun σ => oscSym (w.p σ)) G full
  multi (hk : 3 ≤ k) : MultiGen b w.p l G full

/-- Further regularity and off-diagonal error estimate
for a model generator in signed variables. -/
structure DeepSigned (b : Budget) (k : ℕ) (w : Hy (WC n I)) (l : Hy (Bool → MSym n I I))
    (G : Hy (FOp n (Bool × I) (Bool × I))) : Prop extends Signed b k w l G true where
  off {σ τ : Bool} (h : σ ≠ τ) : Ps b ((1-k)/2) (bentry G σ τ)

structure WaveModel (b : Budget) (k : ℕ) (s : ℝ) (w w' : Hy (WC n I)) (F : Hy (SignFrame n I)) :
    Prop extends GoodFrame b s w F where
  signed : DeepSigned b k w (w.rate w' s) (F.signed w.modelGen)

structure BoostModel (b : Budget) (k : ℕ) (s : ℝ) (w w' : Hy (WC n I))
    (m0 m1 : Hy (MSym n I I)) (F : Hy (SignFrame n I)) :
    Prop extends GoodFrame b s w F where
  clean0 : CleanSym b 1 m0
  clean1 : CleanSym b 0 m1
  signed : DeepSigned b k w (w.boostedRate w' m0 m1 s)
    (F.signed (w.boostedModel m0 m1))

lemma BoostModel.zero {b : Budget} {k : ℕ} {s : ℝ} {w w' : Hy (WC n I)}
    {F : Hy (SignFrame n I)} (h : BoostModel b k s w w' 0 0 F) :
    WaveModel b k s w w' F :=
  ⟨h.toGoodFrame, by simpa only [WC.boostedRate_zero, WC.boostedModel_zero] using h.signed⟩

namespace Signed

variable {b : Budget} {k : ℕ} {w : Hy (WC n I)} {l : Hy (Bool → MSym n I I)}
variable {G H : Hy (FOp n (Bool × I) (Bool × I))} {full : Bool}

lemma skew [EgBaseAPI] (h : Signed b k w l G full) : SkewGen b G :=
  skewGen_of_multi h.principal h.jp

variable [QuantBaseAPI]

lemma perturb (h : Signed b k w l G full) {m : ℝ}
    (hh : OrdOp b m (H - G)) (hm : m ≤ -(98/100) := by rarith) :
    Signed b k w l H :=
  ⟨h.jp, h.principal.perturb hh (hm.trans (by rarith)), fun hk =>
    (h.multi hk).perturb hh (hm.trans (by rarith))⟩

end Signed

end

/-! ## Symbol and regularity bounds -/

class SignSymbolAPI : Prop where

  cleanSpace {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
      {b : Budget} {f : Hy (V n → E)} (hn : n ≤ 4)
      (hf : f ≲g[b, torGauge (sob 50000)] 1) :
    CleanSym b 0 (fun z => f z.1)

  symbSpace {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
      {b : Budget} {f : Hy (V n → E)} (hf : ∀ t : ℝ, f ≲g[b, torGauge (sob t)] 1) :
    Symb b 1 0 0 (fun z => f z.1)

  cleanD {n : ℕ} {I : Type} [Fintype I] {b : Budget} {w : Hy (WC n I)} (hw : SignBase b w) :
    CleanSym b 1 w.D

  cleanH {n : ℕ} {I : Type} [Fintype I] {b : Budget} {w : Hy (WC n I)} (hw : SignBase b w) :
    CleanSym b 1 w.H

  cleanHRpow {n : ℕ} {I : Type} [Fintype I] {b : Budget} {w : Hy (WC n I)} (hw : SignBase b w) (r : ℝ) :
    CleanSym b r (fun z => w.H z ^ r)

  cleanP {n : ℕ} {I : Type} [Fintype I] {b : Budget} {w : Hy (WC n I)} (hw : SignBase b w) (σ : Bool) :
    CleanSym b 1 (w.p σ)

  cleanEnc {n : ℕ} {I : Type} [Fintype I] {b : Budget} {w : Hy (WC n I)}
      (hw : SignBase b w) (s : ℝ) (σ v : Bool) :
    CleanSym b (signLevel s v) (w.encSym s σ v)

  cleanDec {n : ℕ} {I : Type} [Fintype I] {b : Budget} {w : Hy (WC n I)}
      (hw : SignBase b w) (s : ℝ) (v σ : Bool) :
    CleanSym b (-signLevel s v) (w.decSym s v σ)

  cleanRayRate {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {w w' : Hy (WC n I)} (hw : SignBase b w)
      (hw' : w' ≲g[b, torGauge (sob 50000)] 1) (σ : Bool) :
    CleanSym b 0 (w.rayRate w' σ)

  cleanRate {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {w w' : Hy (WC n I)} (hw : SignBase b w)
      (hw' : w' ≲g[b, torGauge (sob 50000)] 1) (s : ℝ) (σ : Bool) :
    CleanSym b 0 (w.rate w' s σ)

  cleanAddRate {n : ℕ} {I : Type} [Fintype I]
      {b : Budget} {w : Hy (WC n I)} {m0 m1 : Hy (MSym n I I)}
      (hw : SignBase b w) (h0 : CleanSym b 1 m0) (h1 : CleanSym b 0 m1)
      (σ : Bool) :
    CleanSym b 0 (w.addRate m0 m1 σ)

  quant_rmult {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {f : Hy (V n → Matrix J I ℂ)}
      (hn : n ≤ 4) (hf : f ≲g[b, torGauge (sob 50000)] 1) :
    Quant b 0 35 (fun z => f z.1) (rmult f) true

  quant_vmulOp {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {f : Hy (V n → Matrix J I ℂ)}
      (hf : ∀ t : ℝ, f ≲g[b, torGauge (sob t)] 1)
      (g : ℝ) (hg : 0 ≤ g := by rarith) :
    Quant b 0 g (fun z => f z.1) (vmulOp f) true

  cleanZero {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {m : ℝ} : CleanSym (n := n) (E := E) b m 0

  boostedModel_cont {n : ℕ} {I : Type} [Fintype I]
      {b : Budget} {k : ℕ} {T : Hy (Set ℝ)} {w : Hy (ℝ → ℕ → WC n I)}
      {m0 m1 : Hy (ℝ → ℕ → MSym n I I)}
      (hw : WaveJetOn b k T w)
      (h0 : ExtraJetOn b k 1 T m0) (h1 : ExtraJetOn b k 0 T m1) :
    Ev (EntryContinuousOn T (fun t => (w t 0).boostedModel (m0 t 0) (m1 t 0)))

export SignSymbolAPI (cleanSpace symbSpace cleanZero quant_rmult quant_vmulOp)

namespace SignBase
export SignSymbolAPI (cleanD cleanH cleanHRpow cleanP cleanEnc cleanDec
  cleanRayRate cleanRate cleanAddRate)
end SignBase

namespace WaveJetOn
export SignSymbolAPI (boostedModel_cont)
end WaveJetOn

/-! ## Frame bounds -/

class SignFrameAPI : Prop where

  bdD {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      (hF : GoodFrame b s w F) (r : ℝ) :
    OBd b (waveWt (r+s)) (vsob r) F.D 1

  bdE {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      (hF : GoodFrame b s w F) (r : ℝ) :
    OBd b (vsob r) (waveWt (r+s)) F.E 1

  bdDdot {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      (hF : GoodFrame b s w F) (r : ℝ) :
    OBd b (waveWt (r+s)) (vsob r) F.Ddot 1

  bdEdot {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      (hF : GoodFrame b s w F) (r : ℝ) :
    OBd b (vsob r) (waveWt (r+s)) F.Edot 1

  /-- Conjugate a mask by corresponding sign frames. -/
  maskOn {n : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      {u : Hy (WC n J)} {F' : Hy (SignFrame n J)}
      {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {m g : ℝ} {full : Bool}
      (hF : GoodFrame b s w F) (hF' : GoodFrame b s u F')
      (he : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z ≠ 0 → w.a z.1 = u.a z.1))
      (ha : Quant b m g a A full) (hg : g ≤ 99/100 := by rarith) :
    Quant b m g (sdiag fun _ => a)
      (F'.D ∘ₗ (bdiag fun _ => A) ∘ₗ F.E) full

  /-- Add accelerations to a generator already compared to
  the model without extra accelerations. -/
  diffBoost {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {k : ℕ} {s : ℝ} {w w' : Hy (WC n I)} {F : Hy (SignFrame n I)}
      {m0 m1 : Hy (MSym n I I)} {G : Hy (FOp n (Bool × I) (Bool × I))}
      {A B : Hy (FOp n I I)} {r : ℝ}
      (h : BoostModel b k s w w' m0 m1 F)
      (hG : OrdOp b r (F.signed G - F.signed w.modelGen))
      (hA : Quant b 1 (98/100) (Complex.I • m0) A)
      (hB : Quant b 0 (98/100) m1 B)
      (hr : r ≤ -(98/100) := by rarith) :
    OrdOp b (-(98/100)) (F.signed (G + accelBoost A B) - F.signed (w.boostedModel m0 m1))

namespace GoodFrame
export SignFrameAPI (bdD bdE bdDdot bdEdot maskOn)
end GoodFrame

namespace BoostModel
export SignFrameAPI (diffBoost)
end BoostModel

/-! ## Comparing actual and model equations -/

class SignCompareAPI : Prop where

  ord_pmul_sub_rmult {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {f : Hy (V n → Matrix J I ℂ)} {c : Hy (ParaCfg n)}
      (hc : ParaCfg.SignLimited b c) (hn : n ≤ 4) (hf : f ≲g[b, torGauge (sob 50000)] 1) :
    OrdOp b (-20) (c.pmul f - rmult f)

  diffPara {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      (hF : GoodFrame b s w F) {c d : Hy (ParaCfg n)}
      (hc : ParaCfg.SignLimited b c) (hd : ParaCfg.SignLimited b d) :
    OrdOp b (-10) (F.signed (w.paraGen c d) - F.signed w.modelGen)

  diffTrue {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
      (hF : GoodFrame b s w F)
      (hall : ∀ r : ℝ, w ≲g[b, torGauge (sob r)] 1) :
    OrdOp b (-10) (F.signed w.trueGen - F.signed w.modelGen)

export SignCompareAPI (ord_pmul_sub_rmult)

namespace GoodFrame
export SignCompareAPI (diffPara diffTrue)
end GoodFrame

/-! ## Obtaining time jets from joint regularity -/

class SignRegionAPI : Prop where

  limited {I : Type} [Fintype I]
      {T S : Set ℝ} {w : ℝ → WC 3 I} {k : ℕ}
      (hw : WC.Region T k w) (hS : IsCompact S) (hs : S ⊆ T) (b : Budget) :
    WC.Limited b S k w

  torAt {I : Type} [Fintype I]
      {b : Budget} {S : Hy (Set ℝ)} {w : Hy (ℝ → WC 3 I)} {k : ℕ}
      (hw : WC.Limited b S k w)
      {t : Hy ℝ} (ht : Ev (t ∈ S)) (hp : Ev (TPer (w t)))
      (r : ℝ) (hr : r + 100 ≤ k) (hk : 100 ≤ k) :
    w t ≲g[b, torGauge (sob r)] 1

  waveJetOn {I : Type} [Fintype I]
      {b : Budget} {S T : Hy (Set ℝ)} {w : Hy (ℝ → WC 3 I)} {m r : ℕ}
      (hw : WC.Limited b S m w) (hr : Ev (WC.Region T r w)) (hs : Ev (S ⊆ T))
      (hc : Ev (IsPreconnected S))
      (k : ℕ) (hk : k + 51000 ≤ m) :
    WaveJetOn b k S (timeJet w)

  pathC1 {I : Type} [Fintype I]
      {b : Budget} {S T : Hy (Set ℝ)} {w : Hy (ℝ → WC 3 I)} {k j : ℕ}
      (hw : WC.Limited b S k w) (hj : Ev (WC.Region T j w)) (hs : Ev (S ⊆ T))
      (r : ℝ) (hr : r + 100 ≤ k) (hk : 100 ≤ k) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (WC.PathC1 S r M w (Ground.dt w))

  hyp_near {I J : Type} [Fintype I]
      {b : Budget} {S : Hy (Set ℝ)} {u : Hy (ℝ → WC 3 I)} {k : ℕ}
      (hu : WC.Limited b S k u)
      {t : Hy ℝ} (ht : Ev (t ∈ S)) {w : Hy (WC 3 J)}
      (hsymm : Ev (∀ x, (w.a x).IsSymm)) (htime : Ev (∀ x, w.a x 0 0 = -1))
      (ha : ∀ x : Hy (V 3), ‖w.a x - (u t).a x‖ ≺[b] 1) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (w.Hyp M)

  /-- At frequencies comparable to 1, symbol Lipschitz bounds with
  no size condition on derivatives of the perturbed field. -/
  symbol_diff {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {S : Hy (Set ℝ)} {u w : Hy (ℝ → WC 3 I)}
      (hu : WC.Limited b S 1 u)
      {t : Hy ℝ} {z : Hy (PS 3)} (ht : Ev (t ∈ S)) (hz : ‖z.2‖ ≐[b] 1)
      (hw : Ev (ContDiffAt ℝ 1 (Ground.uncurry w) (tx t z.1)))
      (ha : ‖(w t).a z.1 - (u t).a z.1‖ ≺[b] 1)
      (s : ℝ) (σ : Bool) :
    let d0 : Hy ℝ := ‖(w t).a z.1 - (u t).a z.1‖
    let d1 : Hy ℝ :=
      ‖fderiv ℝ (Ground.uncurry fun r => (w r).a) (tx t z.1) -
        fderiv ℝ (Ground.uncurry fun r => (u r).a) (tx t z.1)‖
    (w t).H z ≐[b] 1 ∧ (u t).H z ≐[b] 1 ∧
    |(w t).H z - (u t).H z| + |(w t).p σ z - (u t).p σ z| ≲[b] d0 ∧
    ‖hamVF ((w t).p σ) z - hamVF ((u t).p σ) z‖ ≲[b] d0 + d1 ∧
    ‖(w t).rate (Ground.dt w t) s σ z - (u t).rate (Ground.dt u t) s σ z‖
      ≲[b] d0 + d1 + ‖(w t).b z.1 - (u t).b z.1‖

namespace WC.Region
export SignRegionAPI (limited)
end WC.Region

namespace WC.Limited
export SignRegionAPI (torAt waveJetOn pathC1 hyp_near symbol_diff)
end WC.Limited

class SignStaticAPI : Prop extends SignSymbolAPI, SignFrameAPI, SignCompareAPI, SignRegionAPI

/-! ## The diagonalization -/

class SignAPI [SignChoice] : Prop where

  /-- Exact frame reducing the generator at snapshot time. -/
  boost {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {k : ℕ} {w : Hy (ℕ → WC n I)} {m0 m1 : Hy (ℕ → MSym n I I)}
      (hw : WaveJetOK b k w) (h0 : ExtraJetOK b k 1 m0) (h1 : ExtraJetOK b k 0 m1)
      (s : ℝ) :
    BoostModel b k s (w 0) (w 1) (m0 0) (m1 0) (jetBoostFrame k s w m0 m1)

  /-- Frame regularity on an interval. -/
  boost_regular {n : ℕ} {I : Type} [Fintype I]
      {b : Budget} {k : ℕ} {T : Hy (Set ℝ)} {w : Hy (ℝ → ℕ → WC n I)}
      {m0 m1 : Hy (ℝ → ℕ → MSym n I I)}
      (hw : WaveJetOn b k T w) (h0 : ExtraJetOn b k 1 T m0) (h1 : ExtraJetOn b k 0 T m1)
      (s : ℝ) :
    Ev (FrameRegular T (fun t => jetBoostFrame k s (w t) (m0 t) (m1 t)))

namespace WaveJetOK
export SignAPI (boost)
end WaveJetOK

namespace WaveJetOn
export SignAPI (boost_regular)
end WaveJetOn

/-! ## Using the result -/

section
variable {n : ℕ} {I : Type} [Fintype I] {b : Budget} {k : ℕ}

lemma ExtraJetOK.zero [SignSymbolAPI] {m : ℝ} :
    ExtraJetOK (n := n) (I := I) b k m 0 :=
  fun _ _ => cleanZero

lemma ExtraJetOn.zero [SignSymbolAPI] {m : ℝ} {T : Hy (Set ℝ)} :
    ExtraJetOn (n := n) (I := I) b k m T 0 where
  ok _ := ExtraJetOK.zero
  cont _ _ := .of_forall continuousOn_const
  deriv _ _ := .of_forall (fun _ _ _ _ => hasDerivWithinAt_const ..)

variable [SignChoice] [SignAPI] [SignSymbolAPI]

lemma WaveJetOK.model [DecidableEq I] {w : Hy (ℕ → WC n I)}
    (hw : WaveJetOK b k w) (s : ℝ) :
    WaveModel b k s (w 0) (w 1) (jetWaveFrame k s w) :=
  (hw.boost ExtraJetOK.zero ExtraJetOK.zero s).zero

lemma WaveJetOn.regular {T : Hy (Set ℝ)} {w : Hy (ℝ → ℕ → WC n I)}
    (hw : WaveJetOn b k T w) (s : ℝ) :
    Ev (FrameRegular T (fun t => jetWaveFrame k s (w t))) :=
  hw.boost_regular ExtraJetOn.zero ExtraJetOn.zero s

end

lemma WaveJetOn.modelGen_cont {n : ℕ} {I : Type} [Fintype I] {b : Budget} {k : ℕ}
    {T : Hy (Set ℝ)} {w : Hy (ℝ → ℕ → WC n I)}
    [SignSymbolAPI] (hw : WaveJetOn b k T w) :
    Ev (EntryContinuousOn T (fun t => (w t 0).modelGen)) := by
  have h := hw.boostedModel_cont ExtraJetOn.zero ExtraJetOn.zero
  simpa only [Pi.zero_apply, WC.boostedModel_zero] using h

lemma ParaCfg.SignLimited.standard {n : ℕ} (c : ParaCfg n) (b : Budget) :
    ParaCfg.SignLimited b c :=
  ⟨⟨c.stencil, .of_forall rfl⟩, b.of_bound (.const _)⟩

lemma GoodFrame.mask [SignFrameAPI]
    {n : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b : Budget} {s : ℝ} {w : Hy (WC n I)} {F : Hy (SignFrame n I)}
    {u : Hy (WC n J)} {F' : Hy (SignFrame n J)}
    {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {m g : ℝ} {full : Bool}
    (hF : GoodFrame b s w F) (hF' : GoodFrame b s u F') (he : Ev (w.a = u.a))
    (ha : Quant b m g a A full) (hg : g ≤ 99/100 := by rarith) :
    Quant b m g (sdiag fun _ => a)
      (F'.D ∘ₗ (bdiag fun _ => A) ∘ₗ F.E) full :=
  hF.maskOn hF' (fun _ _ => he.mono fun h _ => congrFun h _) ha hg

section

variable [SignCompareAPI] [QuantBaseAPI]

lemma quant_pmul {n : ℕ} {I J : Type} [Fintype I] [Fintype J] [SignSymbolAPI]
    {b : Budget} {f : Hy (V n → Matrix J I ℂ)} {c : Hy (ParaCfg n)}
    (hc : ParaCfg.SignLimited b c) (hn : n ≤ 4) (hf : f ≲g[b, torGauge (sob 50000)] 1) :
    Quant b 0 20 (fun z => f z.1) (c.pmul f) :=
  ((quant_rmult hn hf).gain 20).perturb (ord_pmul_sub_rmult hc hn hf)

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {b : Budget} {k : ℕ} {s : ℝ}
variable {w w' : Hy (WC n I)} {F : Hy (SignFrame n I)} {c d : Hy (ParaCfg n)}

lemma WaveModel.paraGen (h : WaveModel b k s w w' F)
    (hc : ParaCfg.SignLimited b c) (hd : ParaCfg.SignLimited b d) :
    Signed b k w (w.rate w' s) (F.signed (w.paraGen c d)) :=
  h.signed.perturb (h.diffPara hc hd)

lemma WaveModel.trueGen (h : WaveModel b k s w w' F)
    (hall : ∀ r : ℝ, w ≲g[b, torGauge (sob r)] 1) :
    Signed b k w (w.rate w' s) (F.signed w.trueGen) :=
  h.signed.perturb (h.diffTrue hall)

variable [SignFrameAPI] {m0 m1 : Hy (MSym n I I)} {A B : Hy (FOp n I I)}

lemma BoostModel.paraGen (h : BoostModel b k s w w' m0 m1 F)
    (hc : ParaCfg.SignLimited b c) (hd : ParaCfg.SignLimited b d)
    (hA : Quant b 1 (98/100) (Complex.I • m0) A)
    (hB : Quant b 0 (98/100) m1 B) :
    Signed b k w (w.boostedRate w' m0 m1 s) (F.signed (w.paraGen c d + accelBoost A B)) :=
  h.signed.perturb (h.diffBoost (h.diffPara hc hd) hA hB)

lemma BoostModel.trueGen (h : BoostModel b k s w w' m0 m1 F)
    (hall : ∀ r : ℝ, w ≲g[b, torGauge (sob r)] 1)
    (hA : Quant b 1 (98/100) (Complex.I • m0) A)
    (hB : Quant b 0 (98/100) m1 B) :
    Signed b k w (w.boostedRate w' m0 m1 s) (F.signed (w.trueGen + accelBoost A B)) :=
  h.signed.perturb (h.diffBoost (h.diffTrue hall) hA hB)

end

/-! ## Change of frame -/

namespace WC

variable {n : ℕ} {I J : Type} {w : WC n I} {u : WC n J} {z : PS n}

lemma D_congr (h : w.a z.1 = u.a z.1) : w.D z = u.D z := by
  unfold D d; rw [h]

lemma H_congr (h : w.a z.1 = u.a z.1) : w.H z = u.H z := by
  simp only [H, Hsq, D_congr h, c, h]

lemma p_congr (h : w.a z.1 = u.a z.1) (σ) : w.p σ z = u.p σ z := by
  rw [p, p, D_congr h, H_congr h]

lemma encSym_congr (h : w.a z.1 = u.a z.1) (s σ v) :
    w.encSym s σ v z = u.encSym s σ v z := by
  rw [encSym, encSym, H_congr h, p_congr h]

lemma decSym_congr (h : w.a z.1 = u.a z.1) (s v σ) :
    w.decSym s v σ z = u.decSym s v σ z := by
  rw [decSym, decSym, H_congr h, p_congr h]

end WC

namespace GoodFrame

variable [QuantBaseAPI]
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {b : Budget} {s : ℝ}
variable {w u : Hy (WC n I)} {F F' : Hy (SignFrame n I)}

lemma diffD (hF : GoodFrame b s w F) (hF' : GoodFrame b s u F')
    (he : Ev (w.a = u.a)) (σ v : Bool) :
    Ps b (signLevel s v - 1) (bentry (F'.D - F.D) σ v) := by
  simp only [bentry_sub]
  apply Quant.psZero
  exact ((hF'.qD σ v).sub (hF.qD σ v)).congrHigh fun z _ => he.mono fun h => by
    simp only [Pi.sub_apply, WC.encSym_congr (z := z) (congrFun h _), sub_self, Pi.zero_apply]

lemma diffE (hF : GoodFrame b s w F) (hF' : GoodFrame b s u F')
    (he : Ev (w.a = u.a)) (v σ : Bool) :
    Ps b (-signLevel s v - 1) (bentry (F'.E - F.E) v σ) := by
  simp only [bentry_sub]
  apply Quant.psZero
  exact ((hF'.qE v σ).sub (hF.qE v σ)).congrHigh fun z _ => he.mono fun h => by
    simp only [Pi.sub_apply, WC.decSym_congr (z := z) (congrFun h _), sub_self, Pi.zero_apply]

/-- Transition at a seam. -/
lemma seam [QuantCompAPI] [QuantMoreAPI]
    (hF : GoodFrame b s w F) (hF' : GoodFrame b s u F') (he : Ev (w.a = u.a)) :
    Ps b (-1) (F'.D ∘ₗ F.E - LinearMap.id) := by
  suffices h : Ps b (-1) ((F'.D - F.D) ∘ₗ F.E) by
    simpa only [LinearMap.sub_comp, SignFrame.DE] using h
  apply Ps.ofBlocks
  intro σ τ
  simp only [bentry_comp]
  exact Ps.sum (fun v _ => ((hF.diffD hF' he σ v).comp (hF.qE v τ).ps).order)

end GoodFrame

/-! ## Periodicity -/

section

variable {P : ℝ}

lemma timeJet_periodic {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → X → E} (h : Function.Periodic u P) : Function.Periodic (timeJet u) P := by
  intro t
  funext j x
  induction j generalizing t with
  | zero => exact congrFun (h t) x
  | succ j ih =>
      rw [timeJet_succ, timeJet_succ, deriv, deriv, ← fderiv_comp_add_right]
      rw [funext ih]

variable {n : ℕ} {I : Type} [Fintype I] [SignChoice]
variable {w : ℝ → WC n I} {m0 m1 : ℝ → MSym n I I}

lemma boostFrame_periodic (hw : Function.Periodic w P)
    (h0 : Function.Periodic m0 P) (h1 : Function.Periodic m1 P)
    (k : ℕ) (s : ℝ) : Function.Periodic (boostFrame k s w m0 m1) P := fun t => by
  rw [boostFrame, boostFrame, timeJet_periodic hw, timeJet_periodic h0, timeJet_periodic h1]

lemma waveFrame_periodic (hw : Function.Periodic w P)
    (k : ℕ) (s : ℝ) : Function.Periodic (waveFrame k s w) P := fun t => by
  rw [waveFrame, waveFrame, timeJet_periodic hw]

end

/-! ## Restriction -/

section

variable {n : ℕ} {I : Type} [Fintype I] {b : Budget} {k l : ℕ}

lemma WaveJetOK.of_le {w : Hy (ℕ → WC n I)} (h : WaveJetOK b k w)
    (hl : l ≤ k) : WaveJetOK b l w :=
  ⟨h.base, fun j hj => h.tor j (hj.trans (Nat.succ_le_succ hl))⟩

variable {w : Hy (ℝ → ℕ → WC n I)} {T S : Hy (Set ℝ)}

lemma WaveJetOn.of_le (h : WaveJetOn b k T w) (hl : l ≤ k) : WaveJetOn b l T w :=
  ⟨h.conn, fun ht => (h.ok ht).of_le hl,
   fun j hj => h.cont j (hj.trans (Nat.succ_le_succ hl)),
   fun j hj => h.deriv j (hj.trans hl)⟩

lemma WaveJetOn.restrict (h : WaveJetOn b k T w) (hs : Ev (S ⊆ T))
    (hc : Ev (IsPreconnected S)) :
    WaveJetOn b k S w where
  conn := hc
  ok ht := h.ok ((hs.and ht).mono fun hh => hh.1 hh.2)
  cont j hj := ((h.cont j hj).and hs).mono fun hh x => (hh.1 x).mono hh.2
  deriv j hj := ((h.deriv j hj).and hs).mono fun hh t ht x =>
    (hh.1 t (hh.2 ht) x).mono hh.2

variable {m : ℝ}

lemma ExtraJetOK.of_le {a : Hy (ℕ → MSym n I I)} (h : ExtraJetOK b k m a)
    (hl : l ≤ k) : ExtraJetOK b l m a :=
  fun j hj => h j (hj.trans (Nat.succ_le_succ hl))

variable {a : Hy (ℝ → ℕ → MSym n I I)}

lemma ExtraJetOn.of_le (h : ExtraJetOn b k m T a) (hl : l ≤ k) : ExtraJetOn b l m T a :=
  ⟨fun ht => (h.ok ht).of_le hl,
   fun j hj => h.cont j (hj.trans (Nat.succ_le_succ hl)),
   fun j hj => h.deriv j (hj.trans hl)⟩

lemma ExtraJetOn.restrict (h : ExtraJetOn b k m T a) (hs : Ev (S ⊆ T)) :
    ExtraJetOn b k m S a where
  ok ht := h.ok ((hs.and ht).mono fun hh => hh.1 hh.2)
  cont j hj := ((h.cont j hj).and hs).mono fun hh => hh.1.mono (prod_mono hh.2 (Subset.refl _))
  deriv j hj := ((h.deriv j hj).and hs).mono fun hh t ht z hz =>
    (hh.1 t (hh.2 ht) z hz).mono hh.2

end

lemma FrameRegular.restrict {n : ℕ} {I : Type} {S T : Set ℝ} {F : ℝ → SignFrame n I}
    (h : FrameRegular T F) (hs : S ⊆ T) : FrameRegular S F :=
  ⟨h.derivD.mono hs, h.contDdot.mono hs, h.derivE.mono hs, h.contEdot.mono hs⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
