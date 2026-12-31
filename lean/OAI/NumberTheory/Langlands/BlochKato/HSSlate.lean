module

public import OAI.NumberTheory.Langlands.BlochKato.Lottery
public import OAI.NumberTheory.Langlands.BlochKato.HS.Guard
public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI

/-!
# Slates: transverse pullback API

Theorem interface for `sw:X7`, `sr:19` and the upper inequality
for `sr:41`. Here extended to independent mixtures, to simplify
the upper SR pressure argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter Section
open scoped Topology NNReal

variable {D : DivSys} {F : Fam D} {H : Type} {L : Bool → Lottery}

/-- Models indexed by an independent pair of lotteries. -/
structure Slate (F : Fam D) (L : Bool → Lottery) where
  model : (L false).prod (L true) → F.Model

namespace Slate

abbrev keys (L : Bool → Lottery) := (L false).prod (L true)

variable (S : Slate F L)

/-- Decoupled in axis degrees. -/
structure Decoupled : Prop where
  h ⦃p q⦄ : p.1 = q.1 → (S.model p).axis false = (S.model q).axis false
  v ⦃p q⦄ : p.2 = q.2 → (S.model p).axis true = (S.model q).axis true

def axis (i : Bool) : Degree F.Generic :=
  ∑ k : keys L, ((keys L).w k).toNNReal • (S.model k).axis i

def pair := (S.axis false).pairWith (S.axis true)

def chi : ℝ := (keys L).avg fun k => (S.model k).chi.toReal

end Slate

variable [NormedAddCommGroup H]

/-- Spectral energy datum at grid level: prefix readings d
(Differences only, regular cuts only). r at each key typically
χ plus ordinary spectral energy; c includes any tilt cost; d
may use a Hilbert product including weighted exceptional sensors.
-/
def Slate.Records (S : Slate F L) (d : F.Generic → H) (c : ℝ) : Prop :=
  ∃ r : keys L → F.Generic → F.Generic → ℝ,
    (∀ k, (S.model k).Reserve (r k)) ∧
    ∀ ⦃n⦄ (C : FlagChain F.Generic n), (∀ i, F.Regular (C.cut i)) →
      c + (∑ i, ‖d (C.hi i) - d (C.lo i)‖ ^ 2 / C.mass i) / 2 ≤
        (keys L).avg (fun k => ∑ i, r k (C.lo i) (C.hi i))

variable [InnerProductSpace ℝ H]

namespace Section.Fam

variable (F)

/-- Point on a regular chain. -/
def Trial (x : Score2 F.Generic) : Prop :=
  ∃ (n : ℕ) (C : FlagChain F.Generic n) (s : Fin n → ℝ),
    (∀ i, F.Regular (C.cut i)) ∧ Antitone s ∧ x = C.point s

/-- Convergence with degree values. -/
structure Enters {ι : Type} (u : ι → Score2 F.Generic) (l : Filter ι)
    (x : Score2 F.Generic) : Prop where
  mem : x ∈ F.free.pair.dom
  event : ∀ᶠ i in l, u i ∈ F.free.pair.dom
  lim : Tendsto u l (𝓝 x)
  values (j) : Tendsto (fun i => (F.free.axis j).potential (u i)) l
    (𝓝 ((F.free.axis j).potential x))

/-- Linear readings on trials with continuous extension
(in graph topology). -/
structure Response (d : F.Generic → H) (w : Score2 F.Generic → H) : Prop where
  point {n} (C : FlagChain F.Generic n) (hc : ∀ i, F.Regular (C.cut i))
      {s} (hs : Antitone s) :
    w (C.point s) = ∑ i, s i • (d (C.hi i) - d (C.lo i))
  tendsto {ι u} {l : Filter ι} {x} : F.Enters u l x →
    Tendsto (fun i => w (u i)) l (𝓝 (w x))

/-- Canonical when a response exists and on the joint domain. -/
def lift (d : F.Generic → H) : Score2 F.Generic → H :=
  Classical.epsilon (F.Response d)

/-- Regular-chain approximation lemmas. -/
structure TrialFacts : Prop where
  trial_mem {x} : F.Trial x → x ∈ F.free.pair.dom
  approx (x : Score2 F.Generic) :
    ∃ u : ℕ → Score2 F.Generic, (∀ n, F.Trial (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      ∀ j, x ∈ (F.free.axis j).potential.dom →
        Tendsto (fun n => (F.free.axis j).potential (u n)) atTop
          (𝓝 ((F.free.axis j).potential x))

end Section.Fam


namespace Slate

structure Projection (S : Slate F L) : Prop where
  pot_dom (i) : (S.axis i).potential.dom = (F.free.axis i).potential.dom
  pot_eq (i) {x} (hx : x ∈ (F.free.axis i).potential.dom) :
    (S.axis i).potential x =
      (keys L).avg (fun k => ((S.model k).axis i).potential x)

  lip (i) : ∃ C : ℝ, ∀ x ∈ (F.free.axis i).potential.dom,
    ∀ y ∈ (F.free.axis i).potential.dom,
      ((S.axis i).potential x - (F.free.axis i).potential x) -
        ((S.axis i).potential y - (F.free.axis i).potential y) ≤ C * dist x y
  reserve (h : S.Decoupled) (hf : ∀ k, (S.model k).FiniteChi) :
    S.pair.HasReserve S.chi

structure Pullback (S : Slate F L) (d : F.Generic → H) (c : ℝ) : Prop where
  response : F.Response d (F.lift d)
  trace : HS.Trace S.pair (F.lift d) c
  guard : HS.Guard S.pair (F.lift d) c

class API : Prop where
  trialFacts {D : DivSys} (F : Fam D) [F.Sound] : F.TrialFacts
  projection {D : DivSys} {F : Fam D} [F.Sound] {L} (S : Slate F L) : S.Projection
  pull {D : DivSys} {F : Fam D} [F.Sound] {L} {S : Slate F L}
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {d : F.Generic → H} {c : ℝ} (h : S.Decoupled) (hr : S.Records d c) :
    S.Pullback d c

export API (projection)

variable [F.Sound] [API]

theorem Records.pull [CompleteSpace H] {S : Slate F L} {d : F.Generic → H} {c : ℝ}
    (hr : S.Records d c) (h : S.Decoupled) : S.Pullback d c :=
  API.pull h hr

end Slate

namespace Section.Fam

export Slate.API (trialFacts)


theorem TrialFacts.approach (hf : F.TrialFacts) {x} (hx : x ∈ F.free.pair.dom) :
    ∃ u : ℕ → Score2 F.Generic, (∀ n, F.Trial (u n)) ∧ F.Enters u atTop x := by
  obtain ⟨u, hut, hux, hv⟩ := hf.approx x
  refine ⟨u, hut, hx, .of_forall fun i => hf.trial_mem (hut i), hux, fun j => hv j ?_⟩
  cases j
  · exact hx.1
  · exact hx.2

variable {d : F.Generic → H} {w w' : Score2 F.Generic → H}

theorem Response.unique (hw : F.Response d w) (hw' : F.Response d w')
    (hf : F.TrialFacts) : Set.EqOn w w' F.free.pair.dom := by
  intro x hx
  obtain ⟨u, hut, hu⟩ := hf.approach hx
  refine tendsto_nhds_unique (hw.tendsto hu) ((hw'.tendsto hu).congr (fun i => ?_))
  obtain ⟨_, C, s, hc, hs, hi⟩ := hut i
  rw [hi, hw.point C hc hs, hw'.point C hc hs]

theorem Response.lift (hw : F.Response d w) : F.Response d (F.lift d) :=
  Classical.epsilon_spec ⟨w,hw⟩

variable [F.Sound] [Slate.API]

theorem Trial.mem {x} (hx : F.Trial x) : x ∈ F.free.pair.dom :=
  F.trialFacts.trial_mem hx

theorem Response.eq_lift (hw : F.Response d w) :
    Set.EqOn w (F.lift d) F.free.pair.dom :=
  hw.unique hw.lift F.trialFacts

end Section.Fam

namespace Slate

variable {S : Slate F L}

theorem Projection.dom (h : S.Projection) : S.pair.dom = F.free.pair.dom :=
  congrArg₂ (· ∩ ·) (h.pot_dom false) (h.pot_dom true)

theorem Projection.tendsto_iff (h : S.Projection)
    {ι : Type*} {u : ι → Score2 F.Generic} {l : Filter ι} {x}
    (hu : Tendsto u l (𝓝 x))
    {i} (hx : x ∈ (F.free.axis i).potential.dom)
    (he : ∀ᶠ t in l, u t ∈ (F.free.axis i).potential.dom) :
    Tendsto (fun t => (S.axis i).potential (u t)) l (𝓝 ((S.axis i).potential x)) ↔
    Tendsto (fun t => (F.free.axis i).potential (u t)) l (𝓝 ((F.free.axis i).potential x)) := by
  let f z := (S.axis i).potential z - (F.free.axis i).potential z
  have hf : Tendsto (fun t => f (u t)) l (𝓝 (f x)) := by
    obtain ⟨C,hC⟩ := h.lip i
    rw [tendsto_iff_dist_tendsto_zero]
    have hm := (tendsto_iff_dist_tendsto_zero.mp hu).const_mul C
    rw [mul_zero] at hm
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hm
    filter_upwards [he] with t ht
    rw [Real.dist_eq, abs_le]
    exact ⟨by rw [neg_le, neg_sub, dist_comm]; exact hC x hx _ ht, hC _ ht x hx⟩
  constructor
  · intro hv; simpa [f] using hv.sub hf
  · intro hv; simpa [f] using hf.add hv

end Slate
end OAI.NumberTheory.Langlands.BlochKato
