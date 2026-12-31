module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Bid
public import OAI.NumberTheory.Langlands.BlochKato.SW.Snap
public import OAI.NumberTheory.Langlands.BlochKato.SW.Soft

/-!
# One prime's tilt and bid

The desk depends on a phase measure varying along the width index. We
consider trades (at a mesh) with vector bids in return for payments.
Payouts recoverable on all sufficiently refined meshes form a directed
family, to which the snap lemma applies.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Lab Filter MeasureTheory

/-! "Eventually" meshes containing any fixed finite list of rays. -/

def meshOf (s : Finset ℝ) : Mesh := ⟨s.filter (0 < ·), by simp⟩

def meshes : Filter Mesh := atTop.map meshOf

instance : meshes.NeBot := by unfold meshes; infer_instance

lemma mem_meshes (f : Fork) : ∀ᶠ m in meshes, f.Both m := by
  change ∀ᶠ s in atTop, ∀ i, f.ray i ∈ (meshOf s).rays
  rw [eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop ({f.ray i} : Finset ℝ)] with s hs
  exact Finset.mem_filter.mpr ⟨hs (Finset.mem_singleton_self _), f.ray_pos i⟩

variable {K : Type} {X : K → Type} [∀ k, MeasurableSpace (X k)]

/-- At each width and phase: ordinary beams, factors on actual ray
lengths, reaction tests and ordinary pull response. `read` returns
an increment, with zero at the base. -/
structure Desk (U : UFrame K) (μ : ∀ k, Measure (X k)) (A : K → Lab finiteKit) (V : Type) where
  rate : K → Lab finiteKit → ℝ
  base : ∀ k, X k → Beam → Tone (A k)
  mul : ∀ k, X k → Beam → ℝ → ℝ
  read : ∀ k, X k → ℝ → Tone (A k) → V → ℝ
  pull : ℝ → ∀ k, X k → V

variable {U : UFrame K} {μ : ∀ k, Measure (X k)} {A : K → Lab finiteKit}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Desk

variable (D : Desk U μ A V)

def Rated (r : ℝ) (t : ∀ k, X k → Tone (A k)) (R : ∀ k, X k → V) :=
  U.Rates μ (fun v k x => D.read k x r (t k x) v) R

structure Good : Prop where
  pull (r) : 0 < r → Calm (D.pull r)
  null (r) : 0 < r → D.Rated r 0 0

structure Trade (_D : Desk U μ A V) (m : Mesh) where
  active : ∀ k, Set (X k)
  twice : ∀ k, X k → ℝ
  target : m.Index → ∀ k, X k → Tone (A k)
  reply : m.Index → ∀ k, X k → V
  bid : m.Index → ∀ k, X k → V

variable {D} {m : Mesh}

namespace Trade

variable (t : D.Trade m)

def flow (k : K) (x : X k) (j : m.Index) := t.reply j k x - D.pull j.val k x

def bill (k : K) (x : X k) :=
  Bid.payoff (fun j => t.bid j k x) (t.flow k x) - t.twice k x / 2

structure Valid : Prop where
  active (k) : MeasurableSet (t.active k)
  twice : Calm t.twice
  target (j) : Soft (t.target j)
  reply (j) : Calm (t.reply j)
  bid (j) : Calm (t.bid j)
  off (k x) : x ∉ t.active k → t.twice k x = 0 ∧ ∀ j, t.bid j k x = 0
  rated (j) : D.Rated j.val (t.target j) (t.reply j)
  can : ∀ᶠ k in U.f, ∀ x ∈ t.active k, CanTilt (D.rate k) (D.base k x)
    (fun b (j : m.Index) => D.mul k x b j.val) (fun j => t.target j k x) (t.twice k x)

lemma Valid.bill {t : D.Trade m} (ht : t.Valid) (h : D.Good) : Calm t.bill := by
  have b := Calm.pi (fun k x j => t.bid j k x) ht.bid
  have f := Calm.pi t.flow fun j => (ht.reply j).sub (h.pull _ j.pos)
  refine (b.comp₂ f (r := Bid.payoff) ?_).sub (ht.twice.div_const _)
  unfold Bid.payoff Bid.read Bid.pair
  fun_prop

end Trade

lemma Rated.ite {r} {a b R S}
    (ha : D.Rated r a R) (hb : D.Rated r b S)
    {p : ∀ k, X k → Prop} [∀ k x, Decidable (p k x)] (hp : ∀ k, MeasurableSet {x | p k x}) :
    D.Rated r (fun k x => if p k x then a k x else b k x)
      (fun k x => if p k x then R k x else S k x) := by
  unfold Rated
  convert rates_ite ha hb hp using 1
  funext v k x
  by_cases h : p k x <;> simp [h]

lemma Trade.Valid.combine {t u : D.Trade m} (ht : t.Valid) (hu : u.Valid)
    {p : ∀ k, X k → Prop} [∀ k x, Decidable (p k x)] (hp : ∀ k, MeasurableSet {x | p k x}) :
    ∃ v : D.Trade m, v.Valid ∧
      ∀ k x, v.bill k x = if p k x then t.bill k x else u.bill k x := by
  let v : D.Trade m :=
    { active := fun k => ({x | p k x} ∩ t.active k) ∪ ({x | p k x}ᶜ ∩ u.active k)
      twice := fun k x => if p k x then t.twice k x else u.twice k x
      target := fun j k x => if p k x then t.target j k x else u.target j k x
      reply := fun j k x => if p k x then t.reply j k x else u.reply j k x
      bid := fun j k x => if p k x then t.bid j k x else u.bid j k x }
  refine ⟨v, ⟨fun k => ((hp k).inter (ht.active k)).union ((hp k).compl.inter (hu.active k)),
    ht.twice.ite hu.twice hp, fun _ => (ht.target _).ite (hu.target _) hp,
    fun _ => (ht.reply _).ite (hu.reply _) hp, fun _ => (ht.bid _).ite (hu.bid _) hp,
    ?_, fun j => (ht.rated j).ite (hu.rated j) hp, ?_⟩, ?_⟩
  · intro k x
    by_cases h : p k x
    · simpa [v, h] using ht.off k x
    · simpa [v, h] using hu.off k x
  · filter_upwards [ht.can,hu.can] with k hk hl x
    by_cases h : p k x
    · simpa [v, h] using hk x
    · simpa [v, h] using hl x
  · intro k x; unfold Trade.bill Trade.flow
    by_cases h : p k x <;> simp [v, h]

/-- Quote recoverable on every sufficiently refined mesh. -/
def Gains (D : Desk U μ A V) (f : ∀ k, X k → ℝ) :=
  ∀ᶠ m in meshes, ∃ t : D.Trade m, t.Valid ∧ t.bill = f

namespace Good

lemma zero (h : D.Good) : D.Gains 0 := by
  refine .of_forall fun m => ⟨⟨fun _ => ∅,0,0,0,0⟩, ?_, ?_⟩
  · exact ⟨fun _ => .empty, .const _, fun _ => .zero, fun _ => .const _, fun _ => .const _,
      fun _ _ _ => ⟨rfl, fun _ => rfl⟩, fun j => h.null _ j.pos,
      .of_forall fun _ _ hx => hx.elim⟩
  · funext k x
    erw [Trade.bill, Bid.payoff_zero]
    simp

lemma calm (h : D.Good) {f} (hf : D.Gains f) : Calm f := by
  obtain ⟨_,_,ht,rfl⟩ := hf.exists
  exact ht.bill h

lemma max (h : D.Good) {f g} (hf : D.Gains f) (hg : D.Gains g) :
    D.Gains (fun k x => max (f k x) (g k x)) := by
  filter_upwards [hf,hg] with m hm hk
  obtain ⟨t,ht,rfl⟩ := hm
  obtain ⟨u,hu,rfl⟩ := hk
  obtain ⟨v,hv,e⟩ := hu.combine ht (p := fun k x => t.bill k x ≤ u.bill k x)
    (fun k => measurableSet_le ((h.calm hf).meas k).measurable ((h.calm hg).meas k).measurable)
  exact ⟨v,hv, by funext; rw [e, max_def]⟩

end Good

def Hits (D : Desk U μ A V) (w : U.Spot μ) (b : ℝ) :=
  ∃ f, D.Gains f ∧ b ≤ w.eval f

lemma Good.off (h : D.Good) (w : U.Spot μ) {b} (hb : b ≤ 0) : D.Hits w b := by
  refine ⟨_,h.zero,?_⟩
  rwa [w.eval_eq (x := 0) tendsto_const_nhds]

lemma Good.single [∀ k, IsFiniteMeasure (μ k)] {b} (hb : ∀ k, (μ k).real Set.univ = b) (h : D.Good)
    {q} (hq : Calm q) (hp : ∀ w, D.Hits w (w.eval q)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in meshes, ∃ t : D.Trade m, t.Valid ∧ U.mean μ q ≤ U.mean μ t.bill + ε := by
  obtain ⟨f,hf,h⟩ := snap hb hq (fun _ => h.calm) h.zero (fun _ _ => h.max) hp
    (sub_lt_self _ he)
  filter_upwards [hf] with m hm
  obtain ⟨t,ht,rfl⟩ := hm
  exact ⟨_,ht,(sub_lt_iff_lt_add.mp h).le⟩

open scoped Topology in
lemma bound_quotes {P : Type} [Fintype P]
    {X : P → K → Type} [∀ p k, MeasurableSpace (X p k)]
    {μ : ∀ p k, Measure (X p k)} [∀ p k, IsFiniteMeasure (μ p k)]
    {b : P → ℝ} (hb : ∀ p k, (μ p k).real Set.univ = b p)
    {D : ∀ p, Desk U (μ p) A V}
    (h : ∀ p, (D p).Good)
    {C : ℝ} (hc : ∀ m, ∀ t : ∀ p, (D p).Trade m, (∀ p, (t p).Valid) →
      ∑ p, U.mean (μ p) (t p).bill ≤ C)
    {q : ∀ p k, X p k → ℝ} (hq : ∀ p, Calm (q p))
    (hp : ∀ p w, (D p).Hits w (w.eval (q p))) :
    ∑ p, U.mean (μ p) (q p) ≤ C := by
  have l : Tendsto (fun ε : ℝ => C + Fintype.card P * ε) (𝓝[>] 0) (𝓝 C) := by
    simpa [ContinuousWithinAt] using! (continuous_const (y := C) |>.add
      (continuous_const (y := (Fintype.card P : ℝ)) |>.mul continuous_id')).continuousWithinAt
      (s := Set.Ioi (0:ℝ)) (x := 0)
  refine ge_of_tendsto l (eventually_nhdsWithin_of_forall fun ε he => ?_)
  obtain ⟨m,hm⟩ := (eventually_all.mpr (fun p =>
    (h p).single (hb p) (hq p) (hp p) (show 0 < ε from he))).exists
  choose t ht e using hm
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ => e p)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  exact hh.trans (add_le_add (hc m t ht) le_rfl)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.SW
