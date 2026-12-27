module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A joint sampling device

Used for the arithmetic comparison (Ad H.9). We replace concentration by
comparing support functions of attainable vectors of test outcomes over
different packets of embeddings. It suffices to compare maxima of individual
tests **even when optimizing all choices again from scratch for each test**,
provided tests are closed under addition (in use, tensor product, yielding sums
of normalized volumes).

This file proves the abstract device.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Topology
namespace BSD.Ad.Sample

variable {I X : Type*}

section locus

variable {Y : I → Type*} [TopologicalSpace X]

/-- Attainable limiting test outcomes. -/
def locus (l : Filter I) (f : (i : I) → Y i → X) : Set X :=
  {x | ∃ y : (i : I) → Y i, Tendsto (fun i => f i (y i)) l (𝓝 x)}

lemma closed_locus [FirstCountableTopology X]
    {l : Filter I} {k : I → ℕ} (hk : Tendsto k l atTop)
    (f : (i : I) → Y i → X) : IsClosed (locus l f) := by
  classical
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨b, bo, bs⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  -- yₙ realizes membership in bₙ eventually
  have : ∀ n : ℕ, ∃ y : (i : I) → Y i, ∀ᶠ i in l, f i (y i) ∈ b n := by
    intro n
    obtain ⟨z, zb, y, yt⟩ := mem_closure_iff.mp hx _ (bo n).2 (bo n).1
    exact ⟨y, yt.eventually ((bo n).2.mem_nhds zb)⟩
  choose y hy using this
  let N i := Nat.findGreatest (fun n => f i (y n i) ∈ b n) (k i)
  refine ⟨fun i => y (N i) i, bs.tendsto_right_iff.mpr ?_⟩
  intro n _
  filter_upwards [hk.eventually (eventually_ge_atTop n), hy n] with i hi hyi
  have ni : n ≤ N i := Nat.le_findGreatest hi hyi
  exact bs.antitone ni (Nat.findGreatest_spec (P := fun n => f i (y n i) ∈ b n) hi hyi)

lemma compact_locus {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [FirstCountableTopology K] {e : X → K} (he : IsEmbedding e)
    {l : Filter I} [l.NeBot] {k : I → ℕ} (hk : Tendsto k l atTop)
    {f : (i : I) → Y i → X}
    (hf : ∀ y : (i : I) → Y i, ∃ x, Tendsto (fun i => f i (y i)) l (𝓝 x)) :
    IsCompact (locus l f) := by
  have : e '' locus l f = locus l (fun i y => e (f i y)) := by
    ext w
    constructor
    · rintro ⟨x, ⟨y, yt⟩, rfl⟩
      exact ⟨y, he.continuous.continuousAt.tendsto.comp yt⟩
    · rintro ⟨y, yt⟩
      obtain ⟨x, xt⟩ := hf y
      exact ⟨x, ⟨y, xt⟩, tendsto_nhds_unique (he.continuous.continuousAt.tendsto.comp xt) yt⟩
  rw [he.isCompact_iff, this]
  exact (closed_locus hk _).isCompact

end locus

section profiles

variable {P : Type*} [TopologicalSpace X]

/-- A family of compact sets with identical maxima of every observable
in the class. Written as pairwise domination to avoid sup bounds. -/
structure Balanced (O : Set (X → ℝ)) (s : P → Set X) : Prop where
  compact : ∀ p, IsCompact (s p)
  nonempty : ∀ p, (s p).Nonempty
  dominates : ∀ f ∈ O, ∀ p x, x ∈ s p → ∀ q, ∃ y ∈ s q, f x ≤ f y

variable {O : Set (X → ℝ)}

lemma Balanced.step [Nonempty P]
    (add : ∀ f ∈ O, ∀ g ∈ O, f + g ∈ O)
    (cont : ∀ f ∈ O, Continuous f)
    {s : P → Set X} (b : Balanced O s)
    {g : X → ℝ} (hg : g ∈ O) :
    ∃ t : P → Set X, Balanced O t ∧ t ≤ s ∧ ∃ m, ∀ p x, x ∈ t p → g x = m := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨z, zs, gz⟩ := (b.compact p₀).exists_isMaxOn (b.nonempty p₀)
    (cont g hg).continuousOn
  have upper p x (h : x ∈ s p) : g x ≤ g z := by
    obtain ⟨y, ys, le⟩ := b.dominates g hg _ _ h p₀
    exact le.trans (gz ys)
  let t p := s p ∩ {x | g z ≤ g x}
  have eq p x (h : x ∈ t p) := (upper p x h.1).antisymm h.2
  refine ⟨t, ⟨?_, ?_, ?_⟩, fun _ => inter_subset_left, g z, eq⟩
  · exact fun p => (b.compact p).inter_right (isClosed_le continuous_const (cont g hg))
  · exact fun p => b.dominates g hg _ _ zs p
  intro f hf p x xt q
  let k := s q ∩ {y | f x ≤ f y}
  have kc : IsCompact k := (b.compact q).inter_right (isClosed_le continuous_const (cont f hf))
  have kn : k.Nonempty := b.dominates f hf _ _ xt.1 q
  obtain ⟨y, yk, gy⟩ := kc.exists_isMaxOn kn (cont g hg).continuousOn
  refine ⟨y, ⟨yk.1, ?_⟩, yk.2⟩
  change g z ≤ g y
  by_contra! bad
  obtain ⟨a, _, fa⟩ := kc.exists_isMaxOn kn (cont f hf).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt ((f a - f x)/(g z - g y))
  have cost := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  have lin (m : ℕ) : (fun x => f x + (m : ℝ) * g x) ∈ O := by
    induction m with
    | zero => simpa
    | succ m ih => simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc]; exact add _ ih g hg
  obtain ⟨w, ws, gw⟩ := b.dominates _ (lin n) _ _ xt.1 q
  rw [eq p x xt] at gw
  have wk : w ∈ k := ⟨ws, by
    change f x ≤ f w
    linarith only [gw, mul_le_mul_of_nonneg_left (upper q w ws) (Nat.cast_nonneg (α := ℝ) n)]⟩
  linarith only [gw, cost, (show f w ≤ f a from fa wk),
    mul_le_mul_of_nonneg_left (show g w ≤ g y from gy wk) (Nat.cast_nonneg (α := ℝ) n)]

lemma Balanced.pick [T2Space X] {J : Type*} [Countable J]
    (add : ∀ f ∈ O, ∀ g ∈ O, f + g ∈ O)
    (cont : ∀ f ∈ O, Continuous f)
    {s : P → Set X} (b : Balanced O s)
    (g : J → X → ℝ) (hg : ∀ j, g j ∈ O) :
    ∃ x : P → X, (∀ p, x p ∈ s p) ∧ ∀ j p q, g j (x p) = g j (x q) := by
  cases isEmpty_or_nonempty P
  · exact ⟨isEmptyElim, isEmptyElim, fun _ => isEmptyElim⟩
  cases isEmpty_or_nonempty J
  · choose x h using b.nonempty
    exact ⟨x, h, isEmptyElim⟩
  obtain ⟨enum, onto⟩ := exists_surjective_nat J
  let S := {t : P → Set X // Balanced O t}
  have pre (t : S) j :
      ∃ u : S, u.1 ≤ t.1 ∧ ∃ m, ∀ p x, x ∈ u.1 p → g j x = m := by
    obtain ⟨u, bu, hu⟩ := t.2.step add cont (hg j)
    exact ⟨⟨u, bu⟩, hu⟩
  choose next sub eq using pre
  let tower := Nat.rec (motive := fun _ => S) ⟨s,b⟩ (fun n t => next t (enum n))
  have hit p : (⋂ n, (tower n).1 p).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n => sub (tower n) (enum n) p)
      (fun n => (tower n).2.nonempty p) ((tower 0).2.compact p)
      (fun n => ((tower n).2.compact p).isClosed)
  choose x hx using hit
  refine ⟨x, fun p => mem_iInter.mp (hx p) 0, ?_⟩
  intro j p q
  obtain ⟨n,rfl⟩ := onto j
  obtain ⟨m,hm⟩ := eq (tower n) (enum n)
  exact (hm p _ (mem_iInter.mp (hx p) (n+1))).trans
    (hm q _ (mem_iInter.mp (hx q) (n+1))).symm

end profiles

/-- Joint sampling. `A p i` are available choices at packet p and
index i. `Good` is an additive class of tests. Assume all their
real-valued outcomes converge and every achievable value in one packet
can also be achieved *or exceeded* in each other packet, test by test.

Then for any **countable** collection of good tests one can make the
choices such that limits agree exactly across packets, jointly for all
those tests. -/
theorem pick
    {l : Filter I} [l.NeBot] {k : I → ℕ} (hk : Tendsto k l atTop)
    {P J : Type*} [Countable J] {A : P → I → Type*} [∀ p i, Nonempty (A p i)]
    (Good : ((p : P) → (i : I) → A p i → ℝ) → Prop)
    (add : ∀ f g, Good f → Good g → Good (fun p i x => f p i x + g p i x))
    (conv : ∀ f, Good f → ∀ p (x : (i : I) → A p i),
      ∃ v : ℝ, Tendsto (fun i => f p i (x i)) l (𝓝 v))
    (dominates : ∀ f, Good f → ∀ p (x : (i : I) → A p i) v,
      Tendsto (fun i => f p i (x i)) l (𝓝 v) →
      ∀ q, ∃ (y : (i : I) → A q i) (w : ℝ), Tendsto (fun i => f q i (y i)) l (𝓝 w) ∧ v ≤ w)
    {test : J → (p : P) → (i : I) → A p i → ℝ}
    (ht : ∀ j, Good (test j)) :
    ∃ x : (p : P) → (i : I) → A p i, ∀ j, ∃ v : ℝ, ∀ p,
      Tendsto (fun i => test j p i (x p i)) l (𝓝 v) := by
  let vec p i (x : A p i) (j : J) := test j p i x
  have vconv (p : P) (x : (i : I) → A p i) :
      ∃ v, Tendsto (fun i => vec p i (x i)) l (𝓝 v) := by
    choose v hv using fun j => conv _ (ht j) p x
    exact ⟨v, tendsto_pi_nhds.mpr hv⟩
  let O : Set ((J → ℝ) → ℝ) :=
    {f | Continuous f ∧ Good (fun p i x => f (vec p i x))}
  have bal : Balanced O (fun p => locus l (vec p)) := by
    constructor
    · intro p
      exact compact_locus (IsEmbedding.piMap (ι := J) (fun _ => EReal.isEmbedding_coe))
        hk (vconv p)
    · intro p
      obtain ⟨v,h⟩ := vconv p (fun _ => Classical.ofNonempty)
      exact ⟨v, _, h⟩
    · rintro f ⟨fc,fg⟩ p v ⟨x,hx⟩ q
      obtain ⟨y,w,yw,h⟩ := dominates _ fg _ x (f v) (fc.continuousAt.tendsto.comp hx) q
      obtain ⟨u,yu⟩ := vconv q y
      exact ⟨u, ⟨y,yu⟩, h.trans_eq (tendsto_nhds_unique yw (fc.continuousAt.tendsto.comp yu))⟩
  obtain ⟨v,hv,eq⟩ := Balanced.pick (O := O)
    (fun _ hf _ hg => ⟨hf.1.add hg.1, add _ _ hf.2 hg.2⟩)
    (fun _ hf => hf.1) bal (fun j x => x j) (fun j => ⟨continuous_apply _, ht j⟩)
  choose x hx using hv
  refine ⟨x, fun j => ?_⟩
  rcases isEmpty_or_nonempty P with hP|⟨⟨q⟩⟩
  · exact ⟨0, isEmptyElim⟩
  refine ⟨v q j, fun p => ?_⟩
  rw [eq j q p]
  exact tendsto_pi_nhds.mp (hx p) j

end BSD.Ad.Sample

end OAI.NumberTheory.BirchSwinnertonDyer
