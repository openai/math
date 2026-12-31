module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Harmonic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchPositive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNewsPlusAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.AnalyticExamplesAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Joint results in the Cauchy and incoming descriptions

See the Last Generator Theorem (Aa1, final paragraph); In1, Iq1.3.

Here the input will be a conclusion on a single development
(`c : Bool → DevPred`; bool used as a flag for enhanced Scri regularity).
`Sweeps c` says we have open sets and examples satisfying this conclusion.
We **choose** a development for every datum in our Wide set and a recovered datum
for every field in our incoming set; then:

* The conclusion holds on **every one** of the chosen developments, including e.g.
  every one used for the equal-power cubes.
* Data in our strong neighborhoods are always in our Wide set, and there we demand
  the enhanced conclusion.
* Recovered data are Model AF at all orders (also entail enhanced Scri regularity,
  even without the flag, by the specific conclusion).

`Catalogue.Good` collects the assertions; see also the helper `solution`. For the
open sets, strong, wide and news conventions are as in `Principal`, topology as
in `Launch.Strong`. Nonemptiness in both Cauchy topologies is implicit in the example
claims (also after restricting to data of all orders).

The proof joins the model asymptotics achievement with the news cube construction at
a successful launch center. In particular use the cube theorem with exactly the angular
target supplied by `NewsPlusAPI`, so that on this cube the recovered data are Fine AF
and match the ADM four-momentum of that center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Last

set_option autoImplicit false

@[expose] public section
noncomputable section

open News Filter Topology

structure Development where
  N : Mfd 4
  g : Lor N
  M : Set N
  σ : V 3 → N

variable {c : Bool → DevPred} {j : ℕ}

def Development.Gives (X : Development) (p : DevPred) (d : Data) : Prop :=
  X.g.MG X.M X.σ ∧ X.g.data X.σ = d ∧ p X.N X.g X.M X.σ

def Development.Similar (X Y : Development) : Prop :=
  Power.Similar X.g X.M Y.g Y.M

def Radiates (d : Data) (f : News) : Prop :=
  ∀ ⦃N : Mfd 4⦄ ⦃g : Lor N⦄ ⦃M : Set N⦄ ⦃σ : V 3 → N⦄,
    g.MG M σ → g.data σ = d → g.Retarded M f

/-- Choices: use `dev` on `wide`, `recover` on `incoming`. -/
structure Catalogue where
  wide : Set Data
  strong : Set (ℝ × V 3 × Data)
  dev : Data → Development
  k : ℕ
  incoming : Set News
  recover : News → Data
  mass : ℝ

open Classical in
def flag (v : Set (ℝ × V 3 × Data)) (d : Data) : Bool :=
  decide (∃ m b, (m, b, d) ∈ v)

open Classical in
lemma flag_iff (v : Set (ℝ × V 3 × Data)) (d : Data) :
    flag v d ↔ ∃ m b, (m, b, d) ∈ v :=
  decide_eq_true_iff

def Center (m : ℝ) (u : Set Data) (d : Data) : Prop :=
  0 < m ∧ (∃ R, d.StaticEnd m R) ∧ d ∈ u ∧ QuietCenter d ∧ (∀ i, Wide i d)

/-- Around the rest boost parameter, all-order members exist at every boost (and without
changing mass). Applies at a static-end example as in `AnalyticExamplesAll`. -/
def Boosts (v : Set (ℝ × V 3 × Data)) : Prop :=
  ∀ (m R : ℝ) (d : Data), d.StaticEnd m R → (m, 0, d) ∈ v →
    ∀ᶠ b in 𝓝 0, ∃ e, (m, b, e) ∈ v ∧ ∀ i, Strong i m b e ∧ Wide i e

/-- Dense exact-Kerr and analytic rest examples, retained in our open sets.
Density near any rest datum of level k ≥ j in the Wide open set,
staying in the Strong neighborhood too when applicable. Density is through
level k, so this includes all-orders density by taking k arbitrarily high. -/
def Reseeding (j : ℕ) (u : Set Data) (v : Set (ℝ × V 3 × Data)) : Prop :=
  ∀ d ∈ u, ∀ k ≥ j, ∀ m, Strong k m 0 d →
    Reseed.Dense k m d (fun m' e => e ∈ u ∧ ((m, 0, d) ∈ v → (m', 0, e) ∈ v))

/-- At the same mass as *any* such isotropic static-end member with rational mass
(in particular, at the mass supplied by `AnalyticExamplesAll`), there are exact
static-end and analytic/computable examples also in the harmonic-radius convention. -/
def Harmonic (v : Set (ℝ × V 3 × Data)) : Prop :=
  ∀ (m : ℚ) (d : Data) (R : ℝ), ((m : ℝ), 0, d) ∈ v → d.StaticEnd m R →
    Reseed.HarmonicExamples v m

namespace Catalogue

def solution (s : Catalogue) (f : News) : Development :=
  s.dev (s.recover f)

/-- See file header. We are not requiring anything further of the analytic or exact-end
examples with regard to incoming news. We also have an exact-end member as reference
for the incoming construction; `mass` refers to this latter example and also the cubes. -/
structure Good (s : Catalogue) (d₀ : Data) (c : Bool → DevPred) (j : ℕ) : Prop where
  wide_open : WideOpen j s.wide
  strong_open : StrongOpen j s.strong
  into : ∀ m b d, (m, b, d) ∈ s.strong → d ∈ s.wide
  boosts : Boosts s.strong
  positive : ∀ d ∈ s.wide, d.PositiveMass
  mass_rest : ∀ d ∈ s.wide, ∀ k ≥ j, ∀ m, Strong k m 0 d → d.HasADM (tx m 0)
  dense : Reseeding j s.wide s.strong
  /-- Same development even with overlap Wide–Strong–incoming. -/
  outcome : ∀ d ∈ s.wide, (s.dev d).Gives (c (flag s.strong d)) d
  harmonic : Harmonic s.strong
  examples : Ana.AnalyticExamplesAll s.strong
  reference : Center s.mass s.wide d₀ ∧ d₀.HasADM (tx s.mass 0) ∧ (s.mass, 0, d₀) ∈ s.strong
  incoming_nonempty : s.incoming.Nonempty
  incoming_open : OpenAtOrder s.k s.incoming
  band_open : Power.BandOpen s.k s.incoming
  pulse : PulseDense s.incoming
  /-- Same datum even with overlap among cubes. -/
  recovered : ∀ f ∈ s.incoming,
    s.recover f ∈ s.wide ∧ (∀ i, Wide i (s.recover f)) ∧
      (s.recover f).ModelAll ∧ Radiates (s.recover f) f
  /-- Equal-power cubes, including the zero-angular-term decay estimates (`Fine`). -/
  cubes : ∀ (p : ℕ) (w : Fin p → ℝ → ℝ), (∀ i, Continuous (w i)) →
    ∃ F, Power.Cube p w F ∧
      (∀ t, F t ∈ s.incoming ∧ (s.recover (F t)).Fine s.mass ∧
        (s.recover (F t)).HasADM (tx s.mass 0)) ∧
      Pairwise fun t t' => ¬ (s.solution (F t)).Similar (s.solution (F t'))

variable {s : Catalogue} {d₀ : Data}

lemma Good.solution_gives (h : s.Good d₀ c j) (f : News) (hf : f ∈ s.incoming) :
    (s.solution f).Gives (c (flag s.strong (s.recover f))) (s.recover f) ∧
    (s.solution f).g.Retarded (s.solution f).M f := by
  obtain ⟨hd, _, _, hrad⟩ := h.recovered f hf
  have hdev := h.outcome _ hd
  exact ⟨hdev, hrad hdev.1 hdev.2.1⟩

lemma Good.news (h : s.Good d₀ c j) : NewsConclusion s.wide := by
  refine ⟨_, _, h.incoming_nonempty, h.incoming_open, h.pulse, fun f hf => ?_⟩
  obtain ⟨hd, _, _, hrad⟩ := h.recovered f hf
  exact ⟨_, hd, hrad⟩

end Catalogue

/-- Sweep with a specified reference datum. -/
def Captured (c : Bool → DevPred) (d₀ : Data) : Prop :=
  ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ s : Catalogue, s.Good d₀ c j

def Sweeps (c : Bool → DevPred) : Prop :=
  ∃ d₀, Captured c d₀

lemma Sweeps.principal (h : Sweeps c)
    {p : DevPred} (sub : ∀ b N g M σ, c b N g M σ → p N g M σ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      ∃ u : Set Data, WideOpen j u ∧ u.Nonempty ∧
        (∀ d ∈ u, HasDev p d) ∧ NewsConclusion u := by
  obtain ⟨_, j₀, h⟩ := h
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨s, hs⟩ := h j hj
  obtain ⟨⟨_, _, hd, _⟩, _⟩ := hs.reference
  refine ⟨_, hs.wide_open, ⟨_, hd⟩, fun e he => ?_, hs.news⟩
  obtain ⟨mg, data, hon⟩ := hs.outcome _ he
  exact ⟨_, _, _, _, mg, data, sub _ _ _ _ _ hon⟩

/-- Auxiliary hypotheses for distinguishing developments without their time orientation. -/
def Terminal (p : DevPred) : DevPred := fun N g M σ =>
  p N g M σ ∧ g.PastComplete M ∧ (∀ l, BddAbove (g.life M (g.launch σ l)))

end
end

open News Set Filter

variable {c : Bool → DevPred} {d : Data} {e : Development}

private lemma Development.Gives.retarded {p : DevPred} {f : News}
    (h : e.Gives p d) (r : Radiates d f) :
    e.g.Retarded e.M f :=
  r h.1 h.2.1

private lemma Development.Gives.incomplete [ObserverAPI] {p : DevPred}
    (h : e.Gives (Terminal p) d) :
    ∃ v : Tangent e.N, v.base ∈ e.M ∧ e.g.IsCausal v ∧ BddAbove (e.g.life e.M v) := by
  obtain ⟨mg, _, _, _, finite⟩ := h
  have sl : e.g.InitialSlice e.σ :=
    ⟨fun x => mg.cd.of_le (by decide) x trivial, mg.spacelike⟩
  have sub := mg.cauchy.subset
  have hu := ObserverAPI.launch_unit sl mg.toRegular.two sub 0
  have base : (e.g.launch e.σ 0).base ∈ e.M := sub (mem_range_self (0 : Initial).1)
  exact ⟨_, base, (mg.good _ base).causal_of_time hu.1, finite _⟩

private lemma choose_mem {α : Type*} {β : Type*} {s : Set α} (hne : s.Nonempty)
    {P : α → β → Prop} (h : ∀ x ∈ s, ∃ y, P x y) :
    ∃ f : α → β, ∀ x ∈ s, P x (f x) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, _⟩ := h x hx
  have : Nonempty β := ⟨y⟩
  exact ⟨fun a => Classical.epsilon (P a), fun a ha => Classical.epsilon_spec (h a ha)⟩

private lemma reseed [Reseed.Theory]
    {j : ℕ} (hj : 100 ≤ j) {u v} (wide : WideOpen j u) (strong : StrongOpen j v)
    (witness : ∀ d ∈ u, Launch.SpliceWitness d) :
    Reseeding j u v := by
  intro d hd k hk m hs ε pos
  obtain ⟨r, hr, ball⟩ := wide.isOpen d hd
  obtain ⟨s, hs', open_⟩ : ∃ s > 0,
      ∀ m' e, Strong j m' 0 e → edist (m', (0 : V 3)) (m, 0) < s →
        strongSq j (Reseed.remainder m' e - Reseed.remainder m d) < s →
        (m, 0, d) ∈ v → (m', 0, e) ∈ v := by
    by_cases h : (m, 0, d) ∈ v
    · obtain ⟨s, hs', mem⟩ := strong.isOpen _ _ _ h
      exact ⟨s, hs', fun _ _ a b c _ => mem _ _ _ a b c⟩
    · exact ⟨_, hr, fun _ _ _ _ _ h' => (h h').elim⟩
  let δ := min ε (min r s)
  have leε : δ ≤ ε := min_le_left _ _
  have ler : δ ≤ r := min_le_of_right_le (min_le_left _ _)
  have les : δ ≤ s := min_le_of_right_le (min_le_right _ _)
  obtain ⟨m', hm', z, a, v₀, w, rat, exact_, spark, cv, cw, -⟩ :=
    Reseed.Theory.dense (hj.trans hk) hs (witness d hd) δ
      (lt_min pos (lt_min hr hs'))
  have keep (e) (he : Reseed.Close k m d δ m' e) :
      Reseed.Close k m d ε m' e ∧ e ∈ u ∧ ((m, 0, d) ∈ v → (m', 0, e) ∈ v) := by
    obtain ⟨orders, dist, norm⟩ := he
    obtain ⟨weak, rest⟩ := norm j hk
    exact ⟨⟨orders, dist.trans_le leε, fun i hi =>
        ⟨(norm i hi).1.trans_le leε, (norm i hi).2.trans_le leε⟩⟩,
      ball _ (orders j).1 (weak.trans_le ler),
      open_ _ _ (orders j).2 (dist.trans_le les) (rest.trans_le les)⟩
  exact ⟨m', hm', z, a, v₀, w, rat, exact_, spark, (keep _ cv).1, (keep _ cw).1,
    (keep _ cv).2, (keep _ cw).2⟩

public theorem sweep [NewsPlusAPI] [Power.CubeAPI] [ObserverAPI]
    [Reseed.Theory] [PositiveAPI] [Reseed.HarmonicAPI]
    (boosts : ∀ j v, StrongOpen j v → Boosts v)
    {d₀ : Data}
    (h : Success (fun b => Terminal (c b)) (fun u v =>
      (∃ (m R : ℝ), 0 < m ∧ d₀.StaticEnd m R ∧ d₀ ∈ u ∧ (m, 0, d₀) ∈ v ∧
        QuietCenter d₀ ∧ (∀ i, Wide i d₀)) ∧ Ana.AnalyticExamplesAll v ∧
        ∀ d ∈ u, Launch.SpliceWitness d ∧ d.PositiveMass)) :
    Captured c d₀ := by
  obtain ⟨j₀, success⟩ := h
  refine ⟨max j₀ 100, fun j hj => ?_⟩
  obtain ⟨hj, hmin⟩ := max_le_iff.mp hj
  obtain ⟨u, v, _, wide, strong, _, into, win, enhanced,
    ⟨m, R, hm, static, hd₀, hdv, center, all⟩, examples, ok⟩ := success j hj

  have harm : Harmonic v := fun _ _ _ hv hs =>
    Reseed.HarmonicAPI.build hmin strong hv hs (ok _ (into _ _ _ hv)).1

  -- Fix one development, giving preference to the enhanced version.
  have give (d) (hd : d ∈ u) :
      ∃ X : Development, X.Gives (Terminal (c (flag v d))) d := by
    have has : HasDev (Terminal (c (flag v d))) d := by
      cases hb : flag v d
      · exact win d hd
      · obtain ⟨_, _, hv⟩ := (flag_iff _ _).mp hb
        exact enhanced _ _ _ hv
    obtain ⟨N, g, M, σ, good⟩ := has
    exact ⟨⟨N, g, M, σ⟩, good⟩
  obtain ⟨dev, hdev⟩ := choose_mem ⟨_, hd₀⟩ give
  obtain ⟨adm, k, s, f₀, J, hne, hs, pulse, refNews, positive, ⟨ε, pos, ball⟩, realize⟩ :=
    NewsPlusAPI.realize wide center hd₀ hm static
  obtain ⟨recov, hr⟩ := choose_mem hne realize
  refine ⟨⟨u, v, dev, k, s, recov, m⟩, wide, strong, into, boosts _ _ strong,
    fun d hd => (ok d hd).2, fun _ _ _ hk _ => PositiveAPI.rest (hmin.trans hk),
    reseed hmin wide strong (fun d hd => (ok d hd).1), ?_, harm, examples,
    ⟨⟨hm, ⟨_, static⟩, hd₀, center, all⟩, adm, hdv⟩,
    hne, hs, Power.CubeAPI.bandOpen k s hs, pulse, ?_, ?_⟩
  · intro d hd
    obtain ⟨mg, data, ok, _⟩ := hdev d hd
    exact ⟨mg, data, ok⟩
  · intro f hf
    obtain ⟨hmem, orders, model, _, rad⟩ := hr f hf
    exact ⟨hmem, orders, model, rad⟩

  -- Equal power and moments, zero-angular asymptotics, inequivalent even unmarked.
  intro p w hw
  obtain ⟨F, cube, ineqv, close, δ, _, matchEq⟩ :=
    Power.CubeAPI.cube _ refNews _ positive k ε pos p w hw
  have inc (t) : F t ∈ s := ball _ (cube.schwartz t) (close t)
  refine ⟨F, cube, fun t => ?_, ?_⟩
  · obtain ⟨_, _, _, fine, _⟩ := hr _ (inc t)
    exact ⟨inc t, fine δ (matchEq t)⟩
  · intro t t' ne
    obtain ⟨mem, _, _, _, rad⟩ := hr _ (inc t)
    obtain ⟨mem', _, _, _, rad'⟩ := hr _ (inc t')
    have ht := hdev _ mem
    have ht' := hdev _ mem'
    exact ineqv t t' ne _ _ _ _ _ _ (ht.retarded rad) (ht'.retarded rad')
      ht.incomplete ht'.2.2.2.1

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Last
