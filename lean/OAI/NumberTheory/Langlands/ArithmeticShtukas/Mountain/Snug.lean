module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Shuttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.WeirAPI

/-!
# Uniform tolls from yearly source costs and flights

A replay from a perch at a chosen satellite has:
* e.g. bounded cost action at center of static T.src (even just
  at canonical yearly tacks);
* a valid kit with Sync and flights on typical landing rows;
* rate converging (a lower bound away from zero would suffice).

Then all static S at each label, and T at these tacks, have uniform
toll bounds, both maps.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open DG LatticeModifications Cache Sweep Probe Filter _root_.CategoryTheory UpperHalfPlane

variable {J : Type} {u : Filter J} {Z : Type}

section

lemma often_common {Y : Type} (s : Finset Y) (P : Y → ℝ → J → Prop)
    (m : ∀ y c c', c ≤ c' → ∀ j, P y c j → P y c' j)
    (h : ∀ y ∈ s, ∃ c, ∀ᶠ j in u, P y c j) :
    ∃ c, ∀ᶠ j in u, ∀ y ∈ s, P y c j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert y s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨c, p⟩ := h.1
    obtain ⟨d, q⟩ := ih h.2
    refine ⟨max c d, ?_⟩
    filter_upwards [p, q] with j a b
    exact ⟨m _ _ _ (le_max_left _ _) j a,
      fun x hx => m _ _ _ (le_max_right _ _) j (b x hx)⟩

variable {X Y : J → Dial} {k : ∀ j, Kite Z (X j) (Y j)}
    [PricingAPI] [RoofLaw] [WeirAPI]

lemma uniform_S_src {d : ℕ} {lo : ℚ} (ready : ∀ᶠ j in u, (k j).Ready d)
    (cost : ∀ y, lo < y → ∃ c, ∀ᶠ j in u, ∃ b, (k j).Sync y b ∧
      (DMap.mk ((k j).rack.T b).src).Toll ((X j).price I) ((X j).price I) c)
    (x : ℚ) :
    ∃ c, ∀ᶠ j in u, ∀ b, (k j).x.Tuned b x →
      (DMap.mk ((k j).rack.SAt b).src).Toll ((X j).price I) ((Y j).price I) c := by
  obtain ⟨s, high, p⟩ := WeirAPI.source d x lo
  obtain ⟨c, q⟩ := often_common s _
    (by
      rintro y _ _ h _ ⟨_, v, t⟩
      exact ⟨_, v, t.mono h⟩)
    (fun y hy => cost y (high y hy))
  obtain ⟨C, p⟩ := p c
  refine ⟨C, ?_⟩
  filter_upwards [ready, q] with j a b using p a b

lemma uniform_tgt {d : ℕ} {m : Meter} (ok : m.OK) {t : ℚ} {a : ℝ}
    (ready : ∀ᶠ j in u, (k j).Ready d)
    {r : J → ℝ} {w : ℝ} (pos : 0 < w) (rate : Tendsto r u (nhds w))
    (flies : ∀ᶠ j in u, (k j).Flies d m t a (r j)) (x : ℚ) :
    ∃ c, ∀ᶠ j in u,
      (∀ b, (k j).x.Tuned b x →
        (DMap.mk ((k j).rack.SAt b).tgt).Toll ((X j).price I) ((Y j).price I) c) ∧
      ∀ b, (k j).Sync x b →
        (DMap.mk ((k j).rack.T b).tgt).Toll ((X j).price I) ((X j).price I) c := by
  obtain ⟨_, p, h⟩ := exists_between pos
  obtain ⟨c, e⟩ := WeirAPI.target d ok t x a p
  refine ⟨c, ?_⟩
  filter_upwards [ready, rate.eventually (le_mem_nhds h), flies] with j a b f using e a b f

/-- Exact action at a dial's central price, also allowing zero scale. -/
structure AtCenter (X : Dial) (f : X.C ⟶ X.C) (r : ℝ) : Prop where
  sends : (X.price I).Sends (X.price I) f.h 0
  mass (v) : (X.price I).mass (f.obj v) = r * (X.price I).mass v

omit [PricingAPI] [RoofLaw] [WeirAPI] in
lemma AtCenter.toll {X : Dial} {f : X.C ⟶ X.C} {r c}
    (a : AtCenter X f r) (h : r ≤ c) :
    f.Toll (X.price I) (X.price I) (max 0 c) := by
  refine ⟨a.sends.mono (le_max_left _ _), fun v => ?_⟩
  rw [a.mass]
  exact mul_le_mul_of_nonneg_right
    (h.trans ((le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)))) (Price.mass_nonneg ..)

end

open PIT Emission Stereo
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {V : UFrame J} {T : Theme J}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
variable {t : Twin} {w : Years K T} {n : T.Records}

variable [Serre.Available.{0}]

/-- Sample configuration at a perch, with satellite. -/
structure Gondola (h : Perch w V t.fx t.fy n) (π : (W.bind R).Reindex V)
    (o : Thermo t) (τ : Task Z) where
  p : w.Buttons
  l : Aglet J
  g : Grant Z w V n
  pay : ∀ i, Grant Z (w.pull (π.piece i)) (R i) (n.pull (π.piece i))

variable {o : Thermo t} {τ : Task Z} {h : Perch w V t.fx t.fy n}
    {π : (W.bind R).Reindex V}

namespace Gondola

variable (a : Gondola h π o τ)
abbrev pins (i : L) : (w.pull (π.piece i)).Buttons := fun j => a.p (π.piece i j)
abbrev moon (i : L) := rowMoon π a.l i

structure Stops (s : ℕ → ℕ) : Prop where
  permit : o.Permit a.p s h a.g τ
  satellite : o.Satellite h τ a.l
  permits : ∀ᶠ i in W.f, o.Permit (a.pins i) s (row π h i) (a.pay i) τ
  satellites : ∀ᶠ i in W.f, o.Satellite (row π h i) τ (a.moon i)
  rate : Tendsto (fun i => (a.pay i).rate) W.f (nhds a.g.rate)

variable [GeneralizedBooleanAlgebra Z] [MintLaw]

abbrev kite := o.kite h a.g τ a.l
abbrev swing (i : L) := o.kite (row π h i) (a.pay i) τ (a.moon i)

/-- Row packets mutually compatible via the yearly tack. -/
def tacks (y : ℚ) (i : L) : Set (row π h i).tY.Packet :=
  {q | (a.swing i).y.Tuned q y ∧ q.val = o.tack (a.pins i) (row π h i) y}

def Budget : Prop :=
  ∀ y, o.High τ y →
    ∃ c, ∀ᶠ i in W.f, ∀ q ∈ a.tacks y i,
      (DMap.mk ((a.swing i).rack.T q).src).Toll
        ((o.dialX (row π h i)).price I) ((o.dialX (row π h i)).price I) c

def Shown : Prop :=
  ∀ᶠ i in W.f, o.Showing (row π h i) (a.pay i) τ

abbrev Cost (X Y : Dial) (n : Nick Z X.C Y.C) (c : ℝ) :=
  (DMap.mk n.src).Toll (X.price I) (Y.price I) c ∧
    (DMap.mk n.tgt).Toll (X.price I) (Y.price I) c

structure Snug : Prop where
  S (x : ℚ) : ∃ c, ∀ᶠ i in W.f, ∀ b, (a.swing i).x.Tuned b x →
    Cost (o.dialX (row π h i)) (o.dialY (row π h i)) ((a.swing i).rack.SAt b) c
  T (y : ℚ) : o.High τ y → ∃ c, ∀ᶠ i in W.f, ∀ q ∈ a.tacks y i,
    Cost (o.dialX (row π h i)) (o.dialX (row π h i)) ((a.swing i).rack.T q) c

variable {a} {s : ℕ → ℕ}

lemma budget_of
    (p : ∀ y, o.High τ y →
      ∃ c, ∀ᶠ i in W.f, ∀ q ∈ a.tacks y i, ∃ r ≤ c,
        AtCenter (o.dialX (row π h i)) (DMap.mk ((a.swing i).rack.T q).src) r) :
    a.Budget := by
  intro y h
  obtain ⟨c, e⟩ := p y h
  refine ⟨max 0 c, ?_⟩
  filter_upwards [e] with i f
  intro q u
  obtain ⟨r, b, d⟩ := f q u
  exact d.toll b

lemma Stops.nonempty [Forge.DialLaw] (p : a.Stops s) (y) :
    ∀ᶠ i in W.f, (a.tacks y i).Nonempty :=
  p.permits.mono fun _ e => e.tack y _

lemma Stops.sync (p : a.Stops s) (v : a.Shown) {y} (hy : o.High τ y) :
    ∀ᶠ i in W.f, ∀ q ∈ a.tacks y i, (a.swing i).Sync y q := by
  filter_upwards [v, p.satellites] with i e j
  exact fun _ u => e.sync j hy u.1

variable [RoofLaw] [PricingAPI]

structure Warm (a : Gondola h π o τ) (s : ℕ → ℕ) (m : Meter) : Prop extends a.Stops s where
  ok : m.OK
  released : ∀ᶠ i in W.f, o.Released (row π h i) (a.pay i) τ m
  shown : a.Shown

variable [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw] [WeirAPI]

lemma Warm.snug {m} (p : a.Warm s m) (b : a.Budget) : a.Snug := by
  have ready : ∀ᶠ i in W.f, (a.swing i).Ready o.d :=
    p.permits.mono fun _ e => e.kite _
  have flies : ∀ᶠ i in W.f, (a.swing i).Flies o.d m τ.label τ.a (a.pay i).rate := by
    filter_upwards [p.released, p.satellites] with i r j using r.flies j
  have tgt := uniform_tgt p.ok ready p.permit.rate p.rate flies
  constructor
  · intro x
    have e := uniform_S_src (lo := τ.label + o.card.bar * τ.a) ready
      (by
        intro y l
        have hy : o.High τ y := l.le
        obtain ⟨c, h⟩ := b y hy
        refine ⟨c, ?_⟩
        filter_upwards [h, p.sync p.shown hy, p.nonempty y] with i f g u
        obtain ⟨_, v⟩ := u
        exact ⟨_, g _ v, f _ v⟩)
      x
    obtain ⟨c, f⟩ := e
    obtain ⟨d, g⟩ := tgt x
    refine ⟨max c d, ?_⟩
    filter_upwards [f, g] with i fi gi
    exact fun _ h => ⟨(fi _ h).mono (le_max_left _ _), (gi.1 _ h).mono (le_max_right _ _)⟩
  · intro y hy
    obtain ⟨c, f⟩ := b y hy
    obtain ⟨d, g⟩ := tgt y
    refine ⟨max c d, ?_⟩
    filter_upwards [f, g, p.sync p.shown hy] with i fi gi w
    exact fun _ h => ⟨(fi _ h).mono (le_max_left _ _), (gi.2 _ (w _ h)).mono (le_max_right _ _)⟩

end Gondola

variable [GeneralizedBooleanAlgebra Z] [MintLaw]

variable [RoofLaw]

/-- Sample arrival, at one perch. -/
def Gondola.Settled (a : Gondola h π o τ) : Prop :=
  o.Unlocked h a.g τ ∧
    (o.carousel h a.g τ).Panels
      (fun i => o.carousel (row π h i) (a.pay i) τ)
      o.d ((bareDepot K .direct).crowd h.ex π t.fx n).bup
      ((bareDepot K .direct).crowd h.ey π t.fy n).bup
      ((bareDepot K .direct).scan h.ex π t.fx n)
      ((bareDepot K .direct).scan h.ey π t.fy n)

/-- Sampling carriage at a knapsack. -/
abbrev carriage (k : Knapsack) (d : Crew K T) (π : (W.bind R).Reindex V)
    (o : Thermo t) (g : Grant Z d.years V n) (q : RowGrants Z d π n) (τ : Task Z) (l : Aglet J) :
    Gondola (k.perch d V t n) π o τ :=
  ⟨d.p, l, g, q⟩

namespace Thermo

variable [PricingAPI] {s : ℕ → ℕ} {d : Crew K T}
    {g : Grant Z d.years V n} {q : RowGrants Z d π n}

/-- Assemble a sample crossing from per-carriage settlements. -/
lemma landing_scan [PavingLaw]
    (src : o.Alpine s d V n g τ)
    (rows : ∀ᶠ i in W.f,
      o.Alpine s (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i) τ)
    (rate : Tendsto (fun i => (q i).rate) W.f (nhds g.rate))
    (x : d.years.Choir π d.p s t.fx n)
    (y : d.years.Choir π d.p s t.fy n)
    (go : ∀ k : Knapsack, k.Sound → ∀ l {m},
      (carriage k d π o g q τ l).Warm s m →
      (carriage k d π o g q τ l).Settled) :
    o.Landing s (.scan d π n) g q τ := by
  refine Clinics.scan ?_ src (rows.mono fun _ h => h.toLicense) rate x y
  intro m ok rr
  have per (k : Knapsack) (f : k.Sound) :
      ∃ l, (carriage k d π o g q τ l).Settled := by
    have b := Permit.of_license src.toLicense f.toFits
    obtain ⟨l, c, e⟩ := exact_satellite o _ b.validAt τ
    refine ⟨l, go k f l (m := m) ?_⟩
    refine ⟨⟨b, c, ?_, c.rows π e, rate⟩, ok, ?_, ?_⟩
    · exact rows.mono fun _ a => Permit.of_license a.toLicense f.toFits
    · exact rr.mono fun _ h => h k f
    · exact (rows.and rr).mono fun _ h => (h.1.base h.2.access k f).showing
  exact ⟨fun k f => (per k f).choose_spec.1, fun k f => (per k f).choose_spec.2⟩

end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
