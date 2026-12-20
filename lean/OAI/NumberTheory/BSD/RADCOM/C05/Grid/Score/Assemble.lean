module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Moment
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Config
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PositiveScore
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Shape
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Avg

/-!
# Assemble positive score, modulo coordinate linear algebra
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

open MeasureTheory Gauss

variable {k : Kinds} {s : Shape k}

/-- Encoding of widths and faces. -/
public structure Chart (s : Shape k) where
  config : Config
  conf : config.Valid s.IsFace
  low : config.ValidLow s.Node
  scale : ℝ
  pos : 0 < scale
  enc : Duo → HMat ℕ
  add (u v) : enc (u + v) = enc u + enc v
  valid {u : Duo} {rw} : u.In (cond rw ⊤ ⊥) → s.Valid rw (enc u)
  step {d} {rw} : Duo.Cost (cond rw ⊤ ⊥) d →
    ∃ p, s.Step rw p ∧ enc d = p.wt
  large (i) {u : Duo} : u.Small 1 →
    s.Large (config.face i) (config.face .P) (enc u)
  cap (i) {u : Duo} : u.Small 1 →
    scale * s.cap (config.face i) (enc u) = u.cap i
  bound (u) :
    scale * s.cap (config.face .A) (enc u) +
    scale * s.cap (config.face .B) (enc u) +
    scale * s.cap (config.face .C) (enc u) +
    scale * s.cap (config.face .H) (enc u) ≤
      max (u false).a 0 + max (u false).b 0 + max (u true).a 0 + max (u true).b 0

public structure Decoder (k : Kinds) (p : Pairs) (L : ℝ) where
  chart : Chart (k.coord (p.axes 2))
  dec : HMat ℕ → Duo
  roundtrip {A} : k.Valid (p.axes 2) true A → chart.enc (dec A) = A
  bounded {X : Type} [MeasurableSpace X] {M : ℕ → ℝ} {μ : Measure X}
    [IsProbabilityMeasure μ] {g} : GridLaw.IsShift k p 2 M μ g →
    Bounded μ (fun x => dec (g x)) (L⁻¹ ^ 3 * M 3)
  moment {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {β M} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g h} : GridLaw.Law k p 2 β M μ ν g h →
    DeltaLaw (delta μ ν (fun x => dec (g x)) (fun y => dec (h y))) (L⁻¹ ^ 2 * β)

/-! ## Balancedness -/

namespace Chart

variable (c : Chart s) {T : Tower} {C : Sheet} [C.Length]

def τ : ResTest := c.config.d₁.test

def K (W : Grid T C) (u : Duo) : ℝ := c.scale * c.τ.len W (c.enc u)

open TestBox

def score (e : Cube.Ends) : ScoreTest :=
  ⟨c.τ, c.enc (test e), c.scale, -(test e).model⟩

theorem eval (W : Grid T C) (e) :
    (c.score e).eval W 1 = c.K W (test e) - (test e).model := by
  simp only [score, ScoreTest.eval, K, div_one, sub_eq_add_neg]

theorem τ_valid : c.τ.Valid s.Node := c.low.one

theorem all_valid (u) : s.Valid true (c.enc u) :=
  c.valid (fun _ _ => trivial)

variable {W : Grid T C} {rw : Bool}

def values (W : Grid T C) (u : Duo) : Values :=
  c.config.vals c.scale (W.sections s) (c.enc u)

theorem values_k (u) : (c.values W u).k = c.K W u :=
  congrArg (c.scale * ·) (c.τ_valid.len_congr
    (fun _ i => congrFun (W.sections_X i) _)
    (fun _ _ i _ _ => congrFun (congrFun (W.sections_res i) _) _))

variable [C.Linear KB]

theorem klaw (h : W.IsGrid s true 1) : KLaw (c.K W) where
  nonneg _ := mul_nonneg c.pos.le (c.τ.len_nonneg ..)
  bound u := by
    have p := c.config.vals_k_le c.pos.le W (c.enc u)
    have hr (i : Label) (hi : i.free ≤ 1) :
        (c.config.vals c.scale W (c.enc u)).r i =
          c.scale * s.cap (c.config.face i) (c.enc u) := by
      simp only [Config.vals, h.rk (c.low i hi) (c.all_valid u), one_mul]
    rw [hr .A (by decide), hr .B (by decide), hr .C (by decide), hr .H (by decide)] at p
    exact p.trans (c.bound u)
  mid u d cost := by
    obtain ⟨p, hp, e⟩ := c.step (rw := true) cost
    unfold K
    rw [c.add (u+d), c.add u, e]
    exact Config.vals_mid_k (D := s.dom true)
      c.low c.pos.le (s.dom_closed true) h.toRegular (c.all_valid u) hp

variable [Grid.SectionsTheory]

section

variable [T.Laws] [C.Complete] [C.HonestMeets] [C.Ab]

theorem good (h : W.IsGrid s rw 1) {u : Duo} (a : u.Box (cond rw ⊤ ⊥)) :
    c.config.GoodSite (W.sections s) (s.all rw) (c.enc u) where
  conf := c.conf
  site := h.sections_regular.site (c.valid a.1)
  mono i := h.res_mono (c.large i a.2) (c.valid a.1)

theorem full (h : W.IsGrid s rw 1) (g : ∀ ⦃F⦄, s.IsFace F → W.Full s rw 1 F) :
    FullProfile (cond rw ⊤ ⊥) (c.values W) where
  good a := (c.good h a).good c.pos
  cap {u} a := by
    funext i
    change c.scale * W.vol s (c.config.face i) (c.enc u) = _
    rw [g (c.conf i) (c.valid a.1), one_mul, c.cap i a.2]
  step {u d} cost a b e := by
    obtain ⟨p, hp, eq⟩ := c.step cost
    have P : Nonempty (Grid.Pencil (s.all rw) (W.sections s)
        (c.enc u) (c.enc (u+d)) (c.enc (u+d+d))) := by
      rw [c.add (u+d), c.add u, eq]
      exact h.sections_regular.pencil (s.all_closed rw) (c.valid a.1) hp
    obtain ⟨P⟩ := P
    exact (c.good h a).step (c.good h b) (c.good h e) P c.pos

theorem K_model (h : W.IsGrid s rw 1) (g : ∀ ⦃F⦄, s.IsFace F → W.Full s rw 1 F)
    {u : Duo} (mem : u.In (cond rw ⊤ ⊥)) (hs : u.Small 5) :
    c.K W u = u.model := by
  rw [← c.values_k]
  exact (c.full h g).k_eq mem hs

end

theorem balanced (e) : (c.score e).Balanced s where
  valid := c.τ_valid
  width := c.valid (test_has ⊥ e).mem
  nonneg := c.pos.le
  zero h g := by
    have b := test_has ⊥ e
    rw [c.eval, c.K_model h g b.mem (small b), sub_self]

end Chart

open TestBox

/-! ## Comparison and assembly -/

namespace Decoder

variable {p : Pairs} {L : ℝ} (d : Decoder k p L)
  {X : Type} {T : Tower} (W : X → GridSample T)

def lane (x : X) := d.chart.K (W x).grid

variable [MeasurableSpace X] {μ : Measure X} {M : ℕ → ℝ} {g : X → HMat ℕ}

theorem obs_eq (h : GridLaw.IsShift k p 2 M μ g) :
    observed (fun x => d.dec (g x)) (d.lane W) = fun x =>
      d.chart.scale * d.chart.τ.len (W x).grid (d.chart.enc base + g x) := by
  funext x
  simp only [observed, lane, Chart.K, d.chart.add, d.roundtrip (h.valid x)]

theorem sample [IsProbabilityMeasure μ] (h : GridLaw.IsShift k p 2 M μ g)
    (grid : ∀ x, (W x).grid.IsGrid (k.coord (p.axes 2)) true 1)
    (integ : Integrable
      (fun x => d.chart.τ.len (W x).grid (d.chart.enc base + g x)) μ) :
    Sample μ (fun x => d.dec (g x)) (L⁻¹ ^ 3 * M 3) (d.lane W) where
  bounds := d.bounded h
  law x := d.chart.klaw (grid x)
  integrable := by
    rw [d.obs_eq W h]
    exact integ.const_mul _

end Decoder

public theorem assemble [Grid.SectionsTheory]
    (decoders : ∀ {k : Kinds} {p : Pairs} {pool}, p.Valid k pool →
      ∀ (n : ℕ), 0 < (n : ℝ) → Nonempty (Decoder k p n)) :
    PositiveScore where
  exists_tests {k} {p} {pool} hp {β} hβ M := by
    classical
    obtain ⟨n, hn, price, hprice, ε, he, margin⟩ := choose_scale hβ (M 3)
    obtain ⟨d⟩ := decoders hp n hn
    refine ⟨price, hprice, ε, he, Finset.univ.image d.chart.score, ?_, ?_⟩
    · intro S hS
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hS
      exact d.chart.balanced e
    intro T _ X Y _ _ μ _ ν _ g h law L R cmp cost ic cheap nn P ae
    have test := d.chart.τ_valid
    have val := d.chart.all_valid base
    have a := d.sample L law.lane cmp.left (cmp.int_left test val)
    have b := d.sample R law.step cmp.right (cmp.int_right test val)
    obtain ⟨e, y, hy, le⟩ := positive he hprice margin (d.moment law) a b
      (fun x _ hs => d.chart.K_model (cmp.left x) (fun _ i => cmp.full x i)
        (fun _ _ => trivial) hs)
      (by
        rw [d.obs_eq L law.lane, d.obs_eq R law.step, avg_const_mul, avg_const_mul]
        exact mul_le_mul_of_nonneg_left (cmp.le test val) d.chart.pos.le)
      ic cheap nn ae
    refine ⟨d.chart.score e, Finset.mem_image_of_mem _ (Finset.mem_univ e), y, hy, ?_⟩
    rw [d.chart.eval]
    exact le


end OAI.NumberTheory.BSD.RADCOM.C05.Four
