module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Motion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Sky.Reflection
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Spacing

/-!
# Synthesizing the inputs

Seeds in their spots, balanced (or at the initial tilt). Build a motion;
in the final Sky, a surviving seed forces survival of the corresponding
input even after multiplication by the denominator squared.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι σ κ : Type} {P : σ → Rect ι}
    {X Y : Sky ι} {e : Aspect} {c : ℝ≥0} {N : ℕ} {δ : ℝ}

namespace Spot

variable {q : Rect ι}

def echo (s : Spot e N δ q) (x : X.R) : Option ι → X.R
  | none => x
  | some i => X.reflect e s.d i x

def tone (s : Spot e N δ q) (x : X.R) (j : Option ι) : X.R :=
  x^s.m * s.echo x j

theorem tone_map {f : X.R →+* Y.R} (hf : Sky.Moves f)
    (s : Spot e N δ q) (x : X.R) (j : Option ι) :
    f (s.tone x j) = s.tone (f x) j := by
  cases j <;> simp [tone, echo, hf.reflect]

def In (s : Spot e N δ q) (x : X.R) : Prop :=
  ∀ j, X.Edge home (normal e j) (s.edges j) x

variable {s : Spot e N δ q} {x : X.R}

theorem In.low (h : s.In x) : X.Edge home (-radial) (-s.lo) x := by
  rw [lo, ← neg_div]
  exact h (none,false)

theorem In.high (h : s.In x) : X.Edge home radial s.hi x := h (none,true)

theorem In.side (h : s.In x) (i : ι) (b : Bool) :
    X.Edge home (side e (i,b)) s.d x := (h (some i,b)).mono (s.room _)

theorem In.power (h : s.In x) (j : Face ι) :
    X.Bound home (normal e j) (walls q j) (x^s.S) :=
  ((h j).bound.pow' s.S).mono (by rw [edges, mul_div_cancel₀ _ s.pos.ne'])

theorem tick_tone (s : Spot e N δ q) (hx : X.Tick c 0 x) (j : Option ι) :
    X.Tick c 0 (s.tone x j) := by
  refine (hx.t_pow _).t_mul ?_
  cases j
  · exact hx
  · exact Sky.tick_reflect hx ..

theorem In.needs (h : s.In x) (hx : X.Reg c e x) (j : Option ι) :
    X.Needs c e x (s.tone x j) := by
  refine (Sky.Needs.refl.pow hx.tick _).mul ?_ hx (hx.pow _)
  cases j with
  | none => exact .refl
  | some i => exact (Sky.reflection s.d_pos (h.side i)).2 c hx.tick

theorem In.bottom (h : s.In x) (j : Option ι) :
    X.Bound home (-radial) (-s.bottom) (s.tone x j) := by
  have h' : X.Edge home (-radial) (-s.lo) (s.echo x j) := by
    cases j
    · exact h.low
    · exact h.low.reflect_neg ..
  exact ((h.low.bound.pow' s.m).mul h'.bound).mono (by unfold Spot.bottom; linarith)

theorem In.top (h : s.In x) (j : Option ι) :
    X.Bound home radial s.top (s.tone x j) := by
  have h' : X.Edge home radial s.hi (s.echo x j) := by
    cases j
    · exact h.high
    · exact h.high.reflect_rad ..
  exact ((h.high.bound.pow' s.m).mul h'.bound).mono (by unfold Spot.top; linarith)

theorem In.pitch (h : s.In x) (j : Option ι) (k : Face ι) :
    X.Bound home (normal e k) ((spike j k + δ)/N) (s.tone x j) := by
  have hd : 0 < δ / N := by linarith [s.bottom_pos, s.bottom_top, s.top_le]
  rcases k with ⟨_|i, b⟩
  · cases b
    · exact (h.bottom j).mono (by simp [spike,center]; linarith [s.bottom_pos])
    · exact (h.top j).mono (by simp [spike,center]; linarith [s.top_le])
  by_cases he : some i = j
  · subst j
    obtain ⟨ph,pl⟩ := Sky.reflect_bounds s.d_pos (h.side i) h.low h.high
    have up : 2*s.hi/e ≤ 1/N + (δ/N)/2 := by
      unfold hi
      convert s.upper using 1
      ring
    have dn : 1/N - (δ/N)/2 ≤ 2*s.lo/e := by
      unfold lo
      convert s.lower using 1
      ring
    cases b
    · refine (((h.side i false).bound.pow' _).mul pl.bound).mono ?_
      simp only [spike, center, ↓reduceIte, add_div, neg_div]
      linarith only [s.small, hd, dn]
    · refine (((h.side i true).bound.pow' _).mul ph.bound).mono ?_
      simp only [spike, center, ↓reduceIte, add_div]
      linarith only [s.small, hd, up]
  · have h' : X.Edge home (normal e (some i,b)) s.d (s.echo x j) := by
      cases j
      · exact h.side i b
      · exact (h.side i b).reflect_other (fun h => he (congrArg some h)) _
    refine (((h.side i b).bound.pow' _).mul h'.bound).mono ?_
    cases b <;> simp [spike,center,he] <;> linarith [s.small, s.d_pos]

end Spot

namespace Layout

variable [Fintype κ] {t : Tranches κ P}

open scoped Classical

def fiber (t : Tranches κ P) (j : σ) := Finset.univ.filter (fun i => t.parent i = j)

variable (l : Layout t e N δ)

def input (x : κ → X.R) (j : σ) : X.R :=
  ∑ i ∈ fiber t j, x i ^ (l.s i).S

def string (x : κ → X.R) (j : Option ι) : X.R :=
  ∑ i, (l.s i).tone (x i) j

theorem input_map (f : X.R →+* Y.R) (x : κ → X.R) (j : σ) :
    f (l.input x j) = l.input (f ∘ x) j := by
  simp [input]

theorem string_map {f : X.R →+* Y.R} (hf : Sky.Moves f) (x : κ → X.R) (j : Option ι) :
    f (l.string x j) = l.string (f ∘ x) j := by
  simp [string, Spot.tone_map hf]

variable {l} {x : κ → X.R}

theorem motion (hx : ∀ i, (l.s i).In (x i)) (h : ∀ i, X.Tick c 0 (x i)) :
    Motion X c e N δ (l.string x) P (l.input x) where
  plant := {
    tick j := .sum (fun i _ => (l.s i).tick_tone (h i) j)
    bound j k := .sum (fun i _ => (hx i).pitch j k)
  }
  tick j := .sum (fun i _ => (h i).t_pow _)
  bound j k := .sum (fun i hi => ((hx i).power k).mono (by
    rw [← (Finset.mem_filter.mp hi).2]
    exact t.sub i k))

theorem string_bound (hx : ∀ i, (l.s i).In (x i)) (j : Option ι) :
    X.Bound home radial (δ/N/4) (l.string x j) :=
  .sum (fun i _ => ((hx i).top j).mono (l.s i).top_le)

theorem away (hx : ∀ i, (l.s i).In (x i)) (j : Option ι) :
    X.away (l.string x j) := by
  obtain ⟨b,hb,h⟩ := lower_pos (fun i => (l.s i).bottom_pos)
  have hr : X.Bound home (-radial) (-b) (l.string x j) :=
    .sum (fun i _ => ((hx i).bottom j).mono (neg_le_neg (h i).le))
  exact hr.away (by linarith)

theorem better (hx : ∀ i, (l.s i).In (x i)) (h : ∀ i, X.Tick 2 0 (x i))
    (j : Option ι) :
    X.better 0 (-(δ/N)) (l.string x j) := by
  have hd : 0 < δ/N := div_pos l.tol (by exact_mod_cast l.pos)
  exact (((motion hx h).plant.tick j).lower
    ((string_bound hx j).edge (b' := δ/N/3) (by linarith)) (by simp) le_rfl).better
      (by push_cast; linarith)

theorem needs_input (hx : ∀ i, (l.s i).In (x i)) (h : ∀ i, X.Tick c 0 (x i)) (i : κ) :
    X.Needs c e (x i) (l.input x (t.parent i)) := by
  refine Sky.Needs.trans (Sky.Needs.refl.pow (h i) (l.s i).S) ?_
  exact Sky.Needs.isolated (p := home) (j := (none,true))
    _ (fun k => x k ^ (l.s k).S) (fun k => (t.q k).lo) (fun k => (t.q k).hi)
    i (by simp [fiber]) (t.q i).le
    (fun k => (h k).t_pow _)
    (fun k => (hx k).power (none,false))
    (fun k => (hx k).power (none,true))
    (fun _ hk => t.gap (Finset.mem_filter.mp hk).2)

theorem needs_string (hx : ∀ i, (l.s i).In (x i)) (h : ∀ i, X.Reg c e (x i))
    (i : κ) (j : Option ι) :
    X.Needs c e (x i) (l.string x j) :=
  ((hx i).needs (h i) j).trans <|
    Sky.Needs.isolated (p := home) (j := (none,true))
      Finset.univ (fun k => (l.s k).tone (x k) j)
      (fun k => (l.s k).bottom) (fun k => (l.s k).top)
      i (Finset.mem_univ _) (l.s i).bottom_top
      (fun k => (l.s k).tick_tone (h k).tick j)
      (fun k => (hx k).bottom j)
      (fun k => (hx k).top j)
      (fun _ _ => l.gap)

theorem survives [Fintype ι] (hx : ∀ i, (l.s i).In (x i))
    (h : ∀ i, X.Reg c e (x i)) (hr : ∀ j, X.Reg c e (l.string x j))
    (hn : ∃ i, ¬X.better c 0 (x i)) (K : ℕ) :
    let d := common (l.string x) K N
    ∃ i, ¬X.better c 0 (d * (d * l.input x i)) := by
  intro d
  obtain ⟨i,hi⟩ := hn
  have rd : X.Reg c e d := .prod (fun j => (hr j).pow _)
  have nd : X.Needs c e (x i) d :=
    .prod (h i) (fun j => (needs_string hx h i j).pow (h i).tick _)
      (fun j => (hr j).pow _)
  have ni := needs_input hx (fun k => (h k).tick) i
  exact ⟨t.parent i, fun a => hi ((nd.mul (nd.mul ni (h i) rd) (h i) rd).nul a)⟩

end Layout
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
