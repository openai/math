module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Matches

/-!
# Events and matches

Weather on the scene: full phases (`Cloud`) and absolute phase times (`Sky`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open P2 P3 Stars P4 MeasureTheory

variable {s : Setting} {I J : Finset ℝ}

namespace Setting
variable (s)

/-- Phases. -/
abbrev Cloud := ℝ → Phase s.p

abbrev Range (I : Finset ℝ) := I → Phase s.p

/-- Absolute phase times. -/
def time (z : s.Cloud) : s.k.Sky :=
  fun i => ⟨(z i).time, (z i).time_mem⟩

lemma readable : Measurable s.time :=
  measurable_pi_iff.mpr fun i => (Phase.measurable_time.comp (measurable_pi_apply i)).subtype_mk

/-- Extend from the active axes by using a dummy value (never use
an inactive coordinate for phase comparisons). -/
def expand (I : Finset ℝ) (z : s.Range I) : s.Cloud :=
  fun i => if h : i ∈ I then z ⟨i,h⟩ else Classical.ofNonempty

lemma expand_apply (z : s.Range I) {i} (h : i ∈ I) : s.expand I z i = z ⟨i,h⟩ := dite_eq_left h

lemma expandMeas (I : Finset ℝ) : Measurable (s.expand I) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i ∈ I
  · simp only [expand,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [expand,dite_eq_right h]
    exact measurable_const

abbrev event (I : Finset ℝ) (U : Set s.Cloud) :=
  s.expand I ⁻¹' U

/-- Event on a specified set of axes. -/
structure Local (I : Finset ℝ) (U : Set s.Cloud) : Prop where
  meas : MeasurableSet U
  iff {x y} : Set.EqOn x y I → (x ∈ U ↔ y ∈ U)

variable {s}

abbrev subIndex (e : I ⊆ J) : I ↪ J :=
  (Function.Embedding.refl _).subtypeMap e

lemma Local.sub {U : Set s.Cloud} (h : s.Local I U) (e : I ⊆ J) :
    (fun z : s.Range J => z ∘ subIndex e) ⁻¹' s.event I U = s.event J U :=
  Set.ext fun _ => h.iff fun _ m => by rw [s.expand_apply _ m,s.expand_apply _ (e m)]; rfl

lemma local_time {U : Set s.k.Sky} (h : s.k.On I U) :
    s.Local I (s.time ⁻¹' U) :=
  ⟨s.readable h.meas, fun e => h.iff (fun _ hi => Subtype.ext (congrArg Phase.time (e hi)))⟩

/-- Lift of old time minus new time with winding h. -/
def span (s : Setting) (i j : ℝ) (h : ℤ) (r : s.k.Sky) : ℝ :=
  (r i : ℝ) - r j + h * s.k.l

lemma span_meas (s : Setting) (i j h) : Measurable (s.span i j h) :=
  ((s.k.measurable_val i).sub (s.k.measurable_val j)).add measurable_const

end Setting

/-- Matching winding. -/
def Setting.Match (s : Setting) (i j : ℝ) (w : Window) (r : s.k.Sky) (h : ℤ) : Prop :=
  0 < w (s.span i j h r)

variable {X : Scene s} {w : Window} {i j : ℝ} {r : s.k.Sky}

lemma Setting.on_match (mi : i ∈ I) (mj : j ∈ I) (w h) :
    s.k.On I {r | s.Match i j w r h} := by
  have m : Measurable w := w.smooth'.continuous.measurable
  refine ⟨measurableSet_lt measurable_const (m.comp (s.span_meas i j h)), fun _ _ e => ?_⟩
  simp only [_root_.Set.mem_ofPred, Match, span, e _ mi,e _ mj]

abbrev Setting.Small (s : Setting) (w : Window) := ShortWind s.k.l (fun _ : Unit => w)

lemma Setting.Small.unique (g : s.Small w)
    {h k} (a : s.Match i j w r h) (b : s.Match i j w r k) : h = k := by
  obtain ⟨x,y,l,p⟩ := g
  obtain ⟨a₁,a₂⟩ := p () _ a
  obtain ⟨b₁,b₂⟩ := p () _ b
  apply s.k.unique (x := (r i : ℝ) - r j)
  change |s.span i j h r - s.span i j k r| < _
  rw [abs_lt]
  constructor <;> linarith

lemma Setting.Small.finite (g : s.Small w) :
    ∃ l : Finset ℤ, ∀ {i j r h}, s.Match i j w r h → h ∈ l := by
  obtain ⟨x,y,_,p⟩ := g
  refine ⟨Finset.Icc ⌈(x-s.k.l)/s.k.l⌉ ⌊(y+s.k.l)/s.k.l⌋, fun {i j r h} a => ?_⟩
  obtain ⟨b,c⟩ := p () _ a
  obtain ⟨_,_⟩ := (r i).property
  obtain ⟨_,_⟩ := (r j).property
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ s.k.pos,le_div_iff₀ s.k.pos]
  unfold Setting.span at *
  constructor <;> linarith

lemma mono_spoke (w : Window) : (monochrome w).Valid := .const _

lemma mono_apply (w : Window) (t g) : (monochrome w).seam ⟨t,g⟩ = w t :=
  (mono_spoke w).apply _

lemma mono_compact (w : Window) : (monochrome w).seam.Compact := (mono_spoke w).compact

lemma mono_match {X : Scene s} (e : X.Edge i j w) (z : s.Range X.face) {h}
    (a : (monochrome w).seam.Matches (z ⟨i,e.left⟩, z ⟨j,e.right⟩) h) :
    s.Match i j w (s.time (s.expand _ z)) h := by
  obtain ⟨g,p⟩ := a.spoke
  rw [mono_apply] at p
  simp only [Setting.Match,Setting.span,Setting.time,s.expand_apply z e.left,s.expand_apply z e.right]
  exact p

namespace Scene
variable (X)

/-- Every edge has a matching winding. -/
def fair : Set s.k.Sky :=
  {r | ∀ ⦃i j w⦄, X.Edge i j w → ∃ h, s.Match i j w r h}

end Scene

/-- Redundancy condition for the box B and event U. -/
structure Redundant (X : Scene s) (B : Chest s) (U : Set s.Cloud) : Prop where
  face : X.face = B.face
  longer {i t : ℝ} : X.Pin i t → B.time i ≤ t
  heavy {i j : ℝ} {w : Window} (e : X.Edge i j w) :
    ∀ z ∈ s.event B.face U,
      (monochrome w).seam.Heavy (B.time i) (B.time j)
        (z ⟨i,face ▸ e.left⟩, z ⟨j,face ▸ e.right⟩)

namespace Chest

variable (B : Chest s)

/-- Sufficient thickness for this box at a given time bound. -/
structure Threshold (R : ℝ) (n : ℕ) : Prop where
  high (i : ℝ) : i ∈ B.face → B.time i ≤ n
  thick (i j : ℝ) : i ∈ B.face → j ∈ B.face →
    (B.time i + Real.exp R * B.time j) / Phase.period s.p ≤ n

open Filter

lemma threshold (R : ℝ) : ∃ n, B.Threshold R n := by
  have hi : ∀ᶠ n : ℕ in atTop, ∀ i ∈ B.face, B.time i ≤ n :=
    (eventually_all_finset _).mpr fun _ _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have th : ∀ᶠ n : ℕ in atTop, ∀ i ∈ B.face, ∀ j ∈ B.face,
      (B.time i + Real.exp R * B.time j) / Phase.period s.p ≤ n :=
    (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr fun _ _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n,h,t⟩ := (hi.and th).exists
  exact ⟨n,h,fun _ _ a b => t _ a _ b⟩

def need (R : ℝ) := (B.threshold R).choose

lemma needed (R : ℝ) : B.Threshold R (B.need R) :=
  (B.threshold R).choose_spec

lemma thick {U : Set s.k.Sky}
    (face : X.face = B.face)
    (longer : ∀ ⦃i t⦄, X.Pin i t → B.time i ≤ t)
    (R : ℝ)
    (height : ∀ ⦃i j w⦄, X.Edge i j w → ∀ r ∈ U, ∃ t,
      -R ≤ t ∧ (∃ h, t = s.span i j h r) ∧ (B.need R : ℝ) ≤ w t) :
    Redundant X B (s.time ⁻¹' U) := by
  refine ⟨face,@longer,?_⟩
  intro i j w e z m
  obtain ⟨t,b,⟨h,q⟩,l⟩ := height e (s.time (s.expand _ z)) m
  have x : i ∈ B.face := face ▸ e.left
  have y : j ∈ B.face := face ▸ e.right
  simp only [Setting.span,Setting.time,s.expand_apply z x,s.expand_apply z y] at q
  exact Seam.heavy_of_spoke (B.pos _ y).le q b (fun _ => by
    rw [mono_apply]; exact ((B.needed R).thick _ _ x y).trans l)

end Chest

namespace Venue

lemma Heavy.redundant {S : Venue s.k} {D : Desk s.k} {R : ℝ} {U : Set s.k.Sky}
    (h : S.Heavy D U R (D.chest.need R)) :
    Redundant S.house D.chest (s.time ⁻¹' U) := by
  refine D.chest.thick h.face.symm ?_ R ?_
  · intro i t p
    rcases (S.scene.light_pin _).mp p with p|⟨n,rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := S.pin_iff.mp p
      rw [S.rim_cast]
      exact ((D.chest.needed R).high _ h.root).trans
        ((Nat.cast_le.mpr h.pin).trans (lt_add_one _).le)
    · change D.time _ ≤ _
      simp [Desk.time,h.crit n]
  · intro i j w e r m
    obtain ⟨a,rfl,rfl⟩ := S.edge_iff.mp ((S.scene.light_edge _ _).mp e)
    obtain ⟨t,p,g,l⟩ := h.thick r m i a
    exact ⟨t,(abs_le.mp p).1,g,l.le⟩

lemma matched {S : Venue s.k}
    (covers : ∀ i : ℝ, S.Leaf i → X.Edge i S.root (S.wind i ())) :
    X.fair ⊆ s.k.matchesOf S.toAster :=
  fun _ h => Schedule.mem_matchesOf_iff.mpr (fun i e => h (covers i e))

lemma house_edges (S : Venue s.k) (i) (e : S.Leaf i) :
    S.house.Edge i S.root (S.wind i ()) :=
  (S.scene.light_edge _ _).mpr (S.leaf_edge e)

lemma joint_edges {S : Venue s.k} {Y : Ground s}
    (j : S.scene.Joint Y X) (i) (e : S.Leaf i) :
    X.Edge i S.root (S.wind i ()) :=
  j.edge.mpr (.inl (S.leaf_edge e))

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
