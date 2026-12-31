module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Recognition

/-!
# §S6 statements (including intervals not assumed situated in regular grids)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} {x y : F.Generic}

/-- An actual raw interval with both charges finite at both ends.
See Raw.Recognition.good/finite, for every model. -/
structure Page (x y : F.Generic) where
  M : F.Model
  le : x ≤ y
  left : F.Good x
  right : F.Good y

/-- The slope flag of raw tests, including intrinsic characterization
by *both* attainability and extremality of its level sets. -/
structure Reads {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (T : Raw.Tablet L) {x y : L} {le : x ≤ y} (A : Score (RankIcc le)) : Prop where
  l2 : A.L2
  call (t) : T.call x y t = ∫ s, max (s+t) 0 ∂A.law
  first : A.mean = T.bill y - T.bill x
  second : (∫ s, s ^ 2 ∂A.law) = (T.energy x y).toReal
  reaches (t) {z} (hz : z = A.ge (-t) ∨ z = A.gt (-t)) {ε} (he : 0 < ε) :
    ∃ v : RankIcc le, T.good v.val ∧ rdist v z < ε ∧ T.call x y t - ε < T.ask x t v.val
  hem (t) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ z : RankIcc le, T.good z.val → T.call x y t - δ < T.ask x t z.val →
      gap z (A.ge (-t)) < ε ∧ gap (A.gt (-t)) z < ε

namespace Page

variable (P : Page x y)

abbrev chi := P.M.chiOn x y

abbrev totals := P.M.chargesOn x y
abbrev hilb := P.M.hilb x y
abbrev resid := P.M.resid x y
abbrev axis := Raw.axis P.M
abbrev combo (l : ℝ≥0) := Raw.polar P.M l 1
abbrev energy (i : Bool) := (P.axis i).energy x y
abbrev square (l : ℝ≥0) := (P.combo l).energy x y

def mild := P.square 1 < ∞

def budget := (P.square 1).toReal + max (-P.chi.toReal) 0

local notation "r" => rk y - rk x

/-- sw:S6:RR, finite total energy hypothesis. -/
structure Estimate : Prop where
  finite (w) : P.hilb w < ∞
  limit : Tendsto (fun t => P.resid (fun _ => t)) atTop (𝓝 P.chi)
  upper : P.chi ≤ ↑((P.square 1).toReal / 4)

/-- sw:S6:RR second part with finite χ hypothesis.
As in the proof in MS, retain the bounded-ratio qualifier on
residual convergence (see `JointBound` for general asymptotics). -/
structure Converse : Prop where
  axis (i) : P.energy i < ∞
  cost : (P.energy false).toReal + (P.energy true).toReal ≤ 64 * P.budget
  uniform {K : ℝ} (hK : 0 ≤ K) {w : Width} (hw : 0 ≤ w) (ratio : ∀ i, w i ≤ K * w (!i)) :
    |(P.resid w).toReal| ≤ (1 + 32*K) * P.budget
  limit (K) : Tendsto P.resid (growing K) (𝓝 P.chi)
  combo {l} (hl : 0 < l) : P.square l < ∞
  polar {l} (hl : 0 < l) : P.chi.toReal ≤ (P.square l).toReal / (4*(l : ℝ))
  centered {l : ℝ≥0} (hl : 0 < l) :
    P.chi.toReal - P.totals false * P.totals true / (r) ≤
      ((P.square l).toReal - ((l:ℝ)*P.totals false + P.totals true)^2 / (r)) / (4*(l : ℝ))

def J (A : Bool → Score (RankIcc P.le)) (w : Width) :=
  ∫ z, max (z.1+w false) 0 * max (z.2+w true) 0 ∂((A false).pairLaw (A true))

def mainTerm (w : Width) :=
  w true * (P.axis false).call x y (w false) + w false * (P.axis true).call x y (w true) -
  (r) * w false * w true

/-- sw:S6:joint. Pairing is exactly the mixed moment. -/
structure JointBound (A : Bool → Score (RankIcc P.le)) : Prop where
  slopes (i) : Reads (P.axis i) (A i)
  monotone : Monotone (fun w => P.J A w - (P.hilb w).toReal)
  deficit (w) :
    P.J A w - (P.hilb w).toReal ∈ Set.Icc 0 ((A false).pair (A true) - P.chi.toReal)
  upper : P.chi.toReal ≤ (A false).pair (A true)
  equality :
    P.chi.toReal = (A false).pair (A true) ↔ ∀ w, (P.hilb w).toReal = P.J A w
  expansion : Tendsto (fun w => (P.hilb w).toReal - P.mainTerm w) atTop (𝓝 P.chi.toReal)

end Page

/-- The results at every model, every page. The regular field fixes the
slope flags in `JointBound` to the ambient axes calculus, matching
sw:S8 and the transverse theory without further transport. -/
structure Laws (F : Fam D) : Prop where
  estimate {x y : F.Generic} (P : Page x y) (h : P.mild) :
    P.Estimate
  converse {x y : F.Generic} (P : Page x y) (h : P.mild) (f : P.chi ≠ ⊥) :
    P.Converse
  joint {x y : F.Generic} (P : Page x y) (h : P.mild) (f : P.chi ≠ ⊥) :
    ∃ A, P.JointBound A
  axis {x y : F.Generic} (P : Page x y) {i} (h : P.energy i < ∞) :
    ∃ A : Score (RankIcc P.le), Reads (P.axis i) A
  combo {x y : F.Generic} (P : Page x y) {l} (hl : 0 < l) (h : P.square l < ∞) :
    ∃ A : Score (RankIcc P.le), Reads (P.combo l) A
  regular {x y : F.Generic} (P : Page x y) (h : F.Cell x y) (f : P.M.FiniteChi) :
    P.mild ∧ P.chi ≠ ⊥ ∧ P.JointBound (fun i => ((P.M.axis i).slice' P.le).hn)

namespace Reads

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {T : Raw.Tablet L} {x y : L} {le : x ≤ y}
  {A B : Score (RankIcc le)}

private structure Last (T : Raw.Tablet L) (A : Score (RankIcc le)) : Prop where
  attain (t) {ε} (he : 0 < ε) :
    ∃ z : RankIcc le, T.good z.val ∧ rdist z (A.ge (-t)) < ε ∧ T.call x y t - ε < T.ask x t z.val
  final (t) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ z : RankIcc le, T.good z.val → T.call x y t - δ < T.ask x t z.val →
      gap z (A.ge (-t)) < ε

private lemma Last.agree (h : Last T A) (k : Last T B) : A ≤ B := by
  intro s
  let t := -s
  have e : s = -t := (neg_neg s).symm
  rw [e]
  apply gap_nonpos.mp
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,p,f⟩ := k.final t (half_pos he)
  obtain ⟨z,g,d,v⟩ := h.attain t (lt_min p (half_pos he))
  have a := f z g ((sub_le_sub_left (min_le_left ..) _).trans_lt v)
  rw [rdist_comm] at d
  have b := (gap_le_rdist _ _).trans (((lt_min_iff.mp d).2).le)
  linarith only [a,b,gap_triangle (A.ge (-t)) z (B.ge (-t))]

private lemma last (h : Reads T A) : Last T A := by
  refine ⟨fun t => h.reaches t (.inl rfl),?_⟩
  intro t ε e
  obtain ⟨δ,p,f⟩ := h.hem t e
  exact ⟨δ,p,fun z g v => (f z g v).1⟩

theorem unique (h : Reads T A) (k : Reads T B) : A = B :=
  (h.last.agree k.last).antisymm (k.last.agree h.last)

theorem on_grid (h : Reads T A) {D : Degree L} (k : Raw.Badge T D le) :
    A = (D.slice' le).hn := by
  suffices b : Last T (D.slice' le).hn from
    (h.last.agree b).antisymm (b.agree h.last)
  have e (v w : RankIcc le) : gap v w = gap v.val w.val := by
    rw [gap,gap,RankIcc.rk_eq,RankIcc.rk_eq,sub_sub_sub_cancel_right]; rfl
  constructor
  · intro t ε he
    obtain ⟨z,g,l,u,d,v⟩ := k.reaches t he
    exact ⟨⟨z,l,u⟩,g,by rw [rdist,e,e]; exact d,v⟩
  · intro t ε he
    obtain ⟨δ,p,f⟩ := k.largest t he
    exact ⟨δ,p,fun z g v => by rw [e]; exact f z.val g z.lower z.upper v⟩

end Reads

/-- sw:S5:axis in the two-width family formulation. -/
structure AxisFormulas (F : Fam D) : Prop where
  prefix_finite {y : F.Generic} (P : Page ⊥ y) (w) :
    P.hilb w < ∞
  convex {x y : F.Generic} (P : Page x y) (f : ∀ w, P.hilb w < ∞)
      (i) (c u v : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    let H (t : ℝ) := (P.hilb (wp i t c)).toReal
    H (a*u + b*v) ≤ a*H u + b*H v
  rate {x y : F.Generic} (P : Page x y) (f : ∀ w, P.hilb w < ∞) (i a) :
    Tendsto (fun b => (P.hilb (wp i a b)).toReal / b)
      atTop (𝓝 ((P.axis i).call x y a))

def mass (M : F.Model) (l : ℝ≥0) (x y : F.Generic) : ℝ :=
  (l:ℝ)^2 * ((Raw.axis M false).energy x y).toReal +
  ((Raw.axis M true).energy x y).toReal + (l:ℝ) * |(M.chiOn x y).toReal|

/-- Addendum in §S6 after RR; equation (sw:S6:grid).
Weighted the three quantities separately to specify dependence on l. -/
structure Supplement (F : Fam D) : Prop where
  ray {x y : F.Generic} (P : Page x y)
      {l} (p : 0 < l) (m : P.square l < ∞) :
    (∀ w, P.hilb w < ∞) ∧
    ∃ c ≤ (↑((P.square l).toReal / (4*(l:ℝ))) : EReal),
      Tendsto (fun t => P.resid (wp false t (l*t))) atTop (𝓝 c) ∧
        (c ≠ ⊥ → P.mild ∧ P.chi = c)
  grid (M : F.Model) (f : M.FiniteChi) {n} (A : FlagChain F.Generic n)
      {l} (p : 0 < l) (h : (Raw.polar M l 1).Grid A) :
    ∑ i, mass M l (A.lo i) (A.hi i) ≤
      81 * (∑ i, ((Raw.polar M l 1).energy (A.lo i) (A.hi i)).toReal) +
        65 * (l:ℝ) * (-M.chi.toReal)

end OAI.NumberTheory.Langlands.BlochKato.Joint
