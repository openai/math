module
public import OAI.NumberTheory.BSD.C04.Cells.TapeLim
public import OAI.NumberTheory.BSD.C04.D.Diagram
public import OAI.NumberTheory.BSD.C04.Down.Limit
public import OAI.NumberTheory.BSD.C04.E.Probes
public import OAI.NumberTheory.BSD.C04.First.Criterion
public import OAI.NumberTheory.BSD.C04.First.Geometry.Chart
public import OAI.NumberTheory.BSD.C04.First.Geometry.Layout
public import OAI.NumberTheory.BSD.C04.First.Profiles.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04
open C02

/-- Common unit scale from component to total lattice. -/
abbrev GRW.mass (b : GRW) : ℝ :=
  b.W * (b.R : ℝ)^b.g

lemma GRW.mass_pos (b : GRW) : 0 < b.mass :=
  mul_pos (Nat.cast_pos.mpr b.W_pos) (pow_pos (Nat.cast_pos.mpr b.R_pos) _)

lemma GRW.mass_mul_vol (b : GRW) (K : NF) :
    b.mass * (b.coord K).vol K = (b.R : ℝ)^b.g := by
  have hw : (b.W : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ) |>.mpr b.W_pos).ne'
  rw [mass, b.vol_coord, mul_right_comm, mul_inv_cancel₀ hw, one_mul]

namespace First

lemma Chart.mass_mul_vol {b : GRW} (c : Chart (Fin b.g)) (K : NF) :
    b.mass * (c.coord K).vol K = (c.A.det : ℝ) := by
  have hw : (b.W : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ) |>.mpr b.W_pos).ne'
  have hr : (b.R : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ) |>.mpr b.R_pos).ne'
  have hd : (K.deg : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ) |>.mpr K.deg_pos).ne'
  rw [GRW.mass, Coord.vol, c.mult_coord]
  field_simp

variable {I : Type} {K : I → NF} {b : GRW} {C : ℝ}

/-- Initial tape limit, also allowing other scalar widths. -/
abbrev Initial (u : Ultrafilter I) (H : ∀ k, Hub C (b.scale (K k)) (K k)) (w : ℝ) :=
  TapeLim u H (fun k => b.coord (K k)) w (fun _ => b.mass)

/-- Residual tape limit. -/
abbrev Residual (u : Ultrafilter I) (H : ∀ k, Hub C (b.scale (K k)) (K k))
    (c : Chart (Fin b.g)) (w : ℝ) :=
  TapeLim u H (fun k => c.coord (K k)) w (fun _ => b.mass)

variable {u : Ultrafilter I} {H : ∀ k, Hub C (b.scale (K k)) (K k)}

open Filter

lemma total_initial {w : ℝ} (M : Initial u H w) :
    total M.a.L = (b.R : ℝ)^b.g * max w 0 :=
  M.total_tape <| tendsto_const_nhds.congr fun _ => (b.mass_mul_vol _).symm

lemma total_residual {c : Chart (Fin b.g)} {w : ℝ} (R : Residual u H c w) :
    total R.a.L = (c.A.det : ℝ) * max w 0 :=
  R.total_tape <| tendsto_const_nhds.congr fun _ => (c.mass_mul_vol _).symm

lemma total_residual_state {c : Chart (Fin b.g)} {X : State (Fin b.g)}
    (R : Residual u H c X.2) (hc : c.A = X.1) :
    total R.a.L = X.rank := by
  rw [total_residual, State.rank, ← hc, c.pd.delta]

open Label

/-- Profile flag, in a residual limit, testing only a subset of the axes.
One tint; vertical labels. -/
def subprofile {c : Chart (Fin b.g)} {w : ℝ}
    (E : Geo) (R : Residual u H c w) (B : Box) (z : Tint) (β : Fin b.g → ℝ)
    (A : Finset (Fin b.g)) (p : Fin b.g → Pt) : F R.a.L :=
  (R.r₁.down (fun k => (H k).vdown E (c.layout (K k)) w B z p)).profile B.h
    ((A : Set (Fin b.g)).indicator β)

/-- In a residual limit, the patch for additional thickness on a wall,
on a single tint. -/
def wallPatch {c : Chart (Fin b.g)} {w : ℝ}
    (E : Geo) (R : Residual u H c w) (n : I → ℕ)
    (B : Box) (z : Tint) (j : Fin b.g) (l : ℤ) (t : ℚ) : R.a.L :=
  R.r₁.lim (fun k => (divs (n k) (c.v j) l).sup fun q =>
    ((H k).vdown E (c.layout (K k)) w B z (fun _ => q)).cut
      (Age.yPrefix j (t / (L (n k) : ℝ)^2)))

/-- Indexing data and laws supplied by detection. -/
structure Indexed (E : Geo) (pr : Set Nat.Primes) (n : I → ℕ)
    (M : Initial u H b.W) (S : SpecSet M.a.L) where
  res (c : Chart (Fin b.g)) (w : ℝ) : Residual u H c w
  cut : b.Index pr → M.a.L
  zero : cut 0 = ⊥
  sup {i j} (hi : 0 ≤ i) (hj : 0 ≤ j) : cut (i ⊔ j) = cut i ⊔ cut j
  height {i} (hi : 0 ≤ i) : M.a.ht (cut i) = 0
  rank {i} (hi : 0 ≤ i) : total M.a.L - len (cut i) = (b.state i).rank
  specified {i} (hi : 0 ≤ i) : S.cut (cut i)
  proj {i : b.Index pr} (hi : b.Valid i) (c : Chart (Fin b.g)) (hc : c.A = (b.state i).1) :
    Ambient.Surj M.a (res c (b.state i).2).a
  ker {i : b.Index pr} (hi : b.Valid i) (c : Chart (Fin b.g)) (hc : c.A = (b.state i).1) :
    (proj hi c hc).ker = cut i
  prime {i : b.Index pr} (hi : b.Valid i) (c : Chart (Fin b.g)) (hc : c.A = (b.state i).1)
      (p : pr) (t : ℝ) (ht : 0 ≤ t) :
    (proj hi c hc).push (cut (i + TIndex.prime p t)) = (res c (b.state i).2).prim p t
  wall {i : b.Index pr} (hi : b.Valid i) (c : Chart (Fin b.g)) (hc : c.A = (b.state i).1)
      (j : Fin b.g) (l : ℤ) (t : ℚ) (ht : 0 < t) (ha : t ≤ c.a j)
      (B : Box) (hu : B.m ≤ (b.state i).2) (z : Tint) :
    wallPatch E (res c (b.state i).2) n B z j l t ≤
      (proj hi c hc).push (cut (i + TIndex.wall ((c.v j).wall l) t))
  triangle {i : b.Index pr} (hi : b.Valid i) {v r w}
      (h : TapeTriangle (b.state i).1 v r w) (T : ℚ) (ht : 0 < T) (ht' : T ≤ 1.03) :
    ∃ x, cut i ≤ x ∧ S.cut x ∧
      (b.state i).rank * (T : ℝ)^2 / 32 ≤ len x - len (cut i) ∧
      x ≤ cut (i + TIndex.wall w T) ∧
      ∀ t : ℚ, 0 ≤ t → t ≤ T →
        x ≤ cut (i + TIndex.wall v t) ⊔ cut (i + TIndex.wall r (T - t))
  profile {i : b.Index pr} (hi : b.Valid i) (c : Chart (Fin b.g)) (hc : c.A = (b.state i).1)
      (B : Box) (hu : B.m ≤ (b.state i).2) (z : Tint)
      (β : Fin b.g → ℝ) (hβ : ∀ j, 0 < β j)
      (he : c.M = 1 ∨ ∀ j k, β j = β k)
      (A : Finset (Fin b.g)) (p : Fin b.g → Pt) (hp : ∀ j, p j ∈ Algebraic E) :
    ∃ f, 0 ≤ f ∧ S.flag f ∧
      (proj hi c hc).flag f = subprofile E (res c (b.state i).2) B z β A p ∧
      ∀ {i' : b.Index pr} (hi' : b.Valid i')
        (c' : Chart (Fin b.g)) (hc' : c'.A = (b.state i').1)
        (_hu' : B.m ≤ (b.state i').2)
        (_he' : c'.M = 1 ∨ ∀ j k, β j = β k)
        (A' : Finset (Fin b.g)) (p' : Fin b.g → Pt) (_hp' : ∀ j, p' j ∈ Algebraic E)
        (_h : ∀ x, (∀ j ∈ A, c.act x j = p j) → ∀ j ∈ A', c'.act x j = p' j),
        (proj hi' c' hc').flag f ≤ subprofile E (res c' (b.state i').2) B z β A' p'

end First

open First in
/-- Under field exhaustion and the criterion on specifying limit flags,
the initial tape is indexed. -/
class First.IndexedGap : Prop where
  obtain_indexed (E : Geo) (pr : Set Nat.Primes) (hpr : ∀ p ∈ pr, 2 < p.val)
      {C : ℝ}
      {I : Type} {u : Ultrafilter I} [UFree u] {K n} (hh : High u K n)
      {b : GRW} (H : ∀ k, Hub C (b.scale (K k)) (K k))
      (M : Initial u H b.W) (S : SpecSet M.a.L)
      (crit : FirstCriterion (γ := ProbeGen E b) M.r₁ n (fun k => ((H k).probes E).eval) S.flag) :
    Nonempty (Indexed E pr n M S)

end OAI.NumberTheory.BSD.C04
