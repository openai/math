module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Copy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Recipe

/-! Successive stripping by ordinary limits. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! Bridge to successive stripping by ordinary limits. -/

section
namespace Strip

variable {C : Type}

/-- An experiment: price as function of temperature,
scale variables, and one auxiliary motion parameter. -/
abbrev Trial (C : Type) := Temp → ((C → ℝ) × ℝ) → ℝ

def beam (ρ : C → ℕ) (j : ℕ) : (C → ℝ) × ℝ :=
  (Scale.axis j ∘ ρ, 0)

/-- Strip the first n ranks by ordinary limits (whether or not
every rank is used). At a rank subtract the cold coefficient
(cold remaining price at scale one on that rank alone, other
parameters zero), times that scale, and take the ordinary limit.

Earlier parameters are zero for the usual interpretation; we
allow also evaluating at an offset in those parameters. -/
def rounds (P : Trial C) (ρ : C → ℕ) : ℕ → Trial C
  | 0 => P
  | j+1 =>
    let H := rounds P ρ j
    let e := beam ρ j
    fun θ x ↦ limUnder atTop (fun t : ℝ ↦ H θ (t • e + x) - t * H none e)

def finish (P : Trial C) (ρ : C → ℕ) (θ : Temp) (z : ℝ) :=
  rounds P ρ (seam ρ) θ (0, z)

variable [VerticalSystem] {V : Venue}

def amortized (F : File V) : Temp → ℝ
  | none => 0
  | some p => -F.deficit p

/-- Justification and compatibility of ordinary stripping. -/
structure Expansion (F : File V) (m : Dial F.A.C) (P : Trial F.A.C) : Prop where
  stages (ρ j θ x) :
    Tendsto (fun t : ℝ ↦
      rounds P ρ j θ (t • beam ρ j + x) -
        t * rounds P ρ j none (beam ρ j)) atTop (𝓝 (rounds P ρ (j+1) θ x))
  slope {ρ} : F.A.Realizes ρ → ∀ j, j < seam ρ →
    rounds P ρ j none (beam ρ j) = m (Scale.axis j ∘ ρ)
  lex_limit {ρ} : F.A.Realizes ρ → ∀ θ z,
    Tendsto (fun σ ↦ P θ (σ ∘ ρ, z) - m (σ ∘ ρ)) through (𝓝 (finish P ρ θ z))
  stable {ρ ρ'} : F.A.Realizes ρ → F.A.Realizes ρ' → ∀ θ z,
    finish P ρ θ z = finish P ρ' θ z
  center {ρ} : F.A.Realizes ρ → ∀ θ, finish P ρ θ 0 = amortized F θ

end Strip
end

/-! Ordinary stripping gives a lexical limit. -/

section
namespace Strip

section
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {C H : X → ℝ}

lemma Duo.trim (d : Duo C H)
    {i : Y →ₗ[ℝ] X} {m : Y →ₗ[ℝ] ℝ} {F} (f : Flat (C ∘ i) m F) :
    Duo (shave C i m) (shave H i m) where
  cold := d.cold.trim f.funded
  step := d.step.trim (d.funded f)
  bound := by
    obtain ⟨b, hb⟩ := d.bound
    refine ⟨b, fun x ↦ le_ciInf fun y ↦ ?_⟩
    have k := d.cold.step.upper f.funded y x
    linarith [hb (i y + x)]

lemma Duo.comp (d : Duo C H) (i : Y →ₗ[ℝ] X) : Duo (C ∘ i) (H ∘ i) where
  cold := d.cold.comp i
  step x y := by simpa using d.step (i x) (i y)
  bound := d.bound.imp fun _ h x ↦ h (i x)

end

variable {C : Type} {P : Trial C}

def Fired (P : Trial C) := ∀ θ, Duo (P none) (P θ)

private lemma one_stage {ρ : C → ℕ} (j)
    (h : Fired (rounds P ρ j)) :
    Fired (rounds P ρ (j+1)) ∧ ∀ θ x,
      Tendsto (fun t : ℝ ↦
        rounds P ρ j θ (t • beam ρ j + x) -
          t * rounds P ρ j none (beam ρ j)) atTop (𝓝 (rounds P ρ (j+1) θ x)) := by
  let i := LinearMap.toSpanSingleton ℝ _ (beam ρ j)
  let m := LinearMap.toSpanSingleton ℝ _ (rounds P ρ j none (beam ρ j))
  have f : Flat (rounds P ρ j none ∘ i) m atTop := by
    simpa [m, i] using ((h none).cold.comp i).flat_real_explicit
  have eq θ : rounds P ρ (j+1) θ = shave (rounds P ρ j θ) i m := by
    funext x
    rw [rounds]
    exact ((h θ).run f x).limUnder_eq
  constructor
  · intro θ
    rw [eq, eq]
    exact (h θ).trim f
  · intro θ x
    rw [eq θ]
    exact (h θ).run f x

namespace Fired

variable (h : Fired P) (ρ : C → ℕ)
include h

lemma step (j θ x) :
    Tendsto (fun t : ℝ ↦
      rounds P ρ j θ (t • beam ρ j + x) -
        t * rounds P ρ j none (beam ρ j)) atTop (𝓝 (rounds P ρ (j+1) θ x)) := by
  refine (one_stage j ?_).2 θ x
  induction j with
  | zero => simpa [rounds]
  | succ j ih => exact (one_stage j ih).1

end Fired

def subtotal (P : Trial C) (ρ : C → ℕ) (n : ℕ) : Dial ℕ :=
  ∑ j ∈ Finset.range n, (rounds P ρ j none (beam ρ j)) • LinearMap.proj j

lemma subtotal_apply (P : Trial C) (ρ n σ) :
    subtotal P ρ n σ =
      ∑ j ∈ Finset.range n, rounds P ρ j none (beam ρ j) * σ j := by
  simp [subtotal, LinearMap.sum_apply]

lemma subtotal_uses (P : Trial C) (ρ n) :
    Scale.Uses n (subtotal P ρ n) := by
  intro σ τ same
  rw [subtotal_apply, subtotal_apply]
  exact Finset.sum_congr rfl (fun j hj ↦ by rw [same j (Finset.mem_range.mp hj)])

lemma subtotal_axis (P : Trial C) (ρ) {n j} (hj : j < n) :
    subtotal P ρ n (Scale.axis j) = rounds P ρ j none (beam ρ j) := by
  simp [subtotal_apply, Scale.axis, hj]

namespace Fired

variable (h : Fired P) (ρ : C → ℕ)
include h

lemma level (θ n x) :
    Tendsto (fun σ ↦ P θ ((σ ∘ ρ, 0) + x) - subtotal P ρ n σ)
      (Scale.level n) (𝓝 (rounds P ρ n θ x)) := by
  induction n generalizing x with
  | zero =>
    intro S hs
    rw [rounds] at hs
    rw [Scale.level]
    change P θ (((0 : Scale) ∘ ρ, 0)+x) - subtotal P ρ 0 0 ∈ S
    change P θ (0+x) - _ ∈ S
    rw [map_zero, zero_add, sub_zero]
    exact mem_of_mem_nhds hs

  | succ n ih =>
    intro S hs
    have outer := h.step ρ n θ x
    have coe : Tendsto (fun j : ℕ ↦ (j : ℝ)) Scale.free atTop :=
      tendsto_natCast_atTop_atTop.mono_left Scale.free_le_atTop
    rw [Scale.level]
    let σ' := fun (σ : Scale) (j : ℕ) ↦ σ + (j:ℝ) • Scale.axis n
    change ∀ᶠ (j:ℕ) in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level n : Filter Scale),
      P θ ((σ' σ j ∘ ρ, 0) + x) - subtotal P ρ (n+1) (σ' σ j) ∈ S
    have enough : ∀ᶠ (j:ℕ) in (Scale.free : Filter ℕ),
        S ∈ 𝓝 (rounds P ρ n θ ((j:ℝ) • beam ρ n + x) -
          (j:ℝ) * rounds P ρ n none (beam ρ n)) :=
      (outer.comp coe) (eventually_eventually_nhds.mpr hs)
    filter_upwards [enough] with j hj
    have lim := ((ih ((j:ℝ) • beam ρ n + x)).sub_const _).eventually hj
    filter_upwards [lim, Scale.level_zero_after (n := n) le_rfl] with σ haveσ endσ
    have e : (σ' σ j ∘ ρ, (0:ℝ)) = (σ ∘ ρ, 0) + (j:ℝ) • beam ρ n :=
      Prod.ext rfl (by simp [beam])
    have p : subtotal P ρ (n+1) σ = subtotal P ρ n σ := by
      simp [subtotal_apply, Finset.sum_range_succ, endσ]
    rw [e, add_assoc]
    dsimp only [σ']
    rw [map_add, map_smul, p, subtotal_axis _ _ (Nat.lt_succ_self _), ← sub_sub]
    exact haveσ

lemma lexical [Finite C] (θ z) :
    Tendsto (fun σ ↦ P θ (σ ∘ ρ, z) - subtotal P ρ (seam ρ) σ)
      through (𝓝 (finish P ρ θ z)) := by
  intro S hs
  change ∀ᶠ σ in through, P θ (σ ∘ ρ, z) - subtotal P ρ (seam ρ) σ ∈ S
  rw [Scale.eventually_lex (n := seam ρ)]
  · have g := h.level ρ θ (seam ρ) (0, z)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at g
    exact g hs
  · intro σ τ same
    dsimp only
    rw [show σ ∘ ρ = τ ∘ ρ from funext fun i ↦ same _ (lt_seam _ _), subtotal_uses P ρ _ same]

end Fired
lemma linear_finite_limit (d : Dial ℕ) {r : ℝ} (h : Tendsto d through (𝓝 r))
    {n} (uses : Scale.Uses n d) :
    d = 0 := by
  have zero (j) : d (Scale.axis j) = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_trichotomy (d (Scale.axis j)) 0 with a|a|a
      · exact False.elim (not_tendsto_atTop_of_tendsto_nhds h.neg
          ((tendsto_atTop_iff_first (-d)).mpr
            ⟨j, neg_pos.mpr a, fun i hi ↦ by simp [ih i hi]⟩))
      · exact a
      · exact False.elim (not_tendsto_atTop_of_tendsto_nhds h
          ((tendsto_atTop_iff_first d).mpr ⟨j, a, ih⟩))
  refine LinearMap.ext fun σ ↦ ?_
  rw [uses (t := ∑ j ∈ Finset.range n, σ j • Scale.axis j)]
  · simp [map_sum, zero]
  · intro i hi
    simp [Finset.sum_apply, Scale.axis, hi]

lemma Fired.correct [Finite C] (h : Fired P) (ρ : C → ℕ)
    {m : Dial C} {r}
    (ht : Tendsto (fun σ ↦ P none (σ ∘ ρ, 0) - m (σ ∘ ρ)) through (𝓝 r)) :
    subtotal P ρ (seam ρ) = Dial.wire ρ m := by
  rw [← sub_eq_zero]
  apply linear_finite_limit _ (r := r - finish P ρ none 0) (n := seam ρ)
  · simpa using! ht.sub (h.lexical ρ none 0)
  · intro σ τ e
    simp [subtotal_uses _ _ _ e, show σ ∘ ρ = τ ∘ ρ from funext fun i ↦ e _ (lt_seam _ _)]

end Strip
end

/-! Ordinary stripping for prices on a file. -/

section
variable [VerticalSystem] {V : Venue}

namespace Strip

section
variable [Kit V] {F : File V} (h : F.Smooth)
  {m} (plane : Span F.A (F.q.sheet none) m)
include h plane

lemma base_center {ρ} (r : F.A.Realizes ρ) (θ) :
    Tendsto (fun σ ↦ F.q.sheet θ (σ ∘ ρ) - m (σ ∘ ρ))
      through (𝓝 (amortized F θ)) := by
  cases θ with
  | some p => exact (h.quote p plane).1 r
  | none =>
    have u := (plane r).run 0
    simp only [map_zero, add_zero] at u
    exact tendsto_map'_iff.mp u

lemma expand {P : Trial F.A.C}
    (fire : Fired P) (eq : ∀ θ x, P θ (x, 0) = F.q.sheet θ x) :
    Expansion F m P := by
  have center {ρ} (r : F.A.Realizes ρ) (θ) :
      Tendsto (fun σ ↦ P θ (σ ∘ ρ, 0) - m (σ ∘ ρ)) through (𝓝 (amortized F θ)) := by
    simp only [eq]
    exact base_center h plane r θ
  have tick {ρ} (r : F.A.Realizes ρ) := fire.correct ρ (center r none)
  have limit {ρ} (r : F.A.Realizes ρ) (θ z) :
      Tendsto (fun σ ↦ P θ (σ ∘ ρ, z) - m (σ ∘ ρ)) through (𝓝 (finish P ρ θ z)) := by
    simpa [tick r] using fire.lexical ρ θ z
  let i := LinearMap.inl ℝ (Vars F.A) ℝ
  have endval {ρ} (r : F.A.Realizes ρ) (θ z) :
      finish P ρ θ z = shave (P θ) i m (0, z) := by
    apply tendsto_nhds_unique (limit r θ z)
    have f : Flat (P none ∘ i) m (flow ρ) := by
      rw [show P none ∘ i = F.q.sheet none from funext (eq none)]
      exact plane r
    simpa [i, Function.comp_def, project] using tendsto_map'_iff.mp ((fire θ).run f (0, z))
  refine ⟨fire.step, ?_, limit, ?_, fun r θ ↦ tendsto_nhds_unique (limit r θ 0) (center r θ)⟩
  · intro ρ r j hj
    rw [← subtotal_axis _ _ hj, tick r]
    rfl
  · intro _ _ r r' θ z
    rw [endval r, endval r']

end

def original (F : File V) : Trial F.A.C :=
  fun θ t ↦ temp θ (F.q.board t.1)

def axial (F : File V) (v : Rod V F.A.C F.L) : Trial F.A.C :=
  fun θ t ↦ temp θ (F.q.moved v t.1 t.2)

def echo (F : File V) (v : Rod V F.A.C F.L) : Trial F.A.C :=
  fun θ t ↦ temp θ (F.q.board t.1 ⊔ axis v.code (v.y t.1 + t.2))

private def turn (C : Type) : ((C → ℝ) × ℝ) →ₗ[ℝ] Notes C Unit where
  toFun t := pair t.1 (fun _ ↦ t.2)
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

variable [Kit V] {F : File V} (h : F.Smooth)
  {m} (plane : Span F.A (F.q.sheet none) m)
include h plane

lemma expand_original : Expansion F m (original F) :=
  expand h plane (fun θ ↦ (h.sep.duo θ).comp (LinearMap.fst ℝ _ ℝ)) (fun _ _ ↦ rfl)

variable {v} (s : Slot F.q v)
include s

private lemma expand_solo (k : Bool) :
    Expansion F m (fun θ t ↦ temp θ (solo F.q v k t.1 t.2)) := by
  apply expand h plane
  · let Q := score F.q (fun _ : Unit ↦ v) (fun _ ↦ k)
    have sep : Q.Separates := s.unit.sep h.sep _
    have eq θ : Q.sheet θ ∘ turn _ = fun t ↦ temp θ (solo F.q v k t.1 t.2) := by
      ext t
      exact (sheet_pair _ _ _ _ _ _).trans (congrArg _ (play_unit ..))
    intro θ
    simpa only [eq] using (sep.duo θ).comp (turn _)
  · intro θ x
    rw [s.solo_zero]
    rfl

lemma expand_axial : Expansion F m (axial F v) := by
  simpa only [solo_no] using! expand_solo h plane s false

lemma expand_echo : Expansion F m (echo F v) := by
  simpa only [s.solo_yes, pitch] using! expand_solo h plane s true

end Strip
end

/-! Literal successive stripping on generated files; fidelity of readiness and entropy. -/

variable [VerticalSystem] {V : Venue}

namespace File

structure Stripped (F : File V) (m : Dial F.A.C) : Prop where
  sep : F.q.Separates
  base : Expansion F m (original F)
  move {v} : Slot F.q v → Expansion F m (axial F v)
  copy {v} : Slot F.q v → Expansion F m (echo F v)

end File

theorem Generated.stripped [Kit V] {special : File V → Prop}
    (initial : ∀ F, special F → F.A.Total ∧ F.q.Separates)
    {F} (g : Generated special F) :
    ∃ m, F.Stripped m := by
  have h := g.smooth initial
  obtain ⟨m, plane⟩ := h.slope
  exact ⟨m, h.sep, expand_original h plane, fun s ↦ expand_axial h plane s,
    fun s ↦ expand_echo h plane s⟩

namespace File.Stripped

variable {F : File V} {m : Dial F.A.C} (h : F.Stripped m)
    {v : Rod V F.A.C F.L} {o : Pole} {e : ℝ}
include h

lemma diff_limit {P : Strip.Trial F.A.C} (exp : Expansion F m P) {ρ}
    (r : F.A.Realizes ρ) (z) :
    Tendsto (fun σ ↦ P none (σ ∘ ρ, z) - (F.pad ρ σ).rate)
      through (𝓝 (finish P ρ none z)) := by
  simpa [h.base.center r, amortized, original, temp, pad] using
    (exp.lex_limit r none z).sub (h.base.lex_limit r none 0)

/-- `Response` is exactly linear signed response in ordinary successively
stripped cold prices. Stripped cold base price is zero. -/
lemma response_iff :
    F.Response v o e ↔ Slot F.q v ∧
      ∀ ρ, F.A.Realizes ρ → ∀ d, finish (axial F v) ρ none (d * o.sign) = d * e := by
  constructor
  · exact fun g ↦ ⟨g.slot, fun _ r d ↦
      tendsto_nhds_unique (h.diff_limit (h.move g.slot) r _) (g.tends _ r d)⟩
  · rintro ⟨s, w⟩
    refine ⟨s.mem, s.axial, s.free, fun _ r d ↦ ?_⟩
    rw [← w _ r d]
    exact h.diff_limit (h.move s) r _

/-- Thus `e` is the entropy (take `d = 1`). -/
lemma forward_copy (g : F.Response v o e)
    {rigid W} (b : F.Back rigid W v o) (le : W ≤ F.q)
    {ρ} (r : F.A.Realizes ρ) (d) (hd : 0 ≤ d) :
    finish (echo F v) ρ none (d * o.sign) = d * e :=
  tendsto_nhds_unique (h.diff_limit (h.copy g.slot) r _) (g.tends_copy b le r d hd)

end File.Stripped

/-- For reading literal successive stripping: as in K, one may omit
any test at size zero. -/
lemma Strip.zero_sensor [Kit V] {C L : Type} [Finite L] [Nonempty L]
    (r : Rod V C L) {s} (hs : s ∈ r.flags) {x} (h : x s.tick = 0) :
    s.panel r.y x ≤ r.sled x := by
  have idle : r.board 0 ≤ axis r.code 0 := by
    rw [← Quiver.board_singleton]
    apply Kit.idle
    intro v m
    exact (Multiset.mem_singleton.mp m).symm ▸ le_rfl
  have p : s.panel r.y 0 ≤ r.board 0 := by
    rw [r.split]
    apply le_sup_of_le_right
    unfold Rod.lid
    exact Multiset.le_sup (Multiset.mem_map.mpr ⟨s, hs, rfl⟩)
  rw [r.axial (r.agrees s hs).1]
  simpa [Pennant.panel, h, vert_axis] using Pad.vert_mono (p.trans idle) (r.y x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
