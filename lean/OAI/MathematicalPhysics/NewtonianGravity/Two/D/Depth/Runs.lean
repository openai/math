module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Session
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Estimate

/-!
# Running planar machines at depth

A `Layer` over a machine consists of a table, charts and scale over
one level. There are two kinds of soft systems (planar steps `P`) we consider:

* A model, the exact soft map.
* The planar part of a spatial implementation, in soft coordinates.

For each, the layer records how one slot of the machine is implemented
by a fixed number of steps of `P`. All intermediate traces must lie
in a good disk; quantitative comparisons will include them all.

This file also states two internal targets.

* `Seed`: how to request the model. It must realize a **root**
  of a given machine; so must the planar part coming from implementation,
  with quantitative comparison.
* `Highway` provides a request for the synchronized compiler.
  It covers our program and installs all roads needed (`OnRoads`).

Then we develop machine runs (qualitative iteration, implementation of
paths and links).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth

open Symp Metric Set Filter
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Renewal Force

structure Layer (m : Machine 2) where
  T : Table m
  A : m.Phase → Plane ≃ Plane
  d : ℝ

variable {m : Machine 2}

def Layer.child (L : Layer m) (s : Scheme m) (M : ℝ) : Layer m where
  T := s.step L.T
  A p := (s.emb L.T p).trans (L.A m.cut)
  d := L.d * (M⁻¹ * s.factor L.T)

def Layer.level (L : Layer m) (s : Scheme m) (M : ℝ) (i : ℕ) : Layer m :=
  (fun l => Layer.child l s M)^[i] L

def Stays (P : Plane → Plane) (X : Set Plane) (n : ℕ) (x : Plane) : Prop :=
  ∀ j < n, P^[j] x ∈ X

/-- One slot faithfully implemented in `n` steps, for the whole compact
patch of each edge. Ending identity is required on a neighborhood. -/
structure Layer.Runs (L : Layer m) (P : Plane → Plane) (X : Set Plane) (n : ℕ) : Prop where
  pos : 0 < n
  d_pos : 0 < L.d
  chart (p : m.Phase) : ∀ x ∈ m.disk, Lands X L.d (L.A p) x
  step (e : m.Edge) : ∀ x ∈ e.K, orbit P n (L.A e.src) =ᶠ[𝓝 x] L.A e.tgt ∘ L.T.act e
  stays (e : m.Edge) : ∀ x ∈ e.K, Stays P X n (L.A e.src x)

/-- Test all traces, including charts by themselves, for comparison. -/
structure Traces (L N : Layer m) (P Q : Plane → Plane) (n : ℕ)
    (H : (Plane → Plane) → (Plane → Plane) → Plane → Prop) : Prop where
  chart (p : m.Phase) : ∀ x ∈ m.disk, H (L.A p) (N.A p) x
  edge (e : m.Edge) : ∀ j < n, ∀ x ∈ e.K, H (orbit P j (L.A e.src)) (orbit Q j (N.A e.src)) x

/-! ## Seed interface -/

/-- `Q` meets planar requirements of job `J` with error `δ`. -/
structure Meets (J : Job) (Q : Plane → Plane) (δ : ℝ) : Prop where
  analytic : ∀ x ∈ J.disk, ContDiffAt ℝ ω Q x
  preserves : ∀ x ∈ J.disk, ∀ᶠ y in 𝓝 x, Preserves (std 2) (std 2) (fderiv ℝ Q y)
  close : Small J.high J.disk δ (Q - ⇑J.model.T)

structure Paired (L N : Layer m) (P Q : Plane → Plane) (X : Set Plane)
    (n k : ℕ) (η B δ : ℝ) : Prop where
  model : L.Runs P X n
  actual : N.Runs Q X n
  left : Root L.T k η
  right : Root N.T k η
  close : N.T.Close L.T k δ
  traces : Traces L N P Q n fun f g x => CBound k f x B ∧ CBound k (g - f) x δ

/-- Access-test radius for aligning ports with targets (hole radius 1). -/
def width : ℝ := 1 / 32

def Aligned (L : Layer m) (J : Job) : Prop :=
  J.model.δ = width ∧ ∀ b, J.model.target b = L.A (m.port b)

/-- Root machines from model supply, for any requested tolerance.
Comparison includes all traces. `L` for the model is provided before `Q`. -/
def Seed : Prop :=
  ∀ {q : Request 2}, q.Valid → q.radius = 1 →
    ∀ {m : Machine 2}, m.Enlarges q →
      ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∃ (J : Job), J.Ok ∧ ∃ (L : Layer m) (n : ℕ), 0 < n ∧ 0 < L.d ∧
      ∃ C > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ Q, Meets J Q δ →
        ∃ N : Layer m, N.d = L.d ∧ Aligned N J ∧
          Paired L N J.model.T Q J.disk n k η C (C * δ)

/-! ## Roads interface -/

def Covers (r : SyncReq 2) (p : Program) : Prop :=
  ∀ g ∈ p.gates, ∃ b ∈ r.thru, b.dom = g.dom ∧ b.word.act = g.go

/-- Provide compiler request with roads installed. Given routes in a
reproducing machine, there is a tolerance such that: if the actual
root runs and meets tolerance, then at **any positive depth** and
sufficiently small test scale we have roads. -/
def Highway : Prop :=
  ∀ p : Program, p.Valid →
    ∃ r : SyncReq 2, r.Valid ∧ r.radius = 1 ∧ Covers r p ∧
      ∃ M₀ : ℝ,
        ∀ {q : Request 2}, q.Valid → q.radius = 1 →
        ∀ {m : Machine 2} (rts : Sync.Routes m r)
          {s : Scheme m} {M θ : ℝ} {k D : ℕ} {η C : ℝ},
          s.Ready q M θ k D η C → M₀ ≤ M → 4 ≤ k →
          ∃ ε > 0, ∃ σ₀ > 0,
            ∀ {w : Return} {J R K angle}, J.Ok → w.Valid J R K angle →
            ∀ {L : Layer m} {n : ℕ},
              L.Runs w.Q J.disk n → Aligned L J → Root L.T k ε →
                ∀ i : ℕ, 0 < i → ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
                  OnRoads w ((L.level s M i).A rts.W) σ

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth

open Symp Metric Set Filter
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Renewal Force

open Function

/-! ## Soft runs -/

variable {P : Plane → Plane} {X : Set Plane} {n : ℕ}

lemma Stays.add {k : ℕ} {x} (a : Stays P X n x) (b : Stays P X k (P^[n] x)) :
    Stays P X (k + n) x := by
  intro i hi
  rcases lt_or_ge i n with h | h
  · exact a _ h
  rw [← Nat.sub_add_cancel h, iterate_add_apply]
  exact b _ (Nat.sub_lt_right_of_lt_add h hi)

lemma orbit_add (P : Plane → Plane) (i j : ℕ) (f : Plane → Plane) :
    orbit P (i + j) f = orbit P i (orbit P j f) := by
  simp only [orbit, iterate_add]
  rfl

section
variable {w : Return} {J : Job} {R : Rate} {K θ₀ : ℝ}

lemma meets_return (hw : w.Valid J R K θ₀) : Meets J w.Q (R.err K) where
  analytic _ hx := (hw.near_Q hx).self_of_nhds.analytic
  preserves _ hx := (hw.near_Q hx).mono fun _ hy => hy.preserves
  close := hw.approximation

end

/-! ## Paths -/

variable {m : Machine 2} {L : Layer m}

/-- Instantiate a path on input `f` at `x`.
For every edge its input coordinates are in the patch to be implemented. -/
def Playable (L : Layer m) (l : List m.Edge) (f : Plane → Plane) (x : Plane) : Prop :=
  ∀ u e, u ++ [e] <+: l →
    run L.T.act u (f x) ∈ e.K ∧ ContinuousAt (run L.T.act u ∘ f) x

section

variable {p q : m.Phase} {l : List m.Edge} {f : Plane → Plane} {x : Plane}

lemma Playable.tail {e : m.Edge} (h : Playable L (e :: l) f x) :
    Playable L l (L.T.act e ∘ f) x :=
  fun u a ⟨_, hl⟩ => h (e :: u) a ⟨_, congrArg (List.cons e) hl⟩

lemma Playable.shorter (h : Playable L l f x) {u} (hu : u <+: l) : Playable L u f x :=
  fun _ _ huv => h _ _ (huv.trans hu)

lemma Layer.Runs.path (r : L.Runs P X n) (trail : m.Trail p l q) (h : Playable L l f x) :
    orbit P (l.length * n) (L.A p ∘ f) =ᶠ[𝓝 x] L.A q ∘ run L.T.act l ∘ f ∧
    Stays P X (l.length * n) (L.A p (f x)) := by
  induction l generalizing p f with
  | nil =>
    rw [List.length_nil, zero_mul]
    rw [Machine.Trail] at trail
    subst p
    exact ⟨EventuallyEq.refl .., fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons e l ih =>
    rw [Machine.Trail] at trail
    obtain ⟨rfl, trail⟩ := trail
    obtain ⟨he, hc⟩ : f x ∈ e.K ∧ ContinuousAt f x :=
      h [] e ⟨l, rfl⟩
    obtain ⟨hit, stay⟩ := ih trail h.tail
    have step := r.step e _ he
    rw [List.length_cons, Nat.succ_mul, orbit_add]
    refine ⟨?_, (r.stays _ _ he).add ?_⟩
    · exact ((step.comp_tendsto hc).fun_comp (P^[l.length * n])).trans hit
    · have here : P^[n] (L.A e.src (f x)) = _ := step.self_of_nhds
      exact here.symm ▸ stay

lemma exists_read {i} (hi : i < l.length * n) (hn : 0 < n) :
    ∃ u e, u ++ [e] <+: l ∧ ∃ j < n, i = j + u.length * n := by
  have h := (Nat.div_lt_iff_lt_mul hn).mpr hi
  refine ⟨l.take (i / n), l[i / n], ?_, i % n, Nat.mod_lt _ hn, ?_⟩
  · rw [List.take_append_getElem h]
    exact List.take_prefix ..
  · rw [List.length_take, min_eq_left h.le, Nat.mod_add_div']

private lemma trail_src (trail : m.Trail p l q) {u e} (hu : u ++ [e] <+: l) :
    m.Trail p u e.src := by
  obtain ⟨v, rfl⟩ := hu
  rw [List.append_assoc] at trail
  induction u generalizing p with
  | nil => exact (show m.Trail p (e :: v) q from trail).1
  | cons a u ih =>
    rw [List.cons_append, Machine.Trail] at trail
    exact ⟨trail.1, ih trail.2⟩

/-- A trace within the path. -/
lemma Layer.Runs.read (r : L.Runs P X n) (trail : m.Trail p l q)
    (h : Playable L l f x) {u e} (hu : u ++ [e] <+: l) (j : ℕ) :
    orbit P (j + u.length * n) (L.A p ∘ f) =ᶠ[𝓝 x]
      orbit P j (L.A e.src) ∘ run L.T.act u ∘ f := by
  have pref : u <+: l := (List.prefix_append u [e]).trans hu
  rw [orbit_add]
  exact (r.path (trail_src trail hu) (h.shorter pref)).1.fun_comp (P^[j])

end

/-! ## Refining -/

namespace Layer

variable {s : Scheme m} {q : Request 2} {M θ : ℝ}

theorem child_playable (g : s.Safe q M θ L.T) {e : m.Edge} {x} (hx : x ∈ e.K) :
    Playable L (s.sub e) (s.emb L.T e.src) x := by
  intro u a hu
  have through := g.through e u a hu
  exact ⟨interior_subset (through.1 hx), (through.2.1.analytic x hx).continuousAt⟩

theorem Runs.child (r : L.Runs P X n) (hp : s.Planned q M) (g : s.Safe q M θ L.T) :
    (L.child s M).Runs P X (s.len * n) := by
  have hM : 0 < M := zero_lt_two.trans_le hp.radix
  refine ⟨Nat.mul_pos (by have := hp.len_lb; omega) r.pos,
    mul_pos r.d_pos (mul_pos (inv_pos.mpr hM) (lt_trans (by norm_num) g.factor.1)), ?_, ?_, ?_⟩
  · intro p x hx
    have father := r.chart m.cut _ (interior_subset (g.emb_in p hx))
    have embed := g.emb p
    have he : CanAt (s.ratio M L.T • std 2) (std 2) (s.emb L.T p) x :=
      ⟨(embed.analytic _ hx).contDiffAt, (embed.preserves _ hx).self_of_nhds⟩
    refine ⟨father.mem, ?_⟩
    rw [show (L.child s M).d ^ 2 = L.d ^ 2 * s.ratio M L.T by
      simp only [Layer.child, mul_pow, Scheme.ratio]]
    exact father.canAt.comp_scaled he
  · intro e x hx
    rw [← hp.length e]
    have hit := (r.path (hp.trail e) (child_playable g hx)).1
    change _ =ᶠ[_] L.A m.cut ∘ s.place L.T e (s.sub e) at hit
    rw [s.place_sub] at hit
    exact hit
  · intro e x hx
    rw [← hp.length e]
    exact (r.path (hp.trail e) (child_playable g hx)).2

@[simp]
theorem level_zero (L : Layer m) (s : Scheme m) (M : ℝ) : L.level s M 0 = L := rfl

theorem level_succ (L : Layer m) (s : Scheme m) (M : ℝ) (i : ℕ) :
    L.level s M (i + 1) = (L.level s M i).child s M :=
  iterate_succ_apply' ..

@[simp]
theorem level_table (L : Layer m) (s : Scheme m) (M : ℝ) (i : ℕ) :
    (L.level s M i).T = s.level L.T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [level_succ, s.level_succ, ← ih]
    rfl

variable {k D : ℕ} {η C : ℝ}

theorem safe_level (h : s.Ready q M θ k D η C) (ht : Root L.T k η) (i : ℕ) :
    s.Safe q M θ (L.level s M i).T := by
  rw [level_table]; exact h.safe ht i

theorem Runs.level (r : L.Runs P X n) (h : s.Ready q M θ k D η C) (ht : Root L.T k η) (i : ℕ) :
    (L.level s M i).Runs P X (s.len ^ i * n) := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, level_zero] using r
  | succ i ih =>
    rw [level_succ, pow_succ', mul_assoc]
    exact ih.child h.toPlanned (safe_level h ht i)

theorem scale (hd : 0 < L.d) (h : s.Ready q M θ k D η C) (ht : Root L.T k η) (i : ℕ) :
    (L.level s M i).d ∈ Icc (L.d * (M⁻¹ ^ i) ^ 2) L.d := by
  have hM := zero_lt_two.trans_le h.radix
  induction i with
  | zero => rw [pow_zero, one_pow, mul_one, level_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    rw [level_succ, pow_succ _ i, mul_pow, ← mul_assoc]
    have ⟨lo, hi⟩ := (safe_level h ht i).factor
    have dp : 0 ≤ (L.level s M i).d := le_trans (by positivity) ih.1
    have hi' : M⁻¹ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two h.radix
    constructor
    · apply mul_le_mul ih.1 _ (sq_nonneg _) dp
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hi'.trans lo.le) (by positivity)
    · apply le_trans _ ih.2
      apply mul_le_of_le_one_right dp
      exact (inv_mul_le_iff₀ hM).mpr (by rw [mul_one]; exact hi.le.trans h.radix)

/-! ## Paths at runtime -/

open Sync

theorem playable_probe {l : List m.Edge} {K : Set Plane} {w : Word 2} {ε : ℝ}
    (h : Reads l K w k ε C) (ht : Root L.T (k + 1) ε) {b x}
    (hx : x ∈ cthickening ε (src K w b)) :
    Playable L l (probe l b [] L.T) x := by
  intro u e hu
  have pref : u <+: l := (List.prefix_append u [e]).trans hu
  have h1 := interior_subset (h.strict ht b x hx u e hu).1
  have h2 := (h.conformal ht b u pref).analytic x hx
  cases b <;> exact ⟨h1, h2.continuousAt⟩

variable {w : Return} {J : Job} {R : Rate} {K θ₀ : ℝ}

theorem Runs.goes (r : L.Runs w.Q J.disk n) (hw : w.Valid J R K θ₀)
    {p a : m.Phase} {l : List m.Edge} (hl : 0 < l.length) (trail : m.Trail p l a)
    {f : Plane → Plane} {x : Plane} (h : Playable L l f x) :
    (w.token.slice .space).Goes (l.length * n)
      (w.coords (pcUp (L.A p (f x))))
      (w.coords (pcUp (L.A a (run L.T.act l (f x))))) := by
  obtain ⟨hit, stay⟩ := r.path trail h
  have e := hit.self_of_nhds
  simp only [orbit, comp_apply] at e
  rw [← e]
  exact hw.goes (stay 0 (Nat.mul_pos hl r.pos)) stay

theorem Runs.link (r : L.Runs w.Q J.disk n) (hw : w.Valid J R K θ₀)
    (hp : s.Planned q M) (g : s.Safe q M θ L.T) (b : Bool) {x}
    (hx : x ∈ q.band M) :
    (w.token.slice .space).Carries b ((s.linkPath b).length * n)
      (w.coords (pcUp ((L.child s M).A (m.port b) x)))
      (w.coords (pcUp (L.A (m.port b) (s.link L.T b x)))) := by
  have h : Playable L (s.linkPath b) (s.linkStart L.T b) x := by
    intro u e hu
    have read := g.link_read b u e hu
    exact ⟨interior_subset (read.1 hx), (read.2.2.analytic _ hx).continuousAt⟩
  have len := (hp.link_length b).1
  cases b
  · exact r.goes hw len hp.send h
  · have back := r.goes hw len hp.recv h
    change Section.Goes _ _ _
      (w.coords (pcUp (L.A _ (s.linkPlace L.T true (s.linkPath true) x)))) at back
    rw [s.linkPlace_full] at back
    exact back

end Layer

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
