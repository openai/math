module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Machine
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Perm
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Set Metric

variable {d : ℕ} {m : Machine d}

/-! ### Radix sequence -/

def resolution (n : ℕ) : ℕ := 16 ^ n

def radix (C n : ℕ) : ℝ := (resolution n : ℝ) ^ (3 * C)

lemma radix_eq (C n : ℕ) : radix C n = (2 : ℝ) ^ ((4*n) * (3*C)) := by
  rw [radix, resolution, Nat.cast_pow, pow_mul _ (4*n), pow_mul _ 4]
  norm_num

open Filter in
lemma tendsto_radix {C : ℕ} (h : 0 < C) : Tendsto (radix C) atTop atTop :=
  (tendsto_pow_atTop (by positivity : 3*C ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (16:ℕ))))

/-! ### Permutations -/

variable {E : Type*}

section
variable {𝕜 : Type*} [GroupWithZero 𝕜] [MulAction 𝕜 E]

open Classical in
/-- Scalar dilation, fallback identity at zero. -/
def dil (a : 𝕜) : E ≃ E :=
  if h : a ≠ 0 then
    ⟨(a • ·), (a⁻¹ • ·), inv_smul_smul₀ h, smul_inv_smul₀ h⟩
  else .refl _

theorem dil_apply {a : 𝕜} (ha : a ≠ 0) (x : E) : dil a x = a • x := by
  rw [dil, dite_eq_left ha]
  rfl

theorem dil_symm_apply {a : 𝕜} (ha : a ≠ 0) (x : E) :
    (dil a).symm x = a⁻¹ • x := by
  rw [dil, dite_eq_left ha]
  rfl

theorem dil_one : dil (1 : 𝕜) = Equiv.refl E :=
  Equiv.ext (fun x => (dil_apply one_ne_zero x).trans (one_smul _ _))
end

/-- Possibly reverse (if `b = true`). -/
def orient (b : Bool) (f : E ≃ E) : E ≃ E := if b then f.symm else f

@[simp] theorem orient_true (f : E ≃ E) : orient true f = f.symm := rfl
@[simp] theorem orient_false (f : E ≃ E) : orient false f = f := rfl

local notation "Aut" d:arg => PC d ≃ PC d

/-- Algebraic form of placements, of ratio `(M⁻¹)^2`. -/
def IsPlacement (M : ℝ) (f : Aut d) : Prop :=
  ∃ u v : Word d, u.Dyadic ∧ v.Dyadic ∧
    f = (u.equiv.trans (dil M⁻¹)).trans v.equiv

/-! ### Links

Both described from child to parent;
false = sending link, true = receiving link.
-/

def Machine.port (m : Machine d) (b : Bool) : m.Phase :=
  if b then m.next m.gate else m.gate

/-- Coordinates: q wide, p narrow. -/
def linkModel (M : ℝ) : Aut d :=
  Equiv.prodCongr (dil (M⁻¹ ^ 3)) (dil M)

lemma linkModel_apply {M : ℝ} (h : M ≠ 0) (x : PC d) :
    linkModel M x = (M⁻¹ ^ 3 • x.1, M • x.2) := by
  rw [linkModel, Equiv.prodCongr_apply]
  exact Prod.ext (dil_apply (pow_ne_zero _ (inv_ne_zero h)) _) (dil_apply h _)

/-- Compact range of child inputs, either link. -/
def Request.band (q : Request d) (M : ℝ) : Set (PC d) :=
  {x | ‖x.1‖ ≤ q.radius ∧ ‖x.2‖ ≤ q.radius / M}

/-! ### Tables and schemes -/

/-- Table of right errors. Thus the actual through map is the error (near the
identity) followed by `G`. -/
abbrev Table (m : Machine d) := m.Edge → Aut d

def Table.act (T : Table m) (e : m.Edge) : Aut d := (T e).trans e.G

/-- Zero errors: nominal realization. -/
def nominal : Table m := fun _ => .refl _

@[simp]
lemma nominal_act (e : m.Edge) : Table.act nominal e = e.G := rfl

/-- One step of nominal traversal. `before` is the map to the edge input;
`site` the Taylor site for estimating reads here (when needed for contraction). -/
structure Read (m : Machine d) where
  edge : m.Edge
  before : Aut d
  site : PC d

/-- Nominal traversal from one placement to another, in forward order. -/
def Along : Aut d → List (Read m) → Aut d → Prop
  | f, [], g => f = g
  | f, r :: l, g => f = r.before ∧ Along (r.before.trans r.edge.G) l g

/-- Scale calibration uses two probes. -/
structure Probe (m : Machine d) where
  edge : m.Edge
  site : PC d

structure Calibration (m : Machine d) where
  coeff : ℝ
  axis : Fin d
  q : Probe m
  p : Probe m

/-- Read a relative change of **form** scale from two translations. -/
def Calibration.trace (c : Calibration m) (values : m.Edge → PC d → PC d) : ℝ :=
  c.coeff * ((values c.q.edge c.q.site).1 c.axis + (values c.p.edge c.p.site).2 c.axis)

/--
A finite substitution scheme:
* `base` is the nominal phase embedding;
* `reads` gives the through substitutions of common length `len`;
* `chart` and `cal` tell how to correct the phase embeddings;
* `links` are paths for the two links, in **forward** order.
-/
structure Scheme (m : Machine d) where
  base : m.Phase → Aut d
  len : ℕ
  reads : m.Edge → List (Read m)
  chart : m.Phase → List (Read m)
  cal : Calibration m
  links : Bool → List (Read m)

/-- The two kinds of insertions: read a right error or dilate.
The bool flags taking inverse. -/
inductive Move (m : Machine d)
  | read (r : Read m) (inv : Bool)
  | inflate (before : Aut d) (inv : Bool)

def Move.reverse : Move m → Move m
  | .read r b => .read r (!b)
  | .inflate f b => .inflate f (!b)

def Move.pre (f : Aut d) : Move m → Move m
  | .read r b => .read {r with before := f.trans r.before} b
  | .inflate g b => .inflate (f.trans g) b

def undo (l : List (Move m)) : List (Move m) := l.reverse.map Move.reverse

def insertions (l : List (Read m)) : List (Move m) := l.map (.read · false)

namespace Scheme
variable (s : Scheme m)

/-- Provide different link paths with identical substitution. -/
def withLinks (links : Bool → List (Read m)) : Scheme m := { s with links }

/-- Additional dilation (the square enters the ratio). -/
def factor (T : Table m) : ℝ :=
  1 + (1/2) * s.cal.trace (fun e x => T e x - x)

def move (T : Table m) : Move m → Aut d
  | .read r b => (r.before.trans (orient b (T r.edge))).trans r.before.symm
  | .inflate f b => (f.trans (orient b (dil (s.factor T)))).trans f.symm

def correct (p : m.Phase) : List (Move m) :=
  .inflate (.refl _) false :: insertions (s.chart p)

/-- Embedding at the given child phase into the parent's cut phase. -/
def emb (T : Table m) (p : m.Phase) : Aut d :=
  (run (s.move T) (s.correct p)).trans (s.base p)

/-- Through substitutions. -/
def sub (e : m.Edge) : List m.Edge := (s.reads e).map Read.edge

def place (T : Table m) (e : m.Edge) (u : List m.Edge) : Aut d :=
  (s.emb T e.src).trans (run T.act u)

/-- Table of the child. -/
def step (T : Table m) : Table m := fun e =>
  ((s.place T e (s.sub e)).trans (s.emb T e.tgt).symm).trans e.G.symm

/-- Depth-`i` table starting from `T`. -/
def level (T : Table m) (i : ℕ) : Table m := s.step^[i] T

/-- Script to compute an entry of `step`, or with the flag `b` set, its inverse. -/
def script (e : m.Edge) (b : Bool) : List (Move m) :=
  let l := s.correct e.src ++ insertions (s.reads e) ++
    undo ((s.correct e.tgt).map (Move.pre e.G))
  if b then undo l else l

def linkPath (b : Bool) : List m.Edge := (s.links b).map Read.edge

/-- Both links described child to parent. -/
def link (T : Table m) (b : Bool) : Aut d :=
  (s.emb T (m.port b)).trans (orient b (run T.act (s.linkPath b)))

/-- Start of physical link path, as function of child input. -/
def linkStart (T : Table m) (b : Bool) : Aut d :=
  if b then s.link T b else s.emb T (m.port b)

def linkPlace (T : Table m) (b : Bool) (u : List m.Edge) : Aut d :=
  (s.linkStart T b).trans (run T.act u)

/-- The formal schedule, length budgets, algebraic data and exact nominal traversals. -/
structure Planned (q : Request d) (M : ℝ) (patch : Set (PC d) → Prop := Convex ℝ)
    (holes := q.hole) (model : Bool → Aut d := fun _ => linkModel M) : Prop where
  radix : 2 ≤ M
  enlarges : m.Enlarges q patch holes
  len_lb : 2 ≤ s.len
  len_ub : s.len ≤ M
  length (e : m.Edge) : (s.sub e).length = s.len
  trail (e : m.Edge) : m.Trail m.cut (s.sub e) m.cut
  send : m.Trail m.cut (s.linkPath false) m.gate
  recv : m.Trail (m.next m.gate) (s.linkPath true) m.cut
  link_length (b : Bool) : 0 < (s.linkPath b).length ∧ (s.linkPath b).length ≤ M
  base (p : m.Phase) : IsPlacement M (s.base p)
  chart (p : m.Phase) : ∀ r ∈ s.chart p, IsPlacement M r.before
  coeff : IsDyad s.cal.coeff
  cal_q : DyadPoint s.cal.q.site ∧ s.cal.q.site ∈ interior s.cal.q.edge.K
  cal_p : DyadPoint s.cal.p.site ∧ s.cal.p.site ∈ interior s.cal.p.edge.K
  through_along (e : m.Edge) :
    Along (s.base e.src) (s.reads e) (e.G.trans (s.base e.tgt))
  send_along : Along (s.base m.gate) (s.links false) (model false)
  recv_along : Along (model true) (s.links true) (s.base (m.next m.gate))

end Scheme

/-! ### Traversals -/

namespace Along

variable {f g h : Aut d} {l u : List (Read m)}

theorem append (hl : Along f l g) (hu : Along g u h) :
    Along f (l ++ u) h := by
  induction l generalizing f with
  | nil =>
    rw [Along] at hl
    rwa [List.nil_append, hl]
  | cons r l ih =>
    rw [Along] at hl
    rw [List.cons_append, Along]
    exact ⟨hl.1, ih hl.2⟩

theorem of_split (r : Read m) (hl : Along f (l ++ r :: u) g) :
    Along f l r.before ∧ Along (r.before.trans r.edge.G) u g := by
  induction l generalizing f with
  | nil =>
    rwa [List.nil_append, Along] at hl
  | cons a l ih =>
    rw [List.cons_append, Along] at hl
    obtain ⟨h₁, h₂⟩ := ih hl.2
    rw [Along]
    exact ⟨⟨hl.1, h₁⟩, h₂⟩

theorem run_nominal (hl : Along f l g) :
    f.trans (run (Table.act nominal) (l.map Read.edge)) = g := by
  induction l generalizing f with
  | nil =>
    rw [Along] at hl
    exact hl
  | cons r l ih =>
    rw [Along] at hl
    rw [List.map_cons, run_cons, hl.1, nominal_act, ← Equiv.trans_assoc]
    exact ih hl.2

end Along

namespace IsPlacement

variable {M : ℝ} {f : Aut d} {w : Word d}

theorem pre (hf : IsPlacement M f) (hw : w.Dyadic) :
    IsPlacement M (w.equiv.trans f) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  exact ⟨_, _, hw.append hu, hv, by rw [Word.equiv_append]; rfl⟩

theorem post (hf : IsPlacement M f) (hw : w.Dyadic) :
    IsPlacement M (f.trans w.equiv) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  exact ⟨_, _, hu, hv.append hw, by rw [Word.equiv_append]; rfl⟩

end IsPlacement

variable {patch : Set (PC d) → Prop} {holes : Set (PC d)} {model : Bool → Aut d}

theorem Along.placement {M : ℝ} {f g : Aut d} {l : List (Read m)}
    (hl : Along f l g) (hm : m.Regular patch)
    (h : IsPlacement M f ∨ IsPlacement M g) :
    IsPlacement M f ∧ IsPlacement M g ∧ ∀ r ∈ l, IsPlacement M r.before := by
  induction l generalizing f with
  | nil =>
    rw [Along] at hl
    subst g
    obtain h := h.elim id id
    exact ⟨h, h, fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons r l ih =>
    rw [Along] at hl
    obtain ⟨rfl, hl⟩ := hl
    have hw := (hm.edge r.edge).dyadic
    obtain ⟨he, hg, hrest⟩ := ih hl (h.imp_left fun a => a.post hw)
    have hr : IsPlacement M r.before := by
      have h := he.post hw.rev
      rw [Word.equiv_rev, Version.G, Equiv.trans_assoc, Equiv.self_trans_symm] at h
      exact h
    exact ⟨hr, hg, List.forall_mem_cons.mpr ⟨hr, hrest⟩⟩

/-- Algebraic data needed to execute a move. Inflations here may use the
identity or the given edge word as their placement. -/
def Move.Standard (M : ℝ) (g : Aut d) : Move m → Prop
  | .read r _ => IsPlacement M r.before
  | .inflate f _ => f = .refl _ ∨ f = g

theorem undo_all {l : List (Move m)} {P : Move m → Prop}
    (h : ∀ a ∈ l, P a) (hr : ∀ a, P a → P a.reverse) :
    ∀ a ∈ undo l, P a := by
  rintro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  exact hr _ (h _ (List.mem_reverse.mp ha'))

namespace Scheme.Planned

variable {q : Request d} {M : ℝ} {s : Scheme m} (hp : s.Planned q M patch holes model)
include hp

theorem through_placement (e : m.Edge) :
    ∀ r ∈ s.reads e, IsPlacement M r.before :=
  ((hp.through_along e).placement hp.enlarges.toRegular (.inl (hp.base _))).2.2

theorem link_placement (b : Bool) : ∀ r ∈ s.links b, IsPlacement M r.before := by
  cases b
  · exact (hp.send_along.placement hp.enlarges.toRegular (.inl (hp.base _))).2.2
  · exact (hp.recv_along.placement hp.enlarges.toRegular (.inr (hp.base _))).2.2

theorem correct_standard (p : m.Phase) : ∀ a ∈ s.correct p, a.Standard M (.refl _) := by
  rw [correct, List.forall_mem_cons]
  refine ⟨Or.inl rfl, fun _ ha => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  exact hp.chart p _ hr

end Scheme.Planned

theorem Scheme.script_all {s : Scheme m} {e : m.Edge} {P : Move m → Prop}
    (h₁ : P (.inflate (.refl _) false))
    (h₂ : ∀ r ∈ s.chart e.src, P (.read r false))
    (h₃ : ∀ r ∈ s.reads e, P (.read r false))
    (h₄ : P (.inflate e.G false))
    (h₅ : ∀ r ∈ s.chart e.tgt, P (.read {r with before := e.G.trans r.before} false))
    (hr : ∀ a, P a → P a.reverse) (b : Bool) :
    ∀ a ∈ s.script e b, P a := by
  have h : ∀ a ∈ s.script e false, P a := by
    rw [script]
    simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_append]
    refine ⟨⟨?_, ?_⟩, undo_all ?_ hr⟩
    · simpa only [correct, List.forall_mem_cons, insertions, List.forall_mem_map]
        using And.intro h₁ h₂
    · simpa only [insertions, List.forall_mem_map] using h₃
    · rw [List.forall_mem_map, correct, List.forall_mem_cons, insertions, List.forall_mem_map]
      exact ⟨h₄, h₅⟩
  cases b
  · exact h
  · exact undo_all h hr

theorem Scheme.Planned.script_standard {q : Request d} {M : ℝ} {s : Scheme m}
    (hp : s.Planned q M patch holes model) (e : m.Edge) (b : Bool) :
    ∀ a ∈ s.script e b, a.Standard M e.G :=
  Scheme.script_all (Or.inl rfl) (hp.chart _) (hp.through_placement e) (Or.inr rfl)
    (fun _ h => (hp.chart _ _ h).pre (hp.enlarges.edge e).dyadic)
    (fun a => by cases a <;> exact id) b

/-! ### Substitution identities -/

namespace Scheme
variable (s : Scheme m) (T : Table m)

@[simp]
lemma level_zero : s.level T 0 = T := rfl

lemma level_succ (i : ℕ) : s.level T (i+1) = s.step (s.level T i) :=
  Function.iterate_succ_apply' ..

theorem place_sub (e : m.Edge) :
    s.place T e (s.sub e) = ((s.step T).act e).trans (s.emb T e.tgt) := by
  ext x : 1
  simp only [Table.act, step, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem linkPlace_full (b : Bool) :
    s.linkPlace T b (s.linkPath b) = if b then s.emb T (m.port b) else s.link T b := by
  cases b
  · rfl
  · ext x : 1
    simp only [linkPlace, linkStart, ↓reduceIte, link, Equiv.trans_apply, orient_true,
      Equiv.apply_symm_apply]

theorem move_reverse (a : Move m) : s.move T a.reverse = (s.move T a).symm := by
  cases a with
  | read r b | inflate r b => cases b <;> rfl

theorem move_pre (f : Aut d) (a : Move m) :
    s.move T (a.pre f) = (f.trans (s.move T a)).trans f.symm := by
  cases a <;> rfl

theorem run_undo (l : List (Move m)) :
    run (s.move T) (undo l) = (run (s.move T) l).symm := by
  rw [undo, run_map, symm_run]
  exact run_congr (fun a _ => s.move_reverse T a)

theorem run_pre (l : List (Move m)) (f : Aut d) :
    run (s.move T) (l.map (Move.pre f)) =
      (f.trans (run (s.move T) l)).trans f.symm := by
  rw [run_map, conj_run]
  exact run_congr (fun a _ => s.move_pre T f a)

end Scheme

theorem Along.insert {f g : Aut d} {l : List (Read m)} (h : Along f l g)
    (s : Scheme m) (T : Table m) :
    (run (s.move T) (insertions l)).trans g =
      f.trans (run T.act (l.map Read.edge)) := by
  induction l generalizing f with
  | nil =>
    rw [Along] at h
    subst f
    rfl
  | cons r l ih =>
    rw [Along] at h
    change (run (s.move T) (.read r false :: insertions l)).trans g = _
    rw [run_cons, Equiv.trans_assoc, ih h.2, h.1, List.map_cons, run_cons]
    ext x : 1
    simp only [Scheme.move, orient_false, Table.act, Equiv.trans_apply, Equiv.apply_symm_apply]

namespace Scheme

theorem Planned.run_script {q : Request d} {M : ℝ} {s : Scheme m}
    (hp : s.Planned q M patch holes model) (T : Table m) (e : m.Edge) (b : Bool) :
    run (s.move T) (s.script e b) = orient b (s.step T e) := by
  have h : run (s.move T) (s.script e false) = s.step T e := by
    simp only [script, Bool.false_eq_true, ↓reduceIte]
    rw [run_append, run_append, run_undo, run_pre, step, place, emb, sub,
      Equiv.trans_assoc _ (s.base _),
      ← (hp.through_along e).insert s T]
    ext x : 1
    simp only [emb, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  cases b
  · exact h
  · exact (s.run_undo T (s.script e false)).trans (congrArg Equiv.symm h)

/-! ### Nominal correctness -/

variable (s : Scheme m)

@[simp] theorem factor_nominal : s.factor nominal = 1 := by
  simp only [factor, Calibration.trace, nominal, Equiv.refl_apply, sub_self,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero, mul_zero]

@[simp] theorem move_nominal (a : Move m) :
    s.move nominal a = .refl _ := by
  cases a with
  | read r b =>
    cases b <;> exact Equiv.self_trans_symm r.before
  | inflate f b =>
    rw [move, factor_nominal, dil_one]
    cases b <;> exact Equiv.self_trans_symm f

@[simp] theorem run_nominal (l : List (Move m)) :
    run (s.move nominal) l = .refl _ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [run_cons, move_nominal, ih]
    rfl

@[simp] theorem emb_nominal (p : m.Phase) :
    s.emb nominal p = s.base p := by
  rw [emb, run_nominal]; rfl

namespace Planned

variable {s} {q : Request d} {M : ℝ} (hp : s.Planned q M patch holes model)
include hp

theorem step_nominal : s.step nominal = nominal := by
  funext e
  exact (hp.run_script nominal e false).symm.trans (s.run_nominal _)

theorem level_nominal (i : ℕ) : s.level nominal i = nominal :=
  Function.iterate_fixed hp.step_nominal _

theorem link_nominal (b : Bool) : s.link nominal b = model b := by
  rw [link, emb_nominal]
  cases b
  · exact hp.send_along.run_nominal
  · change (s.base (m.next m.gate)).trans _ = _
    rw [← hp.recv_along.run_nominal, Equiv.trans_assoc, linkPath,
      orient_true, Equiv.self_trans_symm]
    rfl

end Planned
end Scheme
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
