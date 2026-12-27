module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Slice

/-!
# Second split: arbitrary PP cut against arbitrary PP cut

Assumes the first split has achieved independence of mixed flag
levels against all PP cuts.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Subobject SharedCat Score PCut

/-! ### Dimension-proportionality implies entropy inequality -/

section
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

/-- A meet is recoverable as one level of a sum. -/
lemma level_cap (x y : Score L) (t) :
    ((x ⊓ const t)+(y ⊓ const t)).level (t+t) = x.level t ⊓ y.level t := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · have h := add_mono (inf_le_left (a:=x) (b:=const t)) (inf_le_right (a:=y) (b:=const t))
      simpa using h (t+t)
    · have h := add_mono (inf_le_right (a:=x) (b:=const t)) (inf_le_left (a:=y) (b:=const t))
      simpa [const_add] using h (t+t)
  · simpa using (inf_le_level_add (f:=x ⊓ const t) (g:=y ⊓ const t) (le_refl (t+t)))

lemma cap_map {d : L → K} (h : IsMap d) (x : Score L) (t) :
    (x ⊓ const t).map d h = x.map d h ⊓ const t := by
  apply Score.ext
  intro r
  by_cases le : r ≤ t <;> simp [le, h.bot]


open MeasureTheory in
lemma entropy_of_prop
    {α : Type*} (d : L → K) (h : IsMap d)
    (pres : (∀ a b, d (a ⊓ b) = d a ⊓ d b) ∨ (∀ a b, d (a ⊔ b) = d a ⊔ d b))
    {R : Type*} [CompleteLattice R] [MetricSpace R] [LengthLattice R] [CompleteSpace R]
    (v : α → Score L) (bv : ∀ i, (v i).Bounded)
    (w : α → Score R) (bw : ∀ i, (w i).Bounded) (hw : EntropyLaw w)
    {c : ℝ} (hc : 0 ≤ c) (sz : ∀ (x : Term α) t,
      size (d ((x.eval v).level t)) = c * size ((x.eval w).level t)) :
    EntropyLaw (fun i => (v i).map d h) := by
  have mass : size (⊤ : K) = c * size (⊤ : R) := by
    simpa [h.top] using sz (.const 0) 0
  have trace (x : Term α) : ((x.eval v).map d h).trace = c * (x.eval w).trace := by
    rw [trace_layer ((x.bounded_eval bv).map h).l1, trace_layer (x.bounded_eval bw).l1,
      ← integral_const_mul]
    congr 1
    funext t
    rw [level_map, sz, mass, mul_sub]
    split <;> simp
  have add (x y : Term α) :
      (x.eval v + y.eval v).map d h = (x.eval v).map d h + (y.eval v).map d h := by
    have l := (((x.bounded_eval bv).add (y.bounded_eval bv)).map h).l1
    have lx := ((x.bounded_eval bv).map h).l1
    have ly := ((y.bounded_eval bv).map h).l1
    have eq : ((x.eval v + y.eval v).map d h).trace =
        ((x.eval v).map d h + (y.eval v).map d h).trace := by
      rw [trace_add lx ly, trace, trace, ← mul_add,
        ← trace_add (x.bounded_eval bw).l1 (y.bounded_eval bw).l1]
      exact trace (.add x y)
    rcases pres with a|a
    · exact (eq_of_le_of_trace (lx.add ly) l (map_add_ge _ _ d h a) eq.le).symm
    · exact eq_of_le_of_trace l (lx.add ly) (map_add_le _ _ d h a) eq.ge
  have comm (x : Term α) : (x.eval v).map d h = x.eval (fun i => (v i).map d h) := by
    induction x with
    | atom => rfl
    | const => exact map_const ..
    | shift _ _ ih => simp [ih]
    | scale _ _ ih => simp [ih]
    | add _ _ ih jh => rw [Term.eval, Term.eval, add, ih, jh]
    | inf x y ih jh =>
      rw [Term.eval, Term.eval, ← ih, ← jh]
      apply Score.ext
      intro t
      have a := add (.inf x (.const t)) (.inf y (.const t))
      simp only [Term.eval, cap_map] at a
      rw [level_map, level_inf, level_inf, ← level_cap, ← level_map _ _ h, a, level_cap]
  have meet (A : Finset (Term α)) :
      ∃ x : Term α,
        (x.eval (fun i => (v i).map d h)).level 0 =
          A.inf (fun e => (e.eval (fun i => (v i).map d h)).level 0) ∧
        (x.eval w).level 0 = A.inf (fun e => (e.eval w).level 0) := by
    classical
    induction A using Finset.induction with
    | empty => exact ⟨.const 0, by simp, by simp⟩
    | insert e A _ ih =>
      obtain ⟨x,hx,lx⟩ := ih
      exact ⟨.inf e x, by rw [Finset.inf_insert, ← hx]; rfl,
        by rw [Finset.inf_insert, ← lx]; rfl⟩
  apply EntropyLaw.of_terms
  have eq (A) : size (Finset.inf A fun e : Term α =>
      (e.eval (fun i => (v i).map d h)).level 0) =
      c * size (A.inf fun e => (e.eval w).level 0) := by
    obtain ⟨x,hx,lx⟩ := meet A
    rw [← hx, ← lx, ← comm, level_map, sz]
  simp_rw [eq]
  exact hw.terms.mul hc

end

namespace Piece

variable {C : Type*} [Category* C] [Abelian C] {X Y : C} (G : Piece X Y)

lemma preserves (h : G.lo = ⊥ ∨ G.hi = ⊤) :
    (∀ a b, G.down (a ⊓ b) = G.down a ⊓ G.down b) ∨
    (∀ a b, G.down (a ⊔ b) = G.down a ⊔ G.down b) := by
  have inj : Function.Injective G.up := Function.LeftInverse.injective G.down_up
  rcases h with h|h
  · left; intro a b
    apply inj
    rw [G.up_inf, up_down, up_down, up_down, h]
    simp only [sup_bot_eq]
    rw [inf_inf_inf_comm a G.hi, inf_idem]
  · right; intro a b
    apply inj
    rw [G.up_sup, up_down, up_down, up_down, h]
    simp only [inf_top_eq]
    rw [sup_sup_sup_comm a G.lo, sup_idem]

end Piece

variable {P : Blueprint.{0}}
variable {I : Type} [Finite I] {J : Type} [Fintype J]

lemma Model.eval_fixed {C : Type*} [Category* C] [Abelian C] {X : C}
    (M : Model P ℕ X) {e : ℕ → ℕ}
    (b : Fml (P.Label ℕ) I) (he : b.axes.EqOn e id) :
    b.eval (M.rename e) = b.eval M := by
  rw [eval_rename, b.map_axes_congr he, Lab.rename_id, Fml.map_id]

namespace Master

variable (r : Master P)

/-- First split outcome. -/
def First : Prop :=
  ∀ (x : Term (ℕ × P.F)) (t) (I : Type) [Finite I] (b : Fml (P.Label ℕ) I),
    (∀ j ∈ x.vars, j.1 ∉ b.axes) →
    size (copies I ((x.eval r.m.M.flags).level t) ⊓ b.eval r.m.M) =
      size ((x.eval r.m.M.flags).level t) * size (b.eval r.m.M)

lemma value (i : Test P) : r.x i = size (i.a.eval r.m.M) := by
  rw [r.rep, r.one, one_mul]

namespace First

variable {r} (h : r.First)
variable (a : Fml (P.Label ℕ) J) {e : ℕ ↪ ℕ}
variable (he : Disjoint a.axes (Set.range e))

abbrev base (r : Master P) (J : Type) [Fintype J] := r.m.M.copies J
abbrev flags (r : Master P) (e : ℕ ↪ ℕ) := (r.m.M.rename e).flags

lemma repeat_level (r : Master P) (e : ℕ ↪ ℕ)
    (x : Term (ℕ × P.F)) (t) :
    (x.eval ((base r J).rename e).flags).level t = copies J ((x.eval (flags r e)).level t) :=
  Model.eval_level_copies _ (r.balanced.toValid.rename e.injective) x t

/-- The PP cut is proportional against all levels evaluated on remaining axes. -/
def Proportional (r : Master P) (e : ℕ ↪ ℕ) (K : PCut r.m.X J) : Prop :=
  ∀ (x : Term (ℕ × P.F)) t,
    size (K ⊓ copies J ((x.eval (flags r e)).level t)) =
      size K * size ((x.eval (flags r e)).level t)

include h he in
lemma proportional : Proportional r e (a.eval r.m.M) := by
  intro x t
  rw [inf_comm, mul_comm]
  have z := h (x.rename fun j => (e j.1,j.2)) t J a
  rw [Term.eval_rename] at z
  refine z ?_
  intro j hj
  obtain ⟨i,_,rfl⟩ := (Term.mem_vars_rename ..).mp hj
  exact Set.disjoint_right.mp he ⟨_,rfl⟩

lemma prop_bot : Proportional r e (⊥ : PCut r.m.X J) := by
  intro x t; simp

lemma prop_top : Proportional r e (⊤ : PCut r.m.X J) := by
  intro x t; simp [len_power, r.one]

lemma slice {T : Family (base r J)} {s : Set ℕ} (d : Disjoint s (Set.range e))
    {p q : PCut r.m.X J} (sp : T.Safe s p) (sq : T.Safe s q) (le : p ≤ q)
    (edge : p = ⊥ ∨ q = ⊤)
    (hp : Proportional r e p) (hq : Proportional r e q) :
    Slice ((base r J).rename e) p q := by
  let G := Piece.grade p q
  have l : G.lo = p := Piece.lo_grade le
  have u : G.hi = q := Piece.hi_grade ..
  have g : G.Good T s e :=
    ⟨(Model.Balanced.copies J r.balanced).toValid, d, l.symm ▸ sp, u.symm ▸ sq⟩
  refine ⟨⟨_,_,G.nextM _ e⟩, ⟨⟨g.valid,?_⟩,g.exchange⟩,rfl,fun _ _ => le_rfl⟩
  · have ref := r.balanced.toLegal.rename e.injective
    change EntropyLaw (G.nextM (base r J) e).flags
    rw [funext g.flag]
    refine entropy_of_prop G.down G.isMap (G.preserves (by rw [l,u]; exact edge)) _
      g.valid_moved.hasFlags.bounded (flags r e) ref.toValid.hasFlags.bounded ref.entropy
      (sub_nonneg.mpr (size_strictMono.monotone le)) ?_
    intro x t
    rw [G.size_down, u, l, repeat_level, hq, hp, sub_mul]

end First

open First

theorem pure (h : r.First) : r.m.M.Pure := by
  intro J I _ _ a b d
  let := Fintype.ofFinite J
  obtain ⟨e,he,fix⟩ := reserve a.axes_finite b.axes_finite d
  have prop := proportional h a he
  have safe := Family.safe_pp J (Family.canonical r.balanced) a
  have br : Represents (base r J) r.x := Represents.sum (fun _ : J => r.rep)
  have indep := r.opt.independent
    (br.rename (Model.Balanced.copies J r.balanced).exchange e.injective)
    (a.eval r.m.M)
    (slice he .bot safe bot_le (.inl rfl) prop_bot prop)
    (slice he safe .top le_top (.inr rfl) prop prop_top) ⟨_,b⟩
  rw [r.value] at indep
  dsimp only at indep
  rw [Model.eval_fixed _ _ fix] at indep
  rw [box_eval, size_flat]
  exact indep

/-! ### Reduction to regular slices -/

def Sufficient : Prop :=
  ∀ (e : ℕ ↪ ℕ) (s : Set ℕ), Disjoint s (Set.range e) →
      ∀ (x : Term (ℕ × P.F)), (∀ j ∈ x.vars, j.1 ∈ s) →
      ∀ a, ContinuousAt (x.eval r.m.M.flags).level a →
        Slice (r.m.M.rename e) ⊥ ((x.eval r.m.M.flags).level a) ∧
        Slice (r.m.M.rename e) ((x.eval r.m.M.flags).level a) ⊤

lemma continuous_copies {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
    (I : Type) [Finite I] : Continuous (copies (X:=X) I) := by
  apply LipschitzWith.continuous (K:=Nat.card I)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← copies_sup, ← copies_inf,
    size_copies, size_copies, mul_sub, NNReal.coe_natCast]

open Filter Topology

theorem sufficient (h : r.Sufficient) : PureModel P := by
  refine ⟨_,r.balanced,r.one,r.pure ?_⟩
  intro x t I _ b d
  let s : Set ℕ := Prod.fst '' (x.vars : Set (ℕ × P.F))
  have disj : Disjoint s b.axes := Set.disjoint_left.mpr (by
    rintro _ ⟨j,hj,rfl⟩; exact d j hj)
  obtain ⟨e,he,fix⟩ := reserve (x.vars.finite_toSet.image _) b.axes_finite disj
  have lim := (x.eval r.m.M.flags).tendsto_level_left t
  refine tendsto_nhds_unique_of_frequently_eq
    (continuous_size.continuousAt.tendsto.comp
      (((continuous_copies I).continuousAt.tendsto.comp lim).inf_nhds tendsto_const_nhds))
    ((continuous_size.continuousAt.tendsto.comp lim).mul_const _) ?_
  have dense := Score.dense_regular (x.eval r.m.M.flags)
  intro bad
  obtain ⟨l,lt,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp bad
  obtain ⟨a,ca,ha⟩ := dense.exists_between lt
  obtain ⟨l₁,l₂⟩ := h e s he x (fun _ hj => ⟨_,hj,rfl⟩) a ca
  have w := r.opt.independent (r.rep.rename r.balanced.exchange e.injective)
    _ l₁ l₂ ⟨_,b⟩
  rw [r.value] at w
  dsimp only at w
  rw [Model.eval_fixed _ _ fix] at w
  exact (sub ha) w

end Master
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
