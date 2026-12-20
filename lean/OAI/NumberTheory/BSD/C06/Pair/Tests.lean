module

public import OAI.NumberTheory.BSD.C06.Pair.Corner
public import OAI.NumberTheory.BSD.C06.Ice.Target
public import OAI.NumberTheory.BSD.C06.Forge.TestDef
public import OAI.NumberTheory.BSD.C06.Frame.Good
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Nonneg

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Pair

open EP Filter Topology
open Complex (I)
open scoped ComplexOrder
variable {c : Color} {ι : Type} {δ : ℚ} {W : Width}

@[expose] def Focus.mixed (f : Focus ι) (S : Span c ι) (z : ℂ) : Op :=
  u (f.dir S.y z) * u (f.dir S.z z)

private theorem Focus.mixed_nonneg (f : Focus ι) (S : Span c ι) (z : ℂ)
    {P : Poly} (h : P.Nonneg W) : (f.mixed S z • P).Nonneg W := by
  rw [mixed, mul_smul]
  exact (h.u _).u _

/-! ## Difference bounded by a bumped evaluation -/

open FMat (outer outer_nonneg)

private theorem u_le {x : MarkRow} (hx : SqRow x) {P : Poly} (h : P.Nonneg W) :
    (u x • P) W ≤ P (W + outer x) := by
  rw [P.add_outer hx]
  exact le_add_of_nonneg_left h.self

private theorem mixed_le {x y : MarkRow} (hx : SqRow x) (hy : SqRow y)
    {P : Poly} (h : P.Nonneg W) {V : Width} (hle : outer x + outer y ≤ V) :
    ((u x * u y) • P) W ≤ P (W + V) := by
  have hx' := le_add_of_nonneg_right (a := W) (outer_nonneg x)
  rw [mul_smul]
  refine (u_le hx (h.u y)).trans ((u_le hy (h.mono hx')).trans (h.le ?_ ?_))
  · exact hx'.trans (le_add_of_nonneg_right (outer_nonneg y))
  · rw [add_assoc]
    gcongr

private theorem add_sq_le (x y : MarkRow) :
    outer (x + y) ≤ (2 : ℝ) • outer x + (2 : ℝ) • outer y := by
  refine (le_add_of_nonneg_right (outer_nonneg (x - y))).trans (le_of_eq ?_)
  rw [outer_add, outer_sub, ← smul_add, two_smul]
  abel

private theorem Focus.dir_I_le (f : Focus ι) (r : Row c ι) :
    outer (f.dir r I) ≤ r.diag (bump f.pair) := by
  classical
  have e : bump f.pair = Pi.single f.i 2 + Pi.single f.j 2 := by
    funext k
    refine f.cases k ?_ ?_ ?_
    · simp [bump_mem f.i_mem_pair, f.ne]
    · simp [bump_mem f.j_mem_pair, f.ne.symm]
    · intro k hk
      rw [bump_notMem hk]
      rw [mem_pair, not_or] at hk
      simp [hk]
  refine (add_sq_le _ _).trans (le_of_eq ?_)
  rw [square_complex_smul, Complex.normSq_I, one_smul, e, Row.diag_add,
      Row.diag_single, Row.diag_single, Rat.cast_ofNat]

private theorem Focus.mixed_I_le (f : Focus ι) (S : Span .M ι)
    {P : Poly} (h : P.Nonneg W) :
    (f.mixed S I • P) W ≤ P (W + S.diag (bump f.pair) (bump f.pair)) :=
  mixed_le (f.dir_I_good S.y).1.toRealRow.sqRow (f.dir_I_good S.z).1.toRealRow.sqRow h
    (add_le_add (f.dir_I_le S.y) (f.dir_I_le S.z))

/-! ## One box -/

variable [Fintype ι]
section
variable [DecidableEq ι]

/-- One trial's focus-pair hypotheses. `P`: two edges imposed;
`Q`: all edges imposed. -/
structure Sliver (S : Span c ι) (δ : ℚ) (f : Focus ι) (P Q : Poly) : Prop where
  pair : DiagLaw S δ f.pair P
  diff {a b} : Ready δ Finset.univ a b → (P - Q).Nonneg (S.diag a b)
  zero (z : ℂ) : (z = 1 ∨ z = -1) → (f.mixed S z • P) S.center = 0

variable {f : Focus ι} {P Q : Poly}

private theorem Sliver.zero_full {S : Span c ι} (tiny : Tiny δ)
    (h : Sliver S δ f P Q) (law : DiagLaw S δ Finset.univ Q)
    (z : ℂ) (hz : z = 1 ∨ z = -1) : (f.mixed S z • Q) S.center = 0 := by
  have hr : Ready δ (Finset.univ (α := ι)) halfs halfs := .half tiny
  have d : 0 ≤ (f.mixed S z • (P - Q)) S.center := (f.mixed_nonneg S z (h.diff hr)).self
  rw [smul_sub, Poly.sub_apply, h.zero z hz, sub_nonneg] at d
  exact d.antisymm (f.mixed_nonneg S z (law.nonneg hr)).self

private theorem Sliver.estimate {S : Span .M ι} (tiny : Tiny δ)
    (h : Sliver S δ f P Q) (law : DiagLaw S δ Finset.univ Q)
    {a b} (hc : Corner δ (f.pairᶜ) a b) :
    (f.mixed S I • P) (S.diag a b) - (f.mixed S I • Q) (S.diag a b) ≤ loss δ f.pair := by
  rw [← Poly.sub_apply, ← smul_sub]
  exact (f.mixed_I_le S (h.diff (hc.ready tiny _))).trans (hc.compare tiny h.pair law)

end

/-! ## Two boxes -/

/-- The ice bound at color M. -/
@[expose] def Spark (S : Span c ι) (δ : ℚ) (f : Focus ι) (P : Poly) : Prop :=
  ∀ h : c = .M, IceBound (h ▸ S) δ f P

variable {S : Span c ι} {f : Focus ι} {P Q P' Q' : Poly}

private theorem Spark.corner [DecidableEq ι] (tiny : Tiny δ) (h : Spark S δ f P)
    (hc : c = .M) {a b} (co : Corner δ (f.pairᶜ) a b) :
    impact δ ^ (f.pairᶜ).card / 10^12 ≤ (f.mixed S I • P) (S.diag a b) := by
  subst c
  obtain ⟨ai,bi⟩ := co.half f.i (by simp)
  obtain ⟨aj,bj⟩ := co.half f.j (by simp)
  have r := co.ready tiny Finset.univ
  have e := h rfl a b r.left r.right
  rw [f.rest_eq] at e
  have ea := f.edit_self a
  have eb := f.edit_self b
  rw [ai,aj] at ea
  rw [bi,bj] at eb
  rw [ea,eb] at e
  rw [← co.idle_eq tiny]
  exact e

@[expose] def blend (P Q : Poly) : Poly :=
  (2 : ℝ)⁻¹ • P + (2 : ℝ)⁻¹ • Q

section
variable [DecidableEq ι]

theorem DiagLaw.blend {A} (hp : DiagLaw S δ A P) (hq : DiagLaw S δ A Q) :
    DiagLaw S δ A (blend P Q) where
  nonneg h := ((hp.nonneg h).smul (by norm_num)).add ((hq.nonneg h).smul (by norm_num))
  low h := by
    rw [Pair.blend, Poly.add_apply, Poly.smul_apply, Poly.smul_apply]
    linarith only [hp.low h, hq.low h]
  high h := by
    rw [Pair.blend, Poly.add_apply, Poly.smul_apply, Poly.smul_apply]
    linarith only [hp.high h, hq.high h]

private theorem op_blend (m : Op) (P Q : Poly) (W : Width) :
    (m • blend P Q) W = 2⁻¹ * (m • P) W + 2⁻¹ * (m • Q) W := by
  rw [blend, smul_add, smul_comm m _ P, smul_comm m _ Q,
      Poly.add_apply, Poly.smul_apply, Poly.smul_apply]

/-- Lower bound approaching a positive constant. -/
@[expose] def glow (δ : ℚ) (f : Focus ι) : ℝ :=
  impact δ ^ (f.pairᶜ).card / 10^12 / 2 - loss δ f.pair

private theorem Spark.positive (tiny : Tiny δ) (ice : Spark S δ f (P + P'))
    (l : DiagLaw S δ Finset.univ Q) (l' : DiagLaw S δ Finset.univ Q')
    (h : Sliver S δ f P Q) (h' : Sliver S δ f P' Q')
    (hc : c = .M) :
    glow δ f ≤ (f.mixed S I • blend Q Q') S.center := by
  subst c
  obtain ⟨a,b,co,le⟩ := exists_corner S tiny _ Finset.univ
    (fun hr => f.mixed_nonneg S I ((l.blend l').nonneg hr)) f.pairᶜ
  apply le_trans _ le
  rw [op_blend, glow]
  have i := ice.corner tiny rfl co
  rw [smul_add, Poly.add_apply] at i
  linarith only [i, h.estimate tiny l co, h'.estimate tiny l' co]

structure Shining (S : Span c ι) (δ : ℚ) (P : Poly) : Prop where
  law : DiagLaw S δ Finset.univ P
  zero (f : Focus ι) (z : ℂ) : (z = 1 ∨ z = -1) → (f.mixed S z • P) S.center = 0
  gap (f : Focus ι) : c = .M → glow δ f ≤ (f.mixed S I • P) S.center

theorem shining (tiny : Tiny δ)
    (l : DiagLaw S δ Finset.univ Q) (l' : DiagLaw S δ Finset.univ Q')
    (tests : ∀ f, ∃ P P', Sliver S δ f P Q ∧ Sliver S δ f P' Q' ∧ Spark S δ f (P + P')) :
    Shining S δ (blend Q Q') where
  law := l.blend l'
  zero f z hz := by
    obtain ⟨_,_,h,h',-⟩ := tests f
    rw [op_blend, h.zero_full tiny l z hz, h'.zero_full tiny l' z hz, mul_zero, add_zero]
  gap f := by
    obtain ⟨_,_,h,h',ice⟩ := tests f
    exact ice.positive tiny l l' h h'

end

/-! ## Limit -/

structure Shine (S : Span c ι) (P : Poly) : Prop where
  target : Target S P
  nonneg : P.Nonneg S.center
  zero (f : Focus ι) (z : ℂ) : (z = 1 ∨ z = -1) → (f.mixed S z • P) S.center = 0
  gap (f : Focus ι) : c = .M → 1 / 10^12 / 2 ≤ (f.mixed S I • P) S.center

namespace Fine
variable [DecidableEq ι] {J : Type} {l : Filter J} {d : J → ℚ}

theorem tendsto_glow (h : Fine l d) (f : Focus ι) :
    Tendsto (fun j => glow (d j) f) l (𝓝 (1 / 10^12 / 2)) := by
  simpa only [glow, one_pow, sub_zero] using
    (((h.tendsto_impact.pow (f.pairᶜ).card).div_const (10^12)).div_const 2).sub
      (h.tendsto_loss f.pair)

theorem shine [l.NeBot] {p : J → Poly} (h : Fine l d)
    (bright : ∀ j, Shining S (d j) (p j)) (ht : Tendsto p l (𝓝 P)) : Shine S P := by
  have conv (m : Op) :
      Tendsto (fun j => (m • p j) S.center) l (𝓝 ((m • P) S.center)) :=
    Poly.tendsto_iff.mp ((m.act.continuous.tendsto _).comp ht) _
  refine ⟨h.target (fun j => (bright j).law) ht, ?_, ?_, ?_⟩
  · exact .limit ht (Eventually.of_forall fun j => (bright j).law.nonneg (.half (h.small j)))
  · intro f z hz
    exact tendsto_nhds_unique_of_eventuallyEq (conv _) tendsto_const_nhds
      (Eventually.of_forall fun j => (bright j).zero f z hz)
  · intro f hc
    exact le_of_tendsto_of_tendsto' (h.tendsto_glow f) (conv _) fun j => (bright j).gap f hc

end Fine

/-! ## Polarization -/

namespace Target
variable [DecidableEq ι]

private theorem first (h : Target S P) (i : ι) (a b) :
    (u (S.y i).row • P) (S.diagR a b) =
      ∏ k ∈ Finset.univ.erase i, (a k + b k) := by
  rw [u_eq (S.y i).sqRow, sub_smul, one_smul, Poly.sub_apply, shift_apply']
  have e : outer (S.y i).row = S.diagR (Pi.single i 1) 0 := by
    rw [Span.diagR, Row.diagR_single, Row.diagR_zero, add_zero, one_smul]
  rw [e, ← S.diagR_add, add_zero, h, h]
  have r := Finset.mem_univ i
  have eq : ∏ k ∈ Finset.univ.erase i, ((a + Pi.single i 1 : ι → ℝ) k + b k) =
      ∏ k ∈ Finset.univ.erase i, (a k + b k) :=
    Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [← Finset.mul_prod_erase _ _ r, eq,
      ← Finset.mul_prod_erase _ (fun k => a k + b k) r]
  simp only [Pi.add_apply, Pi.single_eq_same]
  ring

private theorem second (h : Target S P) (i j : ι) :
    ((u (S.y i).row * u (S.z j).row) • P) S.center = if i = j then 0 else 1 := by
  rw [mul_comm, mul_smul, u_eq (S.z j).sqRow, sub_smul, one_smul,
      Poly.sub_apply, shift_apply']
  have e : outer (S.z j).row = S.diagR 0 (Pi.single j 1) := by
    rw [Span.diagR, Row.diagR_single, Row.diagR_zero, zero_add, one_smul]
  rw [Span.center, S.diag_cast, e, ← S.diagR_add, add_zero, h.first, h.first]
  simp only [halfs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Pi.add_apply, ← add_assoc,
    add_halves, Finset.prod_const_one]
  split_ifs with eq
  · subst j
    rw [Finset.prod_eq_one, sub_self]
    intro k hk
    simp [Finset.ne_of_mem_erase hk]
  · rw [Finset.prod_eq_single_of_mem j (by simpa using Ne.symm eq)]
    · simp
    · intro k _ ne
      simp [ne]

end Target

namespace Focus

private def trace (f : Focus ι) (r : Row c ι) : Op :=
  u (r f.i).row + u (r f.j).row

private def phase (f : Focus ι) (S : Span c ι) (z : ℂ) : Op :=
  e (z • (S.y f.i).row) (S.y f.j).row * e (z • (S.z f.i).row) (S.z f.j).row

omit [Fintype ι] in
private theorem expand (f : Focus ι) (S : Span c ι) {z : ℂ}
    (hz : Complex.normSq z = 1) :
    f.mixed S z + f.mixed S (-z) = 2 * (f.trace S.y * f.trace S.z + f.phase S z) := by
  simp only [mixed, dir, neg_smul, u_add, u_neg, e_neg_left, u_complex_smul, hz, one_smul,
    trace, phase]
  ring

private theorem cross (f : Focus ι) (h : Target S P) :
    ((f.trace S.y * f.trace S.z) • P) S.center = 2 := by
  classical
  simp only [trace, add_mul, mul_add, add_smul, Poly.add_apply, h.second]
  norm_num [f.ne, f.ne.symm]

private theorem test (f : Focus ι) (h : Target S P) {z : ℂ}
    (hz : Complex.normSq z = 1) :
    opTrace (f.phase S z) (shift S.center • P) =
      1 - ((f.mixed S z • P) S.center + (f.mixed S (-z) • P) S.center) / 4 := by
  rw [opTrace_apply, smul_comm, shift_apply, add_zero, ← Poly.add_apply, ← add_smul,
    f.expand S hz, two_mul, add_smul, Poly.add_apply, add_smul, Poly.add_apply,
    f.cross h]
  ring

end Focus

/-! ## Conversion to edge tests -/

namespace Span
variable (S : Span c ι)

@[expose] def edge (i : ι) : Edge where
  a := S.y i
  b := S.z i
  adiv := S.y.div i
  bdiv := S.z.div i
  bc := S.z.color i
  ne := S.apart i i

omit [Fintype ι] in
theorem edge_injective : Function.Injective S.edge :=
  fun _ _ e => S.y.inj (congrArg Edge.a e)

omit [Fintype ι] in
theorem edge_disjoint {i j : ι} (ne : i ≠ j) :
    Disjoint (S.edge i).scope (S.edge j).scope := by
  simp only [Edge.scope, edge, Finset.disjoint_insert_left,
    Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨S.y.inj.ne ne, S.apart _ _⟩, (S.apart _ _).symm, S.z.inj.ne ne⟩

def edges : Finset Edge := Finset.univ.image S.edge

theorem mem_edges {e} : e ∈ S.edges ↔ ∃ i, S.edge i = e := by simp [edges]

theorem card_edges : S.edges.card = Fintype.card ι := by
  rw [edges, Finset.card_image_of_injective _ S.edge_injective, Finset.card_univ]

theorem edges_color : ∀ e ∈ S.edges, e.a.color = c := by
  intro e he
  obtain ⟨i,rfl⟩ := S.mem_edges.mp he
  exact S.y.color i

theorem edges_disjoint : (S.edges : Set Edge).PairwiseDisjoint Edge.scope := by
  intro e he e' he' ne
  obtain ⟨i,rfl⟩ := S.mem_edges.mp he
  obtain ⟨j,rfl⟩ := S.mem_edges.mp he'
  exact S.edge_disjoint (ne ∘ congrArg _)

theorem edges_scope : S.edges.biUnion Edge.scope = S.scope := by
  ext x
  simp [edges, edge, S.mem_scope_iff, exists_or, eq_comm]

omit [Fintype ι] in
theorem center_eq : S.center = Frame.dflt S.scope :=
  S.diag_eq _ (by simp [halfs]) (by simp [halfs])

end Span

/-- Uniform phase gap. -/
def gleam : ℝ := 1 / 10^12 / 2 / 4

theorem gleam_pos : 0 < gleam := by unfold gleam; positivity

namespace Shine

variable (h : Shine S P)
include h

theorem diag (x : Axis → ℝ) :
    P (Frame.diagW S.scope x) = ∏ e ∈ S.edges, (x e.a + x e.b) := by
  rw [Frame.diagW, Span.edges, Finset.prod_image S.edge_injective.injOn,
    ← S.diagR_eq (a := x ∘ S.y) (b := x ∘ S.z) (fun i => x i)
      (fun _ => rfl) (fun _ => rfl), h.target]
  rfl

private theorem real (f : Focus ι) :
    testPair (S.edge f.i) (S.edge f.j) (shift S.center • P) = 1 := by
  have t := f.test h.target Complex.normSq_one
  rw [h.zero f _ (.inl rfl), h.zero f _ (.inr rfl), add_zero, zero_div, sub_zero,
      Focus.phase, one_smul, one_smul] at t
  exact t

private theorem imaginary (f : Focus ι) (hc : c = .M) :
    testPhase (S.edge f.i) (S.edge f.j) (shift S.center • P) ≤ 1 - gleam := by
  change opTrace (f.phase S I) _ ≤ _
  rw [f.test h.target Complex.normSq_I, gleam]
  gcongr
  exact (h.gap f hc).trans (le_add_of_nonneg_right (f.mixed_nonneg S _ h.nonneg).self)

theorem tests :
    ∀ e ∈ S.edges, ∀ e' ∈ S.edges, e ≠ e' →
      testPair e e' (shift (Frame.dflt S.scope) • P) = 1 ∧
      (c = .M → testPhase e e' (shift (Frame.dflt S.scope) • P) ≤ 1 - gleam) := by
  intro e he e' he' ne
  obtain ⟨i,rfl⟩ := S.mem_edges.mp he
  obtain ⟨j,rfl⟩ := S.mem_edges.mp he'
  let f : Focus ι := ⟨i,j, ne ∘ congrArg _⟩
  rw [← S.center_eq]
  exact ⟨h.real f, h.imaginary f⟩

end Shine
end OAI.NumberTheory.BSD.C06.Pair
