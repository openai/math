module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Hybrid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Trace

/-!
Disjoint variable naming, on the row-facing wires of events. The events
give triangular replacements on internal-wire variables, hence a finite
trace formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

open MvPolynomial

/-- Injective naming of variables per event. -/
def codePair : (P.E × Var) ↪ Var := by
  letI := Encodable.ofCountable (P.E × Var)
  exact ⟨Encodable.encode, Encodable.encode_injective⟩

def code (e : P.E) (o : Var) := P.codePair (e,o)

def outer (o) := P.code (P.rowEnd o) o

def inner (g : P.Edge) := P.code g.far g.var

def extSet := P.outer '' M.dom

def allSet := P.extSet ∪ Set.range P.inner

lemma outer_inj : Function.Injective P.outer :=
  fun _ _ h ↦ congrArg Prod.snd (P.codePair.injective h)

lemma inner_not_outer (g : P.Edge) : P.inner g ∉ Set.range P.outer := by
  rintro ⟨o,h⟩
  obtain ⟨he,rfl⟩ := Prod.mk.inj (P.codePair.injective h)
  exact g.ne_endpoint _ he.symm

lemma inner_inj : Function.Injective P.inner := by
  intro g h he
  obtain ⟨hf,hv⟩ := Prod.mk.inj (P.codePair.injective he)
  unfold Edge.far at hf
  rw [hv] at hf
  exact g.ext_event _ hv hf

lemma code_all {e o} (ho : o ∈ P.part e) : P.code e o ∈ P.allSet := by
  by_cases he : e = P.rowEnd o
  · subst e; exact .inl ⟨o,P.part_dom ho,rfl⟩
  obtain ⟨g,rfl,rfl⟩ := P.exists_edge ho he
  exact .inr ⟨g,rfl⟩

def unwind : PolyEnd p Var :=
  bind₁ <| Function.extend P.codePair
    (fun z ↦ rename P.outer (P.expand z.1 (X z.2))) X

lemma unwind_X (e o) : P.unwind (X (P.code e o)) =
    rename P.outer (P.expand e (X o)) := by
  rw [unwind,code,bind₁_X_right,P.codePair.injective.extend_apply]

lemma unwind_code (e Q) :
    P.unwind (rename (P.code e) Q) = rename P.outer (P.expand e Q) := by
  have : P.unwind.comp (rename (P.code e)) = (rename P.outer).comp (P.expand e) := by
    apply MvPolynomial.algHom_ext
    intro; simp [unwind_X]
  exact DFunLike.congr_fun this Q

lemma unwind_ext : ∀ x ∈ P.extSet, P.unwind (X x) = X x := by
  rintro _ ⟨o,ho,rfl⟩
  rw [outer,unwind_X,row_coord _ ho,rename_X]
  rfl

/-- Replacement given by coordinate on the same edge at its near end. -/
def repl (g : P.Edge) : Poly p Var := rename (P.code g.near) (P.W g.near g.var)

lemma unwind_inner (g : P.Edge) :
    P.unwind (X (P.inner g)) = P.unwind (P.repl g) := by
  rw [inner,unwind_X,repl,unwind_code,g.coord]

def rank (g : P.Edge) : ℕ ×ₗ ℝ :=
  toLex ((M.port g.var).level, -P.depth g.far g.var)

lemma uses_repl (g : P.Edge) :
    Uses (P.repl g) (P.extSet ∪ P.inner '' {j | P.rank j < P.rank g}) := by
  refine ((P.uses_W _ _ (g.part _)).inter (P.deps_W _ _)).rename ?_
  rintro o ⟨ho,h⟩
  rcases P.code_all ho with h'|⟨j,hj⟩
  · exact .inl h'
  obtain ⟨he,rfl⟩ := Prod.mk.inj (P.codePair.injective hj)
  refine .inr ⟨j,Prod.Lex.lt_iff.mpr ?_,hj⟩
  rcases h with hv|hlt
  · right
    change (M.port j.var).level = _ ∧ -P.depth j.far j.var < _
    rw [hv,he]
    exact ⟨rfl, neg_lt_neg g.decay⟩
  · exact .inl hlt

/-- Trace base: event factors in coded variables, with power endpoints.
`Q e` raw (as opposed to chart) local factor. -/
def spool (Q : P.E → Poly p Var) (j : Ix) : Poly p Var :=
  (∏ e, rename (P.code e) (P.chart e (Q e))) *
  ∏ o : M.dom, (rename (P.code (P.powerEnd o)) (P.W (P.powerEnd o) o)) ^ j o

variable {Q : P.E → Poly p Var} {i j : Ix}

lemma uses_spool (hQ : ∀ e, M.Here (P.time e) l (Q e)) : Uses (P.spool Q j) P.allSet :=
  Uses.mul
    (uses_prod fun e _ ↦ (P.uses_chart e (hQ e)).rename fun _ ↦ P.code_all)
    (uses_prod fun o _ ↦ ((P.uses_W _ _ (P.part_endpoint _ o.property)).rename
      (fun _ ↦ P.code_all)).pow _)

lemma unwind_spool (hj : On j M.dom) :
    P.unwind (P.spool Q j) = rename P.outer ((∏ e, Q e) * M.powers l j) := by
  have : M.powers l j = ∏ o : M.dom, M.power o l ^ j o := by
    rw [Osc.powers,Finsupp.prod_of_support_subset _ (show j.support ⊆ M.dom from hj)
      _ (by simp)]
    exact (Finset.prod_attach _ _).symm
  simp only [this,spool,map_mul,map_prod,map_pow,unwind_code,expand_chart,
    power_coord _ (Subtype.property _)]

/-- Degree multiplier needed by the finite trace. -/
def boost : ℕ :=
  (Finset.univ.sup (fun g ↦ (P.repl g).totalDegree) + 1) ^ Fintype.card P.Edge

instance : DecidableEq P.Edge := Classical.typeDecidableEq _

lemma spool_loop (hQ : ∀ e, M.Here (P.time e) l (Q e)) (hj : On j M.dom)
    {n : ℕ} (hn : (P.spool Q j).totalDegree * P.boost ≤ n) :
    M.ex l i j (∏ e, Q e) =
      Trace.loop P.inner P.repl (i.mapDomain P.outer) n (P.spool Q j) := by
  rw [Osc.ex_apply, ← coeff_rename_mapDomain P.outer P.outer_inj, ← P.unwind_spool hj]
  exact Trace.trace_coeff _ _ P.unwind_ext _ _ _ P.inner_inj
    (fun g h ↦ P.inner_not_outer g (Set.image_subset_range _ _ h))
    P.unwind_inner P.uses_repl (fun g ↦ i.mapDomain_of_notMem_range _ (P.inner_not_outer g))
    (P.uses_spool hQ) _
    (fun g ↦ Finset.le_sup (f := fun g ↦ (P.repl g).totalDegree) (Finset.mem_univ g)) hn

/-- Local row multi-index. -/
def keys (e : P.E) (a : P.Pr e → ℕ) : Ix :=
  ∑ u, Finsupp.single u.val (a u)

/-- Local polynomial given factor and power indices. -/
def cell (e : P.E) (U : Poly p Var) (b : P.Pr e → ℕ) : Poly p Var :=
  P.chart e U * ∏ u : P.Pr e, P.W e u ^ b u

def localCoeff (e : P.E) (U : Poly p Var) (a b : P.Pr e → ℕ) : QpBar p :=
  (P.cell e U b).coeff (P.keys e a)

/-- Consistency of local indices with external and internal assignments.
Use for row and power sides. -/
structure Match (sides : Var → Bool) (x : Ix) (z : P.Edge → ℕ)
    (a : ∀ e, P.Pr e → ℕ) : Prop where
  outer (o : M.dom) : a (P.endpoint (sides o) o) ⟨o,P.part_endpoint _ o.property⟩ = x o
  inner (g : P.Edge) : a (g.event (sides g.var)) ⟨g.var,g.part _⟩ = z g

variable {a b : ∀ e, P.Pr e → ℕ} {z : P.Edge → ℕ}

private lemma key_match (hi : On i M.dom) (ha : P.Match P.row i z a) :
    ∑ e, (P.keys e (a e)).mapDomain (P.code e) =
      i.mapDomain P.outer + ∑ g, Finsupp.single (P.inner g) (z g) := by
  simp only [keys,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_single]
  rw [P.weave_sum P.row]
  simp only [ha.outer,ha.inner]
  rw [Finsupp.mapDomain, Finsupp.sum_of_support_subset _
    (show i.support ⊆ M.dom from hi) _ (by simp)]
  exact congrArg (· + _) (M.dom.sum_attach (fun o ↦ Finsupp.single (P.outer o) (i o)))

private lemma cell_match (hb : P.Match P.power j z b) :
    ∏ e, rename (P.code e) (P.cell e (Q e) (b e)) =
      P.spool Q j * ∏ g, P.repl g ^ z g := by
  simp only [cell,map_mul,map_prod,map_pow]
  rw [Finset.prod_mul_distrib,P.weave_prod P.power,← mul_assoc]
  simp only [hb.outer,hb.inner]
  rfl

private lemma local_match (hi : On i M.dom)
    (ha : P.Match P.row i z a) (hb : P.Match P.power j z b) :
    (P.spool Q j * ∏ g, P.repl g ^ z g).coeff
      (i.mapDomain P.outer + ∑ g, Finsupp.single (P.inner g) (z g)) =
      ∏ e, P.localCoeff e (Q e) (a e) (b e) := by
  rw [← P.key_match hi ha, ← P.cell_match hb, Trace.slices P.code P.codePair.injective]
  rfl

/-- Global extraction as contraction of local coefficients, given sufficient
edge cap and coherent local indexing. -/
theorem contract_ex (hQ : ∀ e, M.Here (P.time e) l (Q e))
    (hi : On i M.dom) (hj : On j M.dom)
    {n : ℕ} (hn : (P.spool Q j).totalDegree * P.boost ≤ n)
    (c : (P.Edge → Fin (n+1)) → P.E → QpBar p)
    (hc : ∀ z, ∃ a b, P.Match P.row i (fun g ↦ (z g).val) a ∧
      P.Match P.power j (fun g ↦ (z g).val) b ∧
      ∀ e, c z e = P.localCoeff e (Q e) (a e) (b e)) :
    (∑ᶠ z, ∏ᶠ e, c z e) = M.ex l i j (∏ e, Q e) := by
  rw [P.spool_loop hQ hj hn]
  simp only [finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  obtain ⟨a,b,ha,hb,he⟩ := hc z
  simp only [he]
  exact (P.local_match hi ha hb).symm

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
