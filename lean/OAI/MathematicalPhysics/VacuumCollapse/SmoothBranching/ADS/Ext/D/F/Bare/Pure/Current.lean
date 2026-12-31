module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.Pure.Expansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory

/-!
# Plane vertices as tree currents

The tree formalism indexes current coefficients by sets of legs, i.e. squarefree monomials
(`mark`). The density formalism of Bare vertices allows arbitrary series and uses
$d + i p$ plane conventions on individual legs. Here we relate the two directly in the flat
case (no slow derivative $d$); in the current a global factor $i^2=-1$ sits outside
the density, while in the vertex $i$ is folded into the jet. We get frame covariance,
symbol, and opposite stress for vertices from the tree identities. For the soft stress
identity we compute the same three-leg action by omitting one of two legs (Ward).

We also establish the transverse identities, specialize the price estimate to principal
errors and collect the exponential phase-shift rules, completing `Bare.MotionTheory`.
Cf. Geons F4 / ADS `demit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.Pure

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc

open scoped Matrix Classical

variable [Zoom]

lemma zero_ray (a : KM) : ray 0 a = constant a := by simp [ray, constant]; exact ⟨rfl, rfl⟩

lemma ray_zero_amp (p : Tree.V KC) : ray p 0 = 0 := by simp [ray]; exact ⟨rfl, rfl⟩

section

variable {τ : Type} [Finite τ] (p : τ → Tree.V KC) (Y : Finset τ → KM)

/-- Squarefree plane jet. -/
def field : Series τ Jet :=
  ⟨fun d => ray (fun i => MI.weight (fun j => p j i) d) (Series.squarefree Y d)⟩

lemma field_mark (L) : field p Y (MI.mark L) = ray (Tree.mom p L) (Y L) := by
  simp [field, Tree.mom]
  apply congrArg (fun q => ray q _)
  funext
  rw [Finset.sum_apply]

lemma field_zero : field p Y 0 = constant (Y ∅) := by
  rw [← MI.mark_empty, field_mark, Tree.mom, Finset.sum_empty, zero_ray]

lemma met_field : met (field p Y) = Tree.series Y := rfl

lemma dinv_field : dinv (field p Y) = Tree.di Y := by rw [dinv, field_zero]; rfl

lemma sq_i : (Series.C KC.I : Series τ KC) ^ 2 = -1 := by
  rw [← map_pow, KC.I_sq, map_neg, map_one]

lemma der_field :
    der (field p Y) = (Series.C KC.I : Series τ KC) • (Tree.planeD p).dm (Tree.series Y) := by
  ext i a b d : 3
  rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Series.C_mul_apply]
  exact mul_assoc KC.I (MI.weight (fun j => p j i) d) (Series.squarefree Y d a b)

lemma sec_field :
    sec (field p Y) =
      (Series.C KC.I : Series τ KC) ^ 2 • (Tree.planeD p).ddm (Tree.series Y) := by
  rw [sq_i, neg_one_smul]
  ext i j a b d : 4
  let w := fun i => MI.weight (fun j => p j i) d
  let A := Series.squarefree Y d a b
  change -(w i * w j) * A = -(w i * (w j * A))
  rw [neg_mul, mul_assoc]

def treeDensity : M (Series τ KC) :=
  EE.density 0 (Tree.vol Y) (Tree.series Y) (Tree.inv Y)
    ((Tree.planeD p).dm (Tree.series Y)) ((Tree.planeD p).ddm (Tree.series Y))

lemma density_field : density 0 1 (field p Y) = Series.mat (-treeDensity p Y) := by
  rw [density_eq, der_field, sec_field, volume, upper, met_field, dinv_field,
    EE.map_half, map_one, map_zero]
  have h := density_dilate (Series.C KC.I) 0 (Tree.vol Y) (Tree.series Y) (Tree.inv Y)
    ((Tree.planeD p).dm (Tree.series Y)) ((Tree.planeD p).ddm (Tree.series Y))
  rw [mul_zero] at h
  rw [← Tree.vol, ← Tree.inv, h, sq_i, neg_one_smul, treeDensity]

lemma current_eq (L) : Tree.current p Y L = density 0 1 (field p Y) (MI.mark L) := by
  rw [density_field]
  rfl

end

/-! ## Singleton-only inputs and frame pull -/

section

variable {τ : Type} (g : KM) (a : τ → KM)

def bareField (L : Finset τ) : KM :=
  if L = ∅ then g
  else if h : L.card = 1 then a (Finset.card_eq_one.mp h).choose
  else 0

lemma bare_empty : bareField g a ∅ = g := by simp [bareField]

lemma bare_singleton (i : τ) : bareField g a {i} = a i := by simp [bareField]

lemma bare_other {L} (hL : L ≠ ∅) (h : L.card ≠ 1) : bareField g a L = 0 := by
  simp [bareField, hL, h]

lemma bare_pull (J : KM) (L) :
    bareField (Jᵀ * g * J) (fun i => Jᵀ * a i * J) L = Jᵀ * bareField g a L * J := by
  unfold bareField
  split_ifs <;> simp

lemma bare_ok {g : KM} {a : τ → KM} (hg : EE.IsMetric g) (ha : ∀ i, (a i).IsSymm) (L) :
    Tree.FieldOK (bareField g a) L where
  metric := bare_empty .. ▸ hg
  symm := by
    intro I _
    unfold bareField
    split_ifs
    · exact hg.isSymm
    · apply ha
    · rfl

end

section

variable {n : ℕ} (g : KM) (p : Fin n → Tree.V KC) (a : Fin n → KM)

lemma bare_spoked :
    field p (bareField g a) = spoked (constant g) (fun i => ray (p i) (a i)) := by
  ext d : 1
  by_cases hd : d = 0
  · rw [hd, field_zero, bare_empty, spoked_zero]
  by_cases h : ∃ i, d = MI.basis i
  · obtain ⟨i, rfl⟩ := h
    rw [spoked_basis, ← MI.mark_singleton, field_mark, bare_singleton, Tree.mom,
      Finset.sum_singleton]
  rw [spoked_other _ _ _ hd (not_exists.mp h)]
  by_cases e : ∃ L, MI.mark L = d
  · obtain ⟨L, rfl⟩ := e
    rw [field_mark, bare_other, ray_zero_amp]
    · rintro rfl
      exact hd MI.mark_empty
    · intro h'
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h'
      exact h ⟨_, MI.mark_singleton i⟩
  · simp [field, Series.squarefree, e, ray_zero_amp]

lemma flat_bare :
    flat g (fun i => ray (p i) (a i)) =
      (n.factorial : KC)⁻¹ • Tree.current p (bareField g a) Finset.univ := by
  have hm : MI.mark Finset.univ = fun _ : Fin n => 1 := by funext; simp [MI.mark]
  rw [flat, vertex_eq, current_eq, bare_spoked, hm]

end

section

variable [Tree.Theory]

/-- Linear frame change and momentum dilation. -/
theorem pull {g J : KM} (hg : EE.IsMetric g) (hJ : J.det ≠ 0) {c : KC} (hc : c ≠ 0)
    {n : ℕ} (p : Fin n → Tree.V KC) {a : Fin n → KM} (ha : ∀ i, (a i).IsSymm) :
    J * flat (Jᵀ * g * J)
        (fun i => ray (c • (Jᵀ *ᵥ p i)) (Jᵀ * a i * J)) * Jᵀ =
      (c ^ 2) • flat g (fun i => ray (p i) (a i)) := by
  let Y := bareField g a
  let Y' := bareField (Jᵀ * g * J) (fun i => Jᵀ * a i * J)
  let p' := fun i => c • (Jᵀ *ᵥ p i)
  have hf : Tree.Frame 1 c J Finset.univ (Y ∅) (Y' ∅) p p' := by
    unfold Y Y'
    rw [bare_empty, bare_empty]
    exact ⟨one_ne_zero, hc, hJ, hg, (one_smul ..).symm, fun _ _ => rfl⟩
  have h := (hf.pullFacts (bare_ok hg ha _) (fun I _ => by
    rw [one_smul]; exact bare_pull g a J I)).current
  rw [one_pow, div_one] at h
  rw [flat_bare _ p' (fun i => Jᵀ * a i * J), flat_bare, mul_smul_comm, smul_mul_assoc, h,
    smul_comm]

theorem first_flat {g : KM} (hg : EE.IsMetric g) (p : Tree.V KC) {a : KM} (ha : a.IsSymm) :
    flat g (fun _ : Fin 1 => ray p a) = EE.symbol g g⁻¹ p a := by
  have hy := bare_ok (a := fun _ : Fin 1 => a) hg (fun _ => ha) {0}
  rw [flat_bare g (fun _ => p) (fun _ => a), show Finset.univ = {(0 : Fin 1)} by decide,
    (hy.fieldFacts _).singleton rfl, bare_empty, bare_singleton]
  simp

end

/-! ## Expanding the current

The current expands in flat vertices (`expand`) and in fact the strictly nonlinear
part uses only proper-subset inputs. When applying this formula in a larger series
with extra labels, we can embed the splittings by zero extension (`put`).
This proves `expand_embed`. Conversely we can use the same theorem to compute
a two-leg current directly by its arity-two vertex even in a larger series
(`current_bare_two`, on singleton-only inputs).
-/

section

omit [Zoom]

variable {τ σ : Type} (e : τ ↪ σ)

def put : MI τ →+ MI σ where
  toFun d i := if h : ∃ j, e j = i then d h.choose else 0
  map_zero' := by funext; split <;> rfl
  map_add' x y := by funext; rw [Pi.add_apply]; split <;> rfl

lemma put_at (d) (j) : put e d (e j) = d j := by simp [put]

lemma put_inj : Function.Injective (put e) := fun _ _ h => by
  funext j
  simpa only [put_at] using congrFun h (e j)

lemma put_mark (L) : put e (MI.mark L) = MI.mark (L.map e) := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    simp only [put_at, MI.mark_apply, Finset.mem_map']
  · have hi : i ∉ L.map e := by
      intro h'
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h'
      exact h ⟨_, rfl⟩
    rw [MI.mark_apply, ite_eq_right hi]
    simp [put, h]

lemma exists_put {L : Finset τ} {d} (hd : d ≤ MI.mark (L.map e)) : ∃ d', put e d' = d := by
  obtain ⟨I, hI, rfl⟩ := MI.exists_mark hd
  obtain ⟨I', _, rfl⟩ := Finset.subset_map_iff.mp hI
  exact ⟨_, put_mark e I'⟩

variable [Finite τ] [Finite σ] {n : ℕ}

lemma in_put_splits (L : Finset τ) (u : Fin n → MI τ) :
    (fun i => put e (u i)) ∈ splits (MI.mark (L.map e)) n ↔ u ∈ splits (MI.mark L) n := by
  have hz : ∀ d, put e d = 0 ↔ d = 0 :=
    fun d => (map_zero (put e)).symm ▸ (put_inj e).eq_iff
  simp only [mem_splits, ← put_mark, ← map_sum, ne_eq, hz, (put_inj e).eq_iff]

lemma split_lt {d} {u : Fin n → MI τ} (hu : u ∈ splits d n) (hn : 2 ≤ n) (i) : u i < d := by
  obtain ⟨rfl, hu'⟩ := mem_splits.mp hu
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j)
    (bot_lt_iff_ne_bot.mpr (hu' j)) (fun _ _ _ => bot_le)

lemma forge_put {E T : Type} [AddCommMonoid T] (hn : 2 ≤ n) (v : (Fin n → E) → T)
    {L : Finset τ} {f : MI τ → E} {f' : MI σ → E}
    (h : ∀ I, I ⊂ L → I.Nonempty → f (MI.mark I) = f' (MI.mark (I.map e))) :
    forge v (fun _ => f) (MI.mark L) = forge v (fun _ => f') (MI.mark (L.map e)) := by
  refine Finset.sum_bij (fun u _ i => put e (u i)) (fun u => (in_put_splits e _ u).mpr) ?_ ?_ ?_
  · exact fun _ _ _ _ he => funext fun i => put_inj e (congrFun he i)
  · intro u' hu'
    choose u hu using fun i => exists_put e (split_lt hu' hn i).le
    refine ⟨u, (in_put_splits e _ u).mp ?_, funext hu⟩
    rw [funext hu]
    exact hu'
  · intro u hu
    refine congrArg v (funext fun i => ?_)
    have hl := split_lt hu hn i
    obtain ⟨I, hi, he⟩ := MI.exists_mark hl.le
    change f (u i) = f' (put e (u i))
    rw [← he, put_mark]
    apply h
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hi, by rintro rfl; exact hl.ne he.symm⟩
    · rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact (mem_splits.mp hu).2 i (he.symm.trans MI.mark_empty)

end

section

variable [Tree.Theory] [Bare.Theory] {τ σ : Type} [Finite τ] [Finite σ]

lemma lin_flat {g : KM} (hg : EE.IsMetric g) (p : Tree.V KC) {a : KM} (ha : a.IsSymm) :
    linear 0 1 (constant g) (ray p a) = EE.symbol g g⁻¹ p a := by
  rw [← first_flat hg p ha, flat, vertex_one _ _ (show EE.IsMetric (constant g).1 from hg)]

theorem expand {L : Finset τ} (hL : L.Nonempty) (p : τ → Tree.V KC)
    {Y} (hY : Tree.FieldOK Y L) :
    Tree.current p Y L =
      EE.symbol (Y ∅) (Y ∅)⁻¹ (Tree.mom p L) (Y L) +
        ∑ n ∈ Finset.Icc 2 L.card,
          forge (flat (Y ∅)) (fun _ : Fin n => field p Y) (MI.mark L) := by
  have hg : EE.IsMetric (field p Y 0).1 := by rw [field_zero]; exact hY.metric
  have hd : MI.mark L ≠ 0 := by rw [← MI.mark_empty]; exact fun e => hL.ne_empty (MI.mark_inj.mp e)
  have h := expansion 0 1 hg hd
  rw [nonlin, ← current_eq, field_zero, field_mark, lin_flat hY.metric _ (hY.symm L le_rfl),
    MI.size_mark] at h
  exact sub_eq_iff_eq_add'.mp h

theorem expand_embed (e : τ ↪ σ) {L : Finset τ} (hL : L.Nonempty)
    (p : τ → Tree.V KC) {Y} (hY : Tree.FieldOK Y L) {x : MI σ → Jet}
    (hx : ∀ I, I ⊂ L → I.Nonempty → x (MI.mark (I.map e)) = ray (Tree.mom p I) (Y I)) :
    Tree.current p Y L =
      EE.symbol (Y ∅) (Y ∅)⁻¹ (Tree.mom p L) (Y L) +
        ∑ n ∈ Finset.Icc 2 L.card,
          forge (flat (Y ∅)) (fun _ : Fin n => x) (MI.mark (L.map e)) := by
  rw [expand hL p hY]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun n hn => ?_)
  apply forge_put e (Finset.mem_Icc.mp hn).1
  intro I hi hi'
  rw [field_mark, hx I hi hi']

omit [Tree.Theory] [Bare.Theory] [Finite τ] [Finite σ] in
lemma bare_map (e : τ ↪ σ) (g : KM) (a : σ → KM) (I : Finset τ) :
    bareField g a (I.map e) = bareField g (a ∘ e) I := by
  by_cases h : I = ∅
  · rw [h, Finset.map_empty, bare_empty, bare_empty]
  by_cases h' : I.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h'
    rw [Finset.map_singleton, bare_singleton, bare_singleton]
    rfl
  rw [bare_other _ _ h h', bare_other]
  · simpa using h
  · simpa using h'

lemma current_bare_map (e : τ ↪ σ) {L : Finset τ} (hL : L.Nonempty)
    {g : KM} (hg : EE.IsMetric g) (p : σ → Tree.V KC) {a : σ → KM} (ha : ∀ i, (a i).IsSymm) :
    Tree.current p (bareField g a) (L.map e) =
      Tree.current (p ∘ e) (bareField g (a ∘ e)) L := by
  have hm (I : Finset τ) : Tree.mom p (I.map e) = Tree.mom (p ∘ e) I := Finset.sum_map ..
  have hY := bare_ok (a := a ∘ e) hg (fun i => ha (e i)) L
  rw [expand hL.map p (bare_ok hg ha _),
    expand_embed e hL (p ∘ e) hY (x := field p (bareField g a)),
    bare_map, hm, bare_empty, bare_empty, Finset.card_map]
  intro I _ _
  rw [field_mark, bare_map, hm]

lemma current_bare_two (e : Fin 2 ↪ σ)
    {g : KM} (hg : EE.IsMetric g) (p : σ → Tree.V KC) {a : σ → KM} (ha : ∀ i, (a i).IsSymm) :
    Tree.current p (bareField g a) (Finset.univ.map e) =
      (2 : KC) • flat g ![ray (p (e 0)) (a (e 0)), ray (p (e 1)) (a (e 1))] := by
  have he : ![ray (p (e 0)) (a (e 0)), ray (p (e 1)) (a (e 1))] =
      fun i => ray ((p ∘ e) i) ((a ∘ e) i) := by funext i; fin_cases i <;> rfl
  rw [current_bare_map e Finset.univ_nonempty hg p ha, he, flat_bare, smul_smul]
  norm_num

end

/-! ## Stress

For `opposite` apply the two-leg tree stress formula. Then `soft`
is a consequence of `opposite` and Ward. Take the three legs
$(-p,a)$, $(p,b)$ and $(0,s)$. These satisfy the singleton equations,
even though $s$ need only be symmetric (its leg being soft, of
zero momentum). Omitting the first or the third leg computes the
same action (`action_three`): the former gives the vertex involving the soft
input; the latter gives the soft leg paired into the opposite stress.
-/

open EE (symbol pair)

lemma pair_outer (a : KM) (p q : Tree.V KC) :
    pair a (Matrix.vecMulVec p q) = p ⬝ᵥ (a *ᵥ q) := by
  simp [EE.pair, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, Matrix.vecMulVec]

lemma polar_minus {g : KM} {p : Tree.V KC} {a : KM} (ha : Tree.Polar g p a) :
    Tree.Polar g (-p) a :=
  { ha with
    null := by simpa [Tree.sq, Tree.dot, Matrix.mulVec_neg] using ha.null
    transverse := by rw [Matrix.mulVec_neg, Matrix.mulVec_neg, ha.transverse, neg_zero] }

lemma sym_zero (p : Tree.V KC) : EE.sym p 0 = 0 := (SW.lin_sym p).map_zero

lemma symbol_polar {g : KM} {p : Tree.V KC} {a : KM} (ha : Tree.Polar g p a) :
    symbol g g⁻¹ p a = 0 := by
  have hn : p ⬝ᵥ (g⁻¹ *ᵥ p) = 0 := ha.null
  simp [EE.symbol, EE.ricciSymbol, EE.gaugeSymbol, ha.transverse, ha.trace, hn,
    sym_zero, EE.rev_zero, EE.raise_zero]

lemma symbol_rest (g s : KM) : symbol g g⁻¹ 0 s = 0 := by
  simp [EE.symbol, EE.ricciSymbol, EE.gaugeSymbol, sym_zero, EE.rev_zero, EE.raise_zero]

section
variable [Tree.Theory] [Bare.Theory]

theorem opposite {g : KM} (hg : EE.IsMetric g)
    {p : Tree.V KC} {a b : KM} (ha : Tree.Polar g p a) (hb : Tree.Polar g p b) :
    (2 : KC) • flat g ![ray p a, ray (-p) b] =
      (-energy g a b) • Matrix.vecMulVec (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ p) := by
  let e := Function.Embedding.refl (Fin 2)
  let P := ![p, -p]
  let A := ![a, b]
  have hs (i) : (A i).IsSymm := by
    fin_cases i
    · exact ha.symm
    · exact hb.symm
  change (2 : KC) • flat g
    ![ray (P (e 0)) (A (e 0)), ray (P (e 1)) (A (e 1))] = _
  rw [← current_bare_two e hg P hs,
    ((bare_ok hg hs _).fieldFacts P).opposite (i := 0) (j := 1)]
  · rw [bare_empty, bare_singleton, bare_singleton]; rfl
  · decide
  · decide +revert
  · rfl
  · rw [bare_empty, bare_singleton]; exact ha
  · rw [bare_empty, bare_singleton]; exact polar_minus hb

lemma action_three {g : KM} (hg : EE.IsMetric g) {p : Fin 3 → Tree.V KC}
    (hm : Tree.mom p Finset.univ = 0) {a : Fin 3 → KM} (ha : ∀ i, (a i).IsSymm)
    (hs : ∀ i, symbol g g⁻¹ (p i) (a i) = 0)
    (i : Fin 3) (e : Fin 2 ↪ Fin 3) (he : Finset.univ.erase i = Finset.univ.map e) :
    Tree.action p (bareField g a) Finset.univ =
      pair (a i) ((2 : KC) • flat g
        ![ray (p (e 0)) (a (e 0)), ray (p (e 1)) (a (e 1))]) := by
  have h (L) := (bare_ok hg ha L).fieldFacts p
  rw [(h _).missing (Finset.mem_univ i), hm, zero_dotProduct, add_zero, bare_singleton,
    he, current_bare_two _ hg p ha]
  intro I hI
  have hl := Finset.card_lt_card hI
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hl
  by_cases hz : I.card = 0
  · exact (h I).current_empty (Finset.card_eq_zero.mp hz)
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
    rw [(h _).singleton rfl, bare_empty, bare_singleton, hs]

theorem soft {g : KM} (hg : EE.IsMetric g)
    {p : Tree.V KC} {a b s : KM}
    (ha : Tree.Polar g p a) (hb : Tree.Polar g p b) (hs : s.IsSymm) :
    pair a ((2 : KC) • flat g ![ray p b, constant s]) =
      -energy g a b * ((g⁻¹ *ᵥ p) ⬝ᵥ (s *ᵥ (g⁻¹ *ᵥ p))) := by
  let P := ![-p, p, 0]
  let A := ![a, b, s]
  have hm : Tree.mom P Finset.univ = 0 := by simp [Tree.mom, P, Fin.sum_univ_three]
  have hA (i) : (A i).IsSymm := by
    fin_cases i
    · exact ha.symm
    · exact hb.symm
    · exact hs
  have hS (i) : symbol g g⁻¹ (P i) (A i) = 0 := by
    fin_cases i
    · exact symbol_polar (polar_minus ha)
    · exact symbol_polar hb
    · exact symbol_rest g s
  have h := action_three hg hm hA hS
  have he : pair a ((2 : KC) • flat g ![ray p b, ray 0 s]) =
      pair s ((2 : KC) • flat g ![ray (-p) a, ray p b]) :=
    (h 0 (Fin.succAboveEmb 0) (by decide)).symm.trans (h 2 (Fin.succAboveEmb 2) (by decide))
  have ho := opposite hg (polar_minus ha) (polar_minus hb)
  rw [neg_neg] at ho
  rw [← zero_ray, he, ho, EE.pair_smul, pair_outer,
    Matrix.mulVec_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

end

/-! ## Transverse formulas

Polarizing the symbol in momentum selects the energy pairing on the TT subspace.
Then to prove the flux identity, apply the subprincipal transport formula
and use metric compatibility to get a Leibniz rule for the energy pairing.
-/

section

lemma dot_flip {a : KM} (ha : a.IsSymm) (p q : Tree.V KC) :
    p ⬝ᵥ (a *ᵥ q) = q ⬝ᵥ (a *ᵥ p) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ha.eq, dotProduct_comm]

lemma pair_sym {a : KM} (ha : a.IsSymm) (p q : Tree.V KC) :
    pair a (EE.sym p q) = 2 * (q ⬝ᵥ (a *ᵥ p)) := by
  change pair a (Matrix.vecMulVec p q + Matrix.vecMulVec q p) = _
  rw [EE.pair_add, pair_outer, pair_outer, dot_flip ha, two_mul]

lemma symbol_energy {g : KM} (hg : EE.IsMetric g) {p : Tree.V KC} {a b : KM}
    (ha : Tree.Polar g p a) (hb : Tree.Polar g p b) (k : Tree.V KC) :
    pair a (symbol g g⁻¹ k b) = (k ⬝ᵥ (g⁻¹ *ᵥ k)) * energy g a b -
      2 * ((b *ᵥ (g⁻¹ *ᵥ k)) ⬝ᵥ (g⁻¹ *ᵥ (a *ᵥ (g⁻¹ *ᵥ k)))) := by
  have hs : (EE.raise g⁻¹ a).IsSymm := by
    simp [EE.raise, Matrix.IsSymm, hg.inv_isSymm.eq, ha.symm.eq, mul_assoc]
  rw [EE.symbol, EE.pair_raise hg.inv_isSymm, EE.rev, EE.pair_sub, EE.pair_smul,
    EE.pair_comm _ g, hg.pair_raise_self, ha.trace, mul_zero, sub_zero,
    EE.ricciSymbol, EE.pair_sub, EE.pair_smul, energy, EE.gaugeSymbol,
    hb.trace, mul_zero, zero_smul, sub_zero, pair_sym hs, EE.raise,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

def plane (k : Tree.V KC) (a : KM) : Jet := (0, 0, EE.plane k a)

lemma fringe_plane (p q : Tree.V KC) (b : KM) :
    fringe p q b = plane (p + q) b - plane p b - plane q b := by
  simp [fringe, plane]
  funext i j
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, EE.plane, EE.plane, EE.plane,
    ← sub_smul, ← sub_smul, Pi.add_apply, Pi.add_apply]
  congr 1
  ring

lemma linear_sub (Λ v : KC) (g x y : Jet) :
    linear Λ v g (x - y) = linear Λ v g x - linear Λ v g y :=
  (EE.linDensity_linear Λ v g.1 g.1⁻¹ g.2.1 g.2.2).sub x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2

lemma linear_plane (Λ v : KC) {g : Jet} (hg : EE.IsMetric g.1) {b : KM} (hb : b.IsSymm)
    (k : Tree.V KC) :
    linear Λ v g (plane k b) = v • symbol g.1 g.1⁻¹ k b :=
  EE.linDensity_plane Λ v _ hg.inv_isSymm _ _ k hb

theorem pair_fringe (Λ v : KC) {g : Jet} (hg : EE.IsMetric g.1)
    {p : Tree.V KC} {a b : KM}
    (ha : Tree.Polar g.1 p a) (hb : Tree.Polar g.1 p b) (q : Tree.V KC) :
    pair a (linear Λ v g (fringe p q b)) = 2 * v * Tree.dot g.1 p q * energy g.1 a b := by
  simp only [fringe_plane, linear_sub, linear_plane _ _ hg hb.symm, EE.pair_sub, EE.pair_smul,
    symbol_energy hg ha hb, Matrix.mulVec_add, ha.transverse, hb.transverse,
    zero_add, zero_dotProduct, add_dotProduct, dotProduct_add, Tree.dot]
  rw [dot_flip hg.inv_isSymm q p]
  ring

end

section

def conn (g : KM) (dg : Fin 4 → KM) (i : Fin 4) : KM :=
  Matrix.of fun j k => EE.christ g⁻¹ dg j i k

lemma nabla (g : KM) (dg : Fin 4 → KM) (a : KM) (da : Fin 4 → KM) (i : Fin 4) :
    EE.nabla (EE.christ g⁻¹ dg) a da i =
      da i - ((conn g dg i)ᵀ * a + a * conn g dg i) := by
  ext j k : 1
  simp [EE.nabla, conn, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm]

lemma metric_inv {g : KM} (hg : EE.IsMetric g) {dg : Fin 4 → KM}
    (hdg : ∀ i, (dg i).IsSymm) (i : Fin 4) :
    EE.linInv g⁻¹ (dg i) = -(g⁻¹ * (conn g dg i)ᵀ + conn g dg i * g⁻¹) := by
  have h := congrFun (hg.nabla_self hdg) i
  rw [nabla, Pi.zero_apply, sub_eq_zero] at h
  rw [EE.linInv, EE.raise, h, mul_add, add_mul, ← mul_assoc _ g _, hg.inv_mul,
    one_mul, mul_assoc, mul_assoc, hg.mul_inv, mul_one]

lemma raise_nabla {g : KM} (hg : EE.IsMetric g) {dg : Fin 4 → KM}
    (hdg : ∀ i, (dg i).IsSymm) (a : KM) (da : Fin 4 → KM) (i : Fin 4) :
    EE.linRaise g⁻¹ (dg i) a (da i) =
      EE.raise g⁻¹ (EE.nabla (EE.christ g⁻¹ dg) a da i) -
        (conn g dg i * EE.raise g⁻¹ a + EE.raise g⁻¹ a * (conn g dg i)ᵀ) := by
  simp only [EE.linRaise, nabla, metric_inv hg hdg, EE.raise, mul_sub, sub_mul, neg_mul, mul_neg,
    add_mul, mul_add, mul_assoc]
  abel

lemma transfer (Γ a b : KM) :
    pair (Γ * a + a * Γᵀ) b = pair a (Γᵀ * b + b * Γ) := by
  rw [EE.add_pair, EE.pair_add]
  simp only [EE.pair_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
  rw [Matrix.trace_mul_comm Γ, mul_assoc]

lemma energy_comm {g : KM} (hg : EE.IsMetric g) (a b : KM) :
    energy g a b = energy g b a := by
  rw [energy, energy, EE.pair_comm, EE.pair_raise hg.inv_isSymm]

lemma dleib {g : KM} (hg : EE.IsMetric g) {dg : Fin 4 → KM}
    (hdg : ∀ i, (dg i).IsSymm) (a b : KM) (da db : Fin 4 → KM) (i : Fin 4) :
    dEnergy g (dg i) a (da i) b (db i) =
      energy g a (EE.nabla (EE.christ g⁻¹ dg) b db i) +
      energy g b (EE.nabla (EE.christ g⁻¹ dg) a da i) := by
  rw [dEnergy, raise_nabla hg hdg, EE.sub_pair, transfer, energy_comm hg b,
    nabla g dg b, energy, energy, EE.pair_sub]
  abel

lemma transport (g : KM) (dg : Fin 4 → KM) (p : Tree.V KC) (dp : Fin 4 → Tree.V KC)
    (a b : KM) (db : Fin 4 → KM) :
    pair (EE.raise g⁻¹ a) (SW.transport g⁻¹ dg p dp b db) =
      (2 * ∑ i, (g⁻¹ *ᵥ p) i * energy g a (EE.nabla (EE.christ g⁻¹ dg) b db i)) +
      spill g dg p dp * energy g a b := by
  simp only [SW.transport, EE.pair_add, EE.pair_sum, EE.pair_smul, mul_assoc,
    ← Finset.mul_sum, energy, spill]

theorem flux [SW.Theory]
    {g : KM} {p v : Tree.V KC} (h : SW.Setup g g⁻¹ p v) (hn : SW.sq g⁻¹ p = 0)
    {a b : KM} {dg da db : Fin 4 → KM} {dp : Fin 4 → Tree.V KC}
    (hdg : ∀ i, (dg i).IsSymm)
    (ha : SW.TT g⁻¹ p v a) (hb : SW.TT g⁻¹ p v b)
    (hda : ∀ i, (da i).IsSymm) (hdb : ∀ i, (db i).IsSymm)
    (hsa : SW.stays g⁻¹ dg p dp a da)
    (hsb : SW.stays g⁻¹ dg p dp b db) :
    EE.pair a (SW.mid g g⁻¹ dg p dp b db) + EE.pair b (SW.mid g g⁻¹ dg p dp a da) =
      -2 * (spill g dg p dp * energy g a b +
        ∑ i, (g⁻¹ *ᵥ p) i * dEnergy g (dg i) a (da i) b (db i)) := by
  have hg : EE.IsMetric g := ⟨h.g_symm, IsUnit.of_mul_eq_one g⁻¹.det
    (by rw [← Matrix.det_mul, h.inv, Matrix.det_one])⟩
  rw [SW.Theory.mid_transport h hn hdg ha hb hdb hsb,
    SW.Theory.mid_transport h hn hdg hb ha hda hsa, transport, transport, energy_comm hg b a]
  simp only [dleib hg hdg, mul_add, Finset.sum_add_distrib]
  ring

end

/-! ## The principal estimate

Compare actual versus flat using the paired, zero-fee version of the bookkeeping in
`Expansion`. The volume scale factors out exactly.
-/

namespace Books

lemma density_vol {σ : Type} [Finite σ] (Λ v : KC) (g : Series σ Jet) :
    density Λ v g = v • density Λ 1 g := by
  have hm (A : M (Series σ KC)) :
      Series.mat ((Series.C v : Series σ KC) • A) = v • Series.mat A := by
    ext d i j : 2
    rw [Series.mat_apply, Matrix.smul_apply, smul_eq_mul, Series.C_mul_apply,
      Series.smul_apply, Matrix.smul_apply, Series.mat_apply, smul_eq_mul]
  rw [density_eq, density_eq, ← hm, EE.density, EE.density, smul_smul,
    volume, volume, Series.volM, Series.volM, map_one, one_mul, mul_left_comm]

lemma vertex_vol (Λ v : KC) (g : Jet) {n : ℕ} (h : Fin n → Jet) :
    vertex Λ v g h = v • vertex Λ 1 g h := by
  rw [vertex_eq, vertex_eq, density_vol, Series.smul_apply, smul_comm]

theorem principal
    {Λ vol0 : KC} {g : Jet} {p q : ℝ} (hg : Ground 0 p Λ vol0 g)
    (hΛ : Price (q - 2 * p) Λ) (hd : Count p q (g - constant g.1))
    {n : ℕ} {a b : Fin n → Jet} {r : Fin n → ℝ}
    (ha : ∀ i, Count p (r i) (a i)) (hb : ∀ i, Count p (r i) (b i))
    (he : ∀ i, Count p (r i + q) (a i - b i)) :
    Price ((∑ i, r i) + q - 2 * p) (vertex Λ vol0 g a - vol0 • flat g.1 b) := by
  let t : Book (Fin n) := ⟨r, q, 0, le_rfl⟩
  have hc : Pair q (-0-2*p) Λ 0 := by
    refine ⟨hg.cosmo, Price.zero, ?_⟩
    rwa [sub_zero, neg_zero, sub_add_eq_add_sub, zero_add]
  have hp : Book.PairJet q p (-0) g (constant g.1) :=
    ⟨hg.jet, ⟨hg.jet.zero, Price.zero, Price.zero⟩, by rwa [neg_zero, zero_add]⟩
  have hab (i) : Book.PairJet q p (r i) (a i) (b i) := ⟨ha i, hb i, he i⟩
  rw [flat, ← vertex_vol, price_matrix_iff]
  intro i j
  rw [Matrix.sub_apply]
  have H := (t.paid_vertex (g' := constant g.1) hc hg.vol hg.metric rfl hg.inv hp hab i j).gap
  simpa only [t, mul_zero, sub_zero, sub_add_eq_add_sub] using H

end Books

/-! ## Phase shifts

`convolution` is forge allowing zero multiindices. Since inputs (also after shifts)
have no constant term, this change is harmless. We pull the shift through
`convolution` in one slot at a time by reindexing into that slot, and use the
binomial identity for composition.
-/

namespace Shift

lemma divided_add (n : ℕ) (x y : KC) :
    divided n (x + y) = ∑ i ∈ Finset.range (n + 1), divided i x * divided (n - i) y := by
  rw [divided, add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h (k : ℕ) : (k.factorial : KC) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← div_eq_mul_inv, divided, divided, div_mul_div_comm,
    div_eq_div_iff (h n) (mul_ne_zero (h i) (h (n - i)))]
  rw [← Nat.choose_mul_factorial_mul_factorial hle, Nat.cast_mul, Nat.cast_mul]
  simp only [mul_assoc]

variable {σ E : Type} [AddCommGroup E] [Module KC E] (p : σ)

theorem add (x y : KC) (f : MI σ → E) (d) :
    shift p (x + y) f d = shift p x (shift p y f) d := by
  simp only [shift, divided_add, Finset.sum_smul, Finset.smul_sum, smul_smul]
  let F (i j : ℕ) := (divided i x * divided j y) • f (d - (i + j) • MI.basis p)
  refine Eq.trans ?_ ((Finset.sum_range_diag_flip (d p + 1) F).trans ?_)
  · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i hi => ?_
    dsimp [F]
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Pi.sub_apply, Pi.smul_apply, MI.basis_self, smul_eq_mul, mul_one,
      show d p + 1 - i = d p - i + 1 by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsub_tsub, ← add_smul]

lemma head (x : KC) (f : MI σ → E) : shift p x f 0 = f 0 := by simp [shift, divided]

lemma zero (f : MI σ → E) : shift p 0 f = f := by
  funext d
  rw [shift, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [divided]
  · intro j _ hj
    simp [divided, zero_pow hj]

variable [Finite σ] {n : ℕ}

section

omit [Zoom]

def cells (d : MI σ) (n : ℕ) : Finset (Fin n → MI σ) :=
  (Fintype.piFinset fun _ => d.box).filter fun u => ∑ i, u i = d

omit [Finite σ] in
lemma part_le {d : MI σ} {u : Fin n → MI σ} (hu : ∑ i, u i = d) (i) : u i ≤ d :=
  hu ▸ Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)

lemma mem_cells {d : MI σ} {u : Fin n → MI σ} : u ∈ cells d n ↔ ∑ i, u i = d := by
  rw [cells, Finset.mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  exact fun h i => MI.mem_box.mpr (part_le h i)

variable (k : Fin n)

omit [Finite σ] in
lemma axis_range (j : ℕ) (d : MI σ) :
    j ∈ Finset.range (d p + 1) ↔ j • MI.basis p ≤ d := by
  simp [Pi.le_def, MI.basis_apply]
  constructor
  · intro h i
    split
    · subst i; exact h
    · exact Nat.zero_le _
  · intro h; simpa using h p

def bump (j : ℕ) : Fin n → MI σ := Pi.single k (j • MI.basis p)

omit [Finite σ] in
lemma bump_le (j : ℕ) (u) : bump p k j ≤ u ↔ j • MI.basis p ≤ u k := by
  constructor
  · intro h
    simpa [bump] using h k
  · intro h i
    rw [bump, Pi.single_apply]
    split
    · subst i; exact h
    · exact bot_le

omit [Finite σ] in
lemma bump_sum (j : ℕ) (u : Fin n → MI σ) :
    ∑ i, (u + bump p k j) i = (∑ i, u i) + (j • MI.basis p) := by
  simp [bump, Pi.single_apply, Finset.sum_add_distrib]

lemma reindex {A : Type} [AddCommMonoid A] (F : ℕ → (Fin n → MI σ) → A) (d : MI σ) :
    ∑ u ∈ cells d n, ∑ j ∈ Finset.range (u k p + 1), F j (u - bump p k j) =
      ∑ j ∈ Finset.range (d p + 1), ∑ u ∈ cells (d - j • MI.basis p) n, F j u := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun z _ => ⟨z.2, z.1 - bump p k z.2⟩)
    (fun z _ => ⟨z.2 + bump p k z.1, z.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u, j⟩
    simp only [Finset.mem_sigma, axis_range, mem_cells]
    rintro ⟨hu, hj⟩
    have hle := hj.trans (part_le hu k)
    refine ⟨hle, add_right_cancel (b := j • MI.basis p) ?_⟩
    rw [tsub_add_cancel_of_le hle, ← bump_sum, tsub_add_cancel_of_le ((bump_le ..).mpr hj), hu]
  · rintro ⟨j, u⟩
    simp only [Finset.mem_sigma, axis_range, mem_cells]
    rintro ⟨hj, hu⟩
    rw [bump_sum, hu, tsub_add_cancel_of_le hj, ← bump_le]
    exact ⟨rfl, le_add_self⟩
  · rintro ⟨u, j⟩
    simp only [Finset.mem_sigma, axis_range]
    intro h
    rw [tsub_add_cancel_of_le ((bump_le ..).mpr h.2)]
  · rintro ⟨j, u⟩ _
    simp

end

variable {T : Type} [AddCommGroup T] [Module KC T]
variable (v : MultilinearMap KC (fun _ : Fin n => E) T)

def convolution (f : Fin n → MI σ → E) (d : MI σ) : T :=
  ∑ u ∈ cells d n, v (fun i => f i (u i))

lemma forge_eq {f : Fin n → MI σ → E} (hf : ∀ i, f i 0 = 0) :
    forge v f = convolution v f := by
  funext d
  apply Finset.sum_subset (fun u hu => mem_cells.mpr (mem_splits.mp hu).1)
  intro u hu hn
  rw [mem_splits, and_iff_right (mem_cells.mp hu)] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact v.map_coord_zero i (by rw [hi, hf])

lemma move (k : Fin n) (x : KC) (f : Fin n → MI σ → E) :
    convolution v (Function.update f k (shift p x (f k))) =
      shift p x (convolution v f) := by
  funext d
  let F := fun j (u : Fin n → MI σ) => divided j x • v (fun i => f i (u i))
  refine Eq.trans ?_ ((reindex p k F d).trans ?_)
  · refine Finset.sum_congr rfl fun u _ => ?_
    let w := fun i => f i (u i)
    have he : (fun i => Function.update f k (shift p x (f k)) i (u i)) =
        Function.update w k (shift p x (f k) (u k)) := by
      funext i
      by_cases h : i = k <;> simp [w, h]
    rw [he, shift, v.map_update_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [v.map_update_smul]
    refine congrArg (fun a => divided j x • v a) ?_
    funext i
    by_cases h : i = k <;> simp [bump, h, w]
  · simp only [shift, convolution, F, Finset.smul_sum]

lemma all_slots (x : Fin n → KC) (f : Fin n → MI σ → E) (s : Finset (Fin n)) :
    convolution v (fun i => if i ∈ s then shift p (x i) (f i) else f i) =
      shift p (∑ i ∈ s, x i) (convolution v f) := by
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert k s hk ih =>
    let g := fun i => if i ∈ s then shift p (x i) (f i) else f i
    have he : (fun i => if i ∈ insert k s then shift p (x i) (f i) else f i) =
        Function.update g k (shift p (x k) (g k)) := by
      funext i
      by_cases h : i = k <;> simp [g, hk, h]
    rw [he, move]
    unfold g
    rw [ih, Finset.sum_insert hk]
    exact (funext (add p _ _ _)).symm

end Shift

theorem shift_forge {σ E T : Type} [Finite σ]
    [AddCommGroup E] [Module KC E] [AddCommGroup T] [Module KC T]
    (p : σ) {n : ℕ} (v : MultilinearMap KC (fun _ : Fin n => E) T)
    {f : Fin n → MI σ → E} (hf : ∀ i, f i 0 = 0)
    (x : Fin n → KC) (d) :
    forge v (fun i => shift p (x i) (f i)) d = shift p (∑ i, x i) (forge v f) d := by
  rw [Shift.forge_eq _ hf, Shift.forge_eq _ (fun i => (Shift.head ..).trans (hf i))]
  simpa only [Finset.mem_univ, ↓reduceIte] using congrFun (Shift.all_slots p v x f Finset.univ) d

omit [Zoom] in
/-- Bare vertices on plane and shifted inputs. -/
theorem makeMotionTheory [Bare.Theory] [Tree.Theory] [SW.Theory] : Bare.MotionTheory where
  principal := @Books.principal
  pull_flat := by intro z; exact @pull z _
  flat_one := by intro z; exact @first_flat z _
  flat_tree := by intro z σ τ i j; exact @expand_embed z _ _ τ σ j i
  flat_opposite := by intro z; exact @opposite z _ _
  flat_soft := by intro z; exact @soft z _ _
  tt_fringe := @pair_fringe
  tt_flux := by intro z; exact @flux z _
  shift_add := fun p x y f d => Shift.add p x y f d
  forge_shift := @shift_forge

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Bare.Pure.makeMotionTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.Pure
