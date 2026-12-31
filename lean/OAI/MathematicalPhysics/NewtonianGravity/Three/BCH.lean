module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.FlowSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import Mathlib.Analysis.Analytic.Order
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Cover

/-!
## Analytic BCH for a fixed list

Work directly modulo errors of order `ε^(k+1)`, via a quotient `Q` of the space of
bounded observable germs. A small vector field induces a derivation-like operator there.
`Q` is used only as a vector space, on which such operators (or nonempty words of them) are
nilpotent. Hence we can apply the associative algebra BCH formula in `(End ℝ Q)ᵐᵒᵖ`.
Taylor's formula interprets operator exponentials as flow pullbacks.

No positivity of `ε` is required; for example it can be a parameter `t → 0`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Fixed

open Filter Topology Asymptotics AGerm MulOpposite
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ### Quotient setup -/

-- A routine subquotient construction; we want abstract Q for convenience.
structure Slice {V : Type} [AddCommGroup V] [Module ℝ V] (B K : Submodule ℝ V)
    (Q : Type) [AddCommGroup Q] [Module ℝ Q] where
  π : V →ₗ[ℝ] Q
  ker {x} (hx : x ∈ B) : π x = 0 ↔ x ∈ K
  s : Q →ₗ[ℝ] V
  bounded (q) : s q ∈ B
  exact (q) : π (s q) = q

lemma withSlice {V : Type} [AddCommGroup V] [Module ℝ V] (B K : Submodule ℝ V)
    {P : Prop} (h : ∀ {Q : Type} [AddCommGroup Q] [Module ℝ Q], Slice B K Q → P) : P := by
  let W := K.comap B.subtype
  obtain ⟨π, hp⟩ := W.mkQ.exists_extend
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  have app (x : B) : π x = W.mkQ x := LinearMap.congr_fun hp x
  refine h ⟨π, ?_, B.subtype ∘ₗ s, fun q => (s q).2, fun q =>
    (app (s q)).trans (LinearMap.congr_fun hs q)⟩
  intro x hx
  change π (⟨x, hx⟩ : B) = 0 ↔ (⟨x, hx⟩ : B) ∈ W
  rw [app, ← LinearMap.mem_ker, Submodule.ker_mkQ]

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {S : Set E} {k : ℕ} {ε : ι → ℝ} {f X Y : LGerm l S E}
  {Q : Type} [AddCommGroup Q] [Module ℝ Q]

public lemma pow_near (small : Tendsto ε l (𝓝 0)) {m n : ℕ} (h : m ≤ n) :
    (ε ^ n) =O[l] (ε ^ m) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [small.norm.eventually_le_const (by rw [norm_zero]; exact zero_lt_one)]
    with i hi
  rw [one_mul, Pi.pow_apply, Pi.pow_apply, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hi h

lemma bounded_pow (small : Tendsto ε l (𝓝 0)) {n : ℕ} (hf : GEst (ε ^ n) f) : GEst 1 f := by
  rw [← pow_zero ε]
  exact hf.mono (pow_near small n.zero_le)

def level (l : Filter ι) (S : Set E) (w : ι → ℝ) : Submodule ℝ (LGerm l S E) where
  carrier := {f | GEst w f}
  zero_mem' := GEst.zero
  add_mem' := GEst.add
  smul_mem' r _ h := GEst.const_smul h r

structure Chart (l : Filter ι) (S : Set E) (k : ℕ) (ε : ι → ℝ)
    (Q : Type) [AddCommGroup Q] [Module ℝ Q]
    extends Slice (level l S 1) (level l S (ε ^ (k + 1))) Q where
  small : Tendsto ε l (𝓝 0)

abbrev Op (Q : Type) [AddCommGroup Q] [Module ℝ Q] := (Module.End ℝ Q)ᵐᵒᵖ

local instance : Algebra ℚ (Op Q) := Algebra.compHom _ (algebraMap ℚ ℝ)

lemma qsmul (q : ℚ) (a : Op Q) : q • a = (q : ℝ) • a := by rfl

namespace Chart

variable (c : Chart l S k ε Q)

lemma kill (hf : GEst (ε ^ (k + 1)) f) : c.π f = 0 :=
  (c.ker (bounded_pow c.small hf)).mpr hf

variable [CompleteSpace E] {a b : Op Q}

/-! ### Operators -/

/-- Directional differentiation. -/
def D (X : LGerm l S E) : Op Q :=
  op (c.π ∘ₗ dirL.flip X ∘ₗ c.s)

/-- The operator `a` represents differentiation along the small field `X`. -/
structure Rel (X : LGerm l S E) (a : Op Q) : Prop where
  est : GEst ε X
  app {f : LGerm l S E} (hf : GEst 1 f) : a.unop (c.π f) = c.π (f.dir X)

lemma rel_D (hx : GEst ε X) : c.Rel X (c.D X) := by
  refine ⟨hx, fun {f} hf => ?_⟩
  let g := c.s (c.π f)
  have hg : GEst 1 g := c.bounded _
  have d : GEst (ε ^ (k + 1)) (g - f) :=
    (c.ker (hg.sub hf)).mp (by rw [map_sub, c.exact, sub_self])
  change c.π (g.dir X) = c.π (f.dir X)
  rw [← sub_eq_zero, ← map_sub, ← sub_dir]
  apply c.kill
  refine (d.dir hx).mono ?_
  rw [← pow_succ]
  exact pow_near c.small (Nat.le_succ _)

lemma rel_zero : c.Rel 0 0 :=
  ⟨.zero, fun _ => by rw [dir_zero, map_zero]; rfl⟩

variable {c}

lemma Rel.add (hx : c.Rel X a) (hy : c.Rel Y b) : c.Rel (X + Y) (a + b) :=
  ⟨hx.est.add hy.est, fun hf => by rw [dir_add, map_add, ← hx.app hf, ← hy.app hf]; rfl⟩

lemma Rel.smul (q : ℚ) (hx : c.Rel X a) : c.Rel ((q : ℝ) • X) (q • a) := by
  refine ⟨hx.est.const_smul _, fun {f} hf => ?_⟩
  have e : f.dir _ = (q : ℝ) • f.dir X := map_smul (dirL f) (q : ℝ) X
  rw [e, map_smul, ← hx.app hf, qsmul]
  rfl

lemma Rel.dir {w} (hx : c.Rel X a) (hf : GEst w f) : GEst w (f.dir X) := by
  have h : GEst 1 X := hx.est.mono ((isLittleO_one_iff ℝ).mpr c.small).isBigO
  rw [← mul_one w]
  exact hf.dir h

lemma Rel.vbr (hx : c.Rel X a) (hy : c.Rel Y b) : c.Rel (vb X Y) ⁅a, b⁆ := by
  constructor
  · rw [vb_apply]
    exact (hy.dir hx.est).sub (hx.dir hy.est)
  · intro f hf
    rw [dir_vb, map_sub, ← hy.app (hx.dir hf), ← hx.app (hy.dir hf),
        ← hx.app hf, ← hy.app hf]
    rfl

variable (c) {xs : List (LGerm l S E)}

lemma rel_trunc (h : ∀ X ∈ xs, GEst ε X) :
    c.Rel (vecTrunc k xs) (trunc k (xs.map c.D)) := by
  rw [← List.ofFn_get xs, List.map_ofFn]
  exact trunc_rel (L := Vec _) c.Rel c.rel_zero Rel.add Rel.vbr (fun q => Rel.smul q) k
    (x := xs.get) (x' := c.D ∘ xs.get) (fun i => c.rel_D (h _ (List.get_mem ..)))

/-! ### Nilpotence and exponentiation -/

lemma word_app {w : List (Op Q)} (hw : ∀ a ∈ w, ∃ X, c.Rel X a)
    {n : ℕ} (hn : k < w.length + n) (hf : GEst (ε ^ n) f) :
    w.prod.unop (c.π f) = 0 := by
  induction w generalizing n f with
  | nil =>
      rw [List.length_nil, zero_add] at hn
      exact c.kill (hf.mono (pow_near c.small hn))
  | cons a w ih =>
      obtain ⟨X, hx⟩ := hw a List.mem_cons_self
      rw [List.prod_cons, unop_mul, Module.End.mul_apply, hx.app (bounded_pow c.small hf)]
      rw [List.length_cons, Nat.succ_add_eq_add_succ] at hn
      exact ih (fun b hb => hw b (.tail _ hb)) hn (by rw [pow_succ]; exact hf.dir hx.est)

lemma word {w : List (Op Q)} (hw : ∀ a ∈ w, ∃ X, c.Rel X a)
    (hn : k < w.length) : w.prod = 0 := by
  apply unop_injective
  apply LinearMap.ext
  intro q
  rw [← c.exact q]
  exact c.word_app hw (n := 0) hn (by rw [pow_zero]; exact c.bounded q)

variable {c}

lemma Rel.nil (hx : c.Rel X a) : a ^ (k + 1) = 0 := by
  rw [← List.prod_replicate]
  refine c.word ?_ (by rw [List.length_replicate]; exact k.lt_succ_self)
  intro b hb
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hb
  exact ⟨_, hx⟩

lemma Rel.iter (hx : c.Rel X a) (hf : GEst 1 f) (n : ℕ) :
    GEst (ε ^ n) (iterDir X f n) ∧
    (a ^ n).unop (c.π f) = c.π (iterDir X f n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨hf, rfl⟩
  | succ n ih =>
      rw [iterDir, pow_succ, pow_succ, unop_mul, Module.End.mul_apply, ih.2]
      exact ⟨ih.1.dir hx.est, hx.app (bounded_pow c.small ih.1)⟩

lemma Rel.exp (hx : c.Rel X a) (hf : GEst 1 f) :
    (IsNilpotent.exp a).unop (c.π f) = c.π (f.pre (flowExp X).val) := by
  have ht := (hx.est.small c.small).complete.taylor (hx.iter hf (k + 1)).1
  have ht := c.kill ht
  rw [map_sub, sub_eq_zero] at ht
  rw [ht, IsNilpotent.exp_eq_sum hx.nil, map_sum, Finset.unop_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← (hx.iter hf i).2, qsmul, Rat.cast_inv, Rat.cast_natCast]
  rfl

variable (c)

lemma exp_prod (h : ∀ X ∈ xs, GEst ε X) (hf : GEst 1 f) :
    ((xs.map c.D).map IsNilpotent.exp).prod.unop (c.π f) =
      c.π (f.pre (xs.map flowExp).prod.val) := by
  induction xs generalizing f with
  | nil =>
      change c.π f = c.π (f.pre 1)
      rw [PathCalc.pre_one]
  | cons X xs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [unop_mul, Module.End.mul_apply, (c.rel_D (h X List.mem_cons_self)).exp hf,
        ih (fun Y hy => h Y (.tail _ hy)) (hf.pre _), PathCalc.pre_pre]
      rfl

include c in
lemma obs (h : ∀ X ∈ xs, GEst ε X) (hf : GEst 1 f) :
    GEst (ε ^ (k + 1))
      (f.pre (xs.map flowExp).prod.val - f.pre (flowExp (vecTrunc k xs)).val) := by
  apply (c.ker ((hf.pre _).sub (hf.pre _))).mp
  rw [map_sub, ← c.exp_prod h hf, ← (c.rel_trunc h).exp hf, Assoc.exp_trunc, sub_self]
  intro w hw
  refine c.word fun a ha => ?_
  obtain ⟨X, hx, rfl⟩ := List.mem_map.mp (hw ha)
  exact ⟨_, c.rel_D (h X hx)⟩

end Chart

/-- BCH for a fixed list of small fields, with analytic error of order `k+1`. -/
public theorem realize [CompleteSpace E] (k : ℕ) (xs : List (LGerm l S E))
    (small : Tendsto ε l (𝓝 0)) (est : ∀ X ∈ xs, GEst ε X) :
    GEst ε (vecTrunc k xs) ∧
      LMap.Near (ε ^ (k + 1)) (xs.map flowExp).prod.val (flowExp (vecTrunc k xs)).val := by
  apply withSlice (level l S 1) (level l S (ε ^ (k + 1)))
  intro Q _ _ s
  let c : Chart l S k ε Q := ⟨s, small⟩
  refine ⟨(c.rel_trunc est).est, ?_⟩
  have e (g : LGEnd l S) : (ident _).pre g = g.toG :=
    (ident_rep.pre g.rep_ok).eq' g.rep_ok
  have h := c.obs est GEst.ident
  rw [e, e] at h
  exact h

end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Fixed

/-!
## BCH realization, varying number of factors

We combine

* an **exact jet identity** for the BCH error of actual analytic germs: upon scaling
  all fields by `t`, the error has a high-order zero at `t = 0` (from fixed-list BCH);
* **uniform bounds** for the error, including analyticity in this extra scaling
  parameter (handled as one more phase space coordinate).

This separates the algebra (only fixed lists!) from the analysis for growing words.

For convenience we use some extra truncation orders: double the number of orders,
scale up by the reciprocal of `δ = √ε` (total size still going to zero, so we can
work with existing germ estimates), then evaluate at `t = δ` to gain the required
factor `δ^(2*(k+1))`.

See `realize`; the hypotheses are uniform size `w` with number-of-factors times
`w` of order `ε`, and `ε` positive going to zero. The conclusion is the BCH formula
modulo analytic error of order `ε^(k+1)`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Varying

open Filter Topology Asymptotics AGerm Finset
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {S : Set E}

/-! ### The error and its order of vanishing -/

/-- Ordinary time-one flow (totalized outside its source). -/
def solve (v : E → E) : Function.End E :=
  (analyticField v).flow 1

/-- Product of ordinary (totalized) flows. -/
def solves {m : ℕ} (v : Fin m → E → E) : Function.End E :=
  (List.ofFn (solve ∘ v)).prod

/-- BCH error (difference in the two maps). -/
def err (k : ℕ) {m : ℕ} (v : Fin m → E → E) (x : E) : E :=
  solves v x - solve (fieldTrunc k v) x

lemma vanishing {f : ℝ → E} (hf : AnalyticAt ℝ f 0) {n : ℕ} (h : f =O[𝓝 0] fun t => t ^ n) :
    ∀ j < n, iteratedDeriv j f 0 = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  cases e : analyticOrderAt f 0 with
  | top => exact le_top
  | coe m =>
    by_contra! hlt
    obtain ⟨g, hg, hne, he⟩ := hf.analyticOrderAt_eq_natCast.mp e
    have ho := h.trans_isLittleO (isLittleO_pow_pow (ENat.natCast_lt_natCast.mp hlt))
    have hzero : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      apply (ho.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
      rw [ht, sub_zero, inv_smul_smul₀ (pow_ne_zero m (show t ≠ 0 from hne))]
    exact hne (tendsto_nhds_unique hg.continuousAt.continuousWithinAt hzero)

lemma solves_rep {m : ℕ} {X : Fin m → LGerm l S E} {v : Fin m → ι → E → E}
    (hc : ∀ j, GComplete (X j)) (hv : ∀ j, (X j).Rep (v j)) :
    ((List.ofFn X).map flowExp).prod.val.Rep (fun i => solves (fun j => v j i)) := by
  unfold solves
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.map_nil, List.prod_nil]
    exact LMap.one_rep
  | succ m ih =>
    simp only [List.ofFn_succ, List.map_cons, List.prod_cons]
    exact ((hc 0).exp_rep (hv 0)).mul
      (ih (v := Fin.tail v) (fun j => hc j.succ) (fun j => hv j.succ))

lemma mkField {x : E} {v : E → E} (hv : AnalyticAt ℝ v x) :
    ∃ X : LGerm (𝓝 (0 : ℝ)) {x} E, X.Rep (fun t => t • v) ∧ GEst id X := by
  let V : LMap (𝓝 (0 : ℝ)) {x} Set.univ :=
    LMap.fixed v (by rintro _ rfl; exact hv) (fun _ _ => trivial)
  have hr : V.Rep (fun _ => v) := LMap.fixed_rep ..
  let t := id (α := ℝ)
  refine ⟨const t • V.toG, (const_rep t).smul hr, ?_⟩
  change GEst t _
  conv => lhs; rw [← mul_one t]
  exact (GEst.const (isBigO_refl ..)).smul V.est

/-- Vanishing through degree `k` when all fields are scaled by `t`. -/
lemma err_order (k : ℕ) {m : ℕ} (v : Fin m → E → E) {x : E}
    (hv : ∀ j, AnalyticAt ℝ (v j) x) :
    (fun t : ℝ => err k (t • v) x) =O[𝓝 0] fun t => t ^ (k + 1) := by
  choose X hr he using fun j => mkField (hv j)
  obtain ⟨hz, hn⟩ := Fixed.realize k (List.ofFn X) tendsto_id fun _ h =>
    let ⟨j, hj⟩ := List.mem_ofFn.mp h
    hj ▸ he j
  have left := solves_rep (fun j => ((he j).small tendsto_id).complete) hr
  have right := (hz.small tendsto_id).complete.exp_rep (vecTrunc_rep k hr)
  exact (hn.gest.aest (left.sub right) (Set.mem_singleton x)).isBigO

/-! ### Size estimates for terms and flows -/

variable {m : ι → ℕ} {X : LGerm (widenFin l m) S E} {ε w : ι → ℝ}

/-- Uniform size hypotheses for analytic BCH; also ensures completeness and
well-definedness of products. -/
public structure Bounds (m : ι → ℕ) (X : LGerm (widenFin l m) S E) (ε w : ι → ℝ) : Prop where
  small : Tendsto ε l (𝓝 0)
  bound : (fun i => m i * w i) =O[l] ε
  est : GEst (w ∘ Sigma.fst) X

lemma nest_est (n : ℕ) {Y : Fin n → LGerm l S E} (h : ∀ j, GEst w (Y j)) :
    GEst (w ^ n) (vecNest n Y) := by
  induction n with
  | zero => exact GEst.zero
  | succ n ih =>
      cases n with
      | zero => rw [pow_one]; exact h 0
      | succ n =>
          rw [pow_succ', vecNest_succ (Nat.succ_pos _)]
          exact est_vb (h 0) (ih fun j => h j.succ)

lemma zero_term : vterm 0 m X = 0 := by
  refine (vterm_rep 0 X.rep_ok).eq zero_rep (.of_forall fun _ => ?_)
  simp only [fieldTerm, fieldNest, smul_zero, sum_const_zero]

namespace Bounds

variable (h : Bounds m X ε w)
include h

public lemma term (n : ℕ) : GEst (ε ^ n) (vterm n m X) := by
  have hnest := nest_est n (w := w ∘ Sigma.fst) fun a =>
    h.est.reidx (wordProj_tendsto (m := m) a)
  have hc : GEst 1 (const (wordCoeff m n) : LGerm (widen l (Word m n)) S ℝ) :=
    GEst.const (wordCoeff_bdd n)
  have hs := hc.smul hnest
  rw [one_mul] at hs
  have hagg := hs.aggregate (w := w ^ n) (v := 1) (isBigO_refl ..)
  rw [mul_comm] at hagg
  refine hagg.mono ((h.bound.pow n).congr ?_ (fun _ => rfl))
  intro i
  rw [Pi.mul_apply, Pi.one_apply, one_mul, Pi.pow_apply, mul_pow]
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

lemma term_small (n : ℕ) : GEst ε (vterm n m X) := by
  cases n with
  | zero => rw [zero_term]; exact GEst.zero
  | succ n =>
      rw [← pow_one ε]
      exact (h.term _).mono (Fixed.pow_near h.small (Nat.succ_pos _))

public lemma complete_trunc (k : ℕ) : GComplete (vtrunc k m X) :=
  ((GEst.sum fun n _ => h.term_small n).small h.small).complete

lemma near_of_le {k K : ℕ} (hk : k ≤ K) :
    LMap.Near (ε ^ (k + 1)) (flowExp (vtrunc K m X)).val (flowExp (vtrunc k m X)).val := by
  apply flow_near (h.complete_trunc K) (h.complete_trunc k)
  rw [vtrunc, vtrunc, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hk), add_sub_cancel_left]
  exact GEst.sum fun n hn => (h.term n).mono (Fixed.pow_near h.small (mem_Ico.mp hn).1)

omit [CompleteSpace E] in
lemma total : Tendsto (fun i => m i * w i) l (𝓝 0) :=
  h.bound.trans_tendsto h.small

public lemma complete : GComplete X := by
  refine (h.est.small ?_).complete
  refine IsBigO.trans_tendsto ?_ (h.total.comp tendsto_widen_fst)
  refine isBigO_of_le _ fun ⟨i, j⟩ => ?_
  change ‖w i‖ ≤ ‖(m i : ℝ) * w i‖
  rw [norm_mul, Real.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (Fin.pos j))

public lemma taped : LMap.Taped m (flowExp X).val :=
  LMap.Short.taped ⟨flow_near_one h.complete h.est, h.total⟩

lemma err_rep {v} (hv : X.Rep v) (k : ℕ) :
    ((LMap.vprod m (flowExp X).val).toG - (flowExp (vtrunc k m X)).val.toG).Rep
      (fun i => err k (fun j => v ⟨i, j⟩)) :=
  (h.taped.vprod_rep (h.complete.exp_rep hv)).sub
    ((h.complete_trunc k).exp_rep (vtrunc_rep k hv))

end Bounds

/-! ### Uniform bounds in the scaling parameter

For the extra parameter `t`, use horizontal vector fields on the product: they leave
`t` unchanged. Their flows give the flows on slices at constant `t`, and we retain
the analytic estimates *jointly* in space and parameter. To handle the truncation
field in the same way we exploit homogeneity.
-/

omit [CompleteSpace E] in
lemma fieldNest_homog (n : ℕ) (t : ℝ) (v : Fin n → E → E) :
    fieldNest n (t • v) = (t ^ n) • fieldNest n v := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
      cases n with
      | zero => rw [pow_one]; rfl
      | succ n =>
          funext x
          rw [fieldNest, fieldNest, show Fin.tail (t • v) = t • Fin.tail v from rfl, ih]
          simp only [Pi.smul_apply, fderiv_const_smul_field, smul_apply,
            map_smul]
          rw [smul_sub, pow_succ' t (n + 1), mul_smul, mul_smul,
            smul_comm (t ^ (n + 1)) t]

omit [CompleteSpace E] in
lemma fieldTerm_homog (n : ℕ) (t : ℝ) {p : ℕ} (v : Fin p → E → E) (x : E) :
    fieldTerm n (t • v) x = (t ^ n) • fieldTerm n v x := by
  rw [fieldTerm, fieldTerm, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show (t • v) ∘ j = t • (v ∘ j) from rfl, fieldNest_homog, Pi.smul_apply, smul_comm]

def horizontal (v : ℝ → E → E) (z : E × ℝ) : E × ℝ :=
  (v z.2 z.1, 0)

def fibers (v : ℝ → E → E) : Function.End (E × ℝ) :=
  fun z => (solve (v z.2) z.1, z.2)

lemma flow_fiber (v : ℝ → E → E) {z : E × ℝ}
    (ht : 1 ∈ (analyticField (horizontal v)).times z) :
    solve (horizontal v) z = fibers v z := by
  let H := analyticField (horizontal v)
  have snd (t : ℝ) : (H.flow t z).2 = z.2 :=
    H.eq_of_first_integral (fun _ _ => hasFDerivAt_snd.differentiableAt)
      (fun _ _ => by rw [hasFDerivAt_snd.fderiv]; rfl) t z
  refine Prod.ext ?_ (snd 1)
  refine (H.flow_map_arc (analyticField (v z.2)) 1 ht Prod.fst ?_).2.symm.trans ?_
  · intro t ht'
    let y := H.flow t z
    have hy : AnalyticAt ℝ (horizontal v) y := H.flow_mem (H.uIcc_subset_times ht ht')
    rw [← snd t]
    exact ⟨(analyticAt_fst.comp hy).comp (f := fun x => (x, y.2))
        (analyticAt_id.prod analyticAt_const),
      hasFDerivAt_fst.differentiableAt,
      by rw [one_smul, hasFDerivAt_fst.fderiv]; rfl⟩
  · rw [one_mul]
    rfl

abbrev cyl (S : Set E) : Set (E × ℝ) := S ×ˢ {0}

lemma fibers_rep {Y : LGerm l (cyl S) (E × ℝ)} (h : GComplete Y)
    (v : ι → ℝ → E → E) (hv : Y.Rep (fun i => horizontal (v i))) :
    (flowExp Y).val.Rep (fun i => fibers (v i)) := by
  refine (h.exp_rep hv).congr ?_
  have hd := h.isFlowPath.defined hv
  exact ((LMap.tSlice_rep 1).tendsto.eventually hd).mono fun _ => flow_fiber _

lemma fibers_prod {p : ℕ} (v : Fin p → ℝ → E → E) (z : E × ℝ) :
    (List.ofFn (fibers ∘ v)).prod z = (solves (fun j => v j z.2) z.1, z.2) := by
  unfold solves
  induction p with
  | zero =>
      simp only [List.ofFn_zero, List.prod_nil]
      rfl
  | succ p ih =>
      simp only [List.ofFn_succ, List.prod_cons]
      exact congrArg (fibers (v 0)) (ih (Fin.tail v))

-- `extend n Y` represents `t^n • Y` on the cylinder.
def extend (n : ℕ) (Y : LGerm l S E) : LGerm l (cyl S) E :=
  ((LMap.snd : LMap l (cyl S) {(0 : ℝ)}).toG ^ n) • Y.pre LMap.fst

lemma extend_est {Y : LGerm l S E} (h : GEst w Y) (n : ℕ) : GEst w (extend n Y) := by
  rw [← one_mul w, ← one_pow n]
  exact (LMap.snd.est.pow n).smul (h.pre _)

lemma extend_rep {Y : LGerm l S E} {v} (hv : Y.Rep v) (n : ℕ) :
    (extend n Y).Rep (fun i z => (z.2 ^ n) • v i z.1) :=
  (LMap.snd_rep.pow n).smul (hv.pre LMap.fst_rep)

namespace Bounds

variable (h : Bounds m X ε w) {v} (hv : X.Rep v) {x} (hx : x ∈ S)

-- The `i`th list of fields.
abbrev block (v : ((i : ι) × Fin (m i)) → E → E) (i : ι) := fun j => v ⟨i, j⟩

include h hv hx

lemma uniform_left :
    AEst l (fun _ => (x, (0 : ℝ))) 1
      (fun i z => solves (z.2 • block v i) z.1) 1 := by
  let Y := (extend 1 X).pair (0 : LGerm _ _ ℝ)
  have hy : Bounds m Y ε w := ⟨h.small, h.bound, (extend_est h.est 1).pair .zero⟩
  let u j (t : ℝ) := t • v j
  have hr : Y.Rep (fun j => horizontal (u j)) := by
    have hh := extend_rep hv 1
    simp only [pow_one] at hh
    exact hh.pair zero_rep
  have hp := hy.taped.vprod_rep (fibers_rep hy.complete u hr)
  let f := LMap.fst.comp (LMap.vprod m (flowExp Y).val)
  refine f.est.aest ?_ ⟨hx, rfl⟩
  exact (LMap.fst_rep.comp hp).congr (.of_forall fun z =>
    congrArg Prod.fst (fibers_prod (fun j => u ⟨_, j⟩) z.2))

lemma uniform_right (k : ℕ) :
    AEst l (fun _ => (x, (0 : ℝ))) 1
      (fun i z => solve (fieldTrunc k (z.2 • block v i)) z.1) 1 := by
  let Y := (∑ n ∈ range (k + 1), extend n (vterm n m X)).pair (0 : LGerm _ _ ℝ)
  have hy : GEst ε Y :=
    (GEst.sum fun n _ => extend_est (h.term_small n) n).pair .zero
  let u i (t : ℝ) := fieldTrunc k (t • block v i)
  have hr : Y.Rep (fun i => horizontal (u i)) := by
    unfold horizontal
    simp only [u, fieldTrunc, fieldTerm_homog]
    exact (sum_rep fun n _ => extend_rep (vterm_rep n hv) n).pair zero_rep
  have hp := fibers_rep (hy.small h.small).complete u hr
  exact (LMap.fst.comp (flowExp Y).val).est.aest (LMap.fst_rep.comp hp) ⟨hx, rfl⟩

lemma uniform (k : ℕ) :
    AEst l (fun _ => (x, (0 : ℝ))) 1 (fun i z => err k (z.2 • block v i) z.1) 1 :=
  (h.uniform_left hv hx).sub (h.uniform_right hv hx k)

/-! ### Gain and rescaling -/

lemma gain (k : ℕ) {δ : ι → ℝ} (small : Tendsto δ l (𝓝 0)) :
    AEst l (fun _ => x) 1 (fun i => err k (δ i • block v i)) (δ ^ (k + 1)) := by
  have hu := h.uniform hv hx k
  rw [← one_mul (δ ^ (k + 1))]
  refine hu.radial ?_ small
  have hs : Tendsto (fun z : ι × E => (z.1, z.2, (0 : ℝ))) (l ×ˢ 𝓝 x)
      (near l (fun _ => (x, 0)) 1) := by
    rw [show (1 : ι → ℝ) = (fun _ => 1) from rfl, near_const]
    exact tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  have ha := ADom.eventually_local_widen.mp hv.analytic
  rw [near_const]
  filter_upwards [ha.filter_mono (ADom.prod_le_local hx), hs.eventually hu.analyticAt]
    with z hz hza
  exact vanishing (hza.comp (f := fun t => (z.2, t)) (analyticAt_const.prod analyticAt_id))
    (err_order k _ hz)

omit hv hx

lemma boost {δ : ι → ℝ} (small : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ i in l, δ i ≠ 0 ∧ (δ i) ^ 2 = ε i) (k : ℕ) :
    LMap.Near (δ ^ (k + 1)) (LMap.vprod m (flowExp X).val)
      (flowExp (vtrunc k m X)).val := by
  let η := δ⁻¹
  let c := η ∘ Sigma.fst (β := fun i => Fin (m i))
  have hb : (fun i => m i * (η * w) i) =O[l] δ := by
    refine ((isBigO_refl η _).mul h.bound).congr' (.of_forall fun i => mul_left_comm ..) ?_
    filter_upwards [he] with i hi
    change (δ i)⁻¹ * ε i = δ i
    rw [← hi.2, sq, inv_mul_cancel_left₀ hi.1]
  have h' : Bounds m (const c • X) δ (η * w) :=
    ⟨small, hb, (GEst.const (isBigO_refl c _)).smul h.est⟩
  refine (h.err_rep X.rep_ok k).gest fun x hx => ?_
  apply (h'.gain ((const_rep c).smul X.rep_ok) hx k small).congr
  rw [show (1 : ι → ℝ) = (fun _ => 1) from rfl, near_const]
  filter_upwards [tendsto_fst.eventually he] with z hz
  change err k (block X.rep z.1) z.2 = err k (δ z.1 • (δ z.1)⁻¹ • block X.rep z.1) z.2
  rw [smul_inv_smul₀ hz.1]

end Bounds

/-- BCH realization with varying number of factors. -/
public theorem realize (k : ℕ) (m : ι → ℕ) (X : LGerm (widenFin l m) S E)
    (pos : ∀ᶠ i in l, 0 < ε i) (small : Tendsto ε l (𝓝 0))
    (bound : (fun i => m i * w i) =O[l] ε) (est : GEst (w ∘ Sigma.fst) X) :
    LMap.Near (ε ^ (k + 1)) (LMap.vprod m (flowExp X).val) (flowExp (vtrunc k m X)).val := by
  let δ i := √(ε i)
  have hd : Tendsto δ l (𝓝 0) := by simpa only [Real.sqrt_zero] using small.sqrt
  have he : ∀ᶠ i in l, δ i ≠ 0 ∧ (δ i) ^ 2 = ε i :=
    pos.mono fun _ hi => ⟨(Real.sqrt_pos.mpr hi).ne', Real.sq_sqrt hi.le⟩
  have h : Bounds m X ε w := ⟨small, bound, est⟩
  refine ((h.boost hd he (2 * k + 1)).mono ?_).trans (h.near_of_le (by omega))
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
  exact ((show δ ^ 2 =ᶠ[l] ε from he.mono fun _ => And.right).isBigO).pow _

end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Varying

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Split

universe u

abbrev Letter := ℚ ⊕ ℚ

/-- The two kinds of letters stand for rational multiples of x and y respectively. -/
def val {L : Type*} [SMul ℚ L] (x y : L) : Letter → L
  | .inl t => t • x
  | .inr t => t • y

def scale (t : ℚ) : List Letter → List Letter :=
  List.map (Sum.map (t * ·) (t * ·))

def inv (w : List Letter) := (scale (-1) w).reverse

def rep (w : List Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => rep w n ++ w

def step (k : ℕ) (w : List Letter) : List Letter :=
  let t := ((2 : ℚ) ^ k - 2)⁻¹
  rep (scale t w) (2 ^ k) ++ inv (scale (2 * t) w)

/-- A fixed splitting list of any given order. Only positive orders matter. -/
def scheme : ℕ → List Letter
  | 0 => []
  | 1 => [.inl 1, .inr 1]
  | k + 2 => step (k + 2) (scheme (k + 1))

open Finset Assoc

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

section

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] (x y : L)

theorem map_scale (t : ℚ) (w : List Letter) :
    (scale t w).map (val x y) = (w.map (val x y)).map (t • ·) := by
  rw [scale, List.map_map, List.map_map]
  congr 1
  exact funext fun a => by cases a <;> exact mul_smul _ _ _

theorem scale_args (t : ℚ) (w : List Letter) :
    (scale t w).map (val x y) = w.map (val (t • x) (t • y)) := by
  rw [map_scale, List.map_map]
  congr 1
  exact funext fun a => by cases a <;> exact smul_comm _ _ _

end

/-! ### Calculation in the cover -/

variable {L R : Type u} [LieRing L] [LieAlgebra ℚ L] [Ring R] [Algebra ℚ R]
  {k : ℕ} (c : Cover k L R) (x y : L)

def letters (w : List Letter) : List R :=
  w.map (val (c.put 1 x) (c.put 1 y))

def log (w : List Letter) : R := trunc k (letters c x y w)

theorem letters_put (w : List Letter) :
    letters c x y w = (w.map (val x y)).map (c.put 1) := by
  rw [letters, List.map_map]
  congr 1
  funext a
  cases a <;> simp [val]

theorem letters_mem (w : List Letter) :
    ∀ a ∈ letters c x y w, a ∈ space (c.put 1) 1 := by
  rw [letters_put]
  intro a ha
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
  exact letter_mem (c.put 1) z

theorem nest_put (n : ℕ) (z : Fin n → L) :
    nest n (c.put 1 ∘ z) = c.put n (nest n z) := by
  induction n with
  | zero => exact (map_zero _).symm
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [nest, nest]
      change ⁅c.put 1 _, nest _ (c.put 1 ∘ Fin.tail z)⁆ = _
      rw [ih, c.lie_put, Nat.add_comm 1]

theorem term_put (w : List Letter) (n : ℕ) :
    term n (letters c x y w) = c.put n (term n (w.map (val x y))) := by
  rw [letters_put, ← List.ofFn_get (w.map _), List.map_ofFn,
    term_ofFn, term_ofFn, map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul, ← nest_put]; rfl

theorem read_log (w : List Letter) :
    c.get 1 (log c x y w) = trunc k (w.map (val x y)) := by
  rw [log, trunc, trunc, map_sum]
  refine sum_congr rfl fun n hn => ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [term_put, c.get_put (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hn))]
    simp

theorem log_append (hk : 0 < k) (w v : List Letter)
    (h : ⁅log c x y w, log c x y v⁆ = 0) :
    log c x y (w ++ v) = log c x y w + log c x y v := by
  rw [log, letters, List.map_append]
  exact (c.wordsZero.append (letters_mem c x y w) (letters_mem c x y v)).trans
    (trunc_pair_of_comm hk h)

theorem log_rep (hk : 0 < k) (w : List Letter) (n : ℕ) :
    log c x y (rep w n) = (n : ℚ) • log c x y w := by
  induction n with
  | zero => simp [log, rep, letters]
  | succ n ih =>
    rw [rep, log_append _ _ _ hk, ih, Nat.cast_succ, add_smul, one_smul]
    rw [ih, smul_lie, lie_self, smul_zero]

theorem cancel (xs : List R) (h : ∀ a ∈ xs, IsNilpotent a) :
    (xs.map IsNilpotent.exp).prod *
      ((xs.map ((-1 : ℚ) • ·)).reverse.map IsNilpotent.exp).prod = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.map_cons, List.reverse_cons, List.map_append,
      List.prod_cons, List.prod_append, List.map_singleton, List.prod_singleton,
      neg_one_smul, mul_assoc, ← mul_assoc _ _ (IsNilpotent.exp (-a)),
      ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha)), one_mul]
    exact (h _ (List.mem_cons_self ..)).exp_mul_exp_neg_self

theorem log_inv (w : List Letter) : log c x y (inv w) = -log c x y w := by
  have hz := c.wordsZero
  obtain ⟨hm, he⟩ := hz.trunc_spec (letters_mem c x y w)
  obtain ⟨hm', he'⟩ := hz.trunc_spec (letters_mem c x y (inv w))
  have hn := hz.nil hm
  unfold log
  apply (exp_inj (hz.nil hm') hn.neg).mp
  apply hn.isUnit_exp.mul_left_cancel
  have hlist : letters c x y (inv w) = ((letters c x y w).map ((-1 : ℚ) • ·)).reverse := by
    rw [letters, inv, List.map_reverse, map_scale]; rfl
  rw [hn.exp_mul_exp_neg_self, he, he', hlist]
  exact cancel _ (fun _ ha => hz.nil (letters_mem c x y w _ ha))

/-- Universal correctness through order k. -/
def Works (k : ℕ) (w : List Letter) : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℚ L] (x y : L), trunc k (w.map (val x y)) = x + y

theorem log_scale (c : Cover (k + 1) L R) {w} (h : Works.{u} k w) (t : ℚ) :
    log c x y (scale t w) = t • c.put 1 (x + y) +
      t ^ (k + 1) • c.put (k + 1) (term (k + 1) (w.map (val x y))) := by
  rw [log, trunc_succ, term_put, map_scale, term_smul, map_smul,
    letters, scale_args, h R, map_add, smul_add]

theorem combos {x y : L} (h : ⁅x, y⁆ = 0) (a b c d : ℚ) :
    ⁅a • x + b • y, c • x + d • y⁆ = 0 := by
  have h' : ⁅y, x⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h, h', smul_zero, add_zero]

theorem cancel_order (hk : 1 < k) :
    let t := ((2 : ℚ) ^ k - 2)⁻¹
    (2 : ℚ) ^ k • (t • x + t ^ k • y) + -((2 * t) • x + (2 * t) ^ k • y) = x := by
  intro t
  have h : (2 : ℚ) < 2 ^ k := by
    simpa only [pow_one] using pow_lt_pow_right₀ (show (1 : ℚ) < 2 from one_lt_two) hk
  rw [← sub_eq_add_neg, smul_add, smul_smul, smul_smul, mul_pow,
    add_sub_add_right_eq_sub, ← sub_smul, ← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h.ne'),
    one_smul]

theorem improve (hk : 0 < k) {w} (h : Works.{u} k w) :
    Works.{u} (k + 1) (step (k + 1) w) := by
  intro L _ _ x y
  obtain ⟨R, _, _, ⟨c⟩⟩ := exists_cover (k + 1) L
  suffices e : log c x y (step (k + 1) w) = c.put 1 (x + y) by
    rw [← read_log c, e, c.get_put Nat.zero_lt_one (Nat.succ_pos _), Pi.one_apply, one_smul]
  have hk' := Nat.succ_pos k
  unfold step
  rw [log_append _ _ _ hk']
  · rw [log_rep _ _ _ hk', log_inv, log_scale _ _ _ h, log_scale _ _ _ h,
      Nat.cast_pow, Nat.cast_ofNat]
    exact cancel_order _ _ (Nat.succ_lt_succ hk)
  · rw [log_rep _ _ _ hk', log_inv, smul_lie, lie_neg,
      log_scale _ _ _ h, log_scale _ _ _ h, combos, neg_zero, smul_zero]
    rw [c.lie_put, c.vanish (by omega)]

theorem works (n : ℕ) : Works.{u} (n + 1) (scheme (n + 1)) := by
  induction n with
  | zero =>
    intro L _ _ x y
    rw [scheme, trunc_one]
    simp [val]
  | succ n ih =>
    rw [scheme]
    exact improve (Nat.succ_pos _) ih

/-- The splitting is exact in Lie algebra up through requested order. -/
theorem trunc_scheme (hk : 0 < k) : trunc k ((scheme k).map (val x y)) = x + y := by
  cases k with
  | zero => exact absurd hk (lt_irrefl _)
  | succ n => exact works n _ x y

theorem sum_scheme (hk : 0 < k) (x y : ℚ) :
    ((scheme k).map (val x y)).sum = x + y := by
  rw [← trunc_scheme x y hk] -- RHS
  exact (trunc_of_comm hk _ (fun a _ b _ => sub_eq_zero.mpr (mul_comm a b))).symm

end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Split

/-!
## Sampling theorem

For a slow-time-dependent system we can split the dynamics between time and space.
Restricting to a fixed initial time gives a formula via finitely many samples.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
namespace Samples

open Filter Topology AGerm Split
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

-- Advance in slow time (as a multiple of the time scale).
def advance : List Letter → ℚ
  | [] => 0
  | .inl b :: w => advance w + b
  | .inr _ :: w => advance w

-- Record the current time (suffix's advance) on each space letter.
def record : List Letter → List (ℚ × ℚ)
  | [] => []
  | .inl _ :: w => record w
  | .inr b :: w => (advance w, b) :: record w

lemma weights (w : List Letter) :
    ((record w).map Prod.snd).sum = (w.map (val (0 : ℚ) 1)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases a <;>
        simp only [record, List.map_cons, List.sum_cons, ih, val, smul_eq_mul,
          mul_zero, zero_add, mul_one]

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {S : Set E} {ε : ι → ℝ}

lemma translate (x v : E) :
    (analyticField (fun _ => v)).flow 1 x = x + v := by
  have h : (analyticField (fun _ => v)).SolvesOn (fun t => x + t • v) (Set.uIcc 0 1) := by
    refine ⟨fun _ _ => analyticAt_const, fun t _ => ?_⟩
    have hd := ((hasDerivAt_id' t).smul_const v).const_add x
    rw [one_smul] at hd
    exact HasDerivAt.hasDerivWithinAt hd
  rw [(h.flow_end (by rw [zero_smul, add_zero])).2, one_smul]

structure Motion (l : Filter ι) (S : Set E) (ε : ι → ℝ) where
  τ : ι → ℝ
  X : LGerm l (slow S) E
  slice : ℚ → LMap l S (slow S)
  rep (a) : (slice a).Rep (fun i x => ((a : ℝ) * τ i, x))
  small : Tendsto ε l (𝓝 0)
  bound : τ =O[l] ε
  est : GEst ε X

namespace Motion

variable (d : Motion l S ε)

def tick : LGerm l (slow S) (ℝ × E) := (const d.τ).pair 0

def move : LGerm l (slow S) (ℝ × E) := (0 : LGerm _ _ ℝ).pair d.X

def field : Letter → LGerm l (slow S) (ℝ × E) :=
  val (L := Vec _) d.tick.toVec d.move.toVec

def step (p : ℚ × ℚ) := flowExp ((p.2 : ℝ) • d.X.pre (d.slice p.1))

lemma field_est : ∀ a, GEst ε (d.field a)
  | .inl b => ((GEst.const d.bound).pair GEst.zero).const_smul (b : ℝ)
  | .inr b => (GEst.zero.pair d.est).const_smul (b : ℝ)

lemma complete (a) : GComplete (d.field a) := ((d.field_est a).small d.small).complete

lemma inl (a b : ℚ) :
    (flowExp (d.field (.inl b))).val.comp (d.slice a) = d.slice (a + b) := by
  have h : (d.field (.inl b)).Rep (fun i _ => (b : ℝ) • (d.τ i, 0)) :=
    ((const_rep d.τ).pair zero_rep).const_smul (b : ℝ)
  refine (((d.complete _).exp_rep h).comp (d.rep a)).eq (d.rep _) (.of_forall fun _ => ?_)
  rw [Function.comp_apply, translate, Rat.cast_add, add_mul]
  exact Prod.ext rfl (by simp)

lemma inr (a b : ℚ) :
    (flowExp (d.field (.inr b))).val.comp (d.slice a) =
      (d.slice a).comp (d.step (a, b)).val := by
  have hc := (((d.est.pre (d.slice a)).const_smul (b : ℝ)).small d.small).complete
  refine (flow_semiconj hc (d.complete (.inr b)) _ ?_).symm
  have h : (d.field (.inr b)).Rep (fun i z => (b : ℝ) • (0, d.X.rep i z)) :=
    (zero_rep.pair d.X.rep_ok).const_smul (b : ℝ)
  refine ((d.rep a).dir ((d.X.rep_ok.pre (d.rep a)).const_smul (b : ℝ))).eq
    (h.pre (d.rep a)) (.of_forall fun _ => ?_)
  rw [(hasFDerivAt_prodMk_right ..).fderiv]
  exact Prod.ext (smul_zero _).symm rfl

lemma track (w : List Letter) :
    ((w.map d.field).map flowExp).prod.val.comp (d.slice 0) =
      (d.slice (advance w)).comp ((record w).map d.step).prod.val := by
  induction w with
  | nil =>
      exact (LMap.ident_comp _).trans (LMap.comp_ident _).symm
  | cons a w ih =>
      change (((flowExp (d.field a)).val.comp
        ((w.map d.field).map flowExp).prod.val).comp _) = _
      rw [LMap.comp_assoc, ih, ← LMap.comp_assoc]
      cases a with
      | inl b => rw [d.inl]; rfl
      | inr b => rw [d.inr, LMap.comp_assoc]; rfl

lemma slice_snd (a) : LMap.snd.comp (d.slice a) = LMap.ident _ _ :=
  (LMap.snd_rep.comp (d.rep a)).eq' LMap.ident_rep

lemma tick_move : d.tick + d.move = (const d.τ).pair d.X :=
  (((const_rep d.τ).pair zero_rep).add (zero_rep.pair d.X.rep_ok)).eq
    ((const_rep d.τ).pair d.X.rep_ok)
    (.of_forall fun _ => Prod.ext (add_zero _) (zero_add _))

/-- Split into time-advance and spatial motion; on the initial-time slice
this realizes a sample-method approximation. -/
lemma sample {k : ℕ} (hk : 0 < k) :
    LMap.Near (ε ^ (k + 1))
      (LMap.snd.comp ((flowExp ((const d.τ).pair d.X)).val.comp (d.slice 0)))
      ((record (scheme k)).map d.step).prod.val := by
  have he : vecTrunc k ((scheme k).map d.field) = d.tick + d.move :=
    trunc_scheme d.tick.toVec d.move.toVec hk
  have hb := (Fixed.realize k ((scheme k).map d.field) d.small (by
    intro Y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact d.field_est a)).2
  rw [he, d.tick_move] at hb
  have hn := (LMap.Near.refl _ LMap.snd).comp (hb.comp (.refl _ (d.slice 0)))
  rw [d.track, ← LMap.comp_assoc, d.slice_snd, LMap.ident_comp] at hn
  exact hn.symm

end Motion
end Samples

/-! ## Assembly -/

open Samples Split

/-- Analytic BCH results (`FlowSpec`). -/
public theorem results : Results where
  realize k xs _ _ small est := (Fixed.realize k xs small est).2
  vrealize k m X := Varying.realize k m X
  transport := transport_flow
  samples k := by
    have hk := Nat.succ_pos k
    refine ⟨record (scheme (k + 1)), ?_, ?_⟩
    · rw [weights, sum_scheme hk, zero_add]
    · intro ι E _ _ _ l S ε τ X slice hr _ small bound est
      let d : Motion l S ε := ⟨τ, X, slice, hr, small, bound, est⟩
      exact (d.sample hk).mono (Fixed.pow_near small (Nat.le_succ _))

end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
