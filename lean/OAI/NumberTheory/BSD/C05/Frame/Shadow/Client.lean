module
import OAI.NumberTheory.BSD.C05.Frame.Shadow.Snapshot
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
import OAI.NumberTheory.BSD.C05.Flags.GradeFlag
public import OAI.NumberTheory.BSD.C05.Frame.Output
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Output

/-!
# From frames to shadows
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace OAI.NumberTheory.BSD.C05.Reflections
open Paints Variation GFrame Filter HeckeWeil.AR ShaFiniteness
open scoped Classical Matrix Studio.Fast RealInnerProductSpace

variable {ι : Type} {m : ℕ}

/-! ## Embedding the needed parameter space -/

variable (e : ι ↪ Fin m)

private def pad : (ι → ℝ) →ₗ[ℝ] Fin m → ℝ where
  toFun v := Function.extend e v 0
  map_add' v w := by
    ext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h; simp [e.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c v := by
    ext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h; simp [e.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

private theorem pad_in (v i) : pad e v (e i) = v i := e.injective.extend_apply ..
private theorem pad_out (v j) (h : j ∉ Set.range e) : pad e v j = 0 :=
  Function.extend_apply' _ _ _ h

private def spanPair (b : Bool) : (ι → ℝ) →ₗ[ℝ] Pair (Fin m) :=
  (pad e).prod (if b then -(pad e) else pad e)

private theorem fits (b v) : Allowed b (spanPair e b v) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

private def flip (b : Bool) : ℝ := if b then -1 else 1

private theorem run_axis {τ : Type} (f : Frame τ m) (b : Bool) (i : ι) :
    run f (spanPair e b (axis i)) = ((f (e i)).1, flip b • (f (e i)).2) := by
  have h : pad e (axis i) = Pi.single (e i) 1 := by
    ext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj; rw [pad_in]; simp [axis, Pi.single_apply]
    · rw [pad_out _ _ _ hj, Pi.single_apply, ite_eq_right]
      exact fun he => hj ⟨i,he.symm⟩
  cases b <;> simp [run_def, spanPair, flip, h, Pi.single_apply, ite_smul]

variable [Fintype ι]

private theorem ball (b v) {R} (hv : ‖v‖ ≤ R) : ‖spanPair e b v‖ ≤ R := by
  refine le_trans ?_ hv
  have h : ‖pad e v‖ ≤ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj; rw [pad_in]; exact norm_le_pi_norm ..
    · simp [pad_out _ _ _ hj]
  cases b <;> simpa [spanPair, Prod.norm_def]

private theorem span_gram (α b b' v w) :
    gram α (spanPair e b v) (spanPair e b' w) = Board.target (4*α) b b' v w := by
  have dot (x y) : pad e x ⬝ᵥ pad e y = x ⬝ᵥ y :=
    (Fintype.sum_of_injective e e.injective _ _ (fun j hj => by simp [pad_out _ _ _ hj])
      (fun i => by simp [pad_in])).symm
  cases b <;> cases b' <;> simp [gram, J, spanPair, dot, Board.target] <;> ring

/-- Lane moments after inserting a signed diagonal family. -/
private theorem span_moment {τ L : Type} [Fintype L] (w : L → ℝ) (hw : 0 ≤ w)
    (c : (τ → ℝ) →ₗ[ℝ] (τ → ℝ) →ₗ[ℝ] L → ℝ) (f : Frame τ m)
    (a : L → Herm ι ℝ) (b : Bool)
    (ha : ∀ v, eval a v = c (run f (spanPair e b v)).1 (run f (spanPair e b v)).2)
    {k : ℕ} {K : ℝ} (h : ∀ p q, Moment w k K (c (f p).1 (f q).2)) (i j) :
    Moment w k K (entry a i j) := by
  let z (i j) := c (f (e i)).1 (flip b • (f (e j)).2)
  have hz (i j) : Moment w k K (z i j) := by
    unfold z
    rw [map_smul]
    by_cases hb : b = true
    · rw [flip, ite_eq_left hb, neg_one_smul]; exact (h _ _).neg
    rw [flip, ite_eq_right hb, one_smul]
    exact h _ _
  have eq : entry a i j = fun r => (z i j r + z j i r) / 2 := by
    ext
    rw [entry_eq, ha, ha, ha, map_add, map_add, run_axis, run_axis]
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,Pi.add_apply,z]
    ring
  rw [eq]
  exact (hz ..).mid (hz ..) hw

/-! ## Approximate support by central vectors -/

section
variable {T : Studio} (s : T.State) {X : T.P.Swatch}
variable {Λ : Type} [Fintype Λ] {w : Λ → ℝ}

private lemma atomic_push (hw : 0 ≤ w) {f : Λ → ℝ} {x : T.F}
    (h : ∀ t, len (cut x t) = ∑ i, if t ≤ f i then w i else 0) :
    Atomic w f (s.push x) where
  nonneg := hw
  tail t := by
    rw [Studio.State.push, Grading.cut_gradeF, Grading.len_grade]
    exact h t

variable [Palette]

private theorem comparison (hX : 0 ≤ X) {x : s.F} (hx : s.ok x) :
    s.D x X ≤ pair x (s.mark (s.g X)) + s.res (s.G X) * size x := by
  rw [pair_comm, ← sub_le_iff_le_add', ← s.dist_G_mark hX]
  exact (sub_le_sub_right (s.G_support hX hx) _).trans
    ((le_abs_self _).trans (abs_pair_sub_left ..))

private theorem support_cut (hX : 0 ≤ X) (mass : total T.L = 1)
    (x : s.grade.Gr) (hx : s.d.reg x) :
    X ⬝ₘ s.d.d x ≤ pair (indic x) (s.mark (s.g X)) + s.res (s.G X) := by
  rw [← s.d.spread_indic, ← s.D_eq]
  refine (comparison s hX (s.d.regular_indic hx)).trans (add_le_add le_rfl
    (mul_le_of_le_one_right (s.res_nonneg _) ?_))
  apply le_of_sq_le_sq _ zero_le_one
  rw [indic, size_sq_ind, one_pow]
  exact (len_le_total x).trans (s.grade.total_gr.trans mass).le

end

/-! ## A snapshot from a state -/
open Initial

section
variable (U : Framed)
variable (s : U.bench.State) (F : Frame U.bench.ι m)

private def sw (b v) := U.bench.test b (run F (spanPair e b v))

private def snap : Snapshot U.A (fun b => b) ι where
  whole := U.spec.mass
  Z b := LinearMap.toMatrix' ((U.bench.Z b).comp ((run F).comp (spanPair e b)))
  d := U.bench.d
  g := s.grade
  regular := s.regular
  pos := s.pos
  p f := s.push (U.bench.p f)
  err b v := s.res (s.G (sw e U F b v))

private theorem snap_Z (b v) : (snap e U s F).Z b *ᵥ v = U.bench.Z b (run F (spanPair e b v)) :=
  LinearMap.toMatrix'_mulVec ((U.bench.Z b).comp ((run F).comp (spanPair e b))) v

private theorem snap_test (b v) : (snap e U s F).test b v = sw e U F b v :=
  congrArg (U.bench.P.probe (U.bench.block b)) (snap_Z e U s F b v)

private theorem snap_c (b v) :
    (snap e U s F).board.c b v = U.bench.c (run F (spanPair e b v)) := by
  funext i
  rw [Snapshot.c_eq, snap_Z]
  exact (U.c_eq b _ i).symm

private theorem snap_a (b v) :
    (snap e U s F).board.a b v = fun i => sw e U F b v ⬝ₘ s.mean i := by
  funext i
  rw [Snapshot.a_eq, snap_test]; rfl

private theorem snap_center (b v) :
    LatPi.central (M := (snap e U s F).g.Cell) ((snap e U s F).board.a b v) =
      s.mark (s.g (sw e U F b v)) := by
  rw [s.g_eq,s.mark_scaled,snap_a]; rfl

private theorem snap_gram (b b' v w) :
    wdot (snap e U s F).board.m ((snap e U s F).board.a b v) ((snap e U s F).board.a b' w) =
      ⟪s.g (sw e U F b v),s.g (sw e U F b' w)⟫ := by
  rw [snap_a, snap_a, s.inner_g]; rfl

omit [Fintype ι] in
private theorem snap_nonneg (b v) : 0 ≤ sw e U F b v := U.bench.P.probe_nonneg _ _

variable [Palette]

private theorem snap_size (f) : size ((snap e U s F).p f) = wnorm U.A.w f :=
  (s.size_push _).trans (U.bench.size_p f)

private theorem snap_certificate : (snap e U s F).Certificate where
  close := U.spec.close.close
  atomic f := atomic_push s U.bench.w_nonneg (U.p_tail f)
  size_eq := snap_size e U s F
  compare b v f := by
    rw [snap_c,snap_center]
    have hn := snap_nonneg e U F b v
    rw [← snap_size e U s F]
    have ok := U.bench.ok_p f
    exact (U.bench.lower b (run F (spanPair e b v)) f).trans ((s.le_D_push hn ok).trans
      (comparison s hn (s.ok_push ok)))
  support b v x hx := by
    rw [snap_test,snap_center]
    exact support_cut s (snap_nonneg e U F b v) U.spec.mass x hx

end

/-! ## Tight estimates along the extracted subsequence -/

private theorem series [Palette] (U : ℕ → Framed)
    (s : ∀ n, (U n).bench.State) (F : ∀ n, Frame (U n).bench.ι m)
    {α C : ℝ} (h : Output (B := fun n => (U n).bench) s F α C) :
    Series (fun n => (snap e (U n) (s n) (F n)).board) (4*α) C where
  valid n := (snap_certificate e _ _ _).valid
  moment k hk := by
    filter_upwards [h.moments k hk] with n hn
    intro b i j
    exact span_moment e _ (U n).bench.w_nonneg (U n).bench.cxy (F n)
      _ b (snap_c e (U n) (s n) (F n) b) hn i j
  tight R := by
    obtain ⟨M,hM⟩ := h.bound R
    refine ⟨M, fun ε he => ?_⟩
    filter_upwards [hM,h.residual R ε he,h.pairing R ε he] with n hn hr hp
    constructor
    · intro b v hv
      rw [snap_c]; exact hn _ (ball e b _ hv)
    · intro b v hv
      exact hr _ _ (fits e b v) (ball e _ _ hv)
    · intro b b' v w hv hw
      rw [snap_gram, snap_c, snap_c, ← span_gram e]
      exact hp _ _ _ _ (fits ..) (fits ..) (ball e _ _ hv) (ball e _ _ hw)

public theorem shift [Palette] [Extraction] : ShiftFromFrame where
  output U hU := by
    obtain ⟨α,C,ha,hC,h⟩ := Extraction.extract _ hU
    refine ⟨4*α, 8*C, by positivity, by positivity, fun j _ => ?_⟩
    let k := max 2 (Fintype.card j)
    obtain ⟨i⟩ : Nonempty (j ↪ Fin k) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact le_max_right ..)
    obtain ⟨φ,hφ,s,F,_,hout⟩ := h k (le_max_left ..) _ (fun _ => dense_univ)
    exact ⟨φ,hφ,(series i (U ∘ φ) s F hout).shadow hC.le⟩

end OAI.NumberTheory.BSD.C05.Reflections
