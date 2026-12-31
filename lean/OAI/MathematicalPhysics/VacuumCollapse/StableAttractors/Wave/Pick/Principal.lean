module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Lower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields

/-!
# Principal part

Bilinear action and uniform estimates. Freezing coefficients from
admissible paths yields linear equations valid up to level m+1,
since principal coefficients only see displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Set Torus
open scoped Accelerate FastAdditive

variable {ι : Type} [Fintype ι]
variable {m k : ℕ} {M r : ℝ} {B : Box ι m M r}

/-! ## Action: principal acceleration term -/

def act (w : X 3 → WP) (y : Y ι) (x) := (w x).spatial y x

private lemma ops (hk : 3 ≤ k) :
    ∃ H : Fld 3 ↑(k-1 : ℕ) WP →L[ℝ] YFld (k+1) (ι → ℝ) →L[ℝ] Fld 3 ↑(k-1 : ℕ) (ι → ℝ),
      ∀ w z, (H w z).val = act w.val z.val := by
  have h : ((3 : ℕ) : ℝ)/2 + 1 < k :=
    lt_of_lt_of_le (by norm_num : _ < ((3 : ℕ) : ℝ)) (Nat.cast_le.mpr hk)
  have h' : ((k-1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  let D : YFld (k+1) (ι → ℝ) →L[ℝ] Fld 3 ↑(k-1 : ℕ) (Fin 3 → Fin 4 → ι → ℝ) :=
    Fld.pi.comp (.pi fun i => Fld.pi.comp (.pi fun j =>
      (Fld.partialOp h h'.le i).comp (YFld.jetComponent (by omega) (some j))))
  have hk₁ : ((3 : ℕ) : ℝ)/2 < (k-1 : ℕ) := by linarith only [h, h']
  let P := Fld.bilin hk₁ (Cauchy.principal (ι → ℝ))
  refine ⟨(P.flip.comp D).flip, fun w z => ?_⟩
  change (P w (D z)).val = _
  unfold P
  rw [Fld.val_bilin]
  rfl

variable (ι) in
lemma act_bound (hk : 3 ≤ k) :
    ∃ C > 0, ∀ {w} {y : Y ι} {a b : ℝ}, Bd ↑(k-1 : ℕ) w a → YHas (k+1) y →
      ynorm (k+1) y ≤ b → Bd ↑(k-1 : ℕ) (act w y) (C * a * b) := by
  obtain ⟨H, h⟩ := ops (ι := ι) hk
  refine ⟨max ‖H‖ 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  intro w y a b hw hy hb
  let x : Fld 3 ↑(k-1 : ℕ) WP := ⟨w, hw.has⟩
  rw [← hy.val_bundle]
  change Bd _ (act x.val _) _
  rw [← h, Fld.bd_iff]
  exact H.le_of_opNorm₂_le_of_le (le_max_left ..) hw.le (hy.norm_bundle.trans_le hb)

lemma act_path (hk : 3 ≤ k) {S w} {y : ℝ → Y ι} (hw : HPath (k-1) S w)
    (hy : YPath (k+1) S y) :
    HPath (k-1) S (fun t => act (w t) (y t)) := by
  obtain ⟨H, h⟩ := ops (ι := ι) hk
  refine HPath.of_eq ((H.continuous.comp_continuousOn hw.field).clm_apply hy.field)
    (fun t ht => ?_)
  simp only [Function.comp_apply, h, Fld.val_bundle (hw.has t ht), (hy.has t ht).val_bundle]

/-! ## Principal coefficients -/

def Box.principal (B : Box ι m M r) (p : ℝ → Y ι) (t) := post B.Q.wp t (p t).1

variable {p : ℝ → Y ι} {t : ℝ}

private lemma Box.Inside.disp {y : Y ι} (hy : B.Inside t y) :
    Bd m y.1 (M+1) :=
  ⟨hy.has.1, le_trans (le_max_left ..) hy.bound⟩

lemma principal_path (h : Regime m M r) (hp : B.Admissible p) :
    HPath m B.I.set (B.principal p) := by
  have hm := h.level
  exact path_post (by omega) B.per.wp hp.path.fst h.pos.le
    (fun t ht x => ((hp.inside t ht).q x).wp)

variable (ι) in
lemma principal_bound (h : Regime m M r) :
    ∃ C > 0, ∀ {B : Box ι m M r} {p}, B.Admissible p → ∀ t ∈ B.I.set, Bd m (B.principal p t) C := by
  have hm := h.level
  have := h.pos
  obtain ⟨C, c, b⟩ := tame (ι → ℝ) WP (show 3 ≤ m by omega) h.pos.le (by positivity : 0 ≤ M+1)
  refine ⟨C*(1+(M+1)), by positivity, ?_⟩
  intro B p hp t ht
  have i := hp.inside t ht
  exact b (B.per.wp t ht) i.disp (i.disp.lower (Nat.cast_le.mpr (by omega)))
    (fun x => (i.q x).wp.lower (by omega))

variable (ι) in
lemma principal_lip (h : Regime m M r) :
    ∃ C > 0, ∀ {B : Box ι m M r} {p q}, B.Admissible p → B.Admissible q → ∀ t ∈ B.I.set,
      Bd m (B.principal p t - B.principal q t) (C * ynorm m (p t - q t)) := by
  have hm := h.level
  have := h.pos
  obtain ⟨C, c, l⟩ := lip (ι → ℝ) WP (show 3 ≤ m by omega) h.pos.le (by positivity : 0 ≤ M+1)
  refine ⟨C, c, ?_⟩
  intro B p q hp hq t ht
  have i := hp.inside t ht
  have j := hq.inside t ht
  refine l (B.per.wp t ht) i.disp j.disp ⟨(i.has.sub j.has).1, le_max_left ..⟩ ?_
  rintro x _ ⟨a, b, ha, hb, eq, rfl⟩
  exact (i.segment j x _ ⟨a, b, ha, hb, eq, rfl⟩).wp

/-! ## Freezing -/

variable (ι) in
private lemma extend (h : Regime m M r) :
    ∃ D, ∀ {B : Box ι m M r} {p}, B.Admissible p → ∃ u, COn 1 u (slab B.I.set) ∧
      ∀ t ∈ B.I.set, slice u t = (p t).1 ∧ ∀ x, ‖pd 0 u (X.cons t x)‖ ≤ D := by
  have hm := h.level
  have := h.pos
  refine ⟨embedCost 3 0 ↑(m-1 : ℕ) * (M+1), ?_⟩
  intro B p hp
  obtain ⟨q, path, kin, est⟩ : ∃ q, YPath m B.I.set q ∧ Kin B.I q ∧
      ∀ t ∈ B.I.set, (q t).1 = (p t).1 ∧ Bd ↑(m-1 : ℕ) (q t).2 (M+1) := by
    rcases hp.moves with kin | ⟨d, rfl⟩
    · exact ⟨p, hp.path, kin, fun t ht => ⟨rfl, (hp.inside t ht).has.2,
        (le_max_right ..).trans (hp.inside t ht).bound⟩⟩
    · exact ⟨fun _ => (d.1, 0), .mk' hp.path.fst .zero,
        fun _ _ _ => hasDerivWithinAt_const ..,
        fun _ _ => ⟨rfl, (bd_zero _).mono (by positivity)⟩⟩
  obtain ⟨u, hu, eq⟩ := path.lift_one B.I.lt (by omega) kin
  refine ⟨u, hu, fun t ht => ?_⟩
  change (ydata u t).1 = _ ∧ ∀ x, ‖(ydata u t).2 x‖ ≤ _
  rw [eq ht]
  exact ⟨(est t ht).1, (est t ht).2.eval
    (lt_of_lt_of_le (by norm_num : _ < ((2 : ℕ) : ℝ)) (Nat.cast_le.mpr (by omega)))⟩

variable (ι) in
/-- Freely use linear evolution and energy up to level m+1.
Need a representative of the frozen coefficients with ambient-time
regularity; for this we compose with an extension of the displacement. -/
lemma freeze (h : Regime m M r) :
    ∃ N ≥ M, ∀ {B : Box ι m M r} {p}, B.Admissible p → ∃ A : LinearEq ι,
      A.Bounds .raw B.I.set ↑(m+1 : ℕ) N N ∧
      ∀ t ∈ B.I.set, ∀ x, slice A t x = (B.principal p t x, 0) := by
  have hm := h.level
  have hM := h.pos
  obtain ⟨C, -, c⟩ := principal_bound ι h
  obtain ⟨D, d⟩ := extend ι h
  let j : WP →L[ℝ] Coeff ι := ContinuousLinearMap.inl ..
  let E := max ‖axis (X 4) 0‖ D
  obtain ⟨N, n₁, n₂, n₃, n₄⟩ : ∃ N, 1 ≤ N ∧ M ≤ N ∧ ‖j‖*C ≤ N ∧ M*E ≤ N := by
    refine ⟨max 1 (max M (max (‖j‖*C) (M*E))), ?_⟩
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  refine ⟨N, n₂, ?_⟩
  intro B p hp

  -- Composition agrees on slab; high bound follows already.
  obtain ⟨u, hu, eu⟩ := d hp
  let f := fun x => (x, u x)
  let A : LinearEq ι := fun x => j (B.Q.wp (f x))
  have eq t (ht : t ∈ B.I.set) (x) : slice A t x = (B.principal p t x, 0) := by
    unfold slice A f Box.principal post
    rw [← (eu _ ht).1]
    rfl
  have high t (ht : t ∈ B.I.set) : Bd m (slice A t) N := by
    rw [funext (eq t ht)]
    exact ((c hp _ ht).clm j).mono n₃

  -- On the slab we can evaluate at the actual jet inputs of p,
  -- regardless of how displacement was extended.
  let z (x : X 4) := (p (x 0)).jet x.tail
  have q x (hx : x ∈ slab B.I.set) : QBound (m+1) B.Q x (z x) M := by
    simpa using (hp.inside _ hx).q x.tail
  have fx x (hx : x ∈ slab B.I.set) : f x = (x, z x none) := by
    refine Prod.ext rfl ?_
    change u x = (p (x 0)).1 x.tail
    rw [← (eu _ hx).1, slice, X.cons_tail]
  have jb x (hx : x ∈ slab B.I.set) : JetBound 1 B.Q.wp (f x) M :=
    (fx x hx).symm ▸ (q x hx).wp.lower (by omega)
  have sf : COn 1 f (slab B.I.set) :=
    fun x hx => contDiffAt_id.prodMk (hu _ hx)
  have sm : COn 1 A.wp (slab B.I.set) := by
    intro x hx
    have g : CAt 1 B.Q.wp (f x) := (jb x hx).smooth
    exact g.comp x (sf _ hx)

  -- Check linear equation bounds. Last cost is the time derivative.
  refine ⟨A, ⟨ordConnected_Icc, isCompact_Icc, ?_, zero_le_one.trans n₁,
    fun _ => (neg_nonpos.mpr zero_le_one).trans (by positivity),
    fun _ t ht => by simpa using high t ht⟩, eq⟩
  refine ⟨n₁, sm, fun x hx => (j.continuous.continuousAt.comp
    (sm _ hx).continuousAt).continuousWithinAt, ?_, ?_, ?_, fun t ht =>
      (high _ ht).lower (by exact_mod_cast (by omega : 5 ≤ m))⟩
  · intro x hx
    change (B.Q.wp (f x)).Good
    rw [fx x hx]
    exact (q x hx).good
  · intro x hx ξ
    change _ ≤ N * (B.Q.wp (f x)).quad ξ
    rw [fx x hx]
    have l := (q x hx).elliptic ξ
    exact l.trans (mul_le_mul_of_nonneg_right n₂
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans l) hM))
  · intro x hx
    have b := (eu _ hx).2 x.tail
    rw [X.cons_tail] at b
    have bd : ‖pd 0 f x‖ ≤ E := by
      unfold f
      rw [pd_prod _ (show DifferentiableAt ℝ (fun x => x) x from differentiableAt_id)
        (hu x hx).diff1, pd_id, Prod.norm_def]
      exact max_le_max le_rfl b
    change ‖fderiv ℝ (B.Q.wp ∘ f) x _‖ ≤ _
    rw [fderiv_comp x (jb x hx).smooth.diff1 (sf x hx).diff1, ContinuousLinearMap.comp_apply]
    exact ((fderiv ℝ B.Q.wp (f x)).le_of_opNorm_le_of_le
      ((jb x hx).fderiv (m := 0) le_rfl).norm_le bd).trans n₄

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
