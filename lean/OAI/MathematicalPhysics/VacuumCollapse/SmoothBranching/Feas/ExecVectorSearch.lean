module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecListing

/-!
# Searching arrays

We can search arrays in a box, of listed dimension up to `base^6`.
As usual the score to minimize is assumed computable on computable inputs,
here meaning arrays accessible via `VecAccess`. We only need a
weak notion of minimizer: for any other point, *some* negligibly near
point isn't better (up to negligible error).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

namespace Listing

variable {ι : Type}

def digit (L : Listing ι) (b u : ℕ) (i : ι) : ℕ := u / b ^ L.rank i % b

theorem realize (L : Listing ι) {b : ℕ} (x : ι → ℕ) (h : ∀ i, x i < b) :
    ∃ u < b ^ L.n, ∀ i, L.digit b u i = x i := by
  let e : Fin (b ^ L.n) ≃ (ι → Fin b) :=
    ((L.enum.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv).symm
  obtain ⟨u, Eq⟩ := e.surjective fun i => ⟨x i, h i⟩
  exact ⟨u, u.isLt, fun i => congrArg Fin.val (congrFun Eq i)⟩

end Listing

theorem Model.cells_pos (M : Model) : Across (0 < M.cells) :=
  filter_all _ => by intro _; unfold Model.cells Model.D; positivity

theorem Model.fits (M : Model) : Across (∀ n ≤ M.base ^ 6, M.cells ^ n < M.cap) :=
  filter_all _ => fun n hn => by
    have p : 4 < M.base := ¡(M.lt_base (.const 4))
    have q : 0 < M.base := by omega
    unfold Model.cells Model.D Model.cap Model.width
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_lt_pow_right₀ (by decide) ?_
    calc
      _ ≤ M.base * 4 * M.base ^ 6 := Nat.mul_le_mul_left _ hn
      _ < M.base * M.base * M.base ^ 6 := by gcongr
      _ = _ := by ring

variable {ι : Var Type} {L : Slice (Listing ι)}

theorem Runs.digit {u : Var ℕ} {i : Slice ι}
    (h : Runs M W u) (hi : Runs M W (L.rank i))
    (size : Here W (L.n ≤ M.base ^ 6)) :
    Runs M W (L.digit M.cells u i) :=
  (h.div (Safe.cells.run.pow hi (here_all (¡M.fits) _ ((L.rank_lt i).le.trans ¿size)))).mod
    Safe.cells.run

private def clip (r x : ℝ) : ℝ := min r (max (-r) x)

private theorem clip_abs {r : ℝ} (p : 0 ≤ r) (x : ℝ) :
    |clip r x| ≤ r :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_left ..), min_le_left ..⟩

private theorem clip_error {r x : ℝ} (hx : |x| ≤ r) (y : ℝ) :
    |x - clip r y| ≤ |x - y| := by
  have e : clip r x = x := by
    obtain ⟨a, b⟩ := abs_le.mp hx
    rw [clip, max_eq_right a, min_eq_right b]
  calc
    _ = |clip r x - clip r y| := by rw [e]
    _ ≤ _ := (abs_min_sub_min_le_max ..).trans (max_le (by simp)
      ((abs_max_sub_max_le_max ..).trans (max_le (by simp) le_rfl)))

variable [∀ [p : UIdx] [Query p], Fintype ι]

private theorem mesh_box (P : Plan)
    (size : Here W (L.n ≤ P.base ^ 6))
    {r : Var ℝ} (rc : ExactRat P W r) (rm : Modest P W r) (rp : Here W (0 ≤ r))
    (f : Slice ((ι → ℝ) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → ℝ),
      VecAccess P U L x → Here U (‖x‖ ≤ r) → Comp P U (f x)) :
    ∃ (x : Slice (ι → ℝ)) (δ : Var ℝ), VecAccess P W L x ∧ Neglig P W δ ∧
      Here W (P.mesh ≤ δ ∧ ‖x‖ ≤ r ∧ ∀ y : ι → ℝ, ‖y‖ ≤ r →
        ∃ z, ‖z‖ ≤ r ∧ ‖y - z‖ ≤ P.mesh ∧ f x ≤ f z + δ) := by
  let v : Slice (ℕ → ι → ℝ) := fun u i => clip r (P.decode (L.digit P.cells u i))
  have box : Here W (∀ u, ‖v u‖ ≤ r) :=
    here_all fun u => (pi_norm_le_iff_of_nonneg ¿rp).mpr (fun _ => clip_abs ¿rp _)
  have access {U} (e : U ⊒[P] W) {u : Var ℕ} (hu : Runs P U u) :
      VecAccess P U L (v u) := by
    intro V d i hi
    have hd := ((hu.mono d).digit hi (size.mono (d.trans e))).decode
      (here_all Nat.mod_lt _ ¡P.cells_pos)
    have rb := rc.mono (d.trans e)
    apply ExactRat.comp (rb.min (rb.neg.max hd))
    refine .of fun a => ?_
    have b := a.up (d.trans e)
    have : Ev (|v u i| ≤ r) :=
      filter_all _ => (norm_le_pi_norm ..).trans ((¡(box.ev b)) u)
    change (v u i) ≲[P.poly] 1
    ugrow [this, rm.bound b]
  obtain ⟨u, δ, hu, hd, best⟩ := find_min (W := W) P (fun _ => True) (fun k => f (v k))
    (here_all ⟨0, Nat.two_pow_pos _, trivial⟩)
    (fun _ _ _ _ => .of_here (here_all trivial))
    (fun _ e _ h _ => score e _ (access e h) (here_all (¿(box.mono e)) _))
  refine ⟨v u, max P.mesh δ, access .rfl hu, .of (fun a => ?_), ?_⟩
  · have : Ev (0 ≤ max P.mesh δ ∧ max P.mesh δ ≤ P.mesh + |δ|) :=
      filter_all _ => ⟨(¡P.mesh_pos).le.trans (le_max_left ..), max_le
        (le_add_of_nonneg_right (abs_nonneg _))
        ((le_abs_self _).trans (le_add_of_nonneg_left (¡P.mesh_pos).le))⟩
    ugrow [this, P.strict_mesh, hd.strict a]
  exact here_all by
    dsimp only at *
    refine ⟨le_max_left .., (¿box) _, fun y hy => ?_⟩
    have yr (i : ι) : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
    have ym (i : ι) := (¡P.quant_ok) _ ((yr i).trans ((le_abs_self r).trans ¿rm.abs_le_D))
    obtain ⟨k, bk, e⟩ := L.realize _ (fun i => (ym i).1)
    refine ⟨v k, (¿box) _, ?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg (¡P.mesh_pos).le).mpr fun i => ?_
      change |y i - clip r (P.decode (L.digit P.cells k i))| ≤ P.mesh
      rw [e]
      exact (clip_error (yr i) _).trans (ym i).2
    · exact ((¿best).2 k (bk.trans ((¡P.fits) _ ¿size)) trivial).trans
        (by gcongr; exact le_max_right ..)

/-- Search a coordinate box about 0 with exact moderate radius. -/
theorem search_vec_box (P : Plan)
    (size : Here W (L.n ≤ P.base ^ 6))
    {r : Var ℝ} (rc : ExactRat P W r) (rm : Modest P W r) (rp : Here W (0 ≤ r))
    (f : Slice ((ι → ℝ) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → ℝ),
      VecAccess P U L x → Here U (‖x‖ ≤ r) → Comp P U (f x)) :
    ∃ (x : Slice (ι → ℝ)) (δ : Var ℝ), VecAccess P W L x ∧ Neglig P W δ ∧
      Here W (‖x‖ ≤ r ∧ ∀ y : ι → ℝ, ‖y‖ ≤ r →
        ∃ z, ‖z‖ ≤ r ∧ ‖y - z‖ ≤ δ ∧ f x ≤ f z + δ) := by
  obtain ⟨x, δ, a, d, h⟩ := mesh_box P size rc rm rp f score
  exact ⟨x, δ, a, d, here_all ⟨(¿h).2.1, fun y hy =>
    let ⟨z, b, l, g⟩ := (¿h).2.2 y hy
    ⟨z, b, l.trans (¿h).1, g⟩⟩⟩

/-- To find a negligible residual we need only one moderate
(low complexity not required) point with negligible score.
Snap mesh candidates to this point on an appropriate cell.
Snapping preserves access by size alone, so score computability
doesn't require us to implement the test for snapping. -/
theorem search_vec_scalar_root (P : Plan)
    (size : Here W (L.n ≤ P.base ^ 6))
    (f : Slice ((ι → ℝ) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → ℝ),
      VecAccess P U L x → Comp P U (f x))
    (x : Slice (ι → ℝ)) (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (root : Neglig P W (f x)) :
    ∃ y : Slice (ι → ℝ), VecAccess P W L y ∧ Neglig P W (f y) := by
  obtain ⟨m, hm, bd⟩ := (Modest.of bound : Modest P W ‖x‖)
  let snap : Slice ((ι → ℝ) → (ι → ℝ)) := fun t =>
    if ‖x - t‖ ≤ P.mesh then x else t
  have lift {U : Work} {t : Slice (ι → ℝ)} (a : VecAccess P U L t) :
      VecAccess P U L (snap t) := by
    refine a.close fun _ => ?_
    have : Ev (‖snap t - t‖ ≤ P.mesh) :=
      filter_all _ => by
        dsimp only [snap]
        split
        · assumption
        · simpa using (¡P.mesh_pos).le
    ugrow [this, P.strict_mesh]
  obtain ⟨y, δ, a, d, h⟩ := mesh_box P size
    ((ExactRat.nat Safe.base).pow (hm.mono P.early.le)) (Comp.base_pow hm).modest
    (here_all by positivity) (fun t => |f (snap t)|) (fun _ e t b _ => (score e _ (lift b)).abs)
  refine ⟨snap y, lift a, .of fun pt => ?_⟩
  have : Ev (|f (snap y)| ≤ |f x| + δ) :=
    filter_all _ => by
      obtain ⟨z, _, b, g⟩ := (¡(h.ev pt)).2.2 x ((le_abs_self _).trans ¡(bd.ev pt))
      simpa only [show snap z = x from ite_eq_left b] using g
  ugrow [this, root.strict pt, d.strict pt]

theorem search_vec_scalar (P : Plan)
    (size : Here W (L.n ≤ P.base ^ 6))
    (f : Slice ((ι → ℝ) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → ℝ),
      VecAccess P U L x → Comp P U (f x))
    (x : Slice (ι → ℝ)) (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Family (ι → ℝ),
      ‖y - x‖ ≺[P.poly] 1 → f y ≺[P.poly] 1) :
    ∃ y : Slice (ι → ℝ), VecAccess P W L y ∧ Neglig P W (f y) := by
  exact search_vec_scalar_root P size f score x bound (.of fun pt => test pt x (by simp; ugrow []))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]

private lemma unpack_coord (x : E) : CoordSpace.assemble (Coords.get x) = x := by
  suffices ‖CoordSpace.assemble (Coords.get x) - x‖ ≤ 2 * (0 : ℝ) by simpa [sub_eq_zero] using this
  apply CoordSpace.bound _ _ le_rfl
  intro i
  change |coord0 _ (some i)| ≤ _
  rw [CoordSpace.coord0_sub]
  simp [coord0, CoordSpace.get_assemble]

/-- Obtain accessible vector with negligible residual. It suffices
that someone (moderately bounded) has negligible residual. -/
theorem search_vec_root (P : Plan)
    (size : Here W (L.n ≤ P.base ^ 5))
    (f : Slice ((ι → E) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → E),
      VecAccess P U L x → Comp P U (f x))
    (x : Slice (ι → E)) (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (root : Neglig P W (f x)) :
    ∃ y : Slice (ι → E), VecAccess P W L y ∧ Neglig P W (f y) := by
  let : Fintype (Coords.Index E) := Fintype.ofFinite _
  let K := Listing.fixed (Coords.Index E)
  let t : Slice (ι × Coords.Index E → ℝ) := fun ij => Coords.get (x ij.1) ij.2
  let v : Slice ((ι × Coords.Index E → ℝ) → ι → E) :=
    fun u i => CoordSpace.assemble fun j => u (i, j)
  have s : Here W ((L.prod K).n ≤ P.base ^ 6) :=
    here_all le_trans (Nat.mul_le_mul ¿size (¡(P.lt_base (.const K.n))).le)
      (pow_succ P.base 5).ge
  have access {U} (e : U ⊒[P] W) {u : Slice (ι × Coords.Index E → ℝ)}
      (a : VecAccess P U (L.prod K) u) : VecAccess P U L (v u) := by
    intro V d i hi
    have h := (Safe.base.pow (.const 5)).down hi
      (here_all (L.rank_lt i).le.trans ¿(size.mono (d.trans e)))
    refine .fixed fun j => (a d (i, j) ?_).congr
      (here_all (CoordSpace.get_assemble (fun k => u (i, k)) j).symm)
    exact ((Safe.const (K.rank j)).add ((Safe.const K.n).mul h)).run
  suffices ∃ u : Slice (ι × Coords.Index E → ℝ), VecAccess P W (L.prod K) u ∧ Neglig P W (f (v u)) by
    obtain ⟨u, a, b⟩ := this
    exact ⟨v u, access .rfl a, b⟩
  refine search_vec_scalar_root P s (fun u => f (v u))
    (fun _ e _ h => score e _ (access e h)) t ?_ ?_
  · intro _ p
    have : Ev (‖t‖ ≤ ‖x‖) :=
      filter_all _ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ij =>
        (CoordSpace.le _ _).trans (norm_le_pi_norm ..)
    ugrow [this, bound p]
  · exact root.congr (here_all congrArg f (funext fun i => (unpack_coord (x i)).symm))

theorem search_vec (P : Plan)
    (size : Here W (L.n ≤ P.base ^ 5))
    (f : Slice ((ι → E) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → E),
      VecAccess P U L x → Comp P U (f x))
    (x : Slice (ι → E)) (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Family (ι → E),
      ‖y - x‖ ≺[P.poly] 1 → f y ≺[P.poly] 1) :
    ∃ y : Slice (ι → E), VecAccess P W L y ∧ Neglig P W (f y) := by
  exact search_vec_root P size f score x bound (.of fun pt => test pt x (by simp; ugrow []))

theorem VecAccess.of_root [∀ [p : UIdx] [Query p], Nonempty ι]
    (P : Plan) (count : Runs P W L.n) (size : Here W (L.n ≤ P.base ^ 5))
    (f : Slice ((ι → E) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → E),
      VecAccess P U L x → Comp P U (f x))
    {x : Slice (ι → E)} (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (root : Neglig P W (f x))
    (test : ∀ [Point], Active W → ∀ y : Family (ι → E), ‖y‖ ≲[P.poly] 1 →
      f y ≺[P.poly] 1 → ‖y - x‖ ≺[P.poly] 1) :
    VecAccess P W L x := by
  obtain ⟨y, a, b⟩ := search_vec_root P size f score x bound root
  have hb := a.modest_norm count
  refine a.close fun p => ?_
  have d := test p y (hb.bound p) (b.strict p)
  simpa only [norm_sub_rev] using d

theorem VecAccess.of_residual [∀ [p : UIdx] [Query p], Nonempty ι]
    (P : Plan) (count : Runs P W L.n) (size : Here W (L.n ≤ P.base ^ 5))
    (f : Slice ((ι → E) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Slice (ι → E),
      VecAccess P U L x → Comp P U (f x))
    {x : Slice (ι → E)} (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Family (ι → E), ‖y‖ ≲[P.poly] 1 →
      (‖y - x‖ ≺[P.poly] 1 ↔ f y ≺[P.poly] 1)) :
    VecAccess P W L x := by
  exact .of_root P count size f score bound
    (.of fun p => (test p x (bound p)).mp (by simp; ugrow []))
    (fun p y h => (test p y h).mpr)

/-- Sequence access, at computable indices (including indices outside a
designated interval). -/
def SeqAccess (P : Plan) (W : Work) (x : Var (ℕ → E)) : Prop :=
  ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Comp P U (i : Var ℝ) → Comp P U (x i)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CoordSpace E] in
theorem SeqAccess.mono {x : Var (ℕ → E)} (h : SeqAccess P W x) (e : U ⊒[P] W) :
    SeqAccess P U x :=
  fun _ d => h (d.trans e)

theorem search_seq (P : Plan)
    {n : Var ℕ} (count : Runs P W n) (size : Here W (n < P.base ^ 5))
    (f : Var ((ℕ → E) → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var (ℕ → E),
      SeqAccess P U x → Here U (∀ i, n ≤ i → x i = 0) → Comp P U (f x))
    (x : Var (ℕ → E))
    (bound : ∀ [Point], Active W → ∀ i : Hy ℕ, ‖x i‖ ≲[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Hy (ℕ → E),
      Ev (∀ i, n ≤ i → y i = 0) →
      (∀ i : Hy ℕ, Ev (i < n) → ‖y i - x i‖ ≺[P.poly] 1) →
      f y ≺[P.poly] 1) :
    ∃ y : Var (ℕ → E), SeqAccess P W y ∧ Here W (∀ i, n ≤ i → y i = 0) ∧
      Neglig P W (f y) := by
  let J : Slice (Listing (Fin (n + 1))) := Listing.fin _
  let z : Slice ((Fin (n + 1) → E) → ℕ → E) :=
    fun v i => if i < n then v (J.ofNat i) else 0
  have pad : Across (∀ v i, n ≤ i → z v i = 0) :=
    filter_all _ => fun _ _ hi => ite_eq_right (not_lt_of_ge hi)
  have seq {U} (e : U ⊒[P] W) {v : Slice (Fin (n + 1) → E)}
      (a : VecAccess P U J v) : SeqAccess P U (z v) := by
    intro V d i ci
    have r := ci.safe.run
    apply Comp.branch (P := P) (r.lt (count.mono (d.trans e)))
    · refine (a ((Ref.cut _).trans d) (J.ofNat i) ?_).congr
        (here_all (ite_eq_left ¿(here_cut _)).symm)
      exact (r.mono (.cut _)).rank_ofNat (here_all Nat.lt_succ_of_lt ¿(here_cut _))
    · exact Comp.zero.congr (here_all (ite_eq_right ¿(here_cut _)).symm)
  let t : Slice (Fin (n + 1) → E) := fun i => x i.val
  suffices ∃ v : Slice (Fin (n + 1) → E), VecAccess P W J v ∧ Neglig P W (f (z v)) by
    obtain ⟨v, a, b⟩ := this
    exact ⟨z v, seq .rfl a, here_all (¡pad) v, b⟩
  refine search_vec P size (fun v => f (z v))
    (fun _ e v a => score e _ (seq e a) (here_all (¡pad) v)) t ?_ ?_
  · intro _ p
    have : Ev (∃ i, ‖t‖ ≤ ‖x i‖) := filter_all _ => by
      obtain ⟨j, e⟩ := Finite.exists_max (fun j => ‖t j‖)
      exact ⟨j.val, (pi_norm_le_iff_of_nonempty t).mpr e⟩
    obtain ⟨i, b⟩ := ev_exists.mp this
    ugrow [b, bound p i]
  · intro _ p u d
    apply test p _ (filter_all _ => (¡pad) u)
    intro i hi
    have : Ev (‖z u i - x i‖ ≤ ‖u - t‖) :=
      filter_all _ => by
        have eq : t (J.ofNat i) = x i :=
          congrArg x (J.rank_ofNat (Nat.lt_succ_of_lt ¡hi))
        dsimp only [z] at *
        rw [ite_eq_left ¡hi, ← eq]
        exact norm_le_pi_norm (u - t) _
    ugrow [this, d]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
