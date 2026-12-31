module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

/-!
# Between box and classical formulations

Also:

* Residual forcing estimates for constant and classical centers.
* `classical_diff`: turn Sobolev smallness of a difference into classical
  smallness. Uses `QSol.classical_small` on the equation for the difference.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Set Filter
open scoped Accelerate FastAdditive

variable {ι : Type} [Fintype ι] {n : ℕ} {M r : ℝ}

/-! ## Translation -/

section
variable {m : ℕ} (B : Box ι m M r)
variable {y : ℝ → Y ι} {f u : X 4 → ι → ℝ}

@[expose] def src (f : X 4 → ι → ℝ) := fun t => lift (slice f t)

omit [Fintype ι] in
lemma src_sub (f g : X 4 → ι → ℝ) : src f - src g = src (f-g) :=
  funext fun _ => lift_sub.symm

lemma src_bound {I} {e} (p : HPath m I (slice f))
    (h : ∀ t ∈ I, Torus.hnorm m (slice f t) ≤ e) :
    YBound (m+1) I (src f) e :=
  ⟨lift_path p, fun t ht => ynorm_lift.trans_le (h t ht)⟩

private lemma acc (t x) :
    B.Q.spatial t (y t) x = (B.rhs y y t).2 x + (B.low y t).2 x := rfl

private lemma pde_iff : B.PDE y y (B.low y + src f) ↔
    ∀ t ∈ B.I.set, ∀ x, B.Q.pairEq f y B.I.set t x := by
  unfold Box.PDE QSym.pairEq
  refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun x => ?_
  rw [derivWithin_prod_iff, acc, Pi.add_apply, ← add_assoc]
  refine and_congr ?_ Iff.rfl
  change HasDerivWithinAt _ (((y t).2 x + 0) + 0) _ _ ↔ _
  rw [add_zero, add_zero]; rfl

lemma from_sol (hu : QSol n B.I.set B.Q f u) :
    B.PDE (ydata u) (ydata u) (B.low (ydata u) + src f) :=
  (pde_iff B).mpr (fun _ ht x => hu.pairEq ht x)

lemma moves_sol {I : Win} {Q : QEq ι} (hu : QSol n I.set Q f u) : Moves I (ydata u) :=
  .inl (fun _ ht x => (hu.pairEq ht x).1)

private lemma rhs_path (h : Regime m M r) (py : YPath (m+1) B.I.set y)
    (hy : B.Admissible y) : YPath m B.I.set (B.rhs y y) := by
  have hm := h.level
  exact .mk' py.snd
    (act_path (by omega) ((principal_path h hy).lower (Nat.sub_le ..)) py)

lemma to_sol (h : Regime m M r) (py : YPath (m+1) B.I.set y) (hy : B.Admissible y)
    (eq : B.PDE y y (B.low y + src f)) (hf : HPath m B.I.set (slice f)) :
    ∃ u, QSol (m+1) B.I.set B.Q f u ∧ EqOn (ydata u) y B.I.set := by
  have hm := h.level
  refine exists_qSol_of_pairEq B.I.lt (by omega) py ((pde_iff B).mp eq) ?_
  simp_rw [acc]
  have pl := low_path h le_rfl (Nat.le_succ m) Subset.rfl hy.path hy.inside
  have cf : ContinuousOn f (slab B.I.set) := by
    simpa [slice, X.cons_tail] using hf.continuousOn (by omega)
  exact (((rhs_path B h py hy).snd.continuousOn (by omega)).add
    (pl.snd.continuousOn (by omega))).add cf

variable (ι) in
/-- If center is constant, pay a bounded forcing at level m.
Both rows are needed since center needn't be kinematically compatible. -/
lemma residual (h : Regime m M r) :
    ∃ C > 0, ∀ {B : Box ι m M r} {d}, B.c = (fun _ => d) →
      YBound (m+1) B.I.set B.c M →
      ∃ g, YBound m B.I.set g C ∧ B.PDE B.c B.c (B.low B.c + g) := by
  have hm := h.level
  have := h.pos
  obtain ⟨C, c, u⟩ := principal_bound ι h
  obtain ⟨A, a, v⟩ := act_bound ι (show 3 ≤ m by omega)
  obtain ⟨G, g, w⟩ := growth ι h le_rfl (Nat.le_succ m)
  refine ⟨max M (A*C*M) + G*(1+M), by positivity, ?_⟩
  intro B d eq bc
  have hc := center_ok B h
  have pc := bc.path
  have pr := rhs_path B h pc hc
  have pl := low_path h le_rfl (Nat.le_succ m) Subset.rfl hc.path hc.inside
  refine ⟨_, ⟨(pr.add pl).neg, fun t ht => ?_⟩, fun t ht x => ?_⟩
  · rw [Pi.neg_apply, ((pr.add pl).has t ht).ynorm_neg]
    refine ((pr.has t ht).ynorm_add_le (pl.has t ht)).trans (add_le_add ?_ ?_)
    · have bt := bc.le t ht
      exact max_le_max ((le_max_right ..).trans bt)
        (v ((u hc t ht).lower (Nat.cast_le.mpr (Nat.sub_le ..))) (pc.has t ht) bt).le
    · exact (w (hc.inside t ht) (hc.path.has t ht)).2.trans
        (mul_le_mul_of_nonneg_left (by gcongr; exact B.center.le t ht) g.le)
  · rw [Pi.add_apply, Pi.neg_apply, Pi.add_apply, ← add_assoc, add_neg_cancel, eq]
    exact hasDerivWithinAt_const ..

lemma enlarge {Q : QEq ι} {I y M'} (ht : QTube n I Q y r M) (le : M ≤ M') :
    QTube n I Q y r M' :=
  fun t h x z hz => (ht t h x z hz).mono le

end

/-- Residual of a classical reference field. Path regularity of the
spatial part follows again from the principal action and composition
estimates. -/
lemma residual_path (h : Regime n M r) (B : Box ι n M r)
    {v g} (hc : B.c = ydata v)
    (sol : QSol (n+2) B.I.set B.Q g v)
    (hv : COn ↑(n+2 : ℕ) v (slab B.I.set)) :
    HPath n B.I.set (slice g) := by
  have hn := h.level
  have adm : B.Admissible (ydata v) := by
    rw [← hc]
    exact center_ok B h
  have pp := act_path (k := n+1) (by omega) (principal_path h adm) sol.path
  have lp := low_path h (Nat.le_succ n) le_rfl Subset.rfl
    (sol.path.lower (Nat.le_succ _)) adm.inside
  have tt : HPath n B.I.set (slice (pd 0 (pd 0 v))) :=
    hPath_slice (fun x hx => (hv x hx).pds [0, 0] (by simp)) (per_slice_pd
      (uniqueDiffOn_Icc B.I.lt) (fun x hx => (sol.smooth x hx).pd 0 (by decide))
      (fun t ht => (sol.path.has t ht).2.per) 0)
  refine (tt.sub (pp.add lp.snd)).congr (fun t ht => funext (fun x => ?_))
  have hx : X.cons t x ∈ slab B.I.set := by simpa [slab]
  change g (X.cons t x) = pds [0, 0] v (X.cons t x) - B.Q.spatial t (ydata v t) x
  rw [sol.eqn _ hx, B.Q.spatial_ydata (sol.smooth _ hx), add_sub_cancel_left]

/-! ## Classical smallness

In the difference equation we have to account also for how
the principal term on the smoother background changes when
its coefficients change. Thus `background`: principal part
applied to v plus lower-order term, both evaluated at the shifted
jet. Reference is v; solution is u; solve here for u − v.
-/

private abbrev J (ι : Type) := Option (Fin 4) → ι → ℝ

variable (v : X 4 → ι → ℝ) (Q : QEq ι)

private def wp (p : X 4 × (ι → ℝ)) := Q.wp (p.1, p.2 + v p.1)

private def background (p : X 4 × J ι) :=
  (wp v Q (p.1, p.2 none)).acc v p.1 + Q.low (p.1, p.2 + jet v (pd 0 v) p.1)

private def shift (h : X 4 → ι → ℝ) : QEq ι where
  wp := wp v Q
  low p := background v Q p - background v Q (p.1, 0) + h p.1

variable {v Q} {u f g : X 4 → ι → ℝ} {I : Set ℝ}

private lemma data_eq (hu : QSol n I Q f u) (hv : QSol (n+1) I Q g v)
    {t} (ht : t ∈ I) :
    ydata (u-v) t = ydata u t - ydata v t := by
  refine Prod.ext rfl (funext fun x => ?_)
  have hx : X.cons t x ∈ slab I := by simpa [slab]
  exact pd_sub 0 ((hu.smooth _ hx).diff (by decide)) ((hv.smooth _ hx).diff (by decide))

private lemma solve_shift (hu : QSol n I Q f u) (hv : QSol (n+1) I Q g v) :
    QSol n I (shift v Q (f-g)) 0 (u-v) := by
  refine ⟨fun x hx => (hu.smooth x hx).sub (hv.smooth x hx), ?_,
    (hu.path.sub (hv.path.lower (Nat.le_succ _))).congr (fun _ ht => data_eq hu hv ht)⟩
  intro x hx
  have su := hu.smooth _ hx
  have sv := hv.smooth _ hx
  let a := jet (u-v) (pd 0 (u-v)) x
  have ja : a + jet v (pd 0 v) x = jet u (pd 0 u) x := by
    have eq i : pd i (u-v) x + pd i v x = pd i u x :=
      (eq_sub_iff_add_eq).mp (pd_sub i (su.diff (by decide)) (sv.diff (by decide)))
    funext i
    cases i with
    | none => exact sub_add_cancel ..
    | some i => exact Fin.cases (eq 0) (fun j => eq j.succ) i
  have wp₁ : wp v Q (x, a none) = Q.wp (x, u x) :=
    congrArg (fun z => Q.wp (x, z)) (sub_add_cancel (u x) (v x))
  have bg : background v Q (x, a) =
      (Q.wp (x, u x)).acc v x + Q.low (x, jet u (pd 0 u) x) := by
    unfold background; rw [wp₁, ja]
  have bg₀ : background v Q (x, 0) = Q.acc v x := by
    simp only [background, wp, Pi.zero_apply, zero_add]
    rfl
  change _ = (wp v Q (x, a none)).acc (u-v) x +
    (background v Q (x, a) - background v Q (x, 0) + (f x - g x)) + 0
  refine (pds_sub [0, 0] su sv).trans ?_
  rw [hu.eqn _ hx, hv.eqn _ hx, wp₁, WP.acc_sub _ su sv, bg, bg₀]
  have e : Q.acc u x = (Q.wp (x, u x)).acc u x + Q.low (x, jet u (pd 0 u) x) := rfl
  rw [e]; abel

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma pre {x : X 4} {v : X 4 → F} (h : JetBound n v x M) (z : E) :
    JetBound n (fun p => v p.1) (x, z) M := by
  let l := ContinuousLinearMap.fst ℝ (X 4) E
  have b : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one (fun p => by
    rw [one_mul]; exact le_max_left ‖p.1‖ ‖p.2‖)
  exact JetBound.precomp h b

private def cost (n : ℕ) (M : ℝ) := n.factorial * M * (max 1 (1+M)) ^ n

/-- Vertical translation of the coefficient functions. Also translate the
base point to avoid any bound on x in `JetBound.comp`. -/
private lemma vertical {x : X 4} {z : E} {v : X 4 → E} {Q : X 4 × E → F}
    (h : JetBound n v x M) (q : JetBound n Q (x, z+v x) M) :
    JetBound n (fun p => Q (p.1, p.2+v p.1)) (x, z) (cost n M) := by
  let d := (x, z)
  have id : JetBound n (fun p => p + -d) d 1 :=
    (show JetBound n (fun p => p) (d + -d) 1 by simpa using JetBound.id n (d + -d)).translate
  let map := (fun p => p + -d) + fun p => (0, v p.1)
  have eq p : map p + d = (p.1, p.2+v p.1) := by
    unfold map; rw [Pi.add_apply, add_right_comm, add_assoc p, neg_add_cancel, add_zero]
    exact Prod.ext (add_zero _) rfl
  have jm : JetBound n map d (1+M) :=
    id.add (((JetBound.zero n d).mono h.nonneg).prodMk (pre h z))
  have jq : JetBound n Q (map d + d) M := by rw [eq]; exact q
  simpa only [Function.comp_def, eq, cost] using jq.translate.comp jm

end

private lemma jet_v {x} (h : JetBound (n+2) v x M) :
    JetBound n (jet v (pd 0 v)) x M := by
  refine .pi h.nonneg ?_
  intro i; cases i with
  | none => exact h.lower (by omega)
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.pd 0 (by omega)
    · exact h.pd j.succ (by omega)

/-- Coefficient (and hyperbolicity) bounds after shifting.
This is where we pay for higher classical regularity of the reference. -/
private lemma shift_bound (ι) [Fintype ι] (n : ℕ) (M : ℝ) :
    ∃ N, ∀ {Q : QEq ι} {v f x z}, JetBound (n+2) v x M → JetBound n f x 1 →
      QBound n Q x (z + jet v (pd 0 v) x) M → QBound n Q x (jet v (pd 0 v) x) M →
      QBound n (shift v Q f) x z N := by
  let P := Cauchy.principal (ι → ℝ)
  let A := cost n M
  let R := ‖P‖ * (2 ^ n * A * M) + A
  let N := max (max A M) (R+R+1)
  refine ⟨N, ?_⟩
  intro Q v f x z h hf q q₀

  let D := fun x i j => pds [(i : Fin 3).succ, j] v x
  have jd : JetBound n D x M := JetBound.pi h.nonneg
    (fun i => .pi h.nonneg fun j => h.pds [i.succ, j] le_rfl)
  have lo := h.lower (show n ≤ n+2 by omega)
  have bg (y : J ι) (b : QBound n Q x (y + jet v (pd 0 v) x) M) :
      JetBound n (background v Q) (x, y) R := by
    let l : X 4 × J ι →L[ℝ] X 4 × (ι → ℝ) :=
      .prod (.fst ..) ((ContinuousLinearMap.proj none).comp (.snd ..))
    have l1 : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one fun p => by
      rw [one_mul]
      exact max_le_max le_rfl (norm_le_pi_norm p.2 none)
    have j : JetBound n (wp v Q) (l (x, y)) A := vertical lo b.wp
    exact ((j.precomp l1).bilin (pre jd y) P).add (vertical (jet_v h) b.low)

  let l : X 4 × J ι →L[ℝ] X 4 × J ι := (.prod (.fst ..) 0)
  have l1 : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one fun p => by
    rw [one_mul]
    change max ‖p.1‖ ‖(0 : J ι)‖ ≤ _
    rw [norm_zero, Prod.norm_def]
    exact max_le_max le_rfl (norm_nonneg _)
  have bg₀ : JetBound n (background v Q) (l (x, z)) R := bg 0 (by rwa [zero_add])

  have bigger : QBound n Q x (z + jet v (pd 0 v) x) N :=
    q.mono ((le_max_right A M).trans (le_max_left ..))
  have jp : JetBound n (wp v Q) (x, z none) A := vertical lo q.wp
  exact ⟨jp.mono ((le_max_left A M).trans (le_max_left ..)),
    (((bg z q).sub (bg₀.precomp l1)).add (pre hf z)).mono (le_max_right ..),
    bigger.good, bigger.elliptic⟩

/-- Upgrade the difference estimate to spacetime derivative bounds. -/
lemma classical_diff (ι) [Fintype ι] {n : ℕ} (hn : 10 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ {a b} (_ : a < b)
      {Q : QEq ι} {f g u v}
      (_ : QSol n (Icc a b) Q f u) (_ : QSol (n+1) (Icc a b) Q g v)
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n+1) v x M)
      {r} (_ : QTube n (Icc a b) Q (ydata v) r M)
      (_ : ∀ t ∈ Icc a b, ∀ x, ‖(ydata u t).jet x - (ydata v t).jet x‖ ≤ r)
      {e} (_ : e ≤ 1)
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-1) (f-g) x e)
      (_ : ∀ t ∈ Icc a b, ynorm n (ydata u t - ydata v t) ≤ e),
    ∀ x ∈ slab (Ioo a b), JetBound (n-3) (u-v) x (C * e) := by
  obtain ⟨N, j⟩ := shift_bound ι (n-1) M
  obtain ⟨C, c, small⟩ := QSol.classical_small ι (by omega : 6 ≤ n) N
  refine ⟨C, c, ?_⟩
  intro a b ab Q f g u v hu hv jb r tube near e he je bd
  let S := shift v Q (f-g)

  -- The shifted coefficient bounds are needed along a segment.
  have seg t (ht : t ∈ Icc a b) x z (hz : z ∈ segment ℝ 0 ((ydata (u-v) t).jet x)) :
      QBound (n-1) S (X.cons t x) z N := by
    have hx : X.cons t x ∈ slab (Icc a b) := by simpa [slab]
    have hr := (norm_nonneg _).trans (near t ht x)
    rw [data_eq hu hv ht, (hu.path.has t ht).jet_sub ((hv.path.has t ht).lower (Nat.le_succ n))
      (by omega)] at hz
    have ball : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp
      ((convex_closedBall ..).segment_subset (Metric.mem_closedBall_self hr)
        (mem_closedBall_zero_iff.mpr (near t ht x)) hz)
    refine j (by rw [show n-1+2 = n+1 by omega]; exact jb _ hx) ((je _ hx).mono he) ?_ ?_
    · exact (tube t ht x _ (by rwa [jet_ydata ((hv.smooth _ hx).diff (by decide)),
        add_sub_cancel_right])).lower (Nat.sub_le ..)
    · exact (tube t ht x _ (by rwa [jet_ydata ((hv.smooth _ hx).diff (by decide)),
        sub_self, norm_zero])).lower (Nat.sub_le ..)

  have low : (fun x => S.low (x, 0)) = f-g := by funext x; simp [S, shift]
  obtain ⟨w, -, eq, bw⟩ := small ab (solve_shift hu hv) seg he
    (fun x hx => by rw [low]; exact (je x hx).lower (by omega))
    (fun t ht => by rw [data_eq hu hv ht]; exact bd t ht)

  -- Interior: no issue of which extension to take.
  intro x hx
  refine (bw x (Ioo_subset_Icc_self hx)).congr ?_
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually (Icc_mem_nhds hx.1 hx.2)]
    with y hy
  rw [← X.cons_tail y]
  exact congrArg (fun p => p.1 y.tail) (eq hy).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
