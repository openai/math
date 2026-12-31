module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.Backend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI

/-!
# Conormal paths

Internal to the proof of the theorem of `K.Pair`.

For the chirp averaging argument we'll need a calculus for
kernels along paths. In the terminology of ADS bchirp we
could have a whole forest of such conormal operations, with
various chirp charges, etc. We'll subject the computation
to a tightly controlled normal form as we go:

* Have two exposed endpoints.
* Maintain a single path connecting them.
* Concentrate chirp charge on these endpoints.

Here we'll introduce these paths (without charge), and give
them a convenient algebra. In particular we'll do the
geometric manipulations to reorder into a single path after
concatenating edges or multiplying in a second path. We'll
get to charges later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Throughout these internals we work in the same fixed context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
namespace Backend
open ZoomCalc Hull

variable [Zoom]
open Context
variable [Context]
variable [HullTheory] [SepTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
open Mode

/-- Exact paths with a mode and a flag `tight`. Indices:
degree, first lane, number of steps (nonterminal edges).

There are attachments at each point of the path. Edges leading
to internal points satisfy guard conditions. The path gets
strictly narrowed at each step. The mode governs the final
edge and attachment at the tip: in soft mode, the tip
interactions are restricted (to slope-only). With `tight`
true we require the final edge saturated.
-/
inductive Path (m : Mode) (tight : Prop) : Deg → Lane → ℕ → Mat → Prop
  | direct {d e D f K g} :
      Petal d f → Shell m D K → Tip m e g →
      D.p ≤ A → (tight → A ≤ D.p) →
      Path m tight (d+e) D 0 (L f * K * R g)
  | step {d e D E n f K g M} :
      Petal d f → Shell hard D K → Gate D g →
      Path m tight e E n M → D.p < E.p →
      Path m tight (d+e) D (n+1) (L f * (K * R g ⋄ M))

/-- Class with no particular length or scale. -/
abbrev Thread (m : Mode) (t : Prop) (d : Deg) :=
  Hull (fun M => ∃ D n, Path m t d D n M)

/-- A length-restricted class. -/
abbrev Short (m : Mode) (t : Prop) (d : Deg) (l : ℕ) :=
  Hull (fun M => ∃ D n, n ≤ l ∧ Path m t d D n M)

variable {m : Mode} {t u v : Prop} {d d' e e' : Deg} {p : ℝ}
variable {D E : Lane} {n l : ℕ} {M N : Mat} {f g : Vec}

namespace Path

theorem small (a : Path m t d D n M) : D.p ≤ A := by
  induction a with
  | direct _ _ _ h => exact h
  | step _ _ _ _ l ih => exact l.le.trans ih

theorem good (a : Path m t d D n M) : Good M := by
  induction a with
  | direct hf k hg => exact ((k.band.mul' (good_L hf.good)).mul (good_R hg.good)).good
  | step hf k hg _ _ ih =>
    exact (normal_mul (good_L hf.good)).good
      ((k.band.mul (good_R hg.good)).chain_left.good ih)

theorem thread (a : Path m t d D n M) : Thread m t d M :=
  Hull.mem ⟨_, _, a⟩ a.good

theorem short (a : Path m t d D n M) (le : n ≤ l) : Short m t d l M :=
  Hull.mem ⟨_, _, le, a⟩ a.good

theorem fits (a : Path m t d D n M) :
    ∀ {i z v}, M i (z,v) ≠ 0 → Fits D (v-z.2) := by
  induction a with
  | direct _ k =>
    exact fun hn => k.support (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  | step _ k _ _ l ih =>
    intro i z v hn
    obtain ⟨x, hx, hy⟩ := chain_witness (right_ne_zero_of_mul hn)
    rw [← sub_add_sub_cancel v x, add_comm]
    exact (k.support (left_ne_zero_of_mul hx)).add ((ih hy).price.high l)

theorem band (a : Path m t d D n M) : Band D.p M :=
  ⟨a.good, fun hn => (a.fits hn).price⟩

theorem smooth (a : Path m t d D n M) : Smooth (w D.p) M := by
  induction a with
  | direct hf k hg => exact (hf.smooth_l.mul k.ball.smooth).mul hg.petal.smooth_r
  | step hf k hg b _ ih =>
    exact hf.smooth_l.mul ((k.ball.smooth.mul hg.petal.smooth_r).chain ih
      (k.band.mul (good_R hg.good)) b.good)

theorem uniform (a : Path m t d D n M) (i) : UniformZ Sat (M i) :=
  ⟨a.good _, a.smooth.hol (P_far.trans far_sat) (w_mono a.small) i⟩

theorem far (a : Path m t d D n M) (lt : D.p < A) (i) : UniformZ Far (M i) :=
  ⟨a.good _, a.smooth.hol P_far ((w_far lt).le.trans (add_le_add lt.le le_rfl)) i⟩

theorem cusp (a : Path m t d D n M) (hp : A ≤ D.p) : Cusp A d M := by
  cases a with
  | direct hf k hg h =>
    rw [le_antisymm hp h]
    rw [mul_comm (L _)]
    apply Cusp.right _ hp hg.petal
    simpa only [zero_add] using (k.ball.cusp hp).left hf
  | step _ _ _ b l => exact (l.not_ge (b.small.trans hp)).elim

/-! ### Simple path operations -/

theorem weaken (a : Path m t d D n M) (h : u → t) : Path m u d D n M := by
  induction a with
  | direct f k g s j => exact .direct f k g s (fun b => j (h b))
  | step f k g _ l ih => exact .step f k g ih l

theorem toHard (a : Path m t d D n M) : Path hard t d D n M := by
  induction a with
  | direct f k g s j => exact .direct f k.promote g.toHard s j
  | step f k g _ l ih => exact .step f k g ih l

theorem left (a : Path m t d D n M) (hf : Petal e f) :
    Path m t (e+d) D n (L f * M) := by
  cases a with
  | direct x k y s j =>
    rw [← add_assoc, ← mul_assoc, ← mul_assoc, ← L_mul]
    exact .direct (hf.mul x) k y s j
  | step x k y b l =>
    rw [← add_assoc, ← mul_assoc, ← L_mul]
    exact .step (hf.mul x) k y b l

theorem coeff (a : Path m t d D n M) (hf : Petal 0 f) :
    Path m t d D n (L f * M) := zero_add d ▸ a.left hf

theorem right (a : Path m t d D n M) (hf : Tip m e f) :
    Path m t (d+e) D n (M * R f) := by
  induction a with
  | direct x k y s j =>
    rw [add_assoc, mul_assoc, ← R_mul]
    exact .direct x k (y.mul hf) s j
  | step x k y _ l ih =>
    rw [add_assoc, mul_assoc, ← chain_R]
    exact .step x k y ih l

theorem modulate (a : Path m t d D n M) {J} (j : Modulation m D.p J) :
    Path m t d D n (M * J) := by
  induction a with
  | direct x k y s g =>
    rw [mul_right_comm, mul_assoc _ _ J]
    exact .direct x (k.fold j.shaped) y s g
  | step x k y _ l ih =>
    rw [mul_assoc, j.char.chain, mul_right_comm _ (R _) J]
    exact .step x (k.fold j.promote.shaped) y (ih (j.mono l.le)) l

theorem shaped (a : Path m t d D n M) (k : Shaped m D.p N) :
    Thread m t d (M*N) :=
  (separate k).map (normal_mul a.good) (fun _ j _ => (a.modulate j).thread)

end Path

namespace Thread

theorem uniform (a : Thread m t d M) : ∀ i, UniformZ Sat (M i) := by
  refine a.elim (stable_uniform _) ?_
  rintro _ ⟨_, _, b⟩ _; exact b.uniform

theorem weaken (a : Thread m t d M) (h : u → t) : Thread m u d M := by
  refine a.mono ?_
  rintro _ ⟨_, _, b⟩; exact ⟨_, _, b.weaken h⟩

theorem toHard (a : Thread m t d M) : Thread hard t d M := by
  refine a.mono ?_
  rintro _ ⟨_, _, b⟩; exact ⟨_, _, b.toHard⟩

theorem left (a : Thread m t d M) (hf : Petal e f) :
    Thread m t (e+d) (L f * M) := by
  refine a.map (normal_mul (good_L hf.good)) ?_
  rintro _ ⟨_, _, b⟩ _; exact (b.left hf).thread

theorem coeff (a : Thread m t d M) (hf : Petal 0 f) :
    Thread m t d (L f * M) :=
  zero_add d ▸ a.left hf

theorem right (a : Thread m t d M) (hf : Tip m e f) :
    Thread m t (d+e) (M * R f) := by
  refine a.map (normal_mul' (good_R hf.good)) ?_
  rintro _ ⟨_, _, b⟩ _; exact (b.right hf).thread

theorem shell (k : Shell m D M) (s : D.p ≤ A) (j : t → A ≤ D.p) :
    Thread m t 0 M := by
  simpa only [L_one, R_one, one_mul, mul_one, zero_add] using
    (Path.direct Petal.one k Tip.one s j).thread

theorem one : Thread m False 0 1 := by
  refine fill.bind ?_
  rintro _ ⟨D, s, k⟩ _; exact shell (k.castMode m) s False.elim

theorem of_left (hf : Petal d f) : Thread m False d (L f) := by
  simpa only [add_zero, mul_one] using (one (m := m)).left hf

theorem of_right (hf : Tip m d f) : Thread m False d (R f) := by
  simpa only [zero_add, one_mul] using one.right hf

end Thread

theorem Cusp.thread (a : Cusp A d M) : Thread m t d M := by
  refine a.bind ?_
  rintro _ ⟨_, _, hf, b, rfl⟩ _
  exact add_zero d ▸ (Thread.shell (D := ⟨A,.plus⟩) ((b.shell le_rfl).castMode m)
    le_rfl (fun _ => le_rfl)).left hf

theorem Short.thread (a : Short m t d l M) : Thread m t d M := by
  refine a.bind ?_
  rintro _ ⟨_, _, _, b⟩ _; exact b.thread

theorem Short.left (a : Short m t d n M) (hf : Petal e f) (le : n ≤ l) :
    Short m t (e+d) l (L f * M) := by
  refine a.map (normal_mul (good_L hf.good)) ?_
  rintro _ ⟨_, _, s, b⟩ _; exact (b.left hf).short (s.trans le)

/-! ## Prepending a step

This will cost us at most one in the length. If the new edge
is wider, we're done. Else we rotate the head edge through it,
getting a new combined edge, and repeat inductively.
-/

variable {I : Lane} {W : Mat} {w₀ : Vec}

namespace Path

/-- Petal left after a rotation. -/
theorem rotated (s : Shell hard I W) (g : Gate I w₀) (hf : Petal d f) {J}
    (j : Modulation m p J) (l : p ≤ I.p) :
    Petal d (row (W * R w₀ * R f * J)) := by
  rw [mul_assoc W, ← R_mul, mul_right_comm]
  exact hf.edge (s.fold (j.promote.mono l).shaped) g

theorem prepend (a : Path m t d D n M) (s : Shell hard I W) (g : Gate I w₀) :
    Short m t d (n+1) (W * R w₀ ⋄ M) := by
  induction n using Nat.strong_induction_on generalizing d D M I W w₀ with
  | h n ih =>
    rcases lt_or_ge I.p D.p with lt|le
    · simpa only [zero_add, L_one, one_mul] using (step Petal.one s g a lt).short le_rfl
    have b := s.band.mul (good_R g.good)
    cases a with
    | direct x k y sm j =>
      rw [chain_R, ← R_chain]
      refine rotate Hull.stable ((b.mul (good_R x.good)).mono le) k.ball sm y.good
        (fun F l sm _ _ _ _ _ _ _ =>
          ⟨1, fun _ _ _ _ _ _ _ _ => rfl, fun _ => .const _, fun J K r v => ?_⟩)
      rw [one_mul]
      exact (direct (rotated s g x r le) v y sm
        (fun t => (j t).trans l)).short (Nat.zero_le _)
    | @step d e _ E l f K h N x k y tail lt =>
      have bw := b.mul (good_R x.good)
      have far := lt.trans_le tail.small
      rw [← R_chain,
        ← chain_assoc bw ((normal_mul k.good).good (good_R y.good)) tail.band,
        chain_R]
      refine (rotate (stable_good.comap Hull.stable tail.band.chain_right)
        (bw.mono le) k.ball far.le y.good ?_).2
      intro F _ _ i z w v hn hk fit
      obtain ⟨u, gate, cover⟩ := Gate.covers
        (s.support (left_ne_zero_of_mul (left_ne_zero_of_mul hn))) (k.support hk)
        fit far g y
      refine ⟨u, fun _ _ _ _ hw hk hh _ =>
        cover _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hw)) hh (k.support hk),
        gate.good, fun J K' r sk => ?_⟩
      have p := rotated s g x r le
      refine ⟨((sk.band.mul' (good_L p.good)).mul
        (good_R (gate.petal.coeff y.petal).good)).good, ?_⟩
      rw [R_mul, ← mul_assoc, R_chain, mul_assoc, L_chain]
      exact (ih l (Nat.lt_succ_self _) (tail.coeff y.petal) sk gate).left p (Nat.le_succ _)

end Path

theorem Thread.prepend (a : Thread m t d M) (s : Shell hard I W) (g : Gate I w₀) :
    Thread m t d (W * R w₀ ⋄ M) := by
  refine a.map (s.band.mul (good_R g.good)).chain_left ?_
  rintro _ ⟨_, _, b⟩ _; exact (b.prepend s g).thread

theorem Thread.prepend_tiny (a : Thread m t d M) (s : Ball hard p W) (hp : A ≤ p) :
    Thread m t d (W ⋄ M) := by
  simpa only [R_one, mul_one] using
    a.prepend (I := ⟨p,.plus⟩) (s.shell hp) (.tiny hp)

/-! ## Appending an edge

On the right we have more restrictions for moves. In particular
if we're in hard mode or we want to maintain tight paths, we only
do this on tiny lengths.
-/

namespace Path

theorem tip_rotate (b : Ball m p W) (y : Tip m d g)
    (hp : m = hard → A ≤ p) {r} (le : r ≤ p)
    {J} (j : Modulation m r J) :
    Tip m d (row (W * R g * J)) := by
  rw [mul_right_comm]
  exact y.ball (b.fold (j.mono le).shaped) hp

theorem append (a : Path m t d D n M) (b : Ball m p W)
    (hp : m = hard → A ≤ p) (ht : t → A ≤ p) :
    Thread m t d (M ⋄ W) := by
  induction a with
  | step x k y tail _ ih =>
    rw [L_chain, chain_assoc (k.band.mul (good_R y.good)) tail.good b.band]
    exact (ih.prepend k y).left x
  | @direct d e D f K g x k y sm j =>
    rw [mul_assoc, L_chain]
    refine Thread.left ?_ x
    rcases le_total p D.p with l|l
    · refine rotate_plain Hull.stable ((k.band.mul (good_R y.good)).mono l)
        b (l.trans sm) (fun F le sm _ _ r sk => ?_)
      have v := tip_rotate k.ball y (fun h => (hp h).trans l) l r
      exact add_zero e ▸ (Thread.shell sk sm (fun t => (ht t).trans le)).left v.petal
    · rw [R_chain, mul_comm _ W, ← rev_rev (_ ⋄ _), rev_chain, rev_mul, rev_L]
      refine (rotate_plain (stable_good.comap Hull.stable normal_rev)
        ((b.rev.band.mul (good_R y.good)).mono l)
        k.rev.ball sm ?_).2
      intro F le sm J N r sk
      have v := tip_rotate b.rev y hp l r
      refine ⟨(sk.band.mul' (good_L v.good)).good, ?_⟩
      rw [rev_mul, rev_L, mul_comm]
      exact zero_add e ▸ (Thread.shell sk.rev sm (fun t => (j t).trans le)).right v

end Path

theorem Thread.append (a : Thread m t d M) (b : Ball m p W)
    (hp : m = hard → A ≤ p) (ht : t → A ≤ p) :
    Thread m t d (M ⋄ W) := by
  refine a.map b.band.chain_right ?_
  rintro _ ⟨_, _, c⟩ _; exact c.append b hp ht

/-! ## Products

In the nontrivial case of two step paths, they must have
the same first lane to get anything. Then we use `cross`.
Thus we can order the endpoints of the first two edges and
do a new prepend between them. Then multiplying paths from
the first endpoint on is inductive: we've removed two edges
to put in at most one.

We also keep track of tightness: if either path has to
finish at a saturated length, we get this for the output
as well.
-/

namespace Path

/-- Transport tightness. -/
theorem retight (a : Path m t d D n M) (h : u → t ∨ A ≤ D.p) :
    Path m u d D n M := by
  cases a with
  | direct x k y s j => exact direct x k y s (fun hu => (h hu).elim j id)
  | step x k y b l =>
    exact (step x k y b l).weaken (fun hu => (h hu).resolve_right (l.trans_le b.small).not_ge)

theorem direct_mul (x : Petal d f) (k : Shell m D M) (y : Tip m d' g)
    (j : t → A ≤ D.p)
    (b : Path m u e E n N) (le : D.p ≤ E.p) (h : v → t ∨ u) :
    Thread m v (d+d'+e) ((L f * M * R g)*N) := by
  have s (hv : v) : u ∨ A ≤ E.p :=
    (h hv).elim (fun a => .inr ((j a).trans le)) .inl
  rw [mul_right_comm, mul_assoc (L _), mul_comm M, add_right_comm]
  exact (((b.retight s).shaped (k.shaped.mono le)).left x).right y

def ProductBound (m : Mode) (k : ℕ) :=
  ∀ ⦃t u v d e D E n l M N⦄, n+l < k →
    Path m t d D n M → Path m u e E l N → (v → t ∨ u) →
    Thread m v (d+e) (M*N)

theorem aligned {k} (ih : ProductBound m k) (far : D.p < A)
    (x : Gate D f) (y : Gate D g)
    (a : Path m t d I n M) (b : Path m u e E l N)
    (lt : n+(l+1) < k) (h : v → t ∨ u) :
    Aligned hard D (L f*M) (L g*N) (Thread m v (d+e)) := by
  intro F eqn K P s sh
  rw [mul_assoc, ← R_chain, ← R_chain P]
  refine Thread.prepend ?_ s x
  refine (b.prepend sh (y.move far eqn)).map (normal_mul a.good) ?_
  rintro _ ⟨_, _, le, c⟩ _
  exact ih (lt_of_le_of_lt (Nat.add_le_add_left le _) lt) a c h

theorem product_bound (k) : ProductBound m k := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro t u v d e D E n l M N lt a b h
    by_cases z : M*N = 0
    · rw [z]; exact Hull.zero
    obtain ⟨i, y, w, nz⟩ : ∃ i y w, (M*N) i (y,w) ≠ 0 := by
      by_contra! c
      exact z (mat_ext fun _ _ => c _ _ _)
    have d := a.fits (left_ne_zero_of_mul nz)
    have e := b.fits (right_ne_zero_of_mul nz)
    have l := e.le d.price a.small
    have r := d.le e.price b.small
    cases a with
    | direct x s y _ j => exact direct_mul x s y j b l h
    | step x s y ta la =>
      cases b with
      | direct x' s' y' _ j =>
        rw [mul_comm, add_comm]
        exact direct_mul x' s' y' j (step x s y ta la) r (fun hv => (h hv).symm)
      | step x' s' y' tb lb =>
        have far := la.trans_le ta.small
        have side := side_eq (d.sign far) (e.sign (lb.trans_le tb.small))
        have eq : D = E := by
          cases D; cases E
          exact congr (congrArg Lane.mk (le_antisymm l r)) side
        subst E
        rw [mul_mul_mul_comm, ← L_mul, add_add_add_comm, R_chain, R_chain]
        refine Thread.left ?_ (x.mul x')
        refine cross Hull.stable far.le s s'
          (ta.band.mul' (good_L y.good)) (tb.band.mul' (good_L y'.good))
          (aligned ih far y y' ta tb (by omega) h) ?_
        rw [add_comm]
        exact aligned ih far y' y tb ta (by omega) (fun hv => (h hv).symm)

end Path

theorem Thread.product (a : Thread m t d M) (b : Thread m u e N) (h : v → t ∨ u) :
    Thread m v (d+e) (M*N) := by
  refine a.mul b ?_
  rintro _ _ ⟨_, _, a⟩ ⟨_, _, b⟩ _ _
  exact Path.product_bound _ (Nat.lt_succ_self _) a b h

/-! ## Tight threads

Why track tightness? For a tight path we're allowed to switch
modes at will, since for a saturated terminal edge we have
the cusp description of `K.Pair.Matrix`.

Furthermore an accessible one-point profile on the right
can be admitted even as a tight thread. This will be important
for using our algebra under limited propagation conditions.
-/

theorem Path.tight (a : Path m t d D n M) (ht : t) {m' : Mode} :
    Thread m' u d M := by
  induction a with
  | direct x k y s j => exact ((direct x k y s j).cusp (j ht)).thread
  | step x k y _ _ ih => exact (ih.prepend k y).left x

theorem Thread.tight (a : Thread m t d M) (ht : t) {m' : Mode} :
    Thread m' u d M := by
  refine a.bind ?_
  rintro _ ⟨_, _, b⟩ _; exact b.tight ht

theorem Thread.access (a : Petal d f) (b : q.Accessible f) : Thread m t d (R f) := by
  obtain ⟨K, k, row⟩ := mass A
  have cusp : Cusp A d (rev K * R f) := zero_add d ▸
    (Cusp.of_soft k.rev).right le_rfl a
  have eq : (1 : Mat) ⋄ rev K * R f = R f := by
    rw [chain_R, ← rev_one, ← rev_chain, chain_one, rev_L, row, R_one, one_mul]
  rw [← eq]
  refine fill.map cusp.band.chain_right ?_
  rintro W ⟨D, _, s⟩ _
  obtain ⟨g, guard, cover⟩ := b D.s
  obtain ⟨u, gate, near⟩ := (Gate.of_guard (D := D) guard).refill_near
  have save : L u * (rev K * R f) = rev K * R f := by
    apply mat_ext
    rintro i ⟨z,v⟩
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases hz : (rev K * R f) i (z,v) = 0
    · rw [hz, mul_zero]
    have ne := (cover i (z.1,v) (right_ne_zero_of_mul hz)).trans_ne one_ne_zero
    have h := (cusp.band.bound hz).sub_symm.high P_lt
    rw [show L u i (z,v) = 1 from near i _ ne z
        (High.pair (by rw [sub_self]; exact .zero) h), one_mul]
  rw [← save, ← R_chain]
  exact cusp.thread.prepend s.promote gate

/-! ## Taking the diagonal -/

def diag (M : Mat) : Vec := fun i z => M i (z,z.2)

theorem normal_diag : IsNormal diag :=
  normal_pull id fun _ => .pair .id (.snd .id)

theorem Path.diagonal (a : Path m t d D n M) : Petal d (diag M) := by
  rcases lt_or_ge D.p A with l|l
  · refine of_vec_eq Petal.stable.zero (fun i z => Eq.symm ?_)
    by_contra hn
    exact ((a.fits hn).low l).ne_zero (sub_self _)
  · refine (a.cusp l).mapElim Petal.stable normal_diag ?_
    rintro _ ⟨f,K,hf,b,rfl⟩ _
    obtain ⟨u, rfl⟩ := b.softK
    refine of_vec_eq (hf.mul_coeff (.const (u 0))) (fun i z => ?_)
    change f i z * u 0 = f i z * u (z.2-z.2)
    rw [sub_self]

/-! ## Differentiation -/

def deriv (v : PairPt) (M : Mat) : Mat := fun i z => difZ (M i) z v

def sndPt (z : PairPt) : Point := (z.1.1,z.2)

def allowed (v : PairPt) := v.1.1 ∈ q.dirs

theorem deriv_L (f v) : deriv v (L f) = L (diff v.1 f) := rfl
theorem deriv_R (f v) : deriv v (R f) = R (diff (sndPt v) f) := rfl

def LocalHol (M : Mat) := ∀ i z, HolAt (M i) z

theorem deriv_mul (a : LocalHol M) (b : LocalHol N) (v) :
    deriv v (M*N) = deriv v M * N + M * deriv v N :=
  mat_ext fun i z => (a i z).difZ_mul (b i z) v

def Wide (M : Mat) := ∀ i z, Hol (M i) (disc Sat z)

theorem Wide.hol (a : Wide M) : LocalHol M := fun i z => ⟨_, a i z⟩

theorem Wide.mul (a : Wide M) (b : Wide N) : Wide (M*N) :=
  fun i z => (a i z).mul (b i z)

theorem Petal.wide_l (a : Petal d f) : Wide (L f) :=
  a.smooth_l.hol (P_far.trans far_sat) le_rfl

theorem Petal.wide_r (a : Petal d f) : Wide (R f) :=
  a.smooth_r.hol (P_far.trans far_sat) le_rfl

theorem Thread.wide (a : Thread m t d M) : Wide M :=
  fun i => (a.uniform i).hol

theorem Shell.wide (a : Shell m D M) (l : D.p ≤ A) : Wide M :=
  a.ball.smooth.hol (P_far.trans far_sat) (w_mono l)

theorem high_sub_self (x : K) : High p (x-x) := by rw [sub_self]; exact .zero

theorem deriv_chain (m : Band p M) (g : Good N) (a : Wide M) (b : Wide N) (v) :
    deriv v (M ⋄ N) = (deriv (v.1,0) M ⋄ N) + (M ⋄ deriv ((v.1.1,0),v.2) N) := by
  apply mat_ext; intro i z
  simp only [deriv, Pi.add_apply, chain_apply, ← integralZ_add]
  let F (z : PairPt) y := M i (z.1,y) * N i ((z.1.1,y),z.2)
  have h (y) : Hol (fun z' => F z' y) (disc Sat z) := by
    intro u hu hd
    refine Arc.mul (a i (z.1,y) (hu.fst.pair (.const _))
      (fun _ h => (mem_disc.mp (hd h)).fst.pair (high_sub_self _)))
      (b i ((z.1.1,y),z.2) ((hu.fst.fst.pair (.const _)).pair hu.snd) ?_)
    intro t ht
    have e := mem_disc.mp (hd ht)
    exact (e.fst.fst.pair (high_sub_self _)).pair e.snd
  refine (hasDifZ_integralZ_hol (f := F) (fun y _ => h y)
    (fun _ _ => m.int_chain g _ _) ⟨_, Set.Subset.rfl⟩ v).difZ.trans
    (integralZ_congr' (fun y _ => ?_))
  unfold F
  refine (HasDifZ.mul
    (((a.hol i (z.1,y)).hasDifZ _).congr_line ?_)
    (((b.hol i ((z.1.1,y),z.2)).hasDifZ _).congr_line ?_)).difZ
  all_goals
    apply Filter.Eventually.of_forall
    intro s
    congr 1
    ext <;> simp

theorem add_chain (M N W) : (M+N) ⋄ W = (M ⋄ W)+(N ⋄ W) := by
  apply mat_ext; intro i z
  simp only [chain_apply, Pi.add_apply, add_mul, integralZ_add]

/-- Differentiating a real coefficient. -/
theorem Petal.real_diff {g : β → Point → K}
    (a : Petal d (fun i z => g i z))
    (h : ∀ i z, HolAt (g i) z) {v : Point} (hv : v.1 ∈ q.dirs) :
    Petal d (fun i z => (difZ (g i) z v : K)) :=
  of_vec_eq (a.diff hv) (fun i z =>
    (h i z).difZ_linear (Algebra.linearMap K KC) v)

def gDiff (m : Mode) (v : Point) (i : β) (z : Point) : K :=
  match m with
  | soft => 0
  | hard => difZ (q.g i) z v

theorem tip_gDiff {v : Point} (hv : v.1 ∈ q.dirs) :
    Tip m 0 (fun i z => gDiff m v i z) := by
  cases m
  · exact Tip.const (0 : K)
  · exact ((Petal.of_zero setup.ret_g).real_diff
      (fun i => (uniform_g i).holAt) hv).toHard

theorem hasDif_loc (m i z v) :
    HasDifZ (loc m i) z v (v.2,gDiff m v i z) := by
  cases m
  · exact HasDifZ.id.snd.pair (.const _)
  · exact HasDifZ.id.snd.pair (((uniform_g i).holAt z).hasDifZ v)

theorem hasDif_deltaG (m i z v) :
    HasDifZ (deltaG m i) z v
      ((gapS v,0) + gDiff m (sndPt v) i (sndPt z) • ((0,1) : Gap)
        - gDiff m v.1 i z.1 • ((0,1) : Gap)) := by
  have l : HasDifZ (fun z => loc m i z.1) z v (_,_) := hasDif_loc m i z.1 v.1
  have r : HasDifZ (fun z => loc m i (sndPt z)) z v (_,_) :=
    hasDif_loc m i (sndPt z) (sndPt v)
  refine (r.sub l).congr_value ?_
  ext <;> simp [gapS, sndPt]

theorem diff_fits {χ : Gap → KC} (s : ∀ z, χ z ≠ 0 → Fits D z.1) {z v}
    (hn : difZ χ z v ≠ 0) : Fits D z.1 := by
  by_contra no
  apply hn
  refine ((HasDifZ.const 0).congr ?_).difZ
  filter_upwards [disc_mem_nhdsZ D.p] with y hy
  symm
  by_contra h
  have e := (s y h).add (mem_disc.mp hy).fst.sub_symm
  rw [add_sub_cancel] at e
  exact no e

/-- Differentiating a shell keeps the shell, with possible attachments. -/
theorem Shell.derivative (k : Shell m D M) {v} (hv : allowed v) :
    Hull (fun N => ∃ f K g, Petal 0 f ∧ Shell m D K ∧ Tip m 0 g ∧
      N = L f * K * R g) (deriv v M) := by
  obtain ⟨χ, un, s, rfl⟩ := k
  let dk (a : Gap) := kernelG m (fun z => difZ χ z a)
  have sh (a) : Shell m D (dk a) := ⟨_, uniform_diff un a, fun _ => diff_fits s, rfl⟩
  let P N := ∃ f K g, Petal 0 f ∧ Shell m D K ∧ Tip m 0 g ∧ N = L f * K * R g
  have get {f g} (hf : Petal 0 f) (a) (hg : Tip m 0 g) :
      Hull P (L f * dk a * R g) :=
    Hull.mem ⟨_, _, _, hf, sh a, hg, rfl⟩
      ((((sh a).band.mul' (good_L hf.good)).mul (good_R hg.good)).good)
  have e :=
    ((get Petal.one (gapS v,0) Tip.one).add
      (get Petal.one (0,1) (tip_gDiff (v := sndPt v) hv))).sub
      (get (tip_gDiff (m := m) (v := v.1) hv).petal (0,1) Tip.one)
  rw [L_one, R_one, mul_one, mul_one, one_mul, one_mul] at e
  refine of_mat_eq e (fun i z => Eq.symm ?_)
  have hol := un.holAt (deltaG m i z)
  refine ((hasDif_deltaG m i z v).comp hol).difZ.trans ?_
  rw [hol.difZ_dir_sub, hol.difZ_dir_add, hol.difZ_dir_smul,
    hol.difZ_dir_smul, KC.smul_def, KC.smul_def, mul_comm _ (difZ _ _ _)]
  rfl

structure Differ (m : Mode) (t : Prop) (d : Deg) (M : Mat) : Prop where
  thread : Thread m t d M
  diff {v : PairPt} : allowed v → Thread m t d (deriv v M)

namespace Differ

theorem left (a : Differ m t d M) (hf : Petal e f) :
    Differ m t (e+d) (L f * M) where
  thread := a.thread.left hf
  diff hv := by
    rw [deriv_mul hf.wide_l.hol a.thread.wide.hol, deriv_L]
    exact Hull.add (a.thread.left (hf.diff hv)) ((a.diff hv).left hf)

theorem right (a : Differ m t d M) (hf : Tip m e f) :
    Differ m t (d+e) (M * R f) where
  thread := a.thread.right hf
  diff hv := by
    rw [deriv_mul a.thread.wide.hol hf.petal.wide_r.hol, deriv_R]
    exact Hull.add ((a.diff hv).right hf) (a.thread.right (hf.diff hv))

theorem shell (k : Shell m D M) (l : D.p ≤ A) (j : t → A ≤ D.p) :
    Differ m t 0 M where
  thread := Thread.shell k l j
  diff hv := by
    refine (k.derivative hv).bind ?_
    rintro _ ⟨_, _, _, x, s, y, rfl⟩ _
    exact zero_add (0 : Deg) ▸ (Path.direct x s y l j).thread

/-- When differentiating an exact path, we have a band on the tail. -/
theorem prepend (a : Differ m t d M) (b : Band p M)
    (k : Shell hard D W) (g : Gate D f) (l : D.p ≤ A) :
    Differ m t d (W * R f ⋄ M) where
  thread := a.thread.prepend k g
  diff {v} hv := by
    rw [deriv_chain (k.band.mul (good_R g.good)) b.good
      ((k.wide l).mul g.petal.wide_r) a.thread.wide]
    refine Hull.add ?_ ((a.diff (v := ((v.1.1,0),v.2)) hv).prepend k g)
    rw [deriv_mul (k.wide l).hol g.petal.wide_r.hol, deriv_R, add_chain]
    refine Hull.add ?_ ?_
    · refine (k.derivative (v := (v.1,0)) hv).map
        ((normal_mul' (good_R g.good)).then b.chain_right) ?_
      rintro _ ⟨_, _, _, x, s, y, rfl⟩ _
      rw [mul_right_comm _ _ (R f), R_chain, mul_assoc, L_chain]
      exact ((a.thread.coeff y.petal).prepend s g).coeff x
    · obtain ⟨u, gate, save⟩ := g.refill_diff (sndPt (v.1,0))
      rw [← save, R_mul, ← mul_assoc, R_chain]
      exact (a.thread.coeff (g.petal.diff (v := sndPt (v.1,0)) hv)).prepend k gate

end Differ

theorem Path.differ (a : Path m t d D n M) : Differ m t d M := by
  induction a with
  | direct x k y l j =>
    simpa only [add_zero] using ((Differ.shell k l j).left x).right y
  | step x k y tail l ih =>
    exact (ih.prepend tail.band k y (l.le.trans tail.small)).left x

theorem Thread.diff (a : Thread m t d M) {v : PairPt} (hv : allowed v) :
    Thread m t d (deriv v M) := by
  refine a.mapOn (Hull.stable.normalOn_difZ v (fun _ => uniform)) ?_
  rintro _ ⟨_, _, b⟩ _
  exact b.differ.diff hv

end Backend
end

/-! ## Charged threads

Now we add chirp charges. Multiply threads by a phase factor

  `exp(i B (k H − μ L_right))`

where `μ` is the amount of missing Legendre phase. (At zero `μ`
we'll end up able to just average in the right variable.) The
integer `k` tracks the actual chirp charge: how many copies of the
chirp `exp(i B H)` we still have that have not yet been resolved at
close range.

* When `k = μ`, there is no Legendre phase on the right.
  We'll use soft mode.
* When `k ≠ μ`, we use hard mode. To allow multiplying such
  terms and possibly getting back into soft mode, we impose:
  the path is tight, *except* in degrees large enough that we
  couldn't multiply two such exceptions together. The exception
  is for using inaccessible data, as needed for the degree
  observations in ADS.

This class will ultimately be shown closed under all operations.
-/

section
namespace Backend
open ZoomCalc Hull Context Mode
variable [Zoom] [Context]
variable [HullTheory] [SepTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

def fee (k : ℤ) : K := k * q.B

def angle (μ k : ℤ) (i : β) (z : PairPt) :=
  fee k * q.H i z - fee μ * q.L i (sndPt z)

def carrier (μ k : ℤ) : Mat := fun i z => KC.phase (angle μ k i z)

def mode (μ k : ℤ) := if k = μ then soft else hard

def Scarce (d : Deg) :=
  q.pay → ∀ ⦃e f⦄, e ≤ d → q.Program e f → f ≠ 0 → q.Accessible f

def Tight (μ k : ℤ) (d : Deg) := k ≠ μ ∧ Scarce d

abbrev Held (μ k : ℤ) (d : Deg) := Thread (mode μ k) (Tight μ k d) d

/-- The class. -/
abbrev Charged (d : Deg) (μ : ℤ) :=
  Hull (fun N => ∃ k D n M, Path (mode μ k) (Tight μ k d) d D n M ∧ N = carrier μ k * M)

variable {μ ν k l : ℤ} {d e : Deg} {D : Lane} {M N : Mat}

/-! ### Width of charged threads -/

theorem uniform_L_right (i) : UniformZ r (fun z => q.L i (sndPt z)) :=
  (uniform_L i).comp (.pair (.fst (.fst .id)) (.snd .id))
    (fun _ _ h => (mem_disc.mp h).fst.fst.pair (mem_disc.mp h).snd)

theorem uniform_angle (μ k i) : UniformZ r (angle μ k i) :=
  ((UniformZ.const _).mul' (uniform_H i)).sub' ((UniformZ.const _).mul' (uniform_L_right i))

theorem good_carrier (μ k) : Good (carrier μ k) :=
  fun i => (uniform_angle μ k i).lifts.post UniformZ.phase.lifts

theorem price_fee (k) : Price (-2*b) (fee k) := by
  simpa only [fee, zero_add] using (Price.intCast k).mul setup.price.price

theorem low_fee (hk : k ≠ 0) : Low (-2*b) (fee k) := by
  have h : Low 0 (k : K) := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.add_one_le_iff.mpr (abs_pos.mpr hk)))
  simpa only [fee, zero_add] using h.mul setup.price.low

def Control (i : β) (z : PairPt) (v : ℝ) :=
  Sat ≤ v ∧ ∀ μ k, Hol (carrier μ k i) (disc v z)

theorem control_of {i z v p} (le : Sat ≤ v) (w : 0 ≤ -2*b+p+v-r)
    (hp : ∀ y ∈ disc r z, Price p (q.H i y) ∧ Price p (q.L i (sndPt y))) :
    Control i z v := by
  refine ⟨le, fun μ k => ?_⟩
  have rv := r_le.trans (P_far.trans (far_sat.trans le))
  have a := uniform_angle μ k i
  refine (UniformZ.phase.hol (angle μ k i z)).comp ((a.mono' rv).hol z) ?_
  intro y hy
  exact ((a.hol z).high_sub_disc
    (fun t ht => ((price_fee k).mul (hp t ht).1).sub ((price_fee μ).mul (hp t ht).2))
    ((mem_disc.mp hy).mono rv) mem_disc_self (mem_disc.mp hy)).mono w

theorem control_small {i z} (hz : Price 0 z.1.2) (hv : Price 0 z.2) :
    Control i z (2*b+2*r) := by
  apply control_of (p := -r)
  · rw [sat_eq]; unfold A
    linarith only [setup.sep, setup.r_nonneg, h_nn, setup.c_nonneg]
  · exact le_of_eq (by ring)
  · intro y hy
    have h := (mem_disc.mp hy).price.mono setup.r_nonneg
    have a : Price 0 y.1.2 := by
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_add_cancel] using h.fst.snd.add hz
    have b : Price 0 y.2 := by
      simpa only [Prod.snd_sub, sub_add_cancel] using h.snd.add hv
    have s := setup.L_price i (sndPt y) b
    exact ⟨((((a.sub b).mul (setup.g_price i _ a)).mono (zero_add _).ge).sub
      (setup.L_price i _ a) |>.add s), s⟩

theorem exists_control (i p) : ∃ v, ∀ z, Price p z → Control i z v := by
  obtain ⟨s, c, hs⟩ := price_box (B := PairPt) (min p r)
  obtain ⟨t, ht⟩ := c.exists_price_image
    (((uniform_H i).pair (uniform_L_right i)).lifts.mono (Set.subset_univ _))
  refine ⟨max Sat (2*b-t+r), fun z hz =>
    control_of (p := t) (le_max_left ..) (by
      linarith only [le_max_right Sat (2*b-t+r)]) ?_⟩
  intro y hy
  apply ht
  apply hs
  simpa only [sub_add_cancel] using ((mem_disc.mp hy).price.mono
    (min_le_right ..)).add (hz.mono (min_le_left ..))

theorem carrier_hol (μ k) : LocalHol (carrier μ k) := by
  intro i z
  obtain ⟨p, hp⟩ := exists_price z
  obtain ⟨v, h⟩ := exists_control i p
  exact ⟨v, (h z hp).2 μ k⟩

theorem Charged.hol (a : Charged d μ M) {i z v} (c : Control i z v) :
    Hol (M i) (disc v z) := by
  intro g hg hd
  refine (a.elim (stable_arc i hg) ?_).2
  rintro _ ⟨k, _, _, _, b, rfl⟩ good
  exact ⟨good, ((c.2 μ k).mul (((b.uniform i).mono' c.1).hol z)) hg hd⟩

/-! ### Managing the modes -/

theorem Scarce.left (h : Scarce (d+e)) : Scarce d :=
  fun hp _ _ l => h hp (l.trans (fun _ => Nat.le_add_right ..))

theorem Scarce.right (h : Scarce (d+e)) : Scarce e :=
  fun hp _ _ l => h hp (l.trans (fun _ => Nat.le_add_left ..))

theorem scarce_or (hd : d+e ∈ q.D) : Scarce d ∨ Scarce e := by
  by_contra! h
  obtain ⟨a,b⟩ := h
  unfold Scarce at a b
  push Not at a b
  obtain ⟨p, x, f, hx, hf, hn, hi⟩ := a
  obtain ⟨_, y, g, hy, hg, hm, hj⟩ := b
  exact (setup.access p (setup.down.mem hd (add_le_add hx hy)) hf hg hn hm).elim hi hj

theorem Held.charge (a : Held μ k d M) : Charged d μ (carrier μ k * M) := by
  refine a.map (normal_mul (good_carrier μ k)) ?_
  rintro _ ⟨_, _, b⟩ good
  exact Hull.mem ⟨_, _, _, _, b, rfl⟩ ((normal_mul (good_carrier μ k)).good good)

theorem mode_eq (eq : k = μ) : mode μ k = soft := ite_eq_left eq
theorem mode_ne (ne : k ≠ μ) : mode μ k = hard := ite_eq_right ne

theorem held_soft (a : Thread soft False d M) : Held μ μ d M := by
  unfold Held; rw [mode_eq rfl]
  exact a.weaken (fun t => t.1 rfl)

theorem held_product (a : Held μ k d M) (b : Held ν l e N)
    (hd : d+e ∈ q.D) :
    Held (μ+ν) (k+l) (d+e) (M*N) := by
  by_cases eq : k+l = μ+ν
  · by_cases km : k = μ
    · have ln : l = ν := by omega
      subst k; subst l
      unfold Held at a b
      rw [mode_eq rfl] at a b
      exact held_soft (a.product b False.elim)
    · have ln : l ≠ ν := by omega
      have w : Thread hard True (d+e) (M*N) :=
        a.toHard.product b.toHard (fun _ =>
          (scarce_or hd).imp (fun h => ⟨km, h⟩) (fun h => ⟨ln, h⟩))
      exact w.tight trivial
  · unfold Held; rw [mode_ne eq]
    refine a.toHard.product b.toHard (fun t => ?_)
    by_cases km : k = μ
    · exact .inr ⟨by omega, t.2.right⟩
    · exact .inl ⟨km, t.2.left⟩

theorem carrier_add (μ ν k l) : carrier (μ+ν) (k+l) = carrier μ k * carrier ν l := by
  apply mat_ext
  intro i z
  dsimp only [carrier, angle, fee, Pi.mul_apply]
  rw [← KC.phase_add, Int.cast_add, Int.cast_add]
  congr 1
  ring

theorem carrier_zero (μ) : carrier μ 0 = R (q.factor μ) := by
  apply mat_ext
  intro i z
  dsimp only [carrier, angle, fee, R, Request.atV, Request.factor, sndPt]
  rw [Int.cast_zero, zero_mul, zero_mul, zero_sub, neg_mul, neg_mul]

theorem charge_soft (a : Thread soft False d M) : Charged d 0 M := by
  have c : carrier 0 0 = 1 := by
    exact mat_ext fun _ _ => by simp [carrier, angle, fee]
  simpa only [c, one_mul] using (held_soft (μ := 0) a).charge

theorem Charged.product (a : Charged d μ M) (b : Charged e ν N)
    (hd : d+e ∈ q.D) :
    Charged (d+e) (μ+ν) (M*N) := by
  refine a.mul b ?_
  rintro _ _ ⟨k, _, _, _, a, rfl⟩ ⟨l, _, _, _, b, rfl⟩ _ _
  rw [mul_mul_mul_comm, ← carrier_add]
  exact (held_product a.thread b.thread hd).charge

theorem Charged.payment (μ) : Charged 0 μ (q.payment μ) := by
  refine of_mat_eq (held_soft (μ := μ) Thread.one).charge (fun i z => ?_)
  rw [mul_one]
  dsimp only [carrier, angle, fee, Request.H, Request.payment, sndPt]
  rw [mul_add, add_sub_cancel_right]

theorem Charged.program {f} (hd : d ∈ q.D) (hp : q.pay)
    (hn : μ ≠ 0) (hf : q.Program d f) : Charged d μ (R (q.factor μ * f)) := by
  rw [R_mul, ← carrier_zero]
  refine Held.charge ?_
  unfold Held
  rw [mode_ne hn.symm]
  by_cases hz : f = 0
  · subst f; exact (show Thread hard (Tight μ 0 d) d 0 from Hull.zero)
  have a := Petal.of_ret hd (setup.program hp hd hf)
  by_cases h : Scarce d
  · exact Thread.access a (h hp le_rfl hf hz)
  · exact (Thread.of_right a.toHard).weaken (fun t => h t.2)

/-! ### Differentiating charged threads

The angle itself is available *inside* the thread calculus.
Naturally, when `k = μ` we don't require the Legendre term
on the right for doing this.
-/

theorem angle_thread (μ k) :
    Thread (mode μ k) False 0 (fun i z => angle μ k i z) := by
  let T := Thread (mode μ k) False 0
  have mul {M N} (a : T M) (b : T N) : T (M*N) :=
    by simpa only [T,zero_add] using Thread.product (v := False) a b False.elim
  let v : Vec := slo fun x => x
  let G : Vec := fun i z => q.g i z
  let U : Vec := fun i z => q.L i z
  have pu : Petal 0 U := .of_zero setup.ret_L
  have pv : Tip (mode μ k) 0 v := .of_slo (.ofK .id)
  have vv : T (L v - R v) :=
    Hull.sub (Thread.of_left pv.petal) (Thread.of_right pv)
  have pay : T ((L v - R v)*L G - L U) :=
    Hull.sub (mul vv (Thread.of_left (.of_zero setup.ret_g))) (Thread.of_left pu)
  have cost : T (((fee k - fee μ : K) : KC) • R U) := by
    by_cases e : k = μ
    · rw [e, sub_self, KC.ofK_zero, zero_smul]; exact Hull.zero
    · dsimp only [T]; rw [mode_ne e]
      exact Hull.smul _ (Thread.of_right pu.toHard)
  refine of_mat_eq (Hull.add (Hull.smul (fee k : KC) pay) cost) fun i z => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, L, R,
    Request.atW, Request.atV, v, G, U, slo, smul_eq_mul, angle, Request.H, Request.P,
    sndPt, KC.ofK_add, KC.ofK_sub, KC.ofK_mul]
  ring

theorem Charged.derivative (a : Charged d μ M) {v} (hv : allowed v) :
    Charged d μ (deriv v M) := by
  have nr : NormalOn (Charged d μ) (deriv v) := by
    refine normalOn_difZ v (fun _ => Hull.good) (fun i p => ?_)
    obtain ⟨w, h⟩ := exists_control i p
    exact ⟨w, fun _ a z hz => a.hol (h z hz)⟩
  refine a.mapOn nr ?_
  rintro _ ⟨k, _, _, N, b, rfl⟩ _
  rw [deriv_mul (carrier_hol μ k) b.thread.wide.hol]
  refine Hull.add ?_ (Held.charge (b.thread.diff hv))
  let A := deriv v (fun i z => angle μ k i z)
  have h : Held μ k d (A * N) := by
    simpa only [zero_add] using ((angle_thread μ k).diff hv).product b.thread Or.inr
  refine of_mat_eq (Hull.smul KC.I h.charge) fun i z => ?_
  change KC.I * (KC.phase (angle μ k i z) *
      (difZ (fun z => (angle μ k i z : KC)) z v * N i z)) =
    difZ (fun z => KC.phase (angle μ k i z)) z v * N i z
  have hol := (uniform_angle μ k i).holAt z
  rw [((hol.hasDifZ v).phase).difZ,
    show difZ (fun z => (angle μ k i z : KC)) z v = (difZ (angle μ k i) z v : K) from
      hol.difZ_linear (Algebra.linearMap K KC) v]
  ac_rfl

/-! ### Vanishing charge and saturated charge

When chirp charge vanishes, we can make moves as in the
uncharged calculus. A charge at a saturated edge can
always be reduced to this case, thanks to the cusp
calculation (`Cusp.phase_H`).
-/

abbrev Quiet (μ : ℤ) (d : Deg) (M : Mat) :=
  ∃ N, Held μ 0 d N ∧ M = carrier μ 0 * N

theorem Quiet.left (a : Quiet μ d M) (s : Shell hard D N)
    {f} (g : Gate D f) :
    Charged d μ (N * R f ⋄ M) := by
  obtain ⟨W, w, rfl⟩ := a
  rw [carrier_zero, mul_comm _ W, chain_R, ← carrier_zero, mul_comm _ (carrier μ 0)]
  exact Held.charge (w.prepend s g)

theorem Quiet.right {p} (a : Quiet 0 d M) (s : Ball soft p N) :
    Charged d 0 (M ⋄ N) := by
  obtain ⟨W, w, rfl⟩ := a
  rw [show carrier 0 0 = 1 from mat_ext fun _ _ => by simp [carrier, angle, fee], one_mul]
  unfold Held at w; rw [mode_eq rfl] at w
  exact charge_soft ((w.weaken (u := False) False.elim).append s (by simp) False.elim)

theorem path_or_quiet {n} (a : Path (mode μ k) (Tight μ k d) d D n M) :
    (D.p < A ∧ k ≠ 0) ∨ Quiet μ d (carrier μ k * M) := by
  by_cases hk : k = 0
  · subst k; exact .inr ⟨_, a.thread, rfl⟩
  rcases lt_or_ge D.p A with far|tiny
  · exact .inl ⟨far,hk⟩
  refine .inr ⟨_, ((a.cusp tiny).phase_H le_rfl (price_fee k)).thread, mat_ext fun i z => ?_⟩
  simp only [Pi.mul_apply, carrier, angle, fee, Int.cast_zero, zero_mul]
  rw [mul_comm (M i z), ← mul_assoc, ← KC.phase_add, zero_sub, add_comm, ← sub_eq_add_neg]

/-- At zero missing Legendre phase we can always take the diagonal. -/
theorem Charged.diagonal (a : Charged d 0 M) : Petal d (diag M) := by
  refine a.mapElim Petal.stable normal_diag ?_
  rintro _ ⟨k, _, _, _, b, rfl⟩ _
  refine of_vec_eq b.diagonal ?_
  rintro i ⟨x,y⟩
  simp [diag, carrier, angle, H_self, fee]

end Backend
end

/-!
# Chirp charge quenching and the pair theorem

Here we conclude the algebra theorem of `K.Pair`. The main
remaining step is how to move an endpoint on a thread which
still carries a chirp charge and is at long range.

* Compare phase gradient determined by the separation to the
  cost of the move kernel.
* If the gradient is dominant we have exact vanishing after
  integration, by nonstationary phase.
* Otherwise it's a very small move and we can transport
  the charge. Because the phase difference can itself still
  oscillate, we'll separate that out and use up some kernel
  width.
-/

section
namespace Backend
open ZoomCalc Hull

variable [Zoom]
open Context
variable [Context]
variable [HullTheory] [SepTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
open Mode

variable [OscTheory]

variable {μ k : ℤ} {d : Deg} {D : Lane} {M N : Mat} {p j : ℝ}

/-! ## Vanishing comparison -/

/-- Lower bound exponent for the gradient. -/
def grad (p : ℝ) := 2*b - (p+c)

/-- Away from saturation, we have room to do
nonstationary phase as long as the move cost
(`j+q.U`) is also small enough. -/
theorem choice (lt : p < A) (small : j+q.U < grad p) :
    ∃ v < grad p, Far ≤ v ∧ j+q.U ≤ v ∧
      0 ≤ (-2*b+(min p r+r)) + 2*(v-r) := by
  unfold grad at *
  unfold Far
  unfold A at *
  have l : b-(h+c)/2+h < 2*b-(p+c) := by
    linarith only [lt]
  have m : b+(r-min p r)/2 < 2*b-(p+c) := by
    rcases le_total p r with h|h
    · rw [min_eq_left h]
      linarith only [setup.sep, h_nn, setup.c_nonneg, h]
    · rw [min_eq_right h]
      linarith only [lt, hc]
  refine ⟨_, max_lt (max_lt l small) m, le_max_of_le_left (le_max_left ..),
    le_max_of_le_left (le_max_right ..), ?_⟩
  generalize max (b - (h+c)/2 + h) (j+q.U) = r'
  linarith only [le_max_right r' (b+(r-min p r)/2)]

theorem survivor (lt : p < A) (large : grad p ≤ j+q.U) :
    A ≤ j ∧ -h ≤ -2*b+p+j := by
  unfold grad at large; unfold A at *
  constructor
  · linarith only [lt, large, U_le]
  · linarith only [large, setup.ub]

theorem cancel (lt : p < A) (small : j+q.U < grad p) (ne : k ≠ 0)
    {F : K → K} {z} (a : Chirps F z)
    {u : K → KC}
    (amp : ∀ v, Far ≤ v → j+q.U ≤ v → UniformZ v u)
    (supp : ∀ y, u y ≠ 0 → ExactPrice p (y-z)) (c₀ : K) :
    (∫ᶻ y, KC.phase (fee k * F y - c₀) * u y) = 0 := by
  obtain ⟨v, vl, vf, vu, vb⟩ := choice lt small
  let φ (y : K) := fee k * F y - c₀
  have reg : UniformZ r φ := ((UniformZ.const _).mul' a.uniform).sub' (.const _)
  have g := amp v vf vu
  obtain ⟨s, hs⟩ := exists_price z
  change (∫ᶻ y, KC.phase (φ y) • u y) = 0
  refine volumeZ_eq_zero_of_nonstationary
    (.mul (reg.lifts.post UniformZ.phase.lifts) g.lifts)
    ⟨min p s, fun y hy => ?_⟩ (fun y hy => ?_)
  · simpa only [sub_add_cancel] using (((supp y (right_ne_zero_of_mul hy)).price.mono
      (min_le_left ..)).add (hs.mono (min_le_right ..)))
  · have e := supp y (right_ne_zero_of_mul hy)
    refine ⟨v, nonstationaryZ_of_phase (r_le.trans (P_far.trans vf)) vb (reg.hol y)
      ?_ (g.hol y) (Price.one (A := K)) ?_⟩
    · intro t ht
      unfold φ
      rw [ sub_sub_sub_cancel_right, ← mul_sub]
      exact (price_fee k).mul (a.var e.price ht)
    · have h : difZ φ y 1 = fee k * difZ F y 1 :=
        (((HasDifZ.const _).mul ((a.uniform.holAt y).hasDifZ 1)).sub (.const _)).difZ.trans
          (by rw [zero_mul, zero_add, sub_zero])
      rw [h]
      intro bad
      have := bad.le ((low_fee ne).mul (a.low e.low))
      unfold grad at vl
      linarith only [vl, this]

/-- Restriction to one endpoint for cost comparison. -/
theorem slice_left {i v} (a : UniformZ v (M i)) (x z) :
    UniformZ v (fun y => M i ((x,y),z)) :=
  (a.fix_snd z).fix_fst x

theorem slice_right {i v} (a : UniformZ v (M i)) (z) :
    UniformZ v (fun y => M i (z,y)) := a.fix_fst z

abbrev Bare (μ k : ℤ) (d : Deg) := Path (mode μ k) (Tight μ k d) d

variable {n : ℕ}

/-- Move kernel of suitable width (the matrix is oriented
from outside to inside). -/
def MoveWidth (j : ℝ) (M : Mat) :=
  ∀ v, Far ≤ v → j+q.U ≤ v → ∀ i, UniformZ v (M i)

theorem Smooth.moveWidth (a : Smooth (j+q.U) M) (g : Good M) : MoveWidth j M :=
  fun _ h l i => ⟨g i, a.hol (P_far.trans h) l i⟩

theorem cancel_left (a : Bare μ k d D n M) (far : D.p < A) (ne : k ≠ 0)
    (small : j+q.U < grad D.p) (g : MoveWidth j N) :
    N ⋄ carrier μ k * M = 0 := by
  apply mat_ext; rintro i ⟨z,v⟩
  let u (y : K) := N i (z,y) * M i ((z.1,y),v)
  refine Eq.trans ?_ (cancel far small ne (chirps_left i z.1 v) (u := u)
    (fun w l b => (slice_right (g w l b i) z).mul'
      (slice_left ((a.far far i).mono' l) z.1 v)) ?_ (fee μ * q.L i (z.1,v)))
  · exact integralZ_congr' (fun _ _ => mul_left_comm ..)
  · intro y hy
    have t := a.fits (right_ne_zero_of_mul hy)
    rw [← neg_sub]
    exact ⟨t.price.neg, (t.low far).neg⟩

theorem cancel_right (a : Bare 0 k d D n M) (far : D.p < A) (ne : k ≠ 0)
    (small : j+q.U < grad D.p) (g : MoveWidth j N) :
    carrier 0 k * M ⋄ rev N = 0 := by
  apply mat_ext; rintro i ⟨⟨x,v⟩,z⟩
  let u (y : K) := M i ((x,v),y) * N i ((x,z),y)
  refine Eq.trans ?_ (cancel far small ne (chirps_right i x v) (u := u)
    (fun w l b => (slice_right ((a.far far i).mono' l) (x,v)).mul'
      (slice_right (g w l b i) (x,z))) ?_ 0)
  · refine integralZ_congr' (fun y _ => ?_)
    simp only [Pi.mul_apply, carrier, angle, fee, Int.cast_zero, zero_mul, mul_assoc]
    rfl
  · intro y hy
    have t := a.fits (left_ne_zero_of_mul hy)
    exact ⟨t.price, t.low far⟩

/-! ## Transport comparison

Core identity for three consecutive points:

```
H(z,y) + H(y,v) = H(z,v) - X(z,y) * Y(y,v)
```

where `X` is g-gap and `Y` slope gap. Thus when multiplying
matrices with the same chirp factor we again get that chirp
factor, provided we twist matrix multiplication by the
bilinear phase in the gaps. To charge an originally uncharged
move kernel at a surviving length, we can use cusp calculus;
for the remaining bilinear phase we can afford the kernel
modulations by the cost comparison.
-/

namespace Twist

abbrev Triple := PairPt × K

def a (z : Triple) : PairPt := (z.1.1,z.2)
def c (z : Triple) : PairPt := ((z.1.1.1,z.2),z.1.2)

def x (i z) := (deltaG hard i (a z)).2
def y (_ : β) (z) := gapS (c z)

abbrev Tri := FieldOn β Triple
def joint (M N : Mat) : Tri := fun i z => M i (a z) * N i (c z)
def vol (T : Tri) : Mat := fun i z => ∫ᶻ v, T i (z,v)
def twist (k : ℤ) (M N : Mat) : Tri :=
  fun i z => joint M N i z * KC.phase (-fee k * x i z * y i z)

theorem cost (μ k i z) :
    angle 0 k i (a z) + angle μ k i (c z) =
      angle μ k i z.1 + -fee k * x i z * y i z := by
  simp only [angle, fee, Request.H, Request.P, sndPt, a, c, x, y, deltaG, loc, Prod.snd_sub,
    gapS, Int.cast_zero]
  ring

theorem formula (μ k) (M N : Mat) :
    carrier 0 k * M ⋄ carrier μ k * N =
      carrier μ k * vol (twist k M N) := by
  apply mat_ext; intro i z
  rw [Pi.mul_apply, Pi.mul_apply, vol, mul_vol]
  refine integralZ_congr' fun v _ => ?_
  dsimp only [Pi.mul_apply, carrier, twist, joint, a, c]
  have e := cost μ k i (z,v)
  dsimp only [a, c] at e
  rw [mul_mul_mul_comm, ← KC.phase_add, e, KC.phase_add, mul_assoc]
  exact congrArg _ (mul_comm ..)

theorem la : Lifts a := .pair (.fst (.fst .id)) (.snd .id)
theorem lc : Lifts c :=
  .pair (.pair (.fst (.fst (.fst .id))) (.snd .id)) (.snd (.fst .id))

theorem good_joint (m : Good M) (n : Good N) : Good (joint M N) :=
  fun i => (la.post (m i)).mul (lc.post (n i))

def Pool (p j : ℝ) (M N : Mat) (T : Tri) :=
  ∃ X Y, Shaped hard p X ∧ Shaped soft j Y ∧ T = joint (M * X) (N * Y)

theorem normal (m : Band p M) :
    NormalOn (Hull (Pool p j M N)) vol := by
  refine normal_volume (isNormal_id.on Hull.stable) (fun t =>
    ⟨min p t, fun _ ht i z hz v hn => ?_⟩)
  by_contra no
  refine hn (ht.elim (stable_zeroAt i (z,v)) ?_).2
  rintro _ ⟨_, _, x, _, rfl⟩ good
  refine ⟨good, ?_⟩
  by_contra hv
  exact no ((m.mul x.good).target (hz.fst.snd.mono (min_le_right ..))
    (min_le_left ..) (left_ne_zero_of_mul hv))

theorem separated (m : Band p M) (n : Band j N) (le : -h ≤ -2*b+p+j) :
    Hull (Pool p j M N) (twist k M N) := by
  unfold twist
  have xl (i) : Lifts (x i) := (la.post (lifts_deltaG hard i)).snd
  have yl (i) : Lifts (y i) := lc.post Cusp.lifts_gapS
  have sep := separate_monomial (S := Hull (Pool p j M N)) Hull.stable xl yl
    (F := joint M N) (fun i z hn =>
      ⟨(deltaG_price hard i (m.bound (left_ne_zero_of_mul hn))).snd,
        n.bound (right_ne_zero_of_mul hn)⟩) 1 h_nn (price_fee k).neg
      (by rwa [Nat.cast_one, one_mul])
  simp only [pow_one] at sep
  refine sep (fun ξ η g f => ?_)
  let X := kernelG hard (fun z => KC.phase (ξ*z.2))
  have sh : Shaped hard p X :=
    ⟨_, ((un_phase g).mono' (w_lo p)).comp (.snd .id) (fun _ _ h => (mem_disc.mp h).snd),
      fun _ _ => trivial, rfl⟩
  have sy := shaped_softK ((un_phase f).mono' (w_lo j))
  refine Hull.mem ⟨_, _, sh, sy, ?_⟩ ?_
  · funext i z
    rw [joint, mul_right_comm (M _ _), mul_assoc (_ * _)]
    rfl
  · exact fun i => ((good_joint m.good n.good i).mul (la.post (sh.good i))).mul
      (lc.post (sy.good i))

end Twist

theorem transport (m : Band p M) (n : Band j N) (le : -h ≤ -2*b+p+j)
    (ok : ∀ X Y, Shaped hard p X → Shaped soft j Y →
      Held μ k d (M * X ⋄ N * Y)) :
    Charged d μ (carrier 0 k * M ⋄ carrier μ k * N) := by
  rw [Twist.formula]
  refine Held.charge ((Twist.separated m n le).mapOn (Twist.normal m) ?_)
  rintro _ ⟨_, _, x, y, rfl⟩ _; exact ok _ _ x y

variable {m : Mode} {t : Prop}

theorem Cusp.left_chain (a : Cusp p 0 N) (hp : A ≤ p)
    (b : Thread m t d M) (mb : Band j M) :
    Thread m t d (N ⋄ M) := by
  refine a.map mb.chain_right ?_
  rintro _ ⟨_, _, f, k, rfl⟩ _
  rw [L_chain]
  exact (b.prepend_tiny k.promote hp).coeff f

theorem Cusp.right_chain (a : Cusp p 0 N) (hp : A ≤ p)
    (b : Thread hard t d M) (mb : Band j M) :
    Thread hard t d (M ⋄ N) := by
  refine a.map mb.chain_left ?_
  rintro _ ⟨_, _, f, k, rfl⟩ _
  rw [← R_chain]
  exact add_zero d ▸
    (b.right f.toHard).append k.promote (fun _ => hp) (fun _ => hp)

theorem Cusp.issue (a : Cusp p 0 M) (hp : A ≤ p) (k : ℤ) :
    ∃ N, Cusp p 0 N ∧ M = carrier 0 k * N := by
  refine ⟨_, a.phase_H hp (price_fee k).neg, mat_ext fun i z => ?_⟩
  simp only [Pi.mul_apply, carrier, angle, fee, Int.cast_zero, zero_mul, sub_zero]
  rw [mul_left_comm, ← KC.phase_add, neg_mul, add_neg_cancel, KC.phase_zero, mul_one]

/-! ## Quench moves -/

theorem Charged.left (a : Charged d μ M) {I : Lane}
    (s : Shell hard I N) (h : Smooth (I.p+q.U) N)
    {f} (g : Gate I f) :
    Charged d μ (N * R f ⋄ M) := by
  have bn := s.band.mul (good_R g.good)
  refine a.map bn.chain_left ?_
  rintro _ ⟨k, D, _, W, w, rfl⟩ _
  rcases path_or_quiet w with ⟨far,ne⟩|quiet
  · rcases lt_or_ge (I.p+q.U) (grad D.p) with small|large
    · rw [cancel_left w far ne small ((h.mul g.petal.smooth_r).moveWidth bn.good)]
      exact Hull.zero
    · obtain ⟨hp, le⟩ := survivor far large
      have c : Cusp I.p 0 (N * R f) :=
        zero_add (0 : Deg) ▸ (s.ball.cusp hp).right hp g.petal
      obtain ⟨V, t, eq⟩ := c.issue hp k
      rw [eq]
      rw [add_right_comm] at le
      refine transport t.band w.band le (fun X Y x y =>
        (t.kernel hp x).left_chain hp (w.shaped (y.castMode _)) (w.band.mul y.good))
  · exact quiet.left s g

theorem Charged.right (a : Charged d 0 M)
    (s : Ball soft j N) (h : Smooth (j+q.U) N) :
    Charged d 0 (M ⋄ rev N) := by
  refine a.map s.rev.band.chain_right ?_
  rintro _ ⟨k, D, _, W, w, rfl⟩ _
  rcases path_or_quiet w with ⟨far,ne⟩|quiet
  · rcases lt_or_ge (j+q.U) (grad D.p) with small|large
    · rw [cancel_right w far ne small (h.moveWidth s.good)]
      exact Hull.zero
    · obtain ⟨hp, le⟩ := survivor far large
      obtain ⟨V, t, eq⟩ := (s.rev.cusp hp).issue hp k
      rw [eq]
      refine transport w.band t.band le (fun X Y x y => ?_)
      unfold Held
      rw [mode_ne ne]
      exact (t.fold y).right_chain hp (w.toHard.shaped x) (w.band.mul x.good)
  · exact quiet.right s.rev

/-! ### Taking a mean

After a right move, we can take the diagonal. Thus we get
the full mean by another application of dyadic filling.
-/

theorem smooth_cap {χ : K → KC} (hc : UniformZ 0 χ) {e : K} (he : ExactPrice j e) :
    Smooth (j+q.U) (cap χ e) := by
  intro i z a ha _ hg
  unfold cap
  simp only [div_eq_mul_inv]
  refine hc.hol (gapS z * e⁻¹)
    ((ha.snd.sub ha.fst.snd).mul (Arc.const _)) ?_
  intro τ hτ
  rw [mem_disc, ← sub_mul]
  exact (((hg τ hτ).mono (raw_lo j)).mul_price he.inv.price).mono (by rw [add_neg_cancel])

theorem Charged.mean (a : Charged d 0 M)
    (supp : ∀ i z, M i z ≠ 0 → Price 0 z.2) : Petal d (row M) := by
  have nr : IsNormal (fun N => row (M*N)) :=
    normal_volume (normal_mul a.good)
      (fun _ => ⟨0, fun _ _ _ _ _ _ hn => supp _ _ (left_ne_zero_of_mul hn)⟩)
  have get {N j} (b : Ball soft j N) (h : Smooth (j+q.U) N) :
      Good N ∧ Petal d (row (M*N)) :=
    ⟨b.good, (a.right b h).diagonal⟩
  rw [← mul_one M]
  refine (fill_disk (stable_good.comap Petal.stable nr) 0
    (get (cap_disk (ExactPrice.mon 0)) (smooth_cap uniform_disk (ExactPrice.mon 0))) ?_).2
  intro χ e t hc he _
  obtain ⟨_, s, _⟩ := cap_ring hc he
  exact get s.ball (smooth_cap hc.uniform he)

/-! ### Charged closure -/

theorem closed : q.Closed Charged where
  stable _ := Hull.stable
  atW hd hf := charge_soft (Thread.of_left (Petal.of_ret hd hf))
  shape h := charge_soft (Thread.of_right (Tip.of_slo h))
  payment μ _ := Charged.payment μ
  program := Charged.program
  mul h a b := a.product b h
  dif _ a h := a.derivative h
  w _ a ann hd g := by
    obtain ⟨j, he⟩ := exists_exact hd.ne'
    rw [edgeW_mat, ← R_chain]
    exact a.left (raw_shell ann he hd) (raw_smooth ann.toDisk he) (Gate.of_guard g)
  v _ a disk hd := by
    obtain ⟨j, he⟩ := exists_exact hd.ne'
    rw [edgeV_mat]
    exact a.right (raw_ball disk he) (raw_smooth disk he)

/-! ## No payments

If these are disabled, everything is in fact built out
of tensor products, which clearly give the additional
freezing conclusion.
-/

abbrev Tensor (d : Deg) :=
  Hull (fun M => ∃ f g, Petal d f ∧ Tip soft 0 g ∧ M = L f * R g)

namespace Tensor

theorem pure {f g} (x : Petal d f) (y : Tip soft 0 g) :
    Tensor d (L f * R g) :=
  Hull.mem ⟨_, _, x, y, rfl⟩ ((normal_mul (good_L x.good)).good (good_R y.good))

theorem thread (a : Tensor d M) : Thread soft False d M := by
  refine a.bind ?_
  rintro _ ⟨_, _, x, y, rfl⟩ _
  exact add_zero d ▸ (Thread.of_right y).left x

theorem slice (a : Tensor d M) (v) : Petal d (Request.sliceV v M) := by
  refine a.mapElim Petal.stable (normal_pull id (fun _ => .pair .id (.const v))) ?_
  rintro _ ⟨f, g, x, y, rfl⟩ _
  obtain ⟨_, u, _, rfl⟩ := y.shape rfl
  exact x.mul_coeff (.const (u v))

theorem left (a : Tensor d M) (s : Shell hard D N)
    {g} (hg : Gate D g) :
    Tensor d (N ⋄ L g * M) := by
  refine a.map ((normal_mul (good_L hg.good)).then s.band.chain_left) ?_
  rintro _ ⟨f, _, x, y, rfl⟩ _
  rw [← mul_assoc, ← L_mul, chain_R,
    show N ⋄ L (g*f) = L (row (N * R (g*f))) from rfl]
  exact pure (x.edge s hg) y

theorem right (a : Tensor d M) (s : Ball soft j N) :
    Tensor d (M ⋄ rev N) := by
  refine a.map s.rev.band.chain_right ?_
  rintro _ ⟨f, g, x, y, rfl⟩ _
  rw [L_chain]
  have h : R g ⋄ rev N = R (row (N * R g)) :=
    mat_ext fun _ _ => integralZ_congr' fun _ _ => mul_comm ..
  rw [h]
  exact pure x (y.soft_row s)

theorem derivative (a : Tensor d M) {v} (hv : allowed v) : Tensor d (deriv v M) := by
  refine a.mapOn (Hull.stable.normalOn_difZ v (fun _ a => (thread a).uniform)) ?_
  rintro _ ⟨_, _, x, y, rfl⟩ _
  rw [deriv_mul x.wide_l.hol y.petal.wide_r.hol, deriv_L, deriv_R]
  exact Hull.add (pure (x.diff hv) y) (pure x (y.diff hv))

theorem closed (h : ¬q.pay) : q.Closed (fun d _ => Tensor d) where
  stable _ := Hull.stable
  atW hd hf := by
    simpa only [L, R_one, mul_one] using pure (Petal.of_ret hd hf) Tip.one
  shape h := by
    have m := pure Petal.one (Tip.of_slo h)
    rw [L_one, one_mul] at m
    exact m
  payment _ hp := (h hp).elim
  program _ hp := (h hp).elim
  mul _ a b := by
    refine a.mul b ?_
    rintro _ _ ⟨_, _, x, y, rfl⟩ ⟨_, _, u, v, rfl⟩ _ _
    rw [mul_mul_mul_comm, ← L_mul, ← R_mul]
    exact pure (x.mul u) (zero_add (0 : Deg) ▸ y.mul v)
  dif _ a h := a.derivative h
  w _ a ann hd g := by
    obtain ⟨j, he⟩ := exists_exact hd.ne'
    rw [edgeW_mat]
    exact a.left (raw_shell ann he hd) (Gate.of_guard g)
  v _ a disk hd := by
    obtain ⟨j, he⟩ := exists_exact hd.ne'
    rw [edgeV_mat]
    exact a.right (raw_ball disk he)

end Tensor

/-! ## The algebra theorem -/

theorem paired_charge (a : q.Paired d μ M) : Charged d μ M := a _ closed

theorem result : q.Result (2*b+2*r) where
  closed := q.paired_closed_of_closed closed
  average hd a s := ((paired_charge a).mean s).ret hd
  common i p := by
    obtain ⟨v, h⟩ := exists_control i p
    exact ⟨v, fun _ _ _ _ a z hz => (paired_charge a).hol (h z hz)⟩
  widthV _ a i z v hz hv := by
    intro u hu hd
    refine (paired_charge a).hol (control_small (i := i) (z := (z,v)) hz hv)
      ((Arc.const z).pair hu) ?_
    intro t ht
    rw [disc_prod]
    exact ⟨mem_disc_self, hd ht⟩
  hol _ a _ _ hz hv := (paired_charge a).hol (control_small hz hv)
  frozen h hd a v := ((a _ (Tensor.closed h)).slice v).ret hd

end Backend
end

open ZoomCalc Hull

theorem makePairTheory [HullTheory] [SepTheory] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] [OscTheory] : PairTheory where
  pair := by
    intro _ σ β X R _ _ _ _ _ _ _ _ _ q h c r b setup
    let : Backend.Context := { σ, β, X, RawX := R, q, h, c, r, b, setup }
    exact Backend.result

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.ChirpPair.makePairTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair
