module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.World
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Realization of segments and pulses (§CH)

We give the execution theorem for SK words, and a variant for padding.
We allow reached linear matrices (including the target) moderately large.
Blocks will be applied on tests whose width is chosen to accommodate this.

A varying-length chain estimate is needed. To apply the conjugated
variable products lemma (`Chain.can`), we use charts adapted to each
intermediate ideal matrix: the matrix times a small scalar, with
framing at the current epoch. Errors that matter are measured in
these charts; they are small by the single-block estimates and the
chart inversion bounds.

Then we analyze

* the sandwich (linear dilation, middle word, inverse dilation);
* execution of the solving routines, where shots are sandwiches of pulse
  blocks, and the formal schedule equation results in analytic near-equality;
* a final (outer) sandwich around a solving routine, correcting for
  virtual units by the geometric series. The ideal relation of
  virtual gates to outer targets is treated separately (`VirtualTheorem`).

Finally we turn test execution in internal units into the raw
virtual-coordinate guarantee `World.sound`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open Filter CHwords Cal PolyHam
open scoped FastNormed FastCore FastCLM

variable {D : Dim} {k : Knobs} {ι : Type} {l : Filter ι}
  {M : Machine D k}

open SK NC

namespace World

variable (W : World M l) {e : ι → ℕ}
  {x y z : Test D l} {P Q : ι → Sp D.d ℝ} {r c p : ℝ}

private theorem step_linear (s : ι → Symbol D.d)
    (he : W.Time e) (hx : W.Narrow x)
    (h : Lin (fun i => (gen M.T.k (s i)).clm) x y) :
    W.Run (fun i => M.linear (s i)) e (fun i => e i + 1) x y (err k) := by
  refine Steps.Can.of_parts s ?_
  intro a
  have t := tendsto_part (l := l) s a
  rw [W.step_reindex, reidx_mul, reidx_mul, W.frame_reidx he,
    W.frame_reidx (he.add (.const 1))]
  have lin : Lin (fun _ => (gen M.T.k a).clm) (x.reidx t) (y.reidx t) :=
    (h.reindex t).congr (part_eq.mono fun i hi => by rw [← hi]; intro; rfl)
  exact ((W.reindex t).block_linear (M.linear_block a) (he.reindex t)
    (hx.reindex t) lin).can.congr (part_eq.mono fun _ hi => congrArg M.linear hi.symm)

private theorem lin_through {A B C : ι → (D.Z →L[ℝ] D.Z)}
    (hf : Lin A z x) (hg : Lin B z y) (h : ∀ i w, C i (A i w) = B i w) :
    Lin C x y := by
  refine Lin.of_rep (hf.rep z.rep_ok) ((hg.rep z.rep_ok).congr ?_)
  exact .of_forall fun _ => Prod.ext rfl (h _ _).symm

/-! ## Intermediate charts -/

private def zoom (r : ℝ) (P : ι → Sp D.d ℝ) (i) :=
  W.w r i • (P i).clm

private theorem zoom_apply (r : ℝ) (P : ι → Sp D.d ℝ) (i) (v) :
    W.zoom r P i v = W.w r i • P i v := rfl

private theorem zoom_seq (r : ℝ) (P Q : ι → Sp D.d ℝ) (i) (v) :
    (Q i).clm (W.zoom r P i v) = W.zoom r (fun i => Q i * P i) i v := by
  rw [zoom_apply, zoom_apply, map_smul]; rfl

/-- Chart at epoch e embedding a zoomed and transformed test patch.
`x` is the embedding map. Budget a coarse cost X² for pulling errors back. -/
private def View (r : ℝ) (e : ι → ℕ) (P : ι → Sp D.d ℝ) (x : Test D l) : Prop :=
  W.Time e ∧ O W.scale 2 (W.zoom (-r) P⁻¹) ∧
    ∃ y, Lin (W.zoom r P) 1 y ∧ W.Narrow y ∧ x = (W.frame e).val * y

private theorem zoom_cancel (r : ℝ) (P : ι → Sp D.d ℝ) (i) (v) :
    W.zoom (-r) P⁻¹ i (W.zoom r P i v) = v := by
  rw [zoom_apply, zoom_apply, map_smul, Pi.inv_apply, Sp.inv_apply_apply, W.w_neg]
  exact inv_smul_smul₀ (W.w_pos _ _).ne' _

private theorem exists_view (he : W.Time e) (hp : O W.scale c (fun i => (P i).clm))
    (hi : O W.scale c (fun i => ((P i)⁻¹).clm)) (lo : -1 ≤ r)
    (size : c + r ≤ -(ε k / 8)) :
    ∃ x, W.View r e P x := by
  have hz := (O.self _ r).smul hp
  change O W.scale (r + c) (W.zoom r P) at hz
  obtain ⟨y, lin⟩ := Lin.exists_of_width (Width.zero 1 _) hz (by est [size, ε_pos k])
  have bound := (O.self _ (-r)).smul hi
  exact ⟨_, he, bound.mono (by est [size, lo, ε_pos k]), y, lin,
    (lin.width (Width.zero 1 _) hz).mono (by est [size]), rfl⟩

namespace View

variable {W}

private theorem reindex (h : W.View r e P x)
    {κ : Type} {u : Filter κ} {ρ : κ → ι} (t : Tendsto ρ u l) :
    (W.reindex t).View r (e ∘ ρ) (P ∘ ρ) (x.reidx t) := by
  obtain ⟨he, hi, y, lin, hy, rfl⟩ := h
  rw [reidx_mul, W.frame_reidx he]
  have a := lin.reindex t
  rw [show (1 : Test D l).reidx t = 1 from LMap.reidx_ident t] at a
  exact ⟨he.reindex t, hi.reindex t, _, a, hy.reindex t, rfl⟩

private theorem step (s : ι → Symbol D.d)
    (h : W.View r e P x)
    (g : W.View r (fun i => e i + 1) (fun i => gen M.T.k (s i) * P i) y) :
    W.step.Can (fun i => M.linear (s i)) x y (W.w (err k)) := by
  obtain ⟨he, _, x, lin, hx, rfl⟩ := h
  obtain ⟨_, _, y, lin', _, rfl⟩ := g
  exact W.step_linear s he hx (lin_through lin lin' (W.zoom_seq r P (fun i => gen M.T.k (s i))))

private theorem factor (h : W.View r e P x) (hy : Gap W.scale (err k) y x) :
    ∃ f, Gap W.scale (2 + err k) f 1 ∧ y = x * f := by
  obtain ⟨_, hi, x, lin, _, rfl⟩ := h
  have l' := lin.inverse (.of_forall (W.zoom_cancel r P))
  have g := (Gap.refl (W.frame e)⁻¹.val).mul hy
  rw [Units.inv_mul_cancel_left] at g
  obtain ⟨f, lf, near⟩ := l'.perturb hi g (by est) (by est [err_le k])
  refine ⟨f, near, ?_⟩
  have L := lin.pre f
  rw [one_mul] at L
  have cinv (i v) : W.zoom r P i (W.zoom (-r) P⁻¹ i v) = v := by
    simpa only [neg_neg, inv_inv] using W.zoom_cancel (-r) P⁻¹ i v
  rw [mul_assoc, ← (lf.inverse (.of_forall cinv)).unique L, Units.mul_inv_cancel_left]

private theorem exit {v : ι → List (Letter D.d)} {f : ι → ℕ}
    (h : W.View r e (fun _ => 1) x) (g : W.View r f Q y)
    (can : W.step.Can v x y (W.w p))
    (hz : Width W.scale r z) :
    ∃ z', Lin (fun i => (Q i).clm) z z' ∧ W.Run v e f z z' p := by
  obtain ⟨_, _, a, la, _, rfl⟩ := h
  obtain ⟨_, _, b, lb, _, rfl⟩ := g
  obtain ⟨u, lu⟩ := hz.factor
  have l := la.pre u
  rw [one_mul] at l
  cases l.unique lu
  have c := can.pre u
  rw [mul_assoc, mul_assoc _ b] at c
  refine ⟨_, (lin_through la lb ?_).pre u, c⟩
  intro i w
  rw [zoom_apply, zoom_apply, Sp.one_apply, map_smul]; rfl

end View

/-! ## Segment with controlled prefixes -/

private theorem take_next (w : List (Symbol D.d)) (j : Fin w.length) :
    w.take (j.val + 1) = w.take j.val ++ [w.get j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem j.isLt]; rfl

private theorem segments (w : List (Symbol D.d)) (j : Fin w.length) :
    (M.linear (w.get j)).length = M.length ∧
      ∃ u, u.length = j.val * M.length ∧ u ++ M.linear (w.get j) <+: M.segment w := by
  refine ⟨(M.linear_block _).length, M.segment (w.take j.val), ?_, M.segment (w.drop (j.val + 1)), ?_⟩
  · rw [M.length_segment, List.length_take, min_eq_left j.isLt.le]
  · have h := congrArg M.segment (List.take_append_drop (j.val + 1) w)
    rw [take_next w j] at h
    simp only [Machine.segment, List.flatMap_append, List.flatMap_singleton] at h
    exact h

def Controlled (r : ℝ) (w : ι → List (Symbol D.d)) : Prop :=
  W.Time (fun i => (w i).length) ∧ -1 ≤ r ∧
  ∃ (c : ℝ) (b : ι → ℝ), c + r ≤ -(ε k / 8) ∧ O W.scale c b ∧
    ∀ᶠ i in l, ∀ j,
      ‖(eval M.T.k ((w i).take j)).clm‖ ≤ b i ∧
      ‖((eval M.T.k ((w i).take j))⁻¹).clm‖ ≤ b i

/-- SK word or padding: execution via moving charts. -/
theorem segment {w} (hw : W.Controlled r w) (he : W.Time e)
    (hx : Width W.scale r x) :
    ∃ y, Lin (fun i => (eval M.T.k (w i)).clm) x y ∧
      W.Run (fun i => M.segment (w i)) e (fun i => e i + (w i).length) x y (err k + 3) := by
  let n i := (w i).length
  let J i := Fin (n i)
  let K i := Fin (n i + 1)
  let v i j := eval M.T.k ((w i).take j)
  have t : Tendsto Sigma.fst (widen l K) l := tendsto_widen_fst
  obtain ⟨hn, lo, c, b, size, hb, hp⟩ := hw
  -- Widen over the n+1 boundaries to make one uniform chart family.
  have ht := (he.reindex t).add ((hn.reindex t).of_le
    (v := fun i => i.2.val) (.of_forall fun i => Nat.le_of_lt_succ i.2.isLt))
  obtain ⟨a, ha⟩ := (W.reindex t).exists_view (P := fun i => v i.1 i.2.val) ht
    ((hb.reindex t).of_le ((t.eventually hp).mono fun i h => (h _).1))
    ((hb.reindex t).of_le ((t.eventually hp).mono fun i h => (h _).2)) lo size
  have pick (j : (i : ι) → K i) :
      W.View r (fun i => e i + (j i).val) (fun i => v i (j i).val) (a.pick j) := by
    have h := ha.reindex (tendsto_widen_pick j)
    rw [reindex_comp] at h
    rw [← W.reindex_id]
    exact h
  have first : W.View r e (fun _ => 1) (Chain.first n a) := by
    have h := pick (fun _ => (0 : Fin (_ + 1)))
    simp only [v, Fin.val_zero, Nat.add_zero, List.take_zero] at h
    exact h
  have last := pick (fun _ => Fin.last _)
  simp only [v, Fin.val_last, n, List.take_length] at last
  -- x factors through the first zoom. It suffices to run between
  -- the initial and final charts.
  refine first.exit last ?_ hx

  let s (i : Σ i, J i) := (w i.1).get i.2
  let U := W.reindex (tendsto_widen_fst (J := J))
  let f (i : Σ i, J i) := e i.1 + i.2.val
  have before : U.View r f (fun i => v i.1 i.2.val) (Chain.before n a) := by
    have h := ha.reindex (tendsto_widen_cols (K := J) (fun _ => Fin.castSucc))
    rw [reindex_comp] at h
    exact h
  have after : U.View r (fun i => f i + 1) (fun i => gen M.T.k (s i) * v i.1 i.2.val)
      (Chain.after n a) := by
    have eq : (fun i : Σ i, J i => gen M.T.k (s i) * v i.1 i.2.val) =
        fun i => v i.1 (i.2.val + 1) := funext fun i => by
      dsimp only [s, v]
      rw [take_next (w i.1) i.2]
      rw [eval, eval, List.reverse_append, List.reverse_singleton]
      rfl
    rw [eq]
    have h := ha.reindex (tendsto_widen_cols (K := J) (fun _ => Fin.succ))
    rw [reindex_comp] at h
    exact h

  -- Pull single-block errors back to these charts and accumulate.
  have errsum := hn.size.mul (O.self _ (2 + err k))
  refine Steps.Can.mono ?_ (errsum.mono (by est [W.rates.rules])).big
  refine Chain.can n M.length a (fun i => M.linear (s i))
    (fun i => M.length_segment _) (fun i => segments _ _) (ε := U.w (err k)) ?_ ?_
    (errsum.big.trans_tendsto (W.tendsto_w_neg (by est [W.rates.rules])))
  · rw [W.step_reindex]; exact before.step s after
  · exact fun y hy => after.factor hy

/-! ## Padding -/

private theorem eval_none (n) :
    eval M.T.k (List.replicate n (none : Symbol D.d)) = 1 := by
  simp [eval, gen]

theorem fill {n : ι → ℕ} (hn : W.Time n) (he : W.Time e)
    (hx : W.Narrow x) (hlo : err k + 3 ≤ p) (hhi : p ≤ -1) :
    W.Sends (fun i => M.fill (n i)) e (fun i => e i + n i) x x p p := by
  have c : W.Controlled (-(ε k / 8)) (fun i => List.replicate (n i) none) := by
    refine ⟨?_, by est [W.rates.rules], 0, fun _ => ‖(1 : Sp D.d ℝ).clm‖, (zero_add _).le,
      O.const _, .of_forall fun i j => ?_⟩
    · simpa only [List.length_replicate]
    · rw [List.take_replicate, eval_none, inv_one]; exact ⟨le_rfl, le_rfl⟩
  intro x' h
  obtain ⟨y, lin, run⟩ := W.segment c he (hx.transfer (h.mono (by est [hhi, W.rates.rules])))
  simp only [eval_none] at lin
  cases lin.unique (Lin.one _)
  simp only [List.length_replicate] at run
  exact (run.mono hlo).replace h

/-! ## Requests -/

abbrev cost (i : ι) := M.cost (W.n i)

/-- Execute an SK request. Given width r, the size condition allows
every prefix to fit within the single-block estimates. -/
theorem request (q : ι → Request D.d)
    (hv : ∀ᶠ i in l, Valid (W.n i) (q i))
    (hc : O W.scale c (fun i => coeff (q i))) (hc0 : 0 ≤ c)
    (lo : -1 ≤ r) (size : (c + ε k / 1000) + r ≤ -(ε k / 8))
    (ht : O W.scale 1 (fun i => (target (q i)).clm))
    (lin : Lin (fun i => (target (q i)).clm) x y)
    (he : W.Time e) (hx : Width W.scale r x)
    (hlo : err k + 3 ≤ p) (hhi : p ≤ -1) :
    W.Sends (fun i => M.lin (W.n i) (q i)) e (fun i => e i + W.cost i) x y p (p + 1) := by
  let w i := M.sk.solve (W.n i) (q i)
  have len (i) : (w i).length = W.cost i := M.sk.length ..
  have good := ((W.large.eventually M.sk.good).and hv).mono fun i h => h.1 (q i) h.2
  have hw : W.Controlled r w := by
    let b i := (1 + ‖coeff (q i)‖) * W.w (ε k / 1000) i
    refine ⟨?_, lo, _, b, size, ?_, ?_⟩
    · simp only [len]; exact W.cost_time M
    · exact (((O.const 1).mono hc0).add hc.norm).mul (O.self ..)
    · refine good.mono fun i g j => ?_
      dsimp only [b]
      rw [← W.Lw, ← mul_div_assoc]
      exact ⟨g.bound _, g.inv_bound _⟩
  have close : O W.scale (err k) (fun i => (eval M.T.k (w i)).clm - (target (q i)).clm) :=
    (O.self ..).of_le (good.mono fun i g => by rw [W.err_eq]; exact g.close)
  intro x' h
  obtain ⟨z, lz, run⟩ := W.segment hw he (hx.transfer (h.mono (hhi.trans lo)))
  simp only [len] at run
  obtain ⟨y', ly', near⟩ := lin.perturb ht h zero_le_one (by est [hhi])
  exact (run.mono (by est [hlo])).replace
    (((lz.gap ly' close).mono (by est [hlo])).trans (near.mono (add_comm ..).le))

/-! ## Dilation sandwiches -/

structure Stretch (t : ι → RawQ) (u : ι → ℝˣ) (c : ℝ) : Prop where
  eq (i) : Site.scalarVal t i = (u i : ℝ)
  one (i) : 1 ≤ (u i : ℝ)
  size : O W.scale c (fun i => (u i : ℝ))
  pos : 0 ≤ c
  lt : c < 1

namespace Stretch

variable {W} {t : ι → RawQ} {u : ι → ℝˣ}

private theorem norm (h : W.Stretch t u c) (a : Axis D.d) :
    O W.scale c (fun i => (dilate a (u i)).clm) :=
  h.size.dilate a (.of_forall h.one)

private theorem sends (h : W.Stretch t u c) (a : Axis D.d)
    (he : W.Time e) (hx : Width W.scale r x) (lo : -1 ≤ r)
    (size : (c + ε k / 1000) + r ≤ -(ε k / 8))
    (lin : Lin (fun i => (dilate a (u i)).clm) x y)
    (hlo : err k + 3 ≤ p) (hhi : p ≤ -1) :
    W.Sends (fun i => M.lin (W.n i) (.inr a, t i)) e (fun i => e i + W.cost i) x y p (p + 1) := by
  let q i : Request D.d := (.inr a, t i)
  have ce (i) : coeff (q i) = (u i : ℝ) := h.eq i
  have te (i) : target (q i) = dilate a (u i) := by
    have ne : coeff (q i) ≠ 0 := by rw [ce]; exact (u i).ne_zero
    exact (dite_eq_left ne).trans (congrArg (dilate a) (Units.ext (ce i)))
  refine W.request q ?_ ?_ h.pos lo size ?_ ?_ he hx hlo hhi
  · refine (h.size.eventually_le h.lt).mono fun i hi => ?_
    change 1 ≤ coeff (q i) ∧ coeff (q i) ≤ scaleL (W.n i)
    rw [ce]
    refine ⟨h.one _, (le_abs_self _).trans (hi.trans ?_)⟩
    rw [← W.Lw, mul_one]
    exact Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (k.lo_le_one _)
  · simp only [ce]; exact h.size
  · simp only [te]; exact (h.norm a).mono h.lt.le
  · simp only [te]; exact lin

/-- Apply stretch along axis, perform, undo. We budget two units of
precision loss, also when starting with noisy input. Both undilated
ends have known width, and we ask for covariance of the middle ideal
action. -/
theorem sandwich (h : W.Stretch t u c) (a : Axis D.d)
    {w : ι → List (Letter D.d)} {f : ι → ℕ} {A : (Test D l)ˣ} {b q : ℝ}
    (middle : W.Performs w (fun i => e i + W.cost i) f A b q)
    (he : W.Time e) (hf : W.Time f)
    (hx : Width W.scale r x) (hy : Width W.scale r y)
    (act : ∀ z, Lin (fun i => (dilate a (u i)).clm) x z →
      Lin (fun i => (dilate a (u i)).clm) y (A.val * z))
    (lo : -1 ≤ r) (size : (c + ε k / 1000) + (c + r) ≤ -(ε k / 8))
    (width : c + r ≤ b)
    (hq : q ≤ p + 1) (hlo : err k + 3 ≤ p) (hhi : p ≤ -2) :
    W.Sends (fun i => M.sandwich (W.n i) a (t i) (w i))
      e (fun i => f i + W.cost i) x y p (p + 2) := by
  obtain ⟨z, hz⟩ := Lin.exists_of_width hx (h.norm a) (by est [size, h.pos, ε_pos k])
  have first := h.sends a he hx lo (by est [size, h.pos]) hz hlo (by est [hhi])
  have step := middle.sends ((hz.width hx (h.norm a)).mono width) hq
    (by est [width, lo, hhi, h.pos])
  have ly := act z hz
  rw [show p + 2 = p + 1 + 1 by est]
  refine (first.append step).append ?_
  refine h.sends _ hf (ly.width hy (h.norm a)) (by est [lo, h.pos]) size ?_
    (by est [hlo]) (by est [hhi])
  simp only [dilate_swap]
  exact ly.inv

end Stretch

end World

/-!
## Executing shots

The inner solving routine. Each shot is a single sandwiched pulse block;
we can pay for linear-segment losses within it. When we join shots,
we have to avoid propagating losses repeatedly. This works because
a full shot is well-controlled: its ideal action itself is a small
perturbation on our full patch and keeps us in the ready width.
-/

namespace World

variable (W : World M l)
  {e f g : ι → ℕ} {x y z : Test D l}
  {w w' : ι → List (Letter D.d)}
  {P Q : ι → BCH.G M.J.L}

/-- Execution with formal accounting. The ideal action has the matching
log and preserves the width for the next shot (see `Performs`). -/
private def Fired (w : ι → List (Letter D.d)) (e f : ι → ℕ)
    (p : ι → BCH.G M.J.L) : Prop :=
  ∃ A, W.Logged p A ∧ W.Performs w e f A (-(ε k / 2)) (err k + 5)

private theorem Fired.append {W : World M l}
    (h : W.Fired w e f P) (h' : W.Fired w' f g Q) :
    W.Fired (fun i => w i ++ w' i) e g (fun i => Q i * P i) := by
  obtain ⟨A, l, a⟩ := h
  obtain ⟨B, m, b⟩ := h'
  exact ⟨_, m.mul l, a.append b (by est [W.rates.rules])⟩

private theorem travel_logged (he : W.Time e) :
    W.Logged (fun i => BCH.exp ((e i : ℚ) • M.J.proj M.drift)) (W.travel e) := by
  apply Logged.ofFits
  have size := he.size.mono (show σ k ≤ ε k / 100 from by est [W.rates.rules])
  simpa only [Rat.cast_natCast, wind] using Fits.atom (W := W) M.drift_pos
    (fun i => (e i : ℚ)) (by simp only [Rat.cast_natCast]; exact size)

private theorem cov_time {L : ι → Sp D.d ℝ} {A B : NHam D l}
    (cov : Cov W.toSite (fun i => (L i).clm) A B)
    (ha : GComplete (W.field A)) (hb : GComplete (W.field B)) (he : W.Time e)
    (lin : Lin (fun i => (L i).clm) x y) :
    Lin (fun i => (L i).clm) ((W.atTime e (W.exp A)).val * x)
      ((W.atTime e (W.exp B)).val * y) := by
  simp only [atTime, Units.val_mul, mul_assoc]
  exact W.travel_inv_lin he (cov ha hb (W.travel_lin he lin))

abbrev stride (i : ι) := M.stride (W.n i)

variable {m : Aim D} {p : ι → Param M.K}

private theorem mono_signed (s : M.Instruction m) :
    ∃ c, W.ham (M.signed m s) =
      nmono W.s (Finsupp.single m.axis (M.deg m.axis s.index)) c := by
  rw [Kit.signed, Kit.pulse, Pulse.ham]
  split
  · rw [map_neg, ham_nmono, ← map_neg]
    exact ⟨_, rfl⟩
  · rw [ham_nmono]
    exact ⟨_, rfl⟩

private theorem pulse_fit (hp : W.Safe M p) {s} (hs : s ∈ M.shots m)
    (u : ι → ℝˣ) (hu : ∀ i, (u i : ℝ) = (s.u (p i) : ℝ)) :
    W.Fits (fun i => s.scale (M.deg m.axis) (p i) • M.vector m s.index)
      ((W.ham (M.signed m s)).scale (fun i => (u i : ℝ) ^ M.deg m.axis s.index)) := by
  simp only [hu, ← Rat.cast_pow]
  convert Fits.atom (M.hit_block m s).positive
    (fun i => s.u (p i) ^ M.deg m.axis s.index) ((hp.shot W.meter hs).2.mono
      (by est [ε_pos k])) using 1
  funext i
  rw [Shot.scale, Kit.signed]
  split
  · rw [Pi.neg_apply, neg_smul, map_neg, smul_neg]; rfl
  · rfl

private theorem shot (he : W.Time e) (hp : W.Safe M p) {s} (hs : s ∈ M.shots m) :
    W.Fired (fun i => M.shot (W.n i) m (p i) s)
      e (fun i => e i + W.stride i)
      (fun i => Shot.effect (M.J.proj M.drift) (M.deg m.axis) (M.vector m)
        s (p i) ((e i + W.cost i : ℕ) : ℚ)) := by
  obtain ⟨poly, one⟩ := M.shots_valid m s hs
  have ge (i) : 1 ≤ (s.u (p i) : ℝ) := by exact_mod_cast show 1 ≤ s.u (p i) from one _
  let u (i) := Units.mk0 _ (zero_lt_one.trans_le (ge i)).ne'
  have h : W.Stretch (fun i => Param.raw s.u (p i)) u (ε k / 1000) :=
    ⟨fun i => congrArg (fun r : ℚ => (r : ℝ)) (Param.raw_eq poly _), ge,
      (hp.shot W.meter hs).1, by est [ε_pos k], by est [W.rates.rules]⟩
  let A := (W.ham (M.signed m s)).scale (fun i => (u i : ℝ) ^ M.deg m.axis s.index)
  have fit := W.pulse_fit hp hs u (fun _ => rfl)
  let f i := e i + W.cost i
  have hf : W.Time f := he.add (W.cost_time M)
  -- Use as ideal action the scaled pulse, conjugated at the epoch
  -- of the pulse block.
  refine ⟨W.atTime f (W.exp A), ?_, ?_⟩
  · simp only [Shot.effect, neg_smul, BCH.exp_neg]
    have drift := W.travel_logged hf
    exact (drift.inv.mul (.ofFits fit)).mul drift
  · have stable : Gap W.scale (-(ε k / 2)) (W.atTime f (W.exp A)).val 1 :=
      W.atTime_gap (W.gap_exp fit.weight.field (by est [ε_pos k])) f
    refine ⟨stable, fun x hx => ?_⟩
    have hit := W.block_pulse (M.hit_block m s) hf
    have hy := hx.stable stable
    rw [show (fun i => e i + W.stride i) = (fun i => f i + 1 + W.cost i) from
      funext fun i => by simp only [f, stride, Machine.stride, ← Nat.add_assoc, cost]]
    rw [show err k + 5 = err k + 3 + 2 by est]
    refine (h.sandwich m.axis hit he (hf.add (.const _)) hx hy ?_
      (by est [W.rates.rules]) (by est [ε_pos k]) (by est [ε_pos k])
      (by est) le_rfl (by est [err_le k])).run
    intro z lin
    have cov : Cov W.toSite (fun i => (dilate m.axis (u i)).clm)
        A (W.ham (M.signed m s)) := by
      obtain ⟨c, cm⟩ := W.mono_signed s
      simp only [A, cm, scale_nmono]
      exact (W.virtual W.toSite).1.pulse _ _ u c
    exact W.cov_time cov fit.complete
      (W.phi_small (M.hit_block m s).positive).complete hf lin

private theorem volley (he : W.Time e) (hp : W.Safe M p)
    (w : List (M.Instruction m)) (hw : ∀ s ∈ w, s ∈ M.shots m) :
    W.Fired (fun i => w.flatMap (M.shot (W.n i) m (p i)))
      e (fun i => e i + w.length * W.stride i)
      (fun i => M.run m (p i) w ((e i + W.cost i : ℕ) : ℚ)) := by
  induction w generalizing e with
  | nil =>
    simp only [List.length_nil, zero_mul, Nat.add_zero, List.flatMap_nil, Kit.run, Shot.run]
    exact ⟨_, Logged.one, Performs.nil⟩
  | cons s w ih =>
    rw [List.forall_mem_cons] at hw
    have next := ih (he.add (W.stride_time M)) hw.2
    have eq i :
        ((e i + W.cost i : ℕ) : ℚ) + Param.val .stride (p i) =
          ((e i + W.stride i + W.cost i : ℕ) : ℚ) := by
      rw [hp.stride, ← Nat.cast_add, Nat.add_assoc, Nat.add_comm (W.cost i), ← Nat.add_assoc]
    have len i :
        e i + (s :: w).length * W.stride i = e i + W.stride i + w.length * W.stride i := by
      rw [List.length_cons, add_mul, one_mul, Nat.add_comm _ (W.stride i), Nat.add_assoc]
    simp only [List.flatMap_cons, len, Kit.run, Shot.run, eq]
    exact (W.shot he hp hw.1).append next

open Param

def targetHam (m : Aim D) (p : ι → Param M.K) : NHam D l :=
  ∑ j : Fin M.K, (W.ham (M.atom m j)).scale (fun i => (val (.amp j) (p i) : ℝ))

theorem target_fit (hp : W.Safe M p) (m) :
    W.Fits (fun i => M.J.proj (M.target m (p i))) (W.targetHam m p) := by
  simp only [Kit.target, map_sum, map_smul, targetHam]
  have h := Fits.sum (W := W) Finset.univ _ _ (fun j : Fin M.K =>
    Fits.atom (M.atom_pos m j) (fun i => val (.amp j) (p i))
      ((hp.size _).mono (by est [W.rates.rules])))
  convert h using 1
  funext i; rw [Finset.sum_apply]

/-- Execution of the inner target. Compile the shots, then use
the formal solution and log comparison on narrow tests to replace
the ideal product by a single flow. -/
theorem inner (m) (he : W.Time e) (hp : W.Safe M p)
    (epoch : ∀ i, val .epoch (p i) = ((e i + W.cost i : ℕ) : ℚ)) :
    W.Performs (fun i => M.inner (W.n i) m (p i))
      e (fun i => e i + M.innerCost (W.n i) m)
      (W.exp (W.targetHam m p)) (-(ε k / 2)) (err k + 5) := by
  obtain ⟨A, logged, good⟩ := W.volley he hp (M.shots m) (fun _ h => h)
  have fit := W.target_fit hp m
  refine good.replace (W.gap_exp fit.weight.field (by est [ε_pos k])) (fun x hx => ?_)
  exact (logged.gap (.ofFits fit) (fun i => by rw [← epoch, M.shots_run])
    (hx.mono (by est [ε_pos k]))).mono (by est)

end World

/-! ## Virtual unit and observations -/

namespace World

variable (W : World M l)

open AGerm (const)

def panel : Panel W.toSite where
  mult := W.mult
  obs s := W.π (M.obs s)

def blank (a) := W.π (M.blank a)
def drift := W.π M.T.D
def d3 := W.π M.T.d3
def F := W.π M.T.F

private theorem strong {a} (ha : a ∈ M.c.A 0 1) :
    W.Unitless (-0.0009) (W.π a) := by
  simpa only [Nat.cast_one, mul_one] using W.seeds.A0 ha

theorem d3_close : W.Unitless (-0.0009) (W.d3 - 1) := by
  have h := W.strong M.valid.bounds.d3
  rwa [map_sub, map_one] at h

theorem d3_bdd : W.Unitless 0 W.d3 := by
  simpa only [d3, Nat.cast_zero, mul_zero] using W.seeds.A0 M.d3_mem

theorem F_close : W.Unitless (-0.0009) (W.F - const W.eta) := by
  have h := W.strong M.valid.bounds.F
  rwa [map_sub, W.eta_eq] at h

theorem mult_d3 : W.mult.val * W.d3 = 1 := by
  rw [d3, ← W.inv_mult]; exact W.mult.val_inv

theorem mult_close : W.Unitless (-0.0009) (W.mult.val - 1) := by
  have h := (W.unitless_mult.mul W.d3_close).neg
  rwa [zero_add, mul_sub, W.mult_d3, mul_one, neg_sub] at h

theorem obs :
    W.panel.obs = D.measure W.blank (fun f => W.tensor.pb f W.drift) := by
  funext s
  change W.π (M.obs s) = _
  have it : Function.Semiconj W.π (fun x => pb x M.T.D) (fun f => W.tensor.pb f W.drift) :=
    fun x => W.seeds.pb _ _
  cases s with
  | inl =>
    rw [Kit.obs, Dim.measure, Dim.measure]
    split
    · rfl
    · exact map_add _ _ _
  | inr =>
    rw [Kit.obs, Dim.measure, Dim.measure, map_add, it.iterate_right]; rfl

theorem good : W.panel.Good where
  mult := W.unitless_mult
  inv := by
    simp only [panel, inv_mult]
    exact W.d3_bdd
  obs s := by
    have hd : W.Pure 0.0002 W.drift := W.seeds.drift M.valid
    have hb a : W.Unitless (-0.0009) (W.blank a) := W.strong (M.blank_mem a)
    rw [W.obs]
    cases s with
    | inl =>
      rw [Dim.measure]
      split
      · exact hb _
      · exact (hb _).add (hb _)
    | inr =>
      rw [Dim.measure]
      refine (hb _).add ?_
      suffices ∀ n, W.Unitless (-0.0009)
          ((fun f => W.tensor.pb f W.drift)^[n] (W.blank D.firstAxis)) from this _
      intro n
      induction n with
      | zero => exact hb _
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (ih.pb_pure hd).mono (by est)

/-!
## Outer target calibration

In translation and cube targets the geometric approximation to 1/d₃
and d₃, respectively, occurs apart from a common small factor (the
`multiplier`). Control its error by the binomial identity:
1 − η⁻¹ d₃ F vanishes at a good rate. -/

private def base := W.d3 * W.F
private def recip : NGerm D l ℝ := const W.eta⁻¹
private def approx (m : Aim D) : NGerm D l ℝ :=
  ∑ j : Fin M.K, const (W.correction M.K m j) * W.π (M.coeff m j)

private theorem binomial {R : Type} [CommRing R] (c a b : R) (n : ℕ) :
    c - (∑ j : Fin n, (-1) ^ j.val * n.choose (j.val + 1) * a ^ (j.val + 1) *
      (c * b ^ (j.val + 1))) = c * (1 - a * b) ^ n := by
  rw [sub_eq_add_neg (1 : R), add_comm, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [add_comm _ 1, mul_add, mul_one, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← neg_one_mul (a * b), mul_pow, mul_pow, pow_succ (-1 : R)]
  ring

private theorem geom (j : ℕ) :
    const (W.geomFactor M.K j) =
      (-1) ^ j * (M.K.choose (j + 1) : NGerm D l ℝ) * W.recip ^ (j + 1) := by
  rw [recip, ← AGerm.constRingHom_apply, ← AGerm.constRingHom_apply]
  have e : W.geomFactor M.K j = (-1) ^ j * M.K.choose (j + 1) * W.eta⁻¹ ^ (j + 1) := by
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Pi.natCast_apply]
    rfl
  rw [e, map_mul, map_mul, map_pow, map_pow, map_natCast, map_neg, map_one]

private theorem tinyPower (n : ℕ) :
    W.Unitless (-0.0001 * n) ((1 - W.recip * W.base) ^ n) := by
  have cancel : W.recip * const W.eta = 1 := by
    rw [recip, ← AGerm.const_mul, ← AGerm.const_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (show W.eta i ≠ 0 by
      unfold Site.eta Knobs.eta; positivity)
  have step : W.Unitless (-0.0001) (1 - W.recip * W.base) := by
    have a : W.Unitless (ε k) W.recip := .const W.eta_inv_size.big
    have b := a.mul (W.d3_bdd.mul W.F_close)
    rw [mul_sub, mul_sub, mul_left_comm _ _ (const W.eta), cancel, mul_one] at b
    rw [base, ← sub_add_sub_cancel (1 : NGerm D l ℝ) W.d3, ← neg_sub _ 1,
      ← neg_sub (W.recip * _) W.d3]
    exact (W.d3_close.neg.mono (by est)).add (b.neg.mono (by est [W.rates.rules]))
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero]; exact .one
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact ih.mul step

private theorem approx_close (m) :
    W.Unitless (err k) (W.panel.coeff m - W.approx m) := by
  have aux
      (factor : ∀ j, W.π (M.coeff m j) = W.panel.coeff m * W.base ^ (j + 1))
      (corr : ∀ j, W.correction M.K m j = W.geomFactor M.K j) :
      W.Unitless (err k) (W.panel.coeff m - W.approx m) := by
    simp only [approx, factor, corr, geom, binomial]
    exact ((W.good.coeff m).mul (W.tinyPower M.K)).mono (by est [W.meter.K_deep])
  cases m with
  | translate _ =>
    refine aux ?_ (fun _ => rfl)
    intro j
    rw [Kit.coeff, map_mul, map_pow, map_mul, pow_succ']
    change W.F * W.base ^ j = W.mult.val * (W.base * W.base ^ j)
    rw [← mul_assoc, base, ← mul_assoc, W.mult_d3, one_mul]
  | cube _ =>
    refine aux ?_ (fun _ => rfl)
    intro j
    simp only [Kit.coeff, Panel.coeff, panel, inv_mult, base, F, d3, map_mul, map_pow]
    rw [sq, pow_succ']
    simp only [mul_assoc]
  | sensor s =>
    let z : Fin M.K := ⟨0, M.Kpos⟩
    rw [approx, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · rw [show W.correction M.K (.sensor s) z = 1 from rfl, AGerm.const_one, one_mul]
      change W.Unitless _ (W.panel.obs s - W.panel.obs s)
      rw [sub_self]
      exact .zero
    · intro j _ hj
      have ne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have : W.correction M.K (.sensor s) j = 0 := funext fun _ => ite_eq_right ne
      rw [this, AGerm.const_zero, zero_mul]

variable {t : ι → RawQ} {e : ι → ℕ}

open Site (scalarVal)

private theorem target_approx (m e t) :
    W.targetHam m (W.params M e m t) =
      nmono W.s (Finsupp.single m.axis m.degree)
        (const (W.multiplier m (scalarVal t)) * W.approx m) := by
  rw [targetHam, approx, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Kit.atom, Kit.mono, ham_nmono, W.scale_nmono, ← mul_assoc, ← AGerm.const_mul]
  rw [show (fun i => (Param.val (.amp j) (W.params M e m t i) : ℝ)) =
      W.multiplier m (scalarVal t) * W.correction M.K m j from funext (W.amp M e m t j)]

private theorem target_close (m e) (ht : O W.scale 0 (scalarVal t)) :
    W.Weight (err k)
      (W.panel.exactHam m (scalarVal t) - W.targetHam m (W.params M e m t)) := by
  rw [Panel.exactHam, target_approx, ← map_sub, ← mul_sub]
  exact ((W.approx_close m).scale (W.multiplier_size m ht).big).weight_nmono _
    |>.mono (by est [W.rates.rules])

private theorem inner_exact (m) (he : W.Time e) (ht : O W.scale 0 (scalarVal t)) :
    W.Performs (fun i => M.inner (W.n i) m (W.params M e m t i))
      (fun i => e i + W.cost i)
      (fun i => e i + W.cost i + M.innerCost (W.n i) m)
      (W.exp (W.panel.exactHam m (scalarVal t))) (-(ε k / 2)) (err k + 5) := by
  have hp := W.safe_params M W.meter he m ht
  have exactEst := (W.good.exactHam m ht).field
  refine (W.inner m (he.add (W.cost_time M)) hp (W.epoch M e m t)).replace ?_ ?_
  · exact (W.gap_exp exactEst (by est [W.rates.rules])).mono (by est [W.rates.rules])
  · intro x _
    have d := (W.target_close m e ht).field
    rw [map_sub] at d
    have g := flow_near (exactEst.small (by est [W.rates.rules])).complete
      (W.target_fit hp m).complete d.gest
    exact ((Gap.symm (s := W.scale) g).mono (by est)).mul (Gap.refl _)

/-- Compile an aim via the inner routine with geometric correction,
then the outer dilation. The virtual semantics supplies `act`. -/
theorem aim {m x y} {p : ℝ}
    (he : W.Time e) (ht : O W.scale 0 (scalarVal t))
    (act : W.panel.Act m (scalarVal t) x y)
    (hlo : err k + 5 ≤ p) (hhi : p ≤ -2) :
    W.Sends (fun i => M.aim (W.n i) (e i) m (t i))
      e (fun i => e i + M.aimCost (W.n i) m) x y p (p + 2) := by
  have hf : W.Time (fun i => e i + W.cost i + M.innerCost (W.n i) m) :=
    (he.add (W.aim_time M m)).of_le (.of_forall fun i => by
      simp only [Machine.aimCost, cost]
      omega)
  have stretch : W.Stretch (fun i => CH.stretch k (W.n i)) W.dUnit (0.4 * μ) :=
    ⟨fun _ => rfl, W.d_one, W.d_size, by est [μ_eq], by est [μ_eq]⟩
  simp only [Machine.aimCost, ← Nat.add_assoc]
  refine stretch.sandwich _ (W.inner_exact m he ht) he hf act.widthX act.widthY
    (fun _ => act.step) ?_ ?_ ?_ (by est [hlo]) (by est [hlo]) hhi
  all_goals unfold Site.radius; est [W.rates.rules]

end World
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-! ## Correctness of virtual gates (§CH)

Here we put together the analytic scheduler guarantees. The ideal
gate inputs/outputs correspond to tests in old units. From a run on
those tests we get an actual gate in virtual coordinates, with precision
and trace guarantees. Nothing depends on the particular trace, except
the choice of the actual gate itself.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open Filter CHwords Cal PolyHam
open scoped FastNormed FastCore FastCLM

variable {D : Dim} {k : Knobs} {ι : Type} {l : Filter ι}
  {M : Machine D k}

open Site NC

/-- Virtual action for a fixed tag. -/
private def display (g : Glass D ι) (t : ι → ℝ) :
    Tag D → (ι → D.NPhase → D.NPhase)
  | .inl a => g.elem a t
  | .inr (a, b) => fun i => g.sensor i a b

private theorem display_eq (g : Glass D ι) (v : ι → VGate D.d) (i) :
    display g (scalarVal (scalar ∘ v)) (tag (v i)) i = (g.model i).eval (v i) := by
  rcases e : v i with ⟨s, q⟩ | ⟨a, b⟩
  · simp only [tag, display, Glass.elem, scalarVal, Function.comp_apply, e]
    rfl
  · rfl

private theorem scalar_le (v : ι → VGate D.d) (i) (h : (v i).Small) :
    |scalarVal (scalar ∘ v) i| ≤ 1 := by
  suffices |(scalar (v i)).toRat| ≤ 1 by
    unfold scalarVal
    exact_mod_cast this
  generalize v i = x at *
  rcases x with ⟨s, q⟩ | ⟨a, b⟩
  · exact h
  · simp [scalar]

namespace World

variable (W : World M l) {g : Glass D ι}
  {e : ι → ℕ} {t : ι → RawQ} {x y : Test D l}

/-! ## Core algorithm -/

private theorem aim_as (m) (t : ι → RawQ) {u : ι → ℝ}
    (he : W.Time e) (hu : O W.scale 0 u) (act : W.panel.Act m u x y)
    (eq : scalarVal t = u)
    (i : ℕ) (hi : i ≤ 8) :
    W.Sends (fun j => M.aim (W.n j) (e j) m (t j)) e
      (fun j => e j + M.aimCost (W.n j) m)
      x y (err k + 5 + i) (err k + 5 + ((i + 2 : ℕ) : ℝ)) := by
  subst u
  have hup : (i : ℝ) ≤ 8 := by exact_mod_cast hi
  rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
  exact W.aim he hu act (by est) (by est [hup, err_le k])

private theorem central (he : W.Time e)
    (ht : O W.scale 0 (scalarVal t)) (h : W.panel.Central (scalarVal t) x y) :
    W.Run (fun i => M.central (W.n i) (e i) (t i)) e
      (fun i => e i + M.centralCost (W.n i)) x y (err k + 20) := by
  obtain ⟨_, _, _, ha, hb, hc, hd⟩ := h
  have hn : O W.scale 0 (- scalarVal t) := ht.big.neg_left
  have he' := he.add (W.aim_time M (Machine.qStep D))
  have he'' := he'.add (W.aim_time M (Machine.pStep D))
  have he''' := he''.add (W.aim_time M (Machine.qStep D))
  have h1 := W.aim_as _ (fun i => -t i) he hn ha
    (by ext; simp [scalarVal]) 0 (by decide)
  have h2 := W.aim_as _ (fun _ => 1) he' (.const 1) hb
    (by ext; simp [scalarVal]) 2 (by decide)
  have h3 := W.aim_as _ t he'' ht hc rfl 4 (by decide)
  have h4 := W.aim_as _ (fun _ => -1) he''' (.const (-1)) hd
    (by ext; simp [scalarVal]) 6 (by decide)
  simp only [Machine.centralCost, ← Nat.add_assoc]
  exact (((h1.append h2).append h3).append h4).run.mono (by push_cast; est)

private theorem linear_core (hg : W.panel.Shows g) (a : Root D.d)
    (he : W.Time e)
    (valid : ∀ᶠ i in l, |scalarVal t i| ≤ 1)
    (ht : O W.scale 0 (scalarVal t))
    (hx : W.Visible g.ratio W.src x) :
    ∃ y, W.Visible g.ratio (fun i => g.elem a.shape (scalarVal t) i ∘ W.src i) y ∧
      W.Run (fun i => M.lin (W.n i) (.inl a, t i)) e (fun i => e i + W.cost i)
        x y (err k + 20) := by
  let L i := (a.sp (scalarVal t i)).clm
  have hL : O W.scale 0 L :=
    ((O.const 1).add ht.norm).of_le (.of_forall fun _ => a.norm_clm_sp_le _)
  obtain ⟨y, h⟩ := Lin.exists_of_width hx.width hL (by unfold radius; est [W.rates.rules])
  have hr := W.request (fun i => (.inl a, t i)) valid ht le_rfl
    (by unfold radius; est [W.rates.rules]) (by unfold radius; est [W.rates.rules])
    (hL.mono (by est)) h he hx.width le_rfl (by est [err_le k])
  refine ⟨y, ⟨(h.width hx.width hL).mono (by est), ?_⟩, hr.run.mono (by est)⟩
  apply (h.rep hx.rep).congr
  have hf := Test.base_rep hx.rep
  apply ((hf.into_iff.mp x.base.into).eventually hg.zero).mono
  rintro ⟨i, z⟩ hz
  simp only [Function.comp_apply, Glass.elem, ← a.linear_sp]
  let p := W.src i z
  change g.shift i 0 p.1 = p.1 at hz
  change _ = (g.shift i 0 p.1, g.ratio i (g.shift i 0 p.1) • L i p.2)
  rw [hz, map_smul]

private theorem aim_run (m) (t : ι → RawQ) {u : ι → ℝ}
    (he : W.Time e) (act : W.panel.Act m u x y)
    (hu : O W.scale 0 u) (eq : scalarVal t = u) :
    W.Run (fun j => M.aim (W.n j) (e j) m (t j)) e
      (fun j => e j + M.aimCost (W.n j) m)
      x y (err k + 20) :=
  (W.aim_as m t he hu act eq 0 (by decide)).run.mono (by push_cast; est)

private theorem core (hg : W.panel.Shows g) (a : Tag D)
    (he : W.Time e) (valid : ∀ᶠ i in l, |scalarVal t i| ≤ 1)
    (hx : W.Visible g.ratio W.src x) :
    ∃ y, W.Visible g.ratio (fun i => display g (scalarVal t) a i ∘ W.src i) y ∧
      W.Run (fun i => M.core (W.n i) (e i) (t i) a) e
        (fun i => e i + M.coreCost (W.n i) a)
        x y (err k + 20) := by
  have ht := (O.const 1).of_le (s := W.scale) (f := scalarVal t) valid
  rcases a with a | ⟨s, b⟩
  · cases a with
    | ct =>
      obtain ⟨y, act, hy⟩ := hg.central ht hx
      exact ⟨y, hy, W.central he ht act⟩
    | quad a => exact W.linear_core hg (.long a) he valid ht hx
    | mix a b => exact W.linear_core hg (.short a b) he valid ht hx
    | lin a =>
      obtain ⟨y, act, hy⟩ := hg.translate a ht hx
      exact ⟨y, hy, W.aim_run _ t he act ht rfl⟩
    | cubic a =>
      obtain ⟨y, act, hy⟩ := hg.cube a ht hx
      exact ⟨y, hy, W.aim_run _ t he act ht rfl⟩
  obtain ⟨y, act, hy⟩ := hg.sensor s b hx
  refine ⟨y, hy, W.aim_run _ (fun _ => if b then 1 else -1) he act ?_ ?_⟩
  · split
    · exact .const 1
    · exact .const (-1)
  · cases b <;> ext <;> simp [scalarVal]

def start (j : ι → ℕ) (i) := M.start (W.n i) (j i)

variable {j : ι → ℕ} {v : ι → VGate D.d}

private theorem gate (hg : W.panel.Shows g)
    (valid : ∀ᶠ i in l, j i < k.pulses (W.n i) ∧ (v i).Small)
    {a : Tag D} (fixed : ∀ᶠ i in l, tag (v i) = a)
    (hx : W.Visible g.ratio W.src x) :
    ∃ y, W.Visible g.ratio (fun i => (g.model i).eval (v i) ∘ W.src i) y ∧
      W.Run (fun i => M.compiler (W.n i) (j i) (v i)) (W.start j)
        (W.start (fun i => j i + 1)) x y (err k + 20) := by
  have he : W.Time (W.start j) := W.start_time M (valid.mono fun _ h => h.1.le)
  obtain ⟨y, hy, h⟩ := W.core hg a he (valid.mono fun i h => scalar_le v i h.2) hx
  refine ⟨y, ⟨hy.width, hy.rep.congr ?_⟩, ?_⟩
  · apply (ADom.tendsto_local_fst.eventually fixed).mono
    intro z hz
    rw [← hz, display_eq]
  have hf := he.add (W.poly_time (M.poly_core a))
  have hn : W.Time (fun i => M.cap (W.n i) - M.coreCost (W.n i) a) :=
    (W.cap_time M).of_le (.of_forall fun _ => Nat.sub_le ..)
  have hnarrow : W.Narrow y := hy.width.mono (by unfold radius; est [W.rates.rules])
  apply (h.append (W.fill hn hf hnarrow (by est) (by est [err_le k]))).congr
  · filter_upwards [fixed] with i hi
    rw [← hi]
    rfl
  · filter_upwards [W.large.eventually M.fits] with i hi
    rw [add_assoc, Nat.add_sub_of_le (hi a)]
    exact (Nat.succ_mul ..).symm

/-! ## Virtual vs old units -/

open AGerm

variable {r : ι → D.NB → ℝ} {X Y : ι → D.NPhase → D.NPhase}

-- The gate input does indeed fit on our offset patch.
private theorem visible_src (hr : W.panel.ratio.Rep r) :
    ∃ x, W.Visible r W.src x := by
  let b : LMap l D.phaseDom D.nbDom := .fst
  let z : LMap l D.phaseDom (Set.univ : Set D.Z) := .snd
  let v := W.panel.ratio.pre b • ((const W.H : LGerm l D.phaseDom ℝ) • z.toG)
  have hv : Est W.scale (radius k) v :=
    ((W.good.ratio.est.pre b).smul
      ((Est.const W.H_size.big).smul (z.est.est W.scale))).mono
      (by unfold radius; est [W.rates.rules])
  obtain ⟨x, hb, hz⟩ := Test.make b (hv.bdd (by unfold radius; est [W.rates.rules]))
  refine ⟨x, ⟨?_, ?_⟩⟩
  · unfold Width
    exact hz.symm ▸ hv
  · unfold LMap.Rep
    rw [← x.pair, hb, hz]
    exact Rep.pair LMap.fst_rep
      ((hr.pre LMap.fst_rep).smul ((const_rep W.H).smul LMap.snd_rep))

private def back := W.panel.unit⁻¹.val

private theorem cancel (hr : W.panel.ratio.Rep r)
    {X} (hx : x.Rep X) :
    ∀ᶠ p in (ADom.local l D.phaseDom).filter,
      r p.1 (X p.1 p.2).1 * W.back.rep p.1 (X p.1 p.2).1 = 1 := by
  have h := hr.mul W.back.rep_ok
  rw [show W.panel.ratio * W.back = 1 from W.panel.unit.val_inv] at h
  exact ((Test.base_rep hx).into_iff.mp x.base.into).eventually (h.eventually one_rep)

private theorem visible_exists (hr : W.panel.ratio.Rep r)
    (hx : Width W.scale (radius k) x) :
    ∃ X, W.Visible r X x := by
  let X i p :=
    let z := x.rep i p
    (z.1, W.back.rep i z.1 • z.2)
  refine ⟨X, hx, x.rep_ok.congr ?_⟩
  apply (W.cancel hr x.rep_ok).mono
  intro z hz
  simp only [X, smul_smul, hz, one_smul]

-- Convert back to virtual coordinates. This need not give a Test
-- because virtual offsets need not stay bounded.
private def readZ (x : Test D l) := W.back.pre x.base • x.z

private def readBoth (x : Test D l) := x.base.toG.pair (W.readZ x)

private theorem estZ {p} (hx : Width W.scale p x) :
    Est W.scale (μ + p) (W.readZ x) :=
  (W.good.inv_unit.est.pre x.base).smul hx.z

private theorem repZ (hx : x.Rep X) :
    (W.readZ x).Rep (fun i p => W.back.rep i (X i p).1 • (X i p).2) :=
  (W.back.rep_ok.pre (Test.base_rep hx)).smul (Test.z_rep hx)

private theorem repBoth (hx : x.Rep X) :
    (W.readBoth x).Rep (fun i p => ((X i p).1, W.back.rep i (X i p).1 • (X i p).2)) :=
  Rep.pair (Test.base_rep hx) (W.repZ hx)

private theorem visibleZ (hr : W.panel.ratio.Rep r) (hx : W.Visible r X x) :
    (W.readZ x).Rep (fun i p => (X i p).2) := by
  apply (W.repZ hx.rep).congr
  apply (W.cancel hr hx.rep).mono
  intro z hz
  dsimp only at hz ⊢
  rw [smul_smul, mul_comm, hz, one_smul]

private theorem decoded (hr : W.panel.ratio.Rep r) (hx : W.Visible r X x) :
    ((W.readBoth 1).pre x).Rep X := by
  have e := ((W.repBoth LMap.one_rep).pre x.rep_ok).eq
    (W.repBoth x.rep_ok) (.of_forall fun _ => rfl)
  rw [e]
  have hf := Test.base_rep hx.rep
  exact Rep.pair hf (W.visibleZ hr hx)

private theorem visible_test (hr : W.panel.ratio.Rep r) (hx : W.Visible r X x) :
    ∃ f : Test D l, f.Rep (fun i => rescale ((W.H i ^ 2)⁻¹) ∘ X i) := by
  let d i := (W.H i ^ 2)⁻¹
  let v := (const d : LGerm l D.phaseDom ℝ) • W.readZ x
  have hd : O W.scale (-σ k * (2 : ℕ)) d :=
    (W.H_inv_size.pow 2).congr (.of_forall fun i => inv_pow _ _)
  have hv : GEst 1 v :=
    ((Est.const hd.big).smul (W.estZ hx.width)).bdd (by unfold radius; push_cast; est)
  obtain ⟨f, hb, hz⟩ := Test.make x.base hv
  use f
  unfold LMap.Rep
  rw [← f.pair, hb, hz]
  have hf := Test.base_rep hx.rep
  exact Rep.pair hf ((const_rep d).smul (W.visibleZ hr hx))

private def precisionOut (i : ι) := scaleL (W.n i) ^ (-k.gate - 1)

private theorem decoded_gap (hr : W.panel.ratio.Rep r)
    (hx : W.Visible r X x) (hy : W.Visible r Y y)
    (h : Gap W.scale (err k + 20) x y)
    {z} (hz : z ∈ D.phaseDom) :
    AEst l (fun _ => z) 1 (fun i p => X i p - Y i p) W.precisionOut := by
  have hd : Est W.scale μ (W.readBoth 1) :=
    Est.pair (((Test.base 1).est.est W.scale).mono (by est [μ_eq]))
      ((W.estZ (.zero _ _)).mono (add_zero μ).le)
  apply GEst.aest _ ((W.decoded hr hx).sub (W.decoded hr hy)) hz
  apply (h.near.pre_sub hd.gest).mono
  rw [← W.scale.w_add]
  apply (W.scale.big (show _ ≤ err k + 90 by est [μ_eq])).trans
  apply Asymptotics.isBigO_of_le
  intro i
  rw [Real.norm_of_nonneg (W.w_pos _ i).le, ← W.Lw]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by est)) (err_out k)).trans
    (Real.le_norm_self _)

/-! ## From tests to the gate guarantee -/

def framed (r : ι → D.NB → ℝ) (G : ι → D.NPhase → D.NPhase)
    (i : ι) (x : D.NPhase) : D.NPhase :=
  G i (x.1, r i x.1 • x.2)

theorem src_surj (Y : ι → D.NPhase → D.NPhase) :
    ∃ F : ι → D.NPhase → D.NPhase, Y = fun i => F i ∘ W.src i := by
  use fun i => Y i ∘ rescale ((W.H i)⁻¹)
  funext i p
  simp only [Function.comp_apply, rescale, src, inv_smul_smul₀ (W.H_pos i).ne']

variable {tr : ι → Trace D.NPhase}
  {G G' : ι → D.NPhase → D.NPhase}

private theorem to_realization
    (hr : W.panel.ratio.Rep g.ratio)
    {f : ι → ℕ}
    (hG : (W.frame e).val.Rep G) (hG' : (W.frame f).val.Rep G')
    (hx : W.Visible g.ratio W.src x)
    (hy : W.Visible g.ratio (fun i => (g.model i).eval (v i) ∘ W.src i) y)
    {w} (run : W.Run w e f x y (err k + 20))
    (steps : W.step.Allows tr w) :
    realizes l D.nbDom g.model W.H W.precisionOut v tr (fun i => (w i).length)
      (framed g.ratio G) (framed g.ratio G') := by
  obtain ⟨z, hz, twins⟩ := run.can tr steps
  -- Pull back the output through the exit gauge and then the unit
  -- change so as to report the gate's action in virtual coordinates.
  let y' := (W.frame f)⁻¹.val * z
  have ez : (W.frame f).val * y' = z := (W.frame f).mul_inv_cancel_left z
  have gap : Gap W.scale (err k + 20) y' y := by
    have h := (LMap.Near.refl _ (W.frame f)⁻¹.val).mul hz
    rw [Units.inv_mul_cancel_left] at h
    exact h
  obtain ⟨Y, hy'⟩ := W.visible_exists hr (hy.width.transfer
    (gap.mono (by unfold radius; est [W.rates.rules])))
  obtain ⟨F, rfl⟩ := W.src_surj Y
  refine ⟨F, W.visible_test hr hy', fun _ => W.decoded_gap hr hy' hy gap, ?_⟩
  rw [← ez] at twins
  apply twins.congr
  exact (hG.mul hx.rep).rep_eq.and (hG'.mul hy'.rep).rep_eq

def gateGauge (i : ι) (j : ℕ) :=
  W.chart i (M.start (W.n i) j)

def gateFrame (g : Glass D ι) (i : ι) (j : ℕ) :=
  framed g.ratio (fun i => W.gateGauge i j) i

variable {κ : Type} {u : Filter κ} {ρ : κ → ι}

theorem gauge_rep (h : Tendsto ρ u l) {j : κ → ℕ}
    (hj : ∀ᶠ i in u, j i ≤ k.pulses (W.n (ρ i))) :
    ((W.reindex h).frame ((W.reindex h).start j)).val.Rep
      (fun i => W.gateGauge (ρ i) (j i)) :=
  W.chart_rep h ((W.reindex h).start_time M hj)

theorem gauge_ok (h : Tendsto ρ u l) (j : κ → ℕ)
    (hj : ∀ᶠ i in u, j i ≤ k.pulses (W.n (ρ i))) :
    ∃ f, (W.reindex h).Gauge f ∧ f.val.Rep (fun i => W.gateGauge (ρ i) (j i)) :=
  ⟨_, (W.reindex h).gauge ((W.reindex h).start_time M hj), W.gauge_rep h hj⟩

theorem ratio_reidx (h : Tendsto ρ u l) :
    W.panel.ratio.reidx h = (W.reindex h).panel.ratio := by
  rw [Panel.ratio, AGerm.reidx_mul, reidx_const]
  rfl

/-- Single-gate correctness. Use finite gluing by gate tag. -/
theorem sound (hr : W.panel.ratio.Rep g.ratio) (hg : W.panel.Presents g) :
    Sound k M.compiler W.n W.step.model g.model (W.gateFrame g) := by
  intro κ u ρ h j v tr valid w _ steps
  change (W.step.reindex h).Allows tr w at steps
  rw [W.step_reindex] at steps
  let key i := tag (v i)
  apply realizes.of_parts key
  intro a
  have ha := tendsto_part (l := u) key a
  have ht := h.comp ha
  let T := W.reindex ht
  have hr' : T.panel.ratio.Rep (g.reindex ρ).ratio :=
    W.ratio_reidx ht ▸ hr.reidx ht
  have hg' : T.panel.Shows (g.reindex ρ) :=
    hg.shows ht _ T.good rfl (fun _ => rfl)
  have hv := ha.eventually valid
  obtain ⟨x, hx⟩ := T.visible_src hr'
  obtain ⟨y, hy, run⟩ := T.gate hg' hv part_eq hx
  have hs := steps.reindex ha
  rw [step_reindex, reindex_comp] at hs
  exact T.to_realization hr'
    (W.gauge_rep ht (hv.mono fun _ hh => hh.1.le))
    (W.gauge_rep ht (hv.mono fun _ hh => hh.1))
    hx hy run hs

end World
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
