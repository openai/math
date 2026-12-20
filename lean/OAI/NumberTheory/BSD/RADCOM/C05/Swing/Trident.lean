module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Dynamics
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Control

/-!
# Three excursion witnesses and conclusion of the trial

The three witnesses are obtained on a common extension. We use the source
property first (chooses a particular extension), obtaining a parent W over
the run pick U with no extra mass. Forward excursion used on W. For the
other two excursions we still use U and have both endpoints' rank information
unchanged on all extensions.

Witnesses all lie under this common parent, are close & have high slopes.
With slope lower bounds against directions uniformly in the interior, we
bound their degrees in advance. Then reflect the three witnesses together.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Trial
open Energy Filter OAI.NumberTheory.HeckeWeil.AR

variable {B : Blocks} {v : Dims B} {O : Orchard v}
  {P : O.Path} {H : P.Hull}
  (A : Trial H)

/-- Half the test, a PD lower bound. -/
def core : Form v := (2:ℝ)⁻¹ • A.D

lemma pd_core : A.core.PD := A.pd.smul (by norm_num)

lemma core_le : A.core ≤ A.D :=
  (smul_le_smul_of_nonneg_right (by norm_num : (2:ℝ)⁻¹ ≤ 1) A.pd.nonneg).trans_eq
    (one_smul ..)

/-- Expense for the worst of the three tilts of direction. -/
def drag : ℝ := A.loss + 8 * (A.speed+1)

lemma loss_le_drag : A.loss ≤ A.drag := by
  unfold drag; linarith only [A.speed_nn]

lemma drag_nn : 0 ≤ A.drag := A.loss_nn.trans A.loss_le_drag

def dir (k : Params v A.b) : Fin 3 → Form v :=
  ![A.D, A.D + bend k, A.D - bend k]

lemma core_dir {k} (hk : Valid A.D k) (i) : A.core ≤ A.dir k i := by
  fin_cases i
  · exact A.core_le
  · exact A.core_le.trans (le_add_of_nonneg_right hk.bend_nonneg)
  · exact hk.sub_ge

lemma dir_le {k} (hk : Valid A.D k) (i) : A.dir k i ≤ A.D+A.D := by
  fin_cases i
  · exact le_add_of_nonneg_right A.pd.nonneg
  · exact add_le_add le_rfl hk.bend_le
  · exact (sub_le_self A.D hk.bend_nonneg).trans (le_add_of_nonneg_right A.pd.nonneg)

namespace Run

variable {A} (R : A.Run)

def baseGain (t : ℝ) : ℝ := A.gain R.s A.D R.stage (R.pick t)

def bonus (k : Params v A.b) (t : ℝ) : Fin 3 → ℝ :=
  ![0, R.pulse.a k t / k.2, -(R.pulse.z k t / k.2)]

/-- A leg of the trident, in an extension. -/
structure Leg (ε : ℝ) (k : Params v A.b) (t : ℝ) (i : Fin 3) (j : O.Stage)
    (W V : O.Term) : Prop where
  fresh : O.Fresh j V
  le : V ≤ W
  rank : R.pulse.r t ≤ O.r j V + ε
  slope : R.baseGain t + R.bonus k t i ≤ (A.dir k i).dot (O.d j V) + ε

lemma Leg.extend {R : A.Run} {ε k t i j W V j'}
    (h : R.Leg ε k t i j W V) (hj : j ≤ j') :
    R.Leg ε k t i j' W V where
  fresh := A.fits.fresh_mono hj h.fresh
  le := h.le
  rank := by rw [A.basic.r_stable hj h.fresh]; exact h.rank
  slope := by rw [A.basic.d_stable hj h.fresh]; exact h.slope

structure Fork (ε : ℝ) (k : Params v A.b) (t : ℝ) where
  j : O.Stage
  W : O.Term
  V : Fin 3 → O.Term
  later : R.stage ≤ j
  le : R.pick t ≤ W
  rank : O.r j W = R.pulse.r t
  leg (i) : R.Leg ε k t i j W (V i)

structure Ready (ε : ℝ) (k : Params v A.b) (t : ℝ) : Prop where
  valid : Valid A.D k
  mem : t ∈ A.window
  rank : R.s * (A.drag + 2 * A.S.cap A.D) ≤ ε
  deg : R.s * (A.S.cap A.D)^2 ≤ ε
  lower (i) : -A.drag ≤ R.baseGain t + R.bonus k t i

end Run

lemma eventually_ready {ε} (he : 0 < ε) :
    ∀ᶠ R in A.fine, ∀ k, Valid A.D k → ∀ t ∈ A.window, R.Ready ε k t := by
  have small (c : ℝ) : ∀ᶠ R in A.fine, R.s * c ≤ ε :=
    (A.step.mul_const c).eventually (ge_mem_nhds (by simpa))
  filter_upwards [A.a_bounded, A.close zero_lt_one, small (A.drag + 2 * A.S.cap A.D),
    small ((A.S.cap A.D)^2)] with R ha hc hr hd k hk t ht
  refine ⟨hk, ht, hr, hd, ?_⟩
  intro i
  rw [drag, neg_add]
  apply add_le_add (R.gain_lower ht)
  fin_cases i
  · change _ ≤ 0
    linarith only [A.speed_nn]
  · apply (le_div_iff₀ hk.pos).mpr
    linarith only [(abs_le.mp (ha k hk t ht)).1,
      mul_le_mul_of_nonneg_left hk.range.1
        (show 0 ≤ A.speed+1 by linarith only [A.speed_nn])]
  · apply neg_le_neg
    apply (div_le_iff₀ hk.pos).mpr
    linarith only [hc k hk t ht, R.a_upper hk ht, A.speed_nn,
      mul_le_mul_of_nonneg_left hk.range.1
        (show 0 ≤ A.speed+1 by linarith only [A.speed_nn])]

namespace Run.Ready

variable {A} {R : A.Run} {ε : ℝ} {k : Params v A.b} {t : ℝ} (h : R.Ready ε k t)
include h

lemma make (i : Fin 3) {j U W} (hu : O.Fresh j U) (hw : U ≤ W)
    {X Y : Form v} (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : Y ≤ A.D+A.D)
    (dir : Y-X = A.dir k i)
    (full : R.pulse.r t ≤ A.S.r (R.s • Y) j U + R.s * A.drag)
    (last : R.s * (R.baseGain t + R.bonus k t i) ≤
      A.S.r (R.s • Y) j U - A.S.r (R.s • X) j U) :
    ∃ j' V, j ≤ j' ∧ R.Leg ε k t i j' W V := by
  obtain ⟨j', V, hj, hv, hvu, sl, ran⟩ :=
    A.fits.excursion R.small hx hxy hy hu last
  rw [dir] at sl
  exact ⟨j', V, hj, hv, hvu.trans hw, by linarith only [full, ran, h.rank],
    sl.trans (add_le_add le_rfl h.deg)⟩

lemma direct (i : Fin 3) {j U W} (hu : O.Fresh j U) (hw : U ≤ W)
    (rank : O.r j U = R.pulse.r t)
    (le : R.baseGain t + R.bonus k t i ≤ A.gain R.s (A.dir k i) j U) :
    ∃ j' V, j ≤ j' ∧ R.Leg ε k t i j' W V := by
  have last := mul_le_mul_of_nonneg_left le R.pos.le
  rw [A.gain_eq R.pos, rank] at last
  refine h.make i hu hw le_rfl (A.pd_core.nonneg.trans (A.core_dir h.valid i))
    (A.dir_le h.valid i) (sub_zero _) ?_ ?_
  · linarith only [last, mul_le_mul_of_nonneg_left (h.lower i) R.pos.le]
  · rwa [smul_zero, A.fits.r_zero, rank]

lemma backward {j W} (hj : R.stage ≤ j) (hle : R.pick t ≤ W) :
    ∃ j' V, j ≤ j' ∧ R.Leg ε k t 2 j' W V := by
  have hu := R.fresh h.mem
  refine h.make 2 (A.fits.fresh_mono hj hu) hle h.valid.bend_nonneg
    h.valid.bend_le R.small.le_add rfl ?_ ?_
  · rw [(A.fits.ranks R.small.endpoint).r_stable hj hu]
    change O.r _ _ ≤ _
    have lb := (neg_le_neg A.loss_le_drag).trans (R.gain_lower h.mem)
    linarith only [mul_le_mul_of_nonneg_left lb R.pos.le,
      A.gain_eq R.pos A.D R.stage (R.pick t)]
  · rw [(A.fits.ranks R.small.endpoint).r_stable hj hu, (A.fits.ranks
      (R.small.mem h.valid.bend_nonneg (h.valid.bend_le.trans R.small.le_add))).r_stable hj hu]
    exact R.back_gain h.valid h.mem

theorem fork : Nonempty (R.Fork ε k t) := by
  have hu := R.fresh h.mem
  obtain ⟨j,W,hj,hw,hle,r,fw⟩ := R.source h.valid hu
  obtain ⟨j₁,V₁,h₁,v₁⟩ := h.direct 1 hw le_rfl r fw
  obtain ⟨j₂,V₂,h₂,v₂⟩ := h.backward (hj.trans h₁) hle
  have ht := (hj.trans h₁).trans h₂
  obtain ⟨j₃,V₀,h₃,v₀⟩ := h.direct 0 (A.fits.fresh_mono ht hu) hle
    (A.basic.r_stable ht hu) (by
      change A.gain _ _ _ _ + 0 ≤ A.gain _ A.D _ _
      rw [A.gain_stable R.small.endpoint ht hu, add_zero])
  refine ⟨⟨j₃, W, ![V₀,V₁,V₂], ht.trans h₃, hle,
    (A.basic.r_stable ((h₁.trans h₂).trans h₃) hw).trans r, ?_⟩⟩
  intro i
  fin_cases i
  · exact v₀
  · exact v₁.extend (h₂.trans h₃)
  · exact v₂.extend h₃

end Run.Ready

namespace Run

variable {A} {R : A.Run} {δ : ℝ} {k : Params v A.b} {t : ℝ}

structure Copy (F : R.Fork δ k t) where
  term : Fin 3 → O.Term
  named (i) : P.Named (term i)
  rank (i) : |P.r (term i) - O.r F.j (F.V i)| ≤ δ
  deg (i) : ‖P.d (term i) - O.d F.j (F.V i)‖ ≤ δ
  meet (i l) : |P.r (term i ⊓ term l) - O.r F.j (F.V i ⊓ F.V l)| ≤ δ
  charge (i a) :
    |P.r (term i ⊓ A.Q.cut a) - O.r F.j (F.V i ⊓ A.Q.cut a)| ≤ δ

end Run

lemma reflect {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ R in A.fine, ∀ {k t}, R.Ready δ k t →
      ∀ F : R.Fork δ k t, Nonempty (Run.Copy F) := by
  have compact := A.pd_core.compact_cap O.ceiling
    (-A.drag - δ - (A.D+A.D).dot O.ceiling)
  obtain ⟨c,hc⟩ := (compact.image continuous_norm).bddAbove
  let e := Fintype.equivFin A.Q.ι
  have h := A.reflects 3 (fun i => A.Q.cut (e.symm i)) (fun _ => A.named _) c hd
  filter_upwards [A.start_late.eventually h] with R hr k t ready F
  have bounded (i) : ‖O.d F.j (F.V i)‖ ≤ c := by
    have leg := F.leg i
    have bd := (A.basic.ceil leg.fresh).bound (A.basic.r_le ..)
    refine hc ⟨_, ⟨bd, ?_⟩, rfl⟩
    have v := (Form.monotone_dot (sub_nonneg.mpr (A.core_dir ready.valid i)) bd).trans
      (Form.dot_le_dot ((sub_le_self _ A.pd_core.nonneg).trans (A.dir_le ready.valid i))
        O.ceiling_nonneg)
    rw [map_sub, LinearMap.sub_apply] at v
    linarith only [v, leg.slope, ready.lower i]
  obtain ⟨z,zn,zr,zd,zm,zq⟩ := hr F.j (R.above.trans F.later) F.V
    (fun i => (F.leg i).fresh) bounded
  exact ⟨⟨z, zn, (fun i => (zr i).le), (fun i => (zd i).le), (fun i l => (zm i l).le),
    fun i a => by simpa using (zq i (e a)).le⟩⟩

namespace Run

variable {A} {R : A.Run} {δ : ℝ} {k : Params v A.b} {t : ℝ}

lemma Fork.rank_le (F : R.Fork δ k t) (i) : O.r F.j (F.V i) ≤ R.pulse.r t :=
  (A.basic.r_mono _ (F.leg i).le).trans_eq F.rank

namespace Copy

variable {F : R.Fork δ k t} (z : Copy F)

def point (i : Fin 3) : H.L × Form v := (H.cut (z.term i), P.d (z.term i))

lemma limits (i) : H.Limits (z.point i).1 (z.point i).2 :=
  H.limits_cut (z.named i)

lemma rank_err (i) : |len (z.point i).1 - R.pulse.r t| ≤ 2*δ := by
  rw [point, H.len_cut (z.named i)]
  rw [abs_le]
  obtain ⟨l,u⟩ := abs_le.mp (z.rank i)
  constructor <;> linarith only [l,u,F.rank_le i,(F.leg i).rank]

lemma dist_err (i l) : dist (z.point i).1 (z.point l).1 ≤ 6*δ := by
  have part (i l) : gap (z.point i).1 (z.point l).1 ≤ 3*δ := by
    simp only [gap, point, ← H.inf (z.named i) (z.named l), H.len_cut (z.named i),
      H.len_cut (P.named_inf (z.named i) (z.named l))]
    linarith only [(abs_le.mp (z.rank i)).2, (abs_le.mp (z.meet i l)).1,
      A.basic.r_val F.j (F.V i) (F.V l),
      (A.basic.r_mono _ (sup_le (F.leg i).le (F.leg l).le)).trans_eq F.rank, (F.leg l).rank]
  rw [dist_eq_d1, d1]
  linarith only [part i l, part l i]

variable (h : R.Ready δ k t)
include h

lemma net_err (hd : 0 ≤ δ) (i) :
    A.Q.net t (A.S.r (R.s • A.D) R.stage) (R.pick t)
      - A.Q.net t P.r (z.term i) ≤ A.budget * (3*δ) := by
  have gain {U} (hu : O.Fresh R.stage U) :
      A.S.r (R.s • A.D) R.stage U - O.r R.stage U ≤ δ :=
    (A.fits.base_gain R.small A.pd.nonneg R.small.le_add hu).trans
      ((mul_le_mul_of_nonneg_left (by linarith only [A.drag_nn, A.cap_nn])
        R.pos.le).trans h.rank)
  have fresh := R.fresh h.mem
  refine (A.Q.net_sub_le t ?_ ?_).trans (mul_le_mul_of_nonneg_right
    (A.budget_le h.mem) (by positivity))
  · have abs_gain : |A.S.r (R.s • A.D) R.stage (R.pick t) - R.pulse.r t| ≤ δ := by
      refine abs_le.mpr ⟨?_, gain fresh⟩
      change _ ≤ _ - O.r _ _
      have lb : -(A.drag + 2 * A.S.cap A.D) ≤ A.gain R.s A.D R.stage (R.pick t) := by
        linarith only [R.gain_lower h.mem, A.loss_le_drag, A.cap_nn]
      linarith only [mul_le_mul_of_nonneg_left lb R.pos.le,
        A.gain_eq R.pos A.D R.stage (R.pick t), h.rank]
    have e := z.rank_err i
    simp only [point, H.len_cut (z.named i)] at e
    rw [abs_sub_comm] at e
    exact (abs_sub_le _ (R.pulse.r t) _).trans ((add_le_add abs_gain e).trans_eq (by ring))
  · intro a
    have fp := A.basic.fresh_inf fresh (R.ready a)
    let Y := R.pick t ⊓ A.Q.cut a
    have low : O.r F.j (Y ⊓ F.V i) ≤ O.r F.j (F.V i ⊓ A.Q.cut a) :=
      A.basic.r_mono _ (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    have high : O.r F.j (Y ⊔ F.V i) ≤ R.pulse.r t :=
      (A.basic.r_mono _ (sup_le (inf_le_left.trans F.le) (F.leg i).le)).trans_eq F.rank
    have v := A.basic.r_val F.j Y (F.V i)
    rw [A.basic.r_stable F.later fp] at v
    linarith only [low, high, v, gain fp, (F.leg i).rank, (abs_le.mp (z.charge i a)).1]

lemma score_err (hd : 0 ≤ δ) (i) :
    A.obj R.s R.stage t (R.pick t) + R.bonus k t i ≤
      A.prize.score (A.dir k i) t (z.point i) +
        δ * (1 + (A.D+A.D).dot 1 + 3*A.budget) := by
  have nd := A.pd_core.nonneg.trans (A.core_dir h.valid i)
  have d := (Form.abs_dot_le_of_nonneg nd (P.d (z.term i) - O.d F.j (F.V i))).trans
    (mul_le_mul (z.deg i) (Form.dot_le_dot (A.dir_le h.valid i) zero_le_one)
      (Form.dot_nonneg nd zero_le_one) hd)
  rw [map_sub] at d
  rw [obj, point, A.prize_score _ _ (z.named i)]
  have sl := (F.leg i).slope
  unfold baseGain at sl
  linarith only [(abs_le.mp d).1, z.net_err h hd i, sl]

end Copy
end Run

open scoped Topology

lemma trident {ε} (he : 0 < ε) :
    ∀ᶠ R in A.fine, ∀ k, Valid A.D k → ∀ t ∈ A.window,
      Nonempty (Pulse.Witness A.prize A.D k t
        (R.pulse.a k t) (R.pulse.z k t) (R.pulse.r t) ε) := by
  let c := 1 + (A.D+A.D).dot 1 + 3*A.budget
  obtain ⟨δ,hδ,dc⟩ : ∃ δ ∈ Set.Ioc 0 (ε/6), δ*c ≤ ε/2 := by
    have id : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    exact ((show ∀ᶠ δ in 𝓝[>] 0, δ ∈ Set.Ioc 0 (ε/6) from
      Ioc_mem_nhdsGT (by positivity)).and
        ((id.mul_const c).eventually (ge_mem_nhds (by rw [zero_mul]; positivity)))).exists
  filter_upwards [A.eventually_ready hδ.1, A.reflect hδ.1, A.dominates (half_pos he)]
    with R rd cp dom k hk t ht
  have h := rd k hk t ht
  obtain ⟨F⟩ := h.fork
  obtain ⟨z⟩ := cp h F
  have le (i) {x} (hx : x ∈ closure H.graph) :
      A.prize.score A.D t x + R.bonus k t i ≤
        A.prize.score (A.dir k i) t (z.point i) + ε := by
    unfold c at dc
    linarith only [dom t ht x hx, z.score_err h hδ.1.le i, dc]
  refine ⟨⟨z.point 0, z.point 1, z.point 2, z.limits _, z.limits _, z.limits _,
    (z.rank_err 0).trans (by linarith only [he,hδ.2]),
    (z.dist_err 0 1).trans (by linarith only [hδ.2]),
    (z.dist_err 0 2).trans (by linarith only [hδ.2]),
    ?_, fun hx => le 1 hx, fun hx => le 2 hx⟩⟩
  intro x hx
  rw [← add_zero (A.prize.score A.D t x)]
  exact le 0 hx

theorem produces {ε : ℝ} (he : 0 < ε) :
    ∃ p : Pulse v A.b, p.Laws A.prize A.D A.l A.h ε := by
  suffices ∀ᶠ R in A.fine, R.pulse.Laws A.prize A.D A.l A.h ε from
    let ⟨R,h⟩ := this.exists
    ⟨R.pulse,h⟩
  filter_upwards [A.step.eventually (ge_mem_nhds he), A.close he,
    A.low he, A.trident he] with R small close low trident
  exact ⟨R.pos, small, close _, R.high_q, low _, R.integrable,
    fun hk hk' _ _ ht le hu =>
      (R.release hk hk' ht le hu).trans (add_le_add le_rfl small), trident _⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard.Trial


/-! ## Extension from named charges

Finally, approximate an arbitrary charge on limiting degrees. Pulse laws
are stable under this approximation, with slight worsening of accuracy.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {O : Orchard v}
  {P : O.Path} {H : P.Hull}

lemma approximate (Q : H.Prize) (D : Form v) (b : B) (l : ℝ)
    {ε} (he : 0 < ε) :
    ∃ (C : Charge O) (hc : C.Named P), C.toWeights = Q.toWeights ∧
      (∀ X t x, |Q.score X t x - (H.lift C hc).score X t x| ≤ ε) ∧
      ∀ k : Params v b, Valid D k →
        Pulse.base Q D l k ≤ Pulse.base (H.lift C hc) D l k + ε := by
  have sm : Tendsto (fun s : ℝ => Q.size*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id'.mpr nhdsWithin_le_nhds).const_mul Q.size :
      Tendsto (fun s => Q.size*s) (𝓝[>] 0) (𝓝 (Q.size * 0)))
  obtain ⟨s,hs,h1,h2⟩ : ∃ s > 0, Q.size*s ≤ ε ∧ Q.size*s*D.dot 1 ≤ ε :=
    ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
      ((sm.eventually (ge_mem_nhds he)).and
        ((sm.mul_const _).eventually (ge_mem_nhds (by rw [zero_mul]; exact he))))).exists
  have each (i : Q.ι) : ∃ U, P.Named U ∧ dist (Q.cut i) (H.cut U) ≤ s ∧
      ‖Q.award i - P.d U‖ ≤ s := by
    obtain ⟨_, ⟨U,hu,rfl⟩, e⟩ := Metric.mem_closure_iff.mp (Q.limits i) s hs
    rw [Prod.dist_eq, dist_eq_norm (E := Form v)] at e
    exact ⟨U, hu, max_le_iff.mp e.le⟩
  choose u hu hd he' using each
  let C : Charge O := ⟨Q.toWeights, u⟩
  have hc : C.Named P := hu
  let Q' := H.lift C hc
  refine ⟨C,hc,rfl,?_,?_⟩
  · intro X t x
    have pay : |Q.pay x.1 - Q'.pay x.1| ≤ ε := by
      change |(_ + _) - ((∑ i, Q.c i * len (x.1 ⊓ H.cut (u i))) + Q.b*len x.1)| ≤ ε
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      apply le_trans _ h1
      rw [Weights.size, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (Q.nonneg i)]
      apply mul_le_mul_of_nonneg_left _ (Q.nonneg i)
      exact (abs_sub_le_d1 ..).trans ((d1_inf_left_le ..).trans (by
        rw [← dist_eq_d1]; exact hd i))
    rw [Path.Hull.Prize.score, Path.Hull.Prize.score,
      sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]
    exact pay
  · intro k hk
    have deg : ‖Q.degree - Q'.degree‖ ≤ Q.size*s := by
      change ‖(_ + _) - ((∑ i, Q.c i • P.d (u i)) + Q.b • P.d ⊤)‖ ≤ _
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Weights.size, Finset.sum_mul]
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Q.nonneg i)]
      exact mul_le_mul_of_nonneg_left (he' i) (Q.nonneg i)
    have h := (Form.abs_dot_le_of_nonneg (quad_nonneg k) (Q.degree - Q'.degree)).trans
      ((mul_le_mul deg (Form.dot_le_dot hk.quad_le zero_le_one)
        (Form.dot_nonneg (quad_nonneg k) zero_le_one)
        ((norm_nonneg _).trans deg)).trans h2)
    rw [map_sub] at h
    change Pulse.base Q D l k ≤ Pulse.base Q' D l k + ε
    unfold Pulse.base
    linarith only [(abs_le.mp h).2]

lemma Pulse.change_prize {Q Q' : H.Prize} {D} {b : B} {p : Pulse v b} {l h ε}
    (hp : p.Laws Q' D l h (ε/3))
    (sc : ∀ X t x, |Q.score X t x - Q'.score X t x| ≤ ε/3)
    (ba : ∀ k : Params v b, Valid D k → Pulse.base Q D l k ≤ Pulse.base Q' D l k + ε/3) :
    p.Laws Q D l h ε := by
  have le : ε/3 ≤ ε := by linarith only [hp.pos,hp.small]
  refine ⟨hp.pos, hp.small.trans le,
    fun hk t ht => (hp.close hk t ht).trans (add_le_add le_rfl le), hp.high,
    fun {k} hk => by linarith only [ba k hk, hp.low hk, hp.small, hp.pos],
    hp.integrable, fun hk hk' t u ht htu hu =>
      (hp.release hk hk' t u ht htu hu).trans (add_le_add le_rfl le), ?_⟩
  intro k hk t ht
  obtain ⟨w⟩ := hp.trident hk t ht
  refine ⟨⟨w.x, w.y, w.u, w.lx, w.ly, w.lu, w.rank.trans le, w.dy.trans le,
    w.du.trans le, ?_, ?_, ?_⟩⟩
  · intro c hc
    linarith only [w.flat hc, (abs_le.mp (sc D t c)).2, (abs_le.mp (sc D t w.x)).1]
  · intro c hc
    linarith only [w.forward hc, (abs_le.mp (sc D t c)).2,
      (abs_le.mp (sc (D + bend k) t w.y)).1]
  · intro c hc
    linarith only [w.back hc, (abs_le.mp (sc D t c)).2,
      (abs_le.mp (sc (D - bend k) t w.u)).1]

public theorem dynamics : Dynamics where
  pulsates {B v O P} H good refl := by
    obtain ⟨S,f⟩ := good
    refine ⟨2*S.pace, mul_pos (by norm_num) S.pace_pos, ?_⟩
    intro Q D pd l h cover b ε he
    have h3 : 0 < ε/3 := by positivity
    obtain ⟨C,hc,e,sc,ba⟩ := approximate Q D b l h3
    have ready : ∀ᶠ n in atTop, C.Fresh (P.stage n) :=
      eventually_all.mpr fun i => P.fresh (hc i)
    obtain ⟨n,hn⟩ := ready.exists
    let A : Trial H := ⟨S,f,refl,D,pd,C,hc,n,hn,b,l,h, by rwa [e]⟩
    obtain ⟨p,hp⟩ := A.produces h3
    exact ⟨p, Pulse.change_prize hp sc ba⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
