module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Profile

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

/-- Unit-width spectator at stage i. -/
structure Spectator (E : Experiment W G) (i : G.Tree W) (u : QCol ℕ) (b : ℝ) where
  key : ℕ
  y : QCol ℕ
  step : i.toStage.Step W.k G.work G.coords.axes key u y 1
  hit : y.adj * E.q = b • 1

variable {E : Experiment W G} {u : QCol ℕ} {b : ℝ}

lemma Experiment.spectator (E : Experiment W G) (nz : E.q ≠ 0)
    (hu : W.k.Pin i.axes E.color u) (b : ℝ) : Nonempty (Spectator E i u b) := by
  obtain ⟨k,⟨mem,hk⟩,fresh⟩ := (E.ok.infinite E.color).exists_notMem_finset i.axes
  let y := (b / ‖E.q‖ ^ 2) • E.q
  have hy := E.pin_q.smul (b / ‖E.q‖ ^ 2)
  refine ⟨k, y, ⟨mem, fresh, by rw [hk]; exact hu, by rw [hk]; exact hy, one_pos⟩, ?_⟩
  unfold y
  rw [QMat.adj_smul, QMat.smul_mul, QMat.adj_mul_col, smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))]

namespace Spectator

variable (S : Spectator E i u b)

def next : G.Tree W := i.advance S.step.to

lemma le : i ≤ S.next := Grove.Tree.le_advance S.step.to

lemma above : W.Above i.axes S.next.axes := E.above S.le

lemma axes : S.next.axes = insert S.key i.axes := rfl

lemma border : S.next.border = i.border.extend S.key u S.y 1 := rfl

lemma norm : E.norm S.next = E.norm i := by simp [Experiment.norm, Lab.scale, border]

def row : QRow ℕ := QMat.unitRow S.key

def drum (a : ℝ) : Drum := ⟨S.row,a⟩

def offset (a : ℝ) : HMat ℕ := (S.drum a).w

lemma ray : W.k.RayOn S.next.axes S.row := .unitRow (Finset.mem_insert_self ..)

lemma valid_drum {a} (pos : 0 ≤ a) : (S.drum a).Valid W.k S.next.axes := ⟨S.ray,pos⟩

lemma offset_eq (a) : S.offset a = a • (QMat.unitCol S.key).cov := by
  apply HMat.ext
  simp [offset, Drum.w_eq, drum, row, HMat.mat_sq, HMat.mat_cov]

lemma offset_add (a c) : S.offset (a+c) = S.offset a + S.offset c := by
  simp only [offset_eq,add_smul]

lemma offset_zero : S.offset 0 = 0 := by simp [offset_eq]

lemma valid_offset (a) : W.Valid S.next.axes (S.offset a) := by
  rw [S.offset_eq]
  exact (Kinds.Pin.unitCol (Finset.mem_insert_self ..)).cov.smul trivial

def slide (P : Patch W) (a : ℝ) : Patch W := P.shift (S.offset a)

lemma slide_zero (P) : S.slide P 0 = P := by
  simp [slide, offset_zero, Patch.shift]

lemma valid (p : P.Valid i.axes) (a) : (S.slide P a).Valid S.next.axes :=
  (p.mono S.above).shift (S.valid_offset a)

def tilt (a : ℝ) : Border :=
  i.border.plusCov u S.y (a / (1 + a))

lemma tilt_valid (a) : (S.tilt a).Valid W.k i.axes G.coords.axes :=
  (E.stage i).border.plusCov S.step.left S.step.right _

lemma tilt_A (a) : (S.tilt a).A = i.border.A + (a/(1+a)) • u.cov := rfl

lemma tilt_C (a) :
    (S.tilt a).C * E.q = i.border.C * E.q + (a / (1+a) * b) • u := by
  dsimp [tilt,Border.plusCov]
  rw [QMat.add_mul,QMat.smul_mul,QMat.mul_assoc,S.hit,QMat.mul_smul,QMat.mul_one,smul_smul]

lemma tilt_D (a) :
    (S.tilt a).D.quad E.q = i.border.D.quad E.q + a / (1+a) * b^2 := by
  dsimp [tilt,Border.plusCov]
  rw [HMat.add_quad, HMat.smul_quad, QMat.cov_quad, S.hit, norm_smul, QMat.norm_one]
  simp

lemma not_axes : S.key ∉ E.axes i :=
  fun h => (Finset.mem_union.mp h).elim S.step.fresh (fun k => (E.fresh k).2 S.step.mem)

lemma axes_insert : E.axes S.next = insert S.key (E.axes i) := by
  simp [Lab.axes, S.axes]

lemma pin_ext : W.k.Pin (E.axes i) (W.k S.key) (u + E.Z.adj * S.y) :=
  (S.step.left.mono Finset.subset_union_left).add
    ((E.cross.adj.mul_pin S.step.right).mono Finset.subset_union_right)

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending]
include hW

lemma eliminate {c z} (h : Term W i.axes c z) (w : W.Valid E.r A) {a : ℝ} (pos : 0 < 1+a) :
    len (z (E.axes S.next) E.F (S.offset a + S.next.border.appendWidth E.Z A)) =
      (1+a) * len (z (E.axes i) E.F ((S.tilt a).appendWidth E.Z A)) := by
  classical
  have v := h.freeze (E.test i E.curve.face .zero)
  have r := v.spectator (E.ok.sub S.step.mem) S.not_axes
    ((E.stage i).border.appendWidth E.cross w) S.pin_ext pos
  simp only [Ev.freeze_apply, Finset.union_empty, zero_add, mul_one] at r
  rw [S.axes_insert, S.offset_eq, S.border, Border.extend_appendWidth, tilt, Border.plusCov_appendWidth]
  exact r

variable [HMat.RegionTheory]

lemma raw (h : P.Valid i.axes) (w : W.Valid E.r A) {a : ℝ} (pos : 0 < 1+a) :
    E.raw S.next (S.slide P a) A =
      (1+a) * P.profile i.axes (S.tilt a) E.q (A.quad E.x) := by
  rw [← E.append_profile h w (S.tilt_valid a), Experiment.raw, Experiment.start,
      Lab.loc, E.center_add, S.norm]
  dsimp [Patch.wt, Patch.seg, Seg.w, Shot.cut, Loc.read, slide, Patch.shift]
  rw [S.eliminate h.upper w pos, S.eliminate h.lower w pos,
    ← mul_sub, mul_left_comm]
  rfl

lemma price (h : P.Valid i.axes) (w : W.Valid E.r A) {a : ℝ} (pos : 0 < 1+a) :
    E.price S.next (S.slide P a) A =
      (1+a) * P.asym i.axes (S.tilt a) E.q (A.quad E.x) := by
  refine tendsto_nhds_unique (E.eu_inf (S.valid h a) w)
    (E.intercept (S.valid h a) w (r := (1+a) * P.slope i.axes (S.tilt a)) ?_)
  have v := h.profile_shift (S.tilt_valid a) E.pin_q (A.quad E.x)
  refine ((v.comp E.grow_inf).const_mul (1+a)).congr ?_
  intro n
  rw [Function.comp_apply, S.raw h (E.valid_bump w n) pos, E.bump_quad, mul_sub, mul_left_comm (1+a) (E.grow n)]

end Spectator

namespace Spectator
variable (S : Spectator E i 0 b)

lemma profile_flat (a t : ℝ) :
    P.profile i.axes (S.tilt a) E.q t =
      P.profile i.axes i.border E.q (t + a/(1+a)*b^2) := by
  rw [Patch.profile_eq, Patch.profile_eq, S.tilt_A, S.tilt_C, S.tilt_D,
    add_comm (i.border.D.quad E.q), ← add_assoc t]
  simp [tilt]

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

omit [HMat.RegionTheory] in
lemma asym_flat (h : P.Valid i.axes) (a t : ℝ) :
    P.asym i.axes (S.tilt a) E.q t =
      P.asym i.axes i.border E.q (t + a/(1+a)*b^2) := by
  have k : P.slope i.axes (S.tilt a) = P.slope i.axes i.border := by
    rw [Patch.slope_eq, Patch.slope_eq, S.tilt_A]
    simp [tilt]
  refine tendsto_nhds_unique (h.profile_shift (S.tilt_valid a) E.pin_q t)
    ((h.profile_shift (E.stage i).border E.pin_q _).congr ?_)
  intro z
  rw [S.profile_flat, k, add_assoc]

lemma bend (h : P.Valid i.axes) (w : W.Valid E.r A) :
    Tendsto (fun n =>
      E.raw S.next P (E.bump A n) -
      2 * E.raw S.next (S.slide P 1) (E.bump A n) +
      E.raw S.next (S.slide P 2) (E.bump A n)) atTop (𝓝 0) := by
  have aux (a) (ha : 0 < 1 + a) :
      Tendsto (fun n =>
        E.raw S.next (S.slide P a) (E.bump A n) -
        (1+a) * P.asym i.axes i.border E.q (E.grow n + A.quad E.x + a/(1+a)*b^2))
        atTop (𝓝 0) := by
    have k := ((h.profile_inf (E.stage i).border E.pin_q).comp
      (tendsto_atTop_add_const_right _ (a/(1+a)*b^2)
        (tendsto_atTop_add_const_right _ (A.quad E.x) E.grow_inf))).const_mul (1+a)
    rw [mul_zero] at k
    refine k.congr ?_
    intro n
    rw [S.raw h (E.valid_bump w n) ha, S.profile_flat, E.bump_quad, Function.comp_apply, mul_sub]
  have k := ((aux 0 (by norm_num)).sub ((aux 1 (by norm_num)).const_mul 2)).add
    (aux 2 (by norm_num))
  simp only [mul_zero, sub_zero, add_zero] at k
  refine k.congr ?_
  intro n
  rw [slide_zero]
  unfold Patch.asym
  ring

lemma vanish (w : W.Valid E.r A) :
    Triple.Vanish i.axes
      (fun n => (S.drum 1).pencil W (E.start S.next (E.bump A n))) := by
  have k (n) : (E.start S.next (E.bump A n)).Valid W i.axes :=
    World.On.weaken (E.valid_start S.next (E.valid_bump w n)) S.above.sub
  have v := (S.valid_drum zero_le_one).mono
    (Finset.subset_union_left (s₂ := E.r))
  refine ⟨fun n => v.pencil (k n), ?_⟩
  intro P h
  have l := (S.bend h w).div_const (E.norm S.next)
  rw [zero_div] at l
  refine l.congr ?_
  intro n
  dsimp only [Triple.chi, Drum.pencil, Triple.fork]
  rw [h.wt_pair ((k n).jump v.w) ((k n).jump v.w)]
  unfold Experiment.raw
  rw [mul_left_comm (2:ℝ), ← mul_sub, ← mul_add,
    mul_div_cancel_left₀ _ (E.pos_norm S.next).ne', two_mul]
  simp only [slide, Patch.wt, Patch.seg_shift]
  rw [show (2 : ℝ) = 1+1 by norm_num, offset_add]
  simp only [Loc.jump, add_assoc]
  rfl

lemma pinhole (h : P.Valid i.axes) (w : W.Valid E.r A) :
    Tendsto (E.err S.next ((S.drum 1).pinhole P) A) atTop (𝓝 0) := by
  let K := (S.drum 1).pinhole P
  have r : Tendsto (fun n => E.raw S.next K (E.bump A n)) atTop (𝓝 0) := by
    simp only [K, Experiment.raw, Drum.pinhole_wt]
    simpa only [mul_zero] using ((S.vanish w).h h).const_mul (E.norm S.next)
  have d : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have v := (S.valid_drum zero_le_one).pinhole (h.mono S.above)
  have k := (r.const_mul 2).add (r.comp d)
  rw [mul_zero, add_zero] at k
  exact k.congr (fun n => (E.err_eq v w n).symm)

/-- Large probe-spectator cross makes any fixed tail patch cheap,
in the forward shift by 1 on this axis. -/
lemma cheap (nz : E.q ≠ 0) (h : P.Valid i.axes) (w : W.Valid E.r A)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ b, ∃ S : Spectator E i 0 b, ∀ᶠ n in atTop, E.co S.next (S.slide P 1) A n < ε := by
  obtain ⟨c,z,f,k,m,epi⟩ := h.cover
  let K := Patch.term W c z
  have p := m.src
  obtain ⟨b,hb⟩ : ∃ b : ℝ,
      K.profile i.axes i.border E.q (A.quad E.x + 1/(1+1)*b^2) -
      K.asym i.axes i.border E.q (A.quad E.x + 1/(1+1)*b^2) < ε/(1+1) := by
    have t : Tendsto (fun b : ℝ => A.quad E.x + 1/(1+1)*b^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop (by decide)).const_mul_atTop (by norm_num))
    exact (((p.profile_inf (E.stage i).border E.pin_q).comp t).eventually
      (gt_mem_nhds (show 0 < ε/(1+1) by positivity))).exists
  obtain ⟨S⟩ := E.spectator (i := i) nz .zero b
  have lt : E.raw S.next (S.slide K 1) A - E.price S.next (S.slide K 1) A < ε := by
    rw [S.raw p w (by norm_num), S.price p w (by norm_num), S.profile_flat, S.asym_flat p,
      ← mul_sub]
    exact (lt_div_iff₀' (by norm_num)).mp hb
  have v := S.valid_offset 1
  have sk := S.valid p 1
  refine ⟨_, S, ?_⟩
  filter_upwards [((E.eu_inf sk w).const_sub _).eventually (gt_mem_nhds lt)] with n hn
  have le : E.co S.next (S.slide P 1) A n ≤ E.co S.next (S.slide K 1) A n :=
    mul_le_mul_of_nonneg_left
      (((m.mono S.above).shift v).onto_co ((epi.mono S.above).shift v)
        (E.valid_spin S.next w n))
      (E.pos_norm S.next).le
  have eq : E.h S.next (S.slide K 1) A n = E.raw S.next (S.slide K 1) A :=
    E.kernel ((k.mono S.above).shift v) w n
  exact le.trans_lt ((eq_sub_of_add_eq' ((E.h_eq sk w n).symm.trans eq)).trans_lt hn)

end Spectator
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
