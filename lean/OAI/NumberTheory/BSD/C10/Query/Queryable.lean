module
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C10.Query.Mask
public import OAI.NumberTheory.BSD.C10.Query.Orthogonal
public import OAI.NumberTheory.BSD.C10.Query.API
import OAI.NumberTheory.BSD.C10.Query.OrthogonalVolumes
import OAI.NumberTheory.BSD.C10.Query.Grade
import OAI.NumberTheory.BSD.C10.Query.Limit
import OAI.NumberTheory.BSD.C09.Vol.ModelOps
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.External.Basic
import OAI.NumberTheory.BSD.Cat.LinkCut

set_option autoImplicit false

open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj TensorVol
open scoped Quaternion OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

noncomputable section
namespace OAI.NumberTheory.BSD.C10.Actual

open C09 Query

variable {G : PhaseGroup} {D : Deck G} (A : Actual D)
  [A.Full] [ArenaAPI]
  (c : Cfg) (q : Shot.At c.A)

theorem secFin_vol_eq (i : Ind) :
    (A.secFin c i).vol = c.secVol A.engine.N i := by
  have he := D.A.nG.map_injective (A.embed_injective c i)
  rw [← len_top, ← D.A.nG.len_cut, ← Hom.len_map_of_injective he,
    AddFun.cut_top, Hom.map_top, A.range_embed]
  exact A.player.model.len_sec (A.player.secArena c i) _

variable [SectionAPI] [Mold.Laws]

theorem W_secVol (i : Ind) (M : ℝ) {d : ℝ} (hd : 0 < d) :
    (A.mold c i (q.waves i) M).W (A.engine.a * d - M) 0 =
      (q.add c d).secVol A.engine.N i := by
  have h := A.len_maskFin c q hd i M (E := D.A.N.unit) (P := []) (by simp)
  have h' := Mold.W_cyl _ (A.good_mold c i (q.waves i) M).good D.A.N.unit
    (A.engine.a * d - M) 0
  rw [Penalty.zero_push] at h'
  rw [Engine.maskFin, Tags.penalty_nil, Tags.meet_nil, len_top,
    vol_tens, h', vol_unit, mul_one, mul_one] at h
  exact h.symm.trans (A.secFin_vol_eq _ i)

variable {c q} {y : QCol c.A} {m : ℝ}

public theorem orthogonal_moment (h : Orthogonal c q.col y m) :
    Tendsto (fun i => len (A.impose c i (q.waves i))) indFilter
      (𝓝 (A.engine.sec c).lim.vol) ∧
    Tendsto (fun i => (A.mold c i (q.waves i) (A.engine.a * m)).mom) indFilter (𝓝 0) := by
  let F i := A.mold c i (q.waves i) (A.engine.a * m)
  have hg (i) : (D.A.nb _).Good (F i).cut := (A.good_mold ..).good
  rw [Engine.sec_vol]
  refine Shot.At.moment_criterion A.player.N h
    (W := fun i t => (F i).W t 0) (d := fun i => (F i).d (F i).cut)
    (fun i => (F i).mom_nonneg (hg i)) (fun i _ _ => (F i).ax.mono 0)
    (fun i => (F i).tendsto_W (hg i)) (fun i _ => A.W_secVol c q i _)

end OAI.NumberTheory.BSD.C10.Actual

namespace OAI.NumberTheory.BSD.C10.Mold

variable {G : PhaseGroup} {D : Deck G} {X : D.A.N.Obj}

public theorem d_sub (M N : Mold D X) (U) :
    M.d U - N.d U = (M.shift - N.shift) * len U := by rw [d, d]; ring

theorem W_lip_shift {M N : Mold D X} (h : M.cut = N.cut) (t p) :
    |M.W t p - N.W t p| ≤ |M.shift - N.shift| * X.vol := by
  have e : M.W t p = N.W (M.shift - N.shift + t) p := by
    rw [W, W, h, ← add_assoc, add_sub_cancel]
  rw [e]
  simpa only [add_sub_cancel_right, len_top] using N.ax.abs_sub_le p (M.shift - N.shift + t) t

theorem mom_lip_shift {M N : Mold D X} (h : M.cut = N.cut) :
    |M.mom - N.mom| ≤ 3 * (|M.shift - N.shift| * X.vol) := by
  rw [mom, mom, sub_sub_sub_comm, h, d_sub, ← mul_sub]
  have hl : len N.cut ≤ X.vol := by
    rw [← D.A.nG.vol_obj, ← len_top]
    exact len_mono le_top
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (len_nonneg _)]
  norm_num
  linarith [W_lip_shift h 0 0, mul_le_mul_of_nonneg_left hl (abs_nonneg (M.shift - N.shift))]

end OAI.NumberTheory.BSD.C10.Mold

namespace OAI.NumberTheory.BSD.C10.Actual

open C09 Query

private theorem approx {ι : Type} {f g h : ι → ℝ} {a : ℝ} {l : Filter ι}
    (hf : Tendsto f l (𝓝 a)) (hh : Tendsto h l (𝓝 0)) (he : ∀ i, |g i - f i| ≤ h i) :
    Tendsto g l (𝓝 a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun i => f i - h i) (h := fun i => f i + h i) (by simpa using hf.sub hh)
    (by simpa using hf.add hh) (fun i => ?_) (fun i => ?_)
  · linarith [(abs_le.mp (he i)).1]
  · linarith [(abs_le.mp (he i)).2]

variable {G : PhaseGroup} {D : Deck G} (A : Actual D)
  [A.Full] [ArenaAPI] [SectionAPI] [Mold.Laws]

public theorem moment_zero {c : Cfg} {q : Shot.At c.A} {y : QCol c.A} {m : ℝ}
    (h : Orthogonal c q.col y m)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m))) :
    Tendsto (fun i => (A.mold c i (q.waves i) (M i)).mom) indFilter (𝓝 0) := by
  have hl := (hM.sub_const (A.engine.a * m)).abs
  rw [sub_self, abs_zero] at hl
  have ht := (hl.mul (A.ultra.tendsto_vol_one (A.engine.sec c).link)).const_mul 3
  rw [zero_mul, mul_zero] at ht
  refine approx (A.orthogonal_moment h).2 ht (fun i => ?_)
  refine (Mold.mom_lip_shift (M := A.mold c i (q.waves i) (M i))
    (N := A.mold c i (q.waves i) (A.engine.a * m)) rfl).trans_eq ?_
  rw [mold_shift, mold_shift, add_sub_add_left_eq_sub]

public theorem cyl_moment_zero {c : Cfg} {q : Shot.At c.A} {y : QCol c.A} {m : ℝ}
    (h : Orthogonal c q.col y m)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m))) (E : A.P.External) :
    Tendsto (fun i => ((A.mold c i (q.waves i) (M i)).cyl (E.fin i)).mom) indFilter (𝓝 0) := by
  have ht := (A.moment_zero h hM).mul (A.ultra.tendsto_vol_one E.link)
  rw [zero_mul] at ht
  exact ht.congr fun i => (Mold.mom_cyl _ (A.good_mold ..).good _).symm

section pure

variable (p : PConfig) (q : Shot.At p.A)

/-- Base shift after wave-cost. -/
def nominal : ℝ := A.engine.a * p.floor.eval q.col

def baseMold (i : Ind) :=
  A.mold p.cfg i (q.waves i) (A.nominal p q)

def ampMold (E : A.P.External) (i : Ind) :=
  (A.baseMold p q i).cyl (E.fin i)

omit [Mold.Laws] in
theorem good_base (i : Ind) : (A.baseMold p q i).Good := A.good_mold ..

omit [Mold.Laws] in
theorem good_amp (E : A.P.External) (i : Ind) : (A.ampMold p q E i).Good :=
  (A.good_base ..).cyl _

theorem len_base :
    Tendsto (fun i => len (A.baseMold p q i).cut) indFilter (𝓝 (A.engine.sec p.cfg).lim.vol) :=
  (A.orthogonal_moment (q := q) (orthogonal p q.col)).1

theorem mom_base :
    Tendsto (fun i => (A.baseMold p q i).mom) indFilter (𝓝 0) :=
  (A.orthogonal_moment (q := q) (orthogonal p q.col)).2

theorem len_amp (E : A.P.External) :
    Tendsto (fun i => len (A.ampMold p q E i).cut) indFilter
      (𝓝 ((A.engine.sec p.cfg).lim ⊗ₒ E.lim).vol) := by
  rw [vol_tens]
  exact ((A.len_base p q).mul (A.ultra.tendsto_vol_one E.link)).congr fun i =>
    (Mold.len_cyl ..).symm

theorem mom_amp (E : A.P.External) :
    Tendsto (fun i => (A.ampMold p q E i).mom) indFilter (𝓝 0) :=
  A.cyl_moment_zero (q := q) (orthogonal p q.col) tendsto_const_nhds _

variable {E : A.P.External}

omit [Mold.Laws] [SectionAPI] in
theorem W_tags {d : ℝ} (hd : 0 < d)
    {P : Tags (A.engine.sec p.cfg ⊗ₓ E).Cut} (hp : P.Apart) :
    Tendsto (fun i => (A.ampMold p q E i).W (A.engine.a * (d - p.floor.eval q.col))
        (P.penalty.push (·.fin i))) indFilter
      (𝓝 (len (A.engine.rawMask p.cfg q d (P.on (·.lim))))) := by
  rw [← Engine.maskCut_lim]
  refine (A.ultra.tendsto_len_one (A.engine.maskCut p.cfg q d P).link).congr fun i => ?_
  rw [Engine.maskCut_fin, A.len_maskFin p.cfg q hd i (A.nominal p q) (hp.on _),
    Tags.penalty_on, mul_sub]
  rfl

theorem W_amp (t : ℝ) (P : Penalty (A.engine.sec p.cfg ⊗ₓ E).Cut) :
    Tendsto (fun i => (A.ampMold p q E i).W t (P.push (·.fin i))) indFilter
      (𝓝 (A.engine.rawW p q t (P.push (·.lim)))) := by
  rw [Engine.rawW]
  have ha : 0 < (A.engine.a : ℝ) := A.engine.N.a_pos
  split_ifs with ht
  · rw [Penalty.tags_push]
    have h := A.W_tags p q (add_pos_of_pos_of_nonneg (div_pos ht ha)
      (orthogonal p q.col).nonneg) (P.apart_tags 0)
    rwa [add_sub_cancel_right, mul_div_cancel₀ _ ha.ne', Penalty.penalty_tags] at h
  · refine squeeze_zero (fun _ => Mold.W_nonneg ..) (fun i => ?_) (A.mom_amp p q E)
    refine (Mold.W_le_base_add _ (A.good_amp ..).good _ _).trans_eq ?_
    rw [max_eq_right (not_lt.mp ht), zero_mul, zero_add]

public theorem W_raw
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * p.floor.eval q.col)))
    (t : ℝ) (P : Penalty (A.engine.sec p.cfg ⊗ₓ E).Cut) :
    Tendsto (fun i =>
        ((A.mold p.cfg i (q.waves i) (M i)).cyl (E.fin i)).W t (P.push (·.fin i)))
      indFilter (𝓝 (A.engine.rawW p q t (P.push (·.lim)))) := by
  have h := (hM.sub_const (A.engine.a * p.floor.eval q.col)).abs.mul
    (A.ultra.tendsto_vol_one (A.engine.sec p.cfg ⊗ₓ E).link)
  rw [sub_self, abs_zero, zero_mul] at h
  refine approx (A.W_amp p q t P) h fun i => ?_
  refine (Mold.W_lip_shift
    (M := (A.mold p.cfg i (q.waves i) (M i)).cyl (E.fin i))
    (N := A.ampMold p q E i) rfl _ _).trans_eq ?_
  rw [ampMold, baseMold, Mold.cyl_shift, Mold.cyl_shift, mold_shift, mold_shift,
    add_sub_add_left_eq_sub]
  rfl

omit [ArenaAPI] [SectionAPI] [Mold.Laws] [A.Full] in
theorem lim_penalty_surj (P : Penalty E.lim.Cut) :
    ∃ Q : Penalty E.Cut, Q.push (·.lim) = P := by
  refine ⟨P.push (Transport.External.Cut.ofLim A.ultra), ?_⟩
  rw [Penalty.push_push]
  exact P.push_id

omit [ArenaAPI] [SectionAPI] [Mold.Laws] [A.Full] in
theorem lim_tags_surj (P : Tags E.lim.Cut) :
    ∃ Q : Tags E.Cut, Q.on (·.lim) = P := by
  refine ⟨P.on (Transport.External.Cut.ofLim A.ultra), ?_⟩
  induction P with
  | nil => rfl
  | cons x P ih => rw [Tags.on_cons, Tags.on_cons, ih]; rfl

theorem W_mask {d : ℝ} (hd : 0 < d) {E : A.L.Obj}
    {P : Tags ((A.engine.sec p.cfg).lim ⊗ₒ E).Cut} (hp : P.Apart) :
    len (A.engine.rawMask p.cfg q d P) =
      A.engine.rawW p q (A.engine.a * (d - p.floor.eval q.col)) P.penalty := by
  obtain ⟨P,rfl⟩ := A.lim_tags_surj
    (E := A.engine.sec p.cfg ⊗ₓ Transport.External.ofLim A.ultra E) P
  rw [Tags.penalty_on]
  rw [Tags.apart_on] at hp
  exact tendsto_nhds_unique (A.W_tags p q hd hp) (A.W_amp p q _ _)

theorem W_ok (E : A.P.External) :
    PressureOK len (A.engine.rawW p q (E := E.lim)) := by
  let X := A.engine.sec p.cfg ⊗ₓ E
  constructor
  · refine PressureAx.of_surjective_pullback (fun U : X.Cut => U.lim)
      (fun V => ⟨Transport.External.Cut.ofLim A.ultra V, rfl⟩)
      rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) ?_
    refine PressureAx.of_tendsto
      (rs := fun i U => len (U.fin i))
      (Ws := fun i t P => (A.ampMold p q E i).W t (P.push (·.fin i)))
      (fun U => A.ultra.tendsto_len_one U.link) (A.W_amp p q) (fun i => ?_)
    exact (A.ampMold p q E i).ax.pullback (·.fin i)
      rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) zero_le_one
      (fun _ => (one_mul _).symm) (fun _ _ => (one_mul _).symm)
  · intro t
    have h := A.W_amp p q (E := E) t 0
    simp only [Penalty.zero_push] at h
    rw [len_top]
    refine tendsto_nhds_unique h ?_
    exact approx ((A.len_amp p q E).const_mul (max t 0)) (A.mom_amp p q E)
      (fun i => Mold.abs_W_sub_le_mom _ (A.good_amp ..).good _)

theorem W_dilate {r : ℝ} (hr : 0 < r) (t : ℝ)
    (P : Penalty (A.engine.sec p.cfg ⊗ₓ E).lim.Cut) :
    A.engine.rawW p (q.dilate r) (r^2 * t) (P.scale (r^2)) = r^2 * A.engine.rawW p q t P := by
  let z : Z G := Z.e (2 * Real.log r)
  have hf : z.freq = r^2 := by simp [z, Z.freq_e, two_mul, Real.exp_add, Real.exp_log hr, sq]
  have hz (i) : A.ampMold p (q.dilate r) E i = (A.ampMold p q E i).tr z := by
    rw [ampMold, ampMold, (A.good_base ..).tr_cyl, baseMold, baseMold, tr_mold, hf,
      nominal, nominal, Shot.At.col_dilate, QHerm.eval_smul_vec, mul_left_comm,
      show (q.dilate r).waves i = (fun j => (q.waves i j).tr z) from
        funext fun j => (q.waves_dilate hr i j).trans (WaveSum.tr_e ..).symm]
  obtain ⟨P,rfl⟩ := A.lim_penalty_surj P
  rw [← hf, ← Penalty.scale_push]
  refine tendsto_nhds_unique (A.W_amp ..) (((A.W_amp p q t P).const_mul z.freq).congr fun i => ?_)
  rw [hz, Penalty.scale_push, (A.good_amp ..).W_tr]

end pure

section

variable (p r : PConfig) (q : Shot.At p.A) (s : Shot.At r.A) (q' : Shot.At (p.sum r).A)
    (hq : ∀ j, q'.atom (.inl j) = q.atom j)
    (hs : ∀ j, q'.atom (.inr j) = s.atom j)

include hq hs

omit [SectionAPI] [Mold.Laws] in
theorem base_sum (i : Ind) :
    (A.baseMold (p.sum r) q' i).via ((A.engine.split (p.cfg.sumBlock r.cfg)).hom.fin i) =
      (A.baseMold p q i).tens (A.baseMold r s i) := by
  let b := p.cfg.sumBlock r.cfg
  have h1 : q'.waves i ∘ b.anc = q.waves i := by
    funext j
    change q'.waves i (.inl j) = _
    rw [Shot.At.waves_apply, hq]; rfl
  have h2 : q'.waves i ∘ b.rest.anc = s.waves i := by
    funext j
    change q'.waves i (.inr j) = _
    rw [Shot.At.waves_apply, hs]; rfl
  have hc : q'.col = Matrix.fromRows q.col s.col := by
    ext (j|j) u <;> simp [Shot.At.col_apply, hq, hs]
  unfold baseMold
  apply Mold.ext
  · rw [Mold.via_cut, mold_cut]
    refine (A.impose_split b i (q'.waves i)).trans ?_
    rw [h1,h2]
    rfl
  · rw [Mold.via_shift, Mold.tens_shift, mold_shift, mold_shift, mold_shift,
      b.ancPartition.waveCost_split, h1, h2, nominal, nominal, nominal,
      hc, PConfig.floor_sum, QHerm.eval_block_zero, mul_add, add_add_add_comm]

omit [SectionAPI] [Mold.Laws] in
theorem amp_sum (E : A.P.External) (i : Ind) :
    (A.ampMold (p.sum r) q' E i).via ((A.engine.splitR (p.cfg.sumBlock r.cfg) E).hom.fin i) =
      (A.ampMold p q E i).tens (A.baseMold r s i) := by
  have hh : (A.engine.splitR (p.cfg.sumBlock r.cfg) E).hom.fin i =
      (rightComm _ _ _).hom ∘ₒ (A.engine.split (p.cfg.sumBlock r.cfg)).hom.fin i ⊗ₕ
        (E.fin i).id := rfl
  rw [hh, Mold.via_comp, ampMold, Mold.cyl, Mold.via_tens,
    A.base_sum p r q s q' hq hs, Mold.via_id, ampMold, Mold.cyl]
  apply Mold.ext
  · exact rightComm_tens (A.baseMold p q i).cut (A.baseMold r s i).cut
      (Mold.blank D (E.fin i)).cut
  · rw [Mold.via_shift]
    simp

theorem W_sum_aux (t : ℝ) (E : A.P.External)
    (P : Penalty ((A.engine.sec p.cfg).lim ⊗ₒ E.lim).Cut) :
    A.engine.rawW (p.sum r) q' t (P.push fun U =>
        (A.engine.splitR (p.cfg.sumBlock r.cfg) E).lim.hom.comap (U ⊗ₛ ⊤)) =
      A.engine.rawW p q t P * (A.engine.sec r.cfg).lim.vol := by
  obtain ⟨P,rfl⟩ := A.lim_penalty_surj (E := A.engine.sec p.cfg ⊗ₓ E) P
  let e : A.engine.sec (p.sum r).cfg ⊗ₓ E ≅ₓ
      (A.engine.sec p.cfg ⊗ₓ E) ⊗ₓ A.engine.sec r.cfg :=
    A.engine.splitR (p.cfg.sumBlock r.cfg) E
  let P' := P.push fun U => e.hom.comap (U ⊗ₛₓ ⊤)
  have he : (P.push (·.lim)).push (fun U => e.lim.hom.comap (U ⊗ₛ ⊤)) =
      P'.push (·.lim) := by unfold P'; rw [Penalty.push_push, Penalty.push_push]; rfl
  refine (congrArg (A.engine.rawW (p.sum r) q' t) he).trans ?_
  refine tendsto_nhds_unique (A.W_amp (p.sum r) q' t P') ?_
  have hz := (A.len_amp p q E).mul (A.mom_base r s)
  rw [mul_zero] at hz
  refine approx ((A.W_amp p q t P).mul (A.len_base r s)) hz fun i => ?_
  have hei : P'.push (·.fin i) =
      ((P.push (·.fin i)).push (· ⊗ₛ ⊤)).push (e.hom.fin i).comap := by
    simp only [P', Penalty.push_push]
    rfl
  have hi : Function.Injective (e.hom.fin i) := (e.fin i).injective
  rw [hei, ← Mold.W_via _ hi, A.amp_sum p r q s q' hq hs]
  exact Mold.W_tens_left _ _ (A.good_amp ..).good (A.good_base ..).good _ _

end

public theorem isQueryable : A.engine.Queryable where
  rawW_mask p q _ hd _ _ hp := A.W_mask p q hd hp
  rawW_ok p q E := A.W_ok p q (Transport.External.ofLim A.ultra E)
  rawW_dilate p q _ hr t E P :=
    A.W_dilate p q (E := Transport.External.ofLim A.ultra E) hr t P
  rawW_sum p r q q' hq t E P := by
    let s : Shot.At r.A := ⟨⟨r.A, fun j => q'.atom (.inr j)⟩, .refl _⟩
    have hs j : q'.atom (.inr j) = s.atom j := (s.atom_emb j).symm
    exact A.W_sum_aux p r q s q' hq hs t E P

public theorem W_realize [QueryAPI]
    {p p' m : PConfig} (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    (v : p'.View m) {Y : QHerm p'.A} (hY : p'.OK Y) (hv : v.cov = Y)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * Y.eval q.col)))
    (t : ℝ) {E : A.P.External} (P : Penalty (Formula A.engine p.cfg E)) :
    Tendsto (fun i =>
        ((A.mold m.cfg i ((q.push v.anc).waves i) (M i)).cyl (E.fin i)).W t
          (P.push fun U => (U.eval (f.hom.trans v.hom)).fin i))
      indFilter (𝓝 (p.W (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id) t P *
        (A.engine.sec m.cfg).lim.vol)) := by
  let : A.engine.N.Master := A.player.master
  let := A.isQueryable
  have he : m.floor.eval (q.push v.anc).col = Y.eval q.col := by
    rw [Shot.At.eval_push, ← hv]; rfl
  rw [← he] at hM
  have h := A.W_raw m (q.push v.anc) hM t (P.push (·.eval (f.hom.trans v.hom)))
  simp only [Penalty.push_push] at h
  rw [A.engine.rawW_realize f q fresh v hY hv t P] at h
  exact h

end OAI.NumberTheory.BSD.C10.Actual
