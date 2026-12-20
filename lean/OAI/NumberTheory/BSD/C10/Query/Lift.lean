module
public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
import OAI.NumberTheory.BSD.C10.Query.Realizer
import OAI.NumberTheory.BSD.C10.Query.Grade
import OAI.NumberTheory.BSD.C10.DSL.RankInstall
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore

set_option autoImplicit false
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

noncomputable section
namespace OAI.NumberTheory.BSD.C10.Actual.Realizer

open Query C09

section

def Lower (f : Ind → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in indFilter, a - ε ≤ f i

variable {f g : Ind → ℝ} {a b : ℝ}

theorem Lower.of_tendsto_le (hg : Tendsto g indFilter (𝓝 b))
    (hab : a ≤ b) (h : ∀ i, g i ≤ f i) :
    Lower f a :=
  fun _ he => (hg.eventually (le_mem_nhds ((sub_lt_self _ he).trans_le hab))).mono
    fun _ hi => hi.trans (h _)

theorem Lower.trim (h : Lower f a) :
    Tendsto (fun i => min (f i) a) indFilter (𝓝 a) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨m,hcm,hma⟩ := exists_between hc
    have he := h _ (sub_pos.mpr hma)
    rw [sub_sub_cancel] at he
    exact he.mono fun _ hi => lt_min (hcm.trans_le hi) hc
  · exact fun _ h => .of_forall fun _ => (min_le_right ..).trans_lt h

theorem Lower.closed (c : ℝ → ℝ) (hc : Tendsto c (𝓝 0) (𝓝 a))
    (h : ∀ t : ℝ, 0 < t → Lower f (c t)) :
    Lower f a := by
  intro ε he
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))).eventually
      (lt_mem_nhds (sub_lt_self _ he)))).exists
  have h' := h t ht _ (sub_pos.mpr ht')
  rwa [sub_sub_cancel] at h'

end

variable {G : PhaseGroup} {D : Deck G} {A : Actual D}
  {m n : PConfig} {E F : A.P.External}
  {U : (A.engine.sec m.cfg ⊗ₓ E).Cut}
  {q : Shot.At m.A} {s : Shot.At n.A}
  {R : A.Realizer m.cfg U} {d : ℝ}

theorem Flat.good (h : R.Flat q (m.floor.eval q.col)) : R.Good m q 0 where
  close := h.close
  lower hM := Lower.of_tendsto_le (h.zero hM) (by simp) (fun _ => le_rfl)

theorem Good.infLimit (h : R.Good m q d)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m.floor.eval q.col))) :
    Lower (R.deg q M) (d * (A.engine.sec m.cfg).lim.vol) := h.lower hM

theorem Good.mono {x} (h : R.Good m q d) (hx : x ≤ d) : R.Good m q x where
  close := h.close
  lower hM := Lower.of_tendsto_le (h.infLimit hM).trim
    (mul_le_mul_of_nonneg_right hx (vol_nonneg _)) (fun _ => min_le_left ..)

theorem Good.cyl [Mold.Laws] (h : R.Good m q d) (F : A.P.External) :
    (R.cyl F).Good m q (d * F.lim.vol) where
  close := h.close.cyl F
  lower {M} hM := by
    refine Lower.of_tendsto_le
      ((h.infLimit hM).trim.mul (A.ultra.tendsto_vol_one F.link))
      (mul_right_comm ..).le (fun i => ?_)
    change _ ≤ (R.cyl F).deg q M i
    rw [deg_cyl]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (vol_nonneg _)

section grading

variable (R) {k : m.A ≃ n.A} {f : A.engine.sec m.cfg ⊗ₓ E ⟶ₓ A.engine.sec n.cfg ⊗ₓ F}
  (hf : Allows k f)

/-- Realizer for the image through an arrow. -/
abbrev image : A.Realizer n.cfg (f.map U ⊔ ⊥) :=
  R.join (bot ..) hf

abbrev kernel (k : m.A ≃ n.A)
    (f : A.engine.sec m.cfg ⊗ₓ E ⟶ₓ A.engine.sec n.cfg ⊗ₓ F) :
    A.Realizer m.cfg (U ⊓ f.comap ⊥) :=
  R.meet (bot ..) k f

variable (hw : ∀ i, s.waves i ∘ k = q.waves i)

include hw

theorem run_image (i) :
    (R.image hf).run s i = (D.A.nG.map (f.fin i)).map (R.run q i) := by
  rw [image, R.run_join _ hw]; exact sup_bot_eq _

theorem close_both (hr : R.Close q) :
    (R.kernel k f).Close q ∧ (R.image hf).Close s :=
  close_grade hw hf hr (bot_flat (m := 0) ..).close

theorem deg_image (M : Ind → ℝ) (δ : ℝ) (i) :
    R.deg q (fun i => M i + δ) i ≤
      (R.kernel k f).deg q (fun i => M i + δ) i + (R.image hf).deg s M i +
      δ * len ((R.image hf).run s i) := by
  have h : (R.kernel k f).run q i = R.run q i ⊓ (D.A.nG.map (f.fin i)).ker := by
    rw [kernel, R.run_meet _ hw]
    simp [bot, run]
  unfold deg
  rw [h, R.run_image hf hw]
  refine (Mold.d_image _ ((A.mold n.cfg i (s.waves i) (M i)).cyl (F.fin i)) (f.fin i)
    (R.code i (q.waves i)).good).trans_eq ?_
  have hc : waveCost i (q.waves i) = waveCost i (s.waves i) := by
    simp only [waveCost, ← hw, Function.comp_apply]
    rw [k.sum_comp (fun j => (s.waves i j).comass)]
  rw [Mold.cyl_shift, Mold.cyl_shift, mold_shift, mold_shift, hc, ← add_assoc,
    add_sub_cancel_left]

variable {R}

/-- Through an arrow (installation), adjusting both the shift and volume. -/
theorem good_image {δ c b r : ℝ} (hr : R.Good m q d)
    (hδ : A.engine.a * n.floor.eval s.col + δ = A.engine.a * m.floor.eval q.col)
    (hc : (A.engine.sec m.cfg).lim.vol = (A.engine.sec n.cfg).lim.vol * c)
    (hlen : len (f.map U).lim = (A.engine.sec n.cfg).lim.vol * r)
    (hb : (R.kernel k f).Close q →
      ∀ {M}, Tendsto M indFilter (𝓝 (A.engine.a * m.floor.eval q.col)) →
      Lower (fun i => -(R.kernel k f).deg q M i) (-b * (A.engine.sec m.cfg).lim.vol)) :
    (R.image hf).Good n s (c * (d - b) - δ * r) := by
  obtain ⟨h1,h2⟩ := R.close_both hf hw hr.close
  refine ⟨h2, fun {M} hM => ?_⟩
  have hs := hM.add_const δ
  rw [hδ] at hs
  have hl := (close_iff ..).mp h2
  have ht := ((hr.infLimit hs).trim.add (hb h1 hs).trim).sub (hl.const_mul δ)
  refine Lower.of_tendsto_le ht (le_of_eq ?_) fun i => ?_
  · rw [sup_bot_eq, hlen, hc]; ring
  · change _ ≤ (R.image hf).deg s M i
    refine (sub_le_sub
      (add_le_add (min_le_left ..) (min_le_left ..)) le_rfl).trans ?_
    rw [← sub_eq_add_neg, sub_le_iff_le_add, sub_le_iff_le_add', ← add_assoc]
    exact R.deg_image hf hw M δ i

end grading

theorem image_iso {f : A.engine.sec m.cfg ⊗ₓ E ⟶ₓ A.engine.sec m.cfg ⊗ₓ F}
    (hf : Allows (.refl _) f) (hi : ∀ i, Function.Injective (f.fin i))
    (hr : R.Good m q d) :
    (R.image hf).Good m q d where
  close := (R.close_both hf (fun _ => rfl) hr.close).2
  lower {M} hM := by
    have he (i) : (R.image hf).deg q M i = R.deg q M i := by
      unfold deg
      rw [R.run_image hf (q := q) (fun _ => rfl),
        ← Mold.d_via _ (hi i) (R.run q i), Mold.d, Mold.d, Mold.via_shift,
        Mold.cyl_shift, Mold.cyl_shift]
      rfl
    have hh := hr.infLimit hM
    rw [← (funext he)] at hh
    exact hh

end OAI.NumberTheory.BSD.C10.Actual.Realizer

namespace OAI.NumberTheory.BSD.C10.Actual

open Query C09 Realizer
variable {G : PhaseGroup} {D : Deck G} {A : Actual D}
  {p p' m : PConfig} {E : A.P.External}

section

variable [DSL] [A.Full]

theorem len_lift (f : p.Emb p') (v : p'.View m)
    {X} (hx : v.cov.submatrix f.anc = X) (K : Formula A.engine p.cfg E) :
    len (K.eval (f.hom.trans v.hom)).lim =
      (A.engine.sec m.cfg).lim.vol * p.rank X K := by
  let : A.engine.N.Master := A.player.master
  have h := p.len_eval (f.view.trans v) K
  rw [f.view.trans_cov] at h
  rw [← hx]
  exact h

variable [QueryAPI] [ArenaAPI] [SectionAPI] [Mold.Laws]

/-- Kernel charge. In fact applies to any formula and close lift. -/
theorem charge (f : p.Emb p') (v : p'.View m) (hv : p'.OK v.cov)
    {X} (hx : v.cov.submatrix f.anc = X)
    (q : Shot.At p'.A) (hf : f.Fresh q.emb)
    {b} (hb : (v.cov.m * q.col).submatrix f.anc id = b)
    {K : Formula A.engine p.cfg E} {k : ℝ}
    (hk : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧
      -capCost (p.rank X) (p.W X b) K t t ≤ k + ε)
    {U} (hU : U = K.eval (f.hom.trans v.hom))
    (R : A.Realizer m.cfg U) (hr : R.Close (q.push v.anc))
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m.floor.eval (q.push v.anc).col))) :
    Lower (fun i => -(R.deg (q.push v.anc) M i)) (-k * (A.engine.sec m.cfg).lim.vol) := by
  subst U
  refine Lower.closed (fun ε => -(k + ε) * (A.engine.sec m.cfg).lim.vol) ?_ ?_
  · simpa using ((tendsto_id (x := (𝓝 (0 : ℝ)))).const_add k).neg.mul_const
      (A.engine.sec m.cfg).lim.vol
  intro ε he
  obtain ⟨t,-,ht⟩ := hk ε he
  rw [Shot.At.eval_push] at hM
  have hp := A.W_realize f q hf v hv rfl hM t (Penalty.one (t+t) K)
  rw [hx, hb] at hp
  have hlen := (close_iff ..).mp hr
  refine Lower.of_tendsto_le ((hlen.const_mul t).sub hp) ?_ fun i => ?_
  · rw [len_lift f v hx, mul_comm _ (p.rank X K), ← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (neg_le.mp ht) (vol_nonneg _)
  · rw [Penalty.one_push, ← neg_sub, neg_le_neg_iff]
    exact Mold.d_subordinate _ (R.code ..).good (R.le_impose ..) (R.le_target ..) _ _

end

/-- Semantic counterpart of HasLift; quantifies over fresh expansions and models. -/
def Recover (p : PConfig) (X : QHerm p.A) (b : QCol p.A)
    (U : Formula A.engine p.cfg E) (d : ℝ) :=
  ∀ {p' m : PConfig} (f : p.Emb p') (v : p'.View m),
    p'.OK v.cov → v.cov.submatrix f.anc = X →
    ∃ R : A.Realizer m.cfg (U.eval (f.hom.trans v.hom)),
      ∀ q : Shot.At p'.A, f.Fresh q.emb →
        (v.cov.m * q.col).submatrix f.anc id = b → R.Good m (q.push v.anc) d

section

variable {X : QHerm p.A} {b : QCol p.A}
  {U : Formula A.engine p.cfg E} {d : ℝ}

theorem recover_zero [A.Full] [ArenaAPI] [SectionAPI] [Mold.Laws] :
    Recover p X 0 U 0 := by
  intro p' m f v hv hx
  obtain ⟨R,hR⟩ := solved U.valid (f.hom.trans v.hom)
  refine ⟨R, fun q _ hb => Flat.good (hR ⟨orthogonal m _, ?_⟩)⟩
  exact (q.link_push v.anc f.anc m.floor).trans hb

theorem Recover.mono (h : Recover p X b U d) {d'} (hd : d' ≤ d) :
    Recover p X b U d' := by
  intro _ _ f v hv hx
  obtain ⟨R,hR⟩ := h f v hv hx
  exact ⟨R, fun q hf hb => (hR q hf hb).mono hd⟩

theorem recover_embed (e : p.Emb p') {Y : QHerm p'.A} {y : QCol p'.A}
    (h : Recover p (Y.submatrix e.anc) (y.submatrix e.anc id) U d) :
    Recover p' Y y (U.tr e.hom) d := by
  intro _ _ f v hv hx; subst Y
  obtain ⟨R,hR⟩ := h (e.trans f) v hv rfl
  refine ⟨R, fun q hf hb => hR q (hf.pre e) ?_⟩
  rw [← hb]; rfl

theorem Recover.cyl [Mold.Laws] (h : Recover p X b U d) (F : A.P.External) :
    Recover p X b (U.cyl F) (d * F.lim.vol) := by
  intro _ _ f v hv hx
  obtain ⟨R,hR⟩ := h f v hv hx
  exact ⟨R.cyl F, fun q hf hb => (hR q hf hb).cyl _⟩

theorem Recover.iso (h : Recover p X b U d) {F : A.P.External} (φ : E ≅ₓ F) :
    Recover p X b (U.map φ.hom) d := by
  intro _ m f v hv hx
  obtain ⟨R,hR⟩ := h f v hv hx
  have ha := allows_spectator A m.cfg φ.hom
  have he : (U.map φ.hom).eval (f.hom.trans v.hom) =
      ((A.engine.sec m.cfg).id ⊗ₕₓ φ.hom).map (U.eval (f.hom.trans v.hom)) ⊔ ⊥ := by
    rw [sup_bot_eq]; rfl
  rw [he]
  refine ⟨R.image ha, fun q hf hb => image_iso ha ?_ (hR q hf hb)⟩
  exact fun i => ((Iso.refl _).tens (φ.fin i)).injective

end

section install

variable (i : p.Install) (f : p.Emb p')

theorem fresh_lift {S : Type} {r : S ↪ p'.A} (h : f.Fresh r) :
    (i.liftEmb f).Fresh r where
  apart := h.apart
  aux u
  | .inl j, k => h.aux u j k
  | .inr j, k => h.apart u (i.emb j k)

theorem res_lift (Y : QHerm p'.A) :
    (i.extend f).res Y = i.res (Y.submatrix f.anc) :=
  i.lift_res _ _ Y

theorem sub_lift (Y : QHerm p'.A) :
    ((i.extend f).up Y).submatrix (i.liftEmb f).anc = i.up (Y.submatrix f.anc) :=
  i.lift_up _ _ Y

theorem link_lift (Y : QHerm p'.A) (x : QCol p'.A) :
    (((i.extend f).up Y).m * x).submatrix (i.liftEmb f).anc id =
      i.jet (Y.submatrix f.anc) * (Y.m * x).submatrix f.anc id := by
  rw [AuxList.up_m, Matrix.mul_assoc]
  exact i.lift_jet_mul ..

theorem shift_lift (Y : QHerm p'.A) (x : QCol p'.A) :
    ((i.extend f).up Y).eval x =
      Y.eval x + (i.tilt (Y.submatrix f.anc)).eval ((Y.m * x).submatrix f.anc id) := by
  rw [AuxList.up_eq, QHerm.eval_add, QHerm.eval_cong, Y.herm]
  exact congrArg (Y.eval x + ·) (i.lift_tilt_eval ..)

theorem shift_cov (v : p'.View m) (q : Shot.At p'.A) :
    m.floor.eval (q.push v.anc).col = v.cov.eval q.col :=
  q.eval_push _ _

end install

private theorem incR_bot (F : A.P.External) :
    (⊥ : (A.engine.sec p.cfg ⊗ₓ E).Cut).incR F = ⊥ := by
  ext : 1; simp

variable [A.Full] [DSL] [QueryAPI] [ArenaAPI] [SectionAPI] [Mold.Laws]

theorem recover_image
    (i : p.Install) {X : QHerm p.A} {b : QCol p.A}
    (hres : (i.res X).PD) (x : Exit i.pack)
    {C : Formula A.engine i.post.cfg E} {d} (k : ℝ)
    (hk : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧
      -capCost (i.post.rank (i.up X)) (i.post.W (i.up X) (i.jet X * b))
        (C ⊓ Formula.exitPull i.face x ⊥) t t ≤ k + ε)
    (hC : Recover i.post (i.up X) (i.jet X * b) C d) :
    Recover p X b (C.exitMap i.face x)
      ((i.res X).det ^ A.engine.a * (d - k) -
        A.engine.a * (i.tilt X).eval b * p.rank X (C.exitMap i.face x)) := by
  intro p' m f v hv hx
  -- Transport installation across the fresh expansion, and then to the model.
  let j := i.extend f
  have hj : (j.res v.cov).PD := by rw [res_lift, hx]; exact hres
  let I := j.lift v hj
  let f' := i.liftEmb f
  let v' : j.post.View I.post := j.liftView v hj
  have cov : v'.cov = j.up v.cov := j.liftView_cov v hj
  have ok : j.post.OK v'.cov := by rw [cov]; exact j.ok_up hv hj
  have sub : v'.cov.submatrix f'.anc = i.up X := by rw [cov, sub_lift, hx]
  have sq : i.face.Sq I.face (f.hom.trans v.hom) (f'.hom.trans v'.hom) :=
    (i.extend_sq f).trans (j.lift_sq v hj)
  -- Input realizer is now available. Pass it through the arrow.
  obtain ⟨R,hR⟩ := hC f' v' ok sub
  let g := A.engine.exitR I.face x E
  have ev : (C.exitMap i.face x).eval (f.hom.trans v.hom) =
      g.map (C.eval (f'.hom.trans v'.hom)) :=
    Formula.eval_exitMap sq x C
  have ev' : (C.exitMap i.face x).eval (f.hom.trans v.hom) =
      g.map (C.eval (f'.hom.trans v'.hom)) ⊔ ⊥ := by rw [ev, sup_bot_eq]
  have evk : (C ⊓ Formula.exitPull i.face x ⊥).eval (f'.hom.trans v'.hom) =
      C.eval (f'.hom.trans v'.hom) ⊓ g.comap ⊥ := by
    rw [Formula.eval_inf, Formula.eval_exitPull sq, Formula.eval_bot, Engine.pullCut, incR_bot]
  have hg := allows_exit A I.face (k := .refl _) (fun _ => rfl) x E
  rw [ev']
  refine ⟨R.image hg, fun q hf hb => ?_⟩
  -- Same query throughout. Link and shift update.
  let q' : Shot.At j.post.A := q
  have hf' : f'.Fresh q'.emb := fresh_lift i f hf
  have hb' : (v'.cov.m * q'.col).submatrix f'.anc id = i.jet X * b := by
    rw [cov]
    exact (link_lift i f v.cov q.col).trans (by rw [hx,hb])
  have cost : v'.cov.eval q'.col = v.cov.eval q.col + (i.tilt X).eval b := by
    rw [cov]
    exact (shift_lift i f v.cov q.col).trans (by rw [hx,hb])
  -- Grade takes care of closeness and charges kernel.
  refine good_image (q := q'.push v'.anc) (s := q.push v.anc) hg
    (fun _ => rfl) (hR q' hf' hb') ?_ ?_ ?_ ?_
  · rw [shift_cov, shift_cov, cost, mul_add]
  · let : A.engine.N.Master := A.player.master
    rw [j.sec_lift, res_lift, hx]
  · rw [← ev, len_lift f v hx]
  · exact charge f' v' ok sub q' hf' hb' hk evk.symm _

theorem recover {X b} {E : A.engine.P.External} {U : Formula A.engine p.cfg E} {d}
    (h : p.HasLift X b U d) : Recover p X b U d := by
  induction h with
  | zero => exact recover_zero
  | mono _ h ih => exact ih.mono h
  | embed f _ ih => exact recover_embed f ih
  | cyl F _ ih => exact ih.cyl F
  | iso f _ ih => exact ih.iso f
  | image i hres x k hk _ ih => exact recover_image i hres x k hk ih

end OAI.NumberTheory.BSD.C10.Actual

namespace OAI.NumberTheory.BSD.C10

open C09

public theorem finiteQuery [DSL] [QueryAPI] [ArenaAPI] [SectionAPI] [Mold.Laws] :
    FiniteQuery where
  queryable A _ := A.isQueryable
  qpart_split A _ := A.split_qpart
  mold_good A _ c i := A.good_mold c i
  mold_zero A _ := A.mold_empty
  mold_tr A _ c i := A.tr_mold c i
  tendsto_impose A _ := A.impose_tendsto
  tendsto_len_impose A _ p q :=
    (A.orthogonal_moment (q := q) (Query.orthogonal p q.col)).1
  tendsto_mom A _ p q _ hM :=
    A.moment_zero (q := q) (Query.orthogonal p q.col) hM
  projectFin_inf A _ := A.len_projectFin_inf
  tendsto_W A _ p q _ h t _ P := A.W_raw p q h t P
  tendsto_W_realize A _ := A.W_realize
  exists_realizer A _ _ _ _ f v _ hY hv _ _ _ _ h := by
    subst hv
    exact Actual.recover h f v hY rfl

end OAI.NumberTheory.BSD.C10
