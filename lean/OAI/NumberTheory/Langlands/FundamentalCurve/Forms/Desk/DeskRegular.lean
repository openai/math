module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskRaw
import OAI.NumberTheory.Langlands.FundamentalCurve.LCQAction

/-!
# Raw compatibility with local steps
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Shadow CategoryTheory Global Filter Topology

variable {k : Type} [Field k]

private lemma step_id {A B : CommAlgCat.{0} k} (f : A ⟶ B) (z w : LCQ A) :
    Steps.map (loc f) (Steps.gauss _ (z,w)) =
    Steps.map (loc f) (Steps.ofLCQ z) + Complex.I • Steps.map (loc f) (Steps.ofLCQ w) := by
  rw [show (z,w) = (z,0)+(0,w) from by simp]
  simp only [map_add, Steps.gauss_fst, Steps.gauss_snd, map_smul]

variable [Points k] (X : Desk k)

private abbrev inclusion (s : Finset X.pool.I) :=
  CommAlgCat.ofHom (X.B.word s).val

private abbrev footprint := X.whole.footprint

private abbrev lcq {R : CommAlgCat.{0} k} (c : LCQ R) (p : Phi R) := c • p

private lemma seed_smul {s t} (h : s ≤ t) (z : LCQ (X.B.word s)) {p : Phi X.R}
    (hp : p ∈ X.whole.seeds t) :
    lcq (LCQ.map (X.inclusion s).hom.toRingHom z) p ∈ X.whole.seeds t := by
  refine ⟨X.d.pb_lcq hp.1 _,?_⟩
  intro T f g e
  unfold lcq
  rw [Phi.map_lcq_smul, Phi.map_lcq_smul, hp.2 f g e, ← LCQ.map_comp, ← LCQ.map_comp]
  congr 3
  exact RingHom.ext fun r => e _ (X.B.word_mono h r.2)

variable [HaveOmega k] [RatPSD.StepAction] [X.Working]

private def Echoes (t : Finset X.pool.I) (x : X.room.D) (c : Step X.R) : Prop :=
  ∃ y : X.room.D, y.val = X.room.act c x ∧ y.val ∈ X.footprint t ∧
    X.room.raw y = X.d.act c.val (X.room.raw x)

omit [HaveOmega k] in
private lemma act_seed (z : LCQ X.R) (p : Phi X.R) :
    X.room.act (Steps.ofLCQ z) (X.whole.val p) = X.whole.val (lcq z p) := by
  change X.raw.lcq.action (Steps.map (loc X.inc) _) _ = _
  rw [show Steps.map (loc X.inc) (Steps.ofLCQ z) = _ from
    Steps.ofLCQ_natural X.inc.hom.toRingHom z]
  change X.raw.lcq.action _ (X.board.q.of (Phi.map X.inc p)) =
    X.board.q.of (Phi.map X.inc (lcq z p))
  unfold lcq
  rw [RatPSD.IsLCQ.action_ofLCQ, Phi.map_lcq_smul]

omit [HaveOmega k] in
private lemma echo_add_i {t} {x : X.room.D} {c d} (hc : X.Echoes t x c) (hd : X.Echoes t x d) :
    X.Echoes t x (c + Complex.I • d) := by
  obtain ⟨a,ha,fa,ea⟩ := hc
  obtain ⟨b,hb,fb,eb⟩ := hd
  refine ⟨a+Complex.I • b, ?_, add_mem fa (X.whole.imag t fb), ?_⟩
  · simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ha, hb,
      map_add, map_smul, add_apply, smul_apply]
  · simp only [map_add, map_smul, ea, eb]
    change _ = X.d.act (_ + Complex.I • _) _
    rw [map_add, map_smul]
    rfl

variable [X.Geared] [Points.HeightAPI k] [Points.AccessAPI k] [HaveComponent k] [ClockRead k]

private lemma echoed_rational {s t} (h : s ≤ t) {x : X.room.D}
    (hx : x.val ∈ X.footprint t) (z : LCQ (X.B.word s)) :
    X.Echoes t x (Steps.map (loc (X.inclusion s)) (Steps.ofLCQ z)) := by
  let c := LCQ.map (X.inclusion s).hom.toRingHom z
  rw [show Steps.map (loc (X.inclusion s)) (Steps.ofLCQ z) = Steps.ofLCQ c from
    Steps.ofLCQ_natural (X.inclusion s).hom.toRingHom z]
  obtain ⟨a,ha,hI⟩ := X.whole.witness hx
  have hb n := X.seed_smul h z (hI n)
  have lim := ((X.room.act (Steps.ofLCQ c)).continuous.tendsto _).comp ha.lim
  have hy := X.whole.represents t _ hb (lim.congr fun n => X.act_seed c (a n))
  refine ⟨⟨_,hy.mem⟩,rfl,(X.whole.footprint_iff ..).mpr ⟨_,hb,hy.lim⟩,?_⟩
  let b : Symbol X.d := ⟨_, X.whole.symbol hy⟩
  erw [X.raw.base.sends b _ hy, X.raw.base.sends a _ ha,
    realize_lcq c a b (fun _ => rfl)]
  have : toComplex c.toReal = (Steps.ofLCQ c).val := by
    ext1 p
    rw [Steps.ofLCQ_apply]
    change ((c.toReal p):ℂ) = _
    rw [LCQ.toReal_apply]
    norm_cast
  rw [this]
  rfl

private lemma echoed_gauss {s t} (h : s ≤ t) {x : X.room.D}
    (hx : x.val ∈ X.footprint t) (z w : LCQ (X.B.word s)) :
    X.Echoes t x (Steps.map (loc (X.inclusion s)) (Steps.gauss _ (z,w))) := by
  rw [step_id]
  exact X.echo_add_i (X.echoed_rational h hx z) (X.echoed_rational h hx w)

private lemma echoes_limit {t} {x : X.room.D} {c : ℕ → Step X.R} {z}
    (h : ∀ i, X.Echoes t x (c i)) (lim : Tendsto c atTop (𝓝 z)) :
    X.Echoes t x z := by
  choose y e hy ry using h
  let p := X.room.act z x
  have ct : Continuous X.room.act :=
    X.raw.lcq.continuous_action.comp (Steps.continuous_map _)
  have ly : Tendsto (fun i => (y i).val) atTop (𝓝 p) := by
    simp only [e]
    exact ((ct.clm_apply continuous_const).tendsto _).comp lim
  have hp := (X.whole.closed t).mem_of_tendsto ly (Eventually.of_forall hy)
  let a : X.room.D := ⟨_,X.whole.mem_D _ hp⟩
  refine ⟨a,rfl,hp,?_⟩
  have hl : Tendsto (fun i => z.val - (c i).val) atTop (𝓝 0) := by
    simpa using ((continuous_subtype_val.tendsto _).comp lim).const_sub z.val
  have hk : Tendsto (fun i => (a - y i).val) atTop (𝓝 0) := by
    simpa using! ly.const_sub p
  have h₁ : X.d.Small (fun i => X.room.raw (a - y i)) :=
    X.whole.small_raw (I := t) (fun i => sub_mem hp (hy i)) hk
  rw [← sub_eq_zero, ← Deco.small_const]
  simpa only [map_sub, LinearMap.sub_apply, ry, sub_sub_sub_cancel_right] using
    h₁.sub (Deco.small_act (X.room.raw x) hl)

public lemma regular (c) (hc : X.LocalStep c) : X.room.Regular c := by
  classical
  obtain ⟨s,w,rfl⟩ := hc
  let z := Steps.map (loc (X.inclusion s)) w
  obtain ⟨a,ha,hlim⟩ := mem_closure_iff_seq_limit.mp (Steps.dense_gauss w)
  have h (x : X.room.D) : ∃ t, X.Echoes t x z := by
    obtain ⟨I,hx⟩ := X.whole.footprint_of_D x.prop
    refine ⟨I ⊔ s, X.echoes_limit (fun i => ?_) (((Steps.continuous_map _).tendsto _).comp hlim)⟩
    obtain ⟨⟨p,q⟩,hi⟩ := ha i
    rw [Function.comp_apply, ← hi]
    exact X.echoed_gauss le_sup_right (X.whole.mono _ le_sup_left hx) p q
  choose t y e _ r using h
  change X.room.Regular z
  exact ⟨fun x => (e x ▸ (y x).prop), fun x =>
    (congrArg X.room.raw (Subtype.ext (e x).symm)).trans (r x)⟩
