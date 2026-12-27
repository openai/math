module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Excess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Layer

/-!
# Anchoring layers and descending readings

For a regular system, a step can be verified at just one pair
of section objects. Thus a system of readings descends along a
retraction commuting with the readings: more precisely, if the
associated projector respects the readings, they descend to any
choice of step anchors on the retract.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Preadditive
open BSD.P4.Wide

namespace BSD.P4.Tide

universe v u
variable {V : Type} [Nontrivial V] {C : Type u} [Category.{v} C] [Preadditive C]
variable {T U : Tide V C} {q r : ℝ} {a b : Pole V} {v : V}

def Excess.bump (h : q ≤ r) (hb : Bump v a b)
    (hq : (T.X q).High a) (hr : (T.X r).High a)
    (s : Splitting ((T.X q).inc hq hb.le)
      ((T.X q).read v (-a v) (hq.mono hb.le) le_rfl))
    (t : Splitting ((T.X r).inc hr hb.le)
      ((T.X r).read v (-a v) (hr.mono hb.le) le_rfl))
    (e : IsIso (T.alphaBand h v (-b v) (-a v))) :
    Excess (T.alpha h hq hr) (T.alpha h (hq.mono hb.le) (hr.mono hb.le))
      ((T.X q).inc hq hb.le) ((T.X r).inc hr hb.le) :=
  Excess.ofIso s t (asIso (T.alphaBand h v (-b v) (-a v))) (T.inc_alpha h _ _ _) (T.alpha_read h _ _ v _)


def Regular.excess (reg : T.Regular) (h : q ≤ r)
    (hq : (T.X q).High a) (hr : (T.X r).High a) (hab : a ≤ b) :
    Excess (T.alpha h hq hr) (T.alpha h (hq.mono hab) (hr.mono hab))
      ((T.X q).inc hq hab) ((T.X r).inc hr hab) :=
  let bump {v c d} (he : Bump v c d) (hq' : (T.X q).High c) (hr' : (T.X r).High c) :=
    Excess.bump h he hq' hr' ((T.split q).bump hq' he).some ((T.split r).bump hr' he).some
      (reg h v _ _)
  let P (c) := ∀ hac : a ≤ c, Nonempty (Excess (T.alpha h hq hr)
    (T.alpha h (hq.mono hac) (hr.mono hac)) ((T.X q).inc hq hac) ((T.X r).inc hr hac))
  have hp : P b := by
    refine bump_induction (P := P) (fun _ => ⟨bump (Bump.refl (Classical.arbitrary V) a) hq hr⟩) ?_ hab
    intro v c d hac he ih _
    rw [← (T.X q).inc_inc hq hac he.le, ← (T.X r).inc_inc hr hac he.le]
    exact ⟨(ih hac).some.trans (bump he _ _)⟩
  (hp hab).some

/-- One fixed finite-anchor choice of a layer. -/
structure Berth (T : Tide V C) (h : q ≤ r) where
  pole : Pole V
  hq : (T.X q).High pole
  hr : (T.X r).High pole
  K : C
  π : (T.X r).E pole ⟶ K
  splits : Splits (T.alpha h hq hr) π


variable {h : q ≤ r} {K : C}

/-- To verify a reading, check that it's zero at the lower
cutoff and computes the layer at one fixed anchor. -/
theorem Regular.verify (reg : T.Regular) (R : T.Form K)
    (vanish : ∀ {c} (hc : (T.X q).High c), R.atE q hc = 0)
    (hq : (T.X q).High a) (hr : (T.X r).High a)
    (s : Splits (T.alpha h hq hr) (R.atE r hr)) (hq' : (T.X q).High b) (hr' : (T.X r).High b) :
    Splits (T.alpha h hq' hr') (R.atE r hr') := by
  obtain ⟨d,ad,bd⟩ := exists_ge_ge a b
  let e := reg.excess h hq hr ad
  have up := e.up s.some
  have hv : e.q ≫ R.atE r hr = R.atE r (hr.mono ad) := by
    rw [← R.inc_atE r hr ad]
    exact e.q_j_comp _ (by rw [R.alpha_atE, vanish])
  rw [hv] at up
  rw [← R.inc_atE r hr' bd]
  exact ⟨(reg.excess h hq' hr' bd).down up⟩

def Berth.step (B : T.Berth h) (reg : T.Regular) (R : T.Form B.K)
    (vanish : ∀ {c} (hc : (T.X q).High c), R.atE q hc = 0) (hπ : R.atE r B.hr = B.π) :
    T.Step h :=
  ⟨_, R, reg.verify R vanish B.hq B.hr (hπ.symm ▸ B.splits)⟩

theorem exists_wide (f : T ⟶ U) (q r : ℝ) (a b : Pole V) :
    ∃ c ≥ b, (U.X q).High c ∧ (U.X r).High c ∧
      (f.app q).Allows a c ∧ (f.app r).Allows a c := by
  obtain ⟨x,hx,hq,_⟩ := (f.app q).both_high (f.app q) a
  obtain ⟨y,hy,hr,_⟩ := (f.app r).both_high (f.app r) a
  obtain ⟨d,xd,yd⟩ := exists_ge_ge x y
  obtain ⟨c,bc,dc⟩ := exists_ge_ge b d
  exact ⟨c,bc,hx.mono (xd.trans dc),hy.mono (yd.trans dc),
    hq.mono le_rfl (xd.trans dc),hr.mono le_rfl (yd.trans dc)⟩

namespace Descent

variable (reg : U.Regular) (f : T ⟶ U) (g : U ⟶ T) (ret : g ≫ f = 𝟙 _)
  (B : U.Berth h) (S : T.Step h) (hf : S.Respects S (f ≫ g))

theorem vanish {c} (hc : (U.X q).High c) : (S.read.pre g).atE q hc = 0 := by
  obtain ⟨b,hb,hg,_⟩ := (g.app q).both_high (g.app q) c
  rw [← S.read.onE_atE g q hc hb hg, S.read_lo, Limits.comp_zero]

include reg ret
theorem kernel (z : K ⟶ (U.X r).E B.pole)
    (hz : z ≫ (S.read.pre g).atE r B.hr = 0) : z ≫ B.π = 0 := by
  obtain ⟨b,_,bq,br,_,hg⟩ := exists_wide g q r B.pole 0
  rw [← S.read.onE_atE g r B.hr br hg, ← Category.assoc] at hz
  obtain ⟨t,ht⟩ := (S.splits bq br).ses.kernel _ hz
  obtain ⟨c,ac,cq,cr,fq,fr⟩ := exists_wide f q r b B.pole
  let e := reg.excess h B.hq B.hr ac
  have ee : (g.app r).onE B.hr br hg ≫ (f.app r).onE br cr fr = (U.X r).inc B.hr ac := by
    have hfg : g.app r ≫ f.app r = 𝟙 _ := congrArg (fun i => i.app r) ret
    rw [Wide.Hom.onE_onE, Wide.Hom.congr_onE hfg, Wide.Hom.onE_id _ B.hr ac]
  rw [← e.j_q_assoc B.π, ← ee =≫ (e.q ≫ B.π), Category.assoc, ← Category.assoc, ← ht, Category.assoc,
    f.alpha_onE_assoc h bq br cq cr fq fr, (e.up B.splits.some).zero]
  simp

include hf
theorem split : ∃ (y : B.K ⟶ S.K) (x : S.K ⟶ B.K),
    B.π ≫ y = (S.read.pre g).atE r B.hr ∧ x ≫ y = hf.map ∧ y ≫ x = 𝟙 _ := by
  obtain ⟨y,hy⟩ := B.splits.ses.cokernel ((S.read.pre g).atE r B.hr)
    (by rw [Form.alpha_atE, vanish])
  obtain ⟨b,_,bq,br,_⟩ := exists_wide g q r B.pole 0
  obtain ⟨c,ac,_,cr,_,fr⟩ := exists_wide f q r b B.pole
  let e := reg.excess h B.hq B.hr ac
  let s := (S.splits bq br).some
  let x := s.s ≫ (f.app r).onE br cr fr ≫ e.q ≫ B.π
  have xy : x ≫ y = hf.map := by
    unfold x
    simp only [Category.assoc, hy]
    rw [← Form.inc_atE _ r B.hr ac, e.q_j_comp _ (by rw [Form.alpha_atE, vanish]),
      Form.onE_atE, Form.pre_pre, ← hf.read_map, Form.post_atE, s.s_p_assoc]
  refine ⟨y,x,hy,xy,?_⟩
  have hr : (S.read.pre g).post hf.map = S.read.pre g := by
    rw [Form.pre_post, hf.read_map, Form.pre_pre, ← Category.assoc, ret, Category.id_comp]
  have hz : ((y ≫ x) - 𝟙 _) ≫ y = 0 := by
    rw [sub_comp, Category.assoc, xy, Category.id_comp, sub_eq_zero]
    have := B.splits.ses.epi
    apply (cancel_epi B.π).mp
    rw [← Category.assoc, hy]
    exact congrArg (fun R => R.atE r B.hr) hr
  rw [← sub_eq_zero, ← Category.comp_id (y ≫ x - _), ← B.splits.some.s_p, ← Category.assoc]
  exact kernel reg f g ret B S _ (by rw [Category.assoc, ← hy, B.splits.some.s_p_assoc, B.splits.some.s_p, hz])

end Descent

structure Berth.Mark (B : U.Berth h) where
  read : U.Form B.K
  lo {d} (hd : (U.X q).High d) : read.atE q hd = 0
  eq : read.atE r B.hr = B.π

def Berth.Mark.step {B : U.Berth h} (M : B.Mark) (reg : U.Regular) : U.Step h :=
  B.step reg M.read (fun hd => M.lo hd) M.eq

theorem Step.descend (reg : U.Regular) (f : T ⟶ U) (g : U ⟶ T) (ret : g ≫ f = 𝟙 _)
    (B : U.Berth h) (S : T.Step h) (hf : S.Respects S (f ≫ g)) :
    ∃ M : B.Mark, S.Respects (M.step reg) f ∧ (M.step reg).Respects S g := by
  obtain ⟨y,x,hy,hxy,hyx⟩ := Descent.split reg f g ret B S hf
  refine ⟨⟨(S.read.pre g).post x, ?_, ?_⟩, ⟨x,?_⟩, ⟨y,?_⟩⟩
  · intro d hd; simp [Descent.vanish]
  · rw [Form.post_atE, ← hy, Category.assoc, hyx, Category.comp_id]
  · change S.read.post x = ((S.read.pre g).post x).pre f
    rw [← Form.pre_post, Form.pre_pre, ← hf.read_map, Form.post_post, ← hxy,
      Category.assoc, hyx, Category.comp_id]
  · change ((S.read.pre g).post x).post y = _
    rw [Form.post_post, hxy, Form.pre_post, hf.read_map, Form.pre_pre,
      ← Category.assoc, ret, Category.id_comp]

namespace Atlas

structure Retract (A : T.Atlas) (U : Tide V C) where
  f : T ⟶ U
  g : U ⟶ T
  ret : g ≫ f = 𝟙 _
  comp : A.Respects A (f ≫ g)
  reg : U.Regular
  berth {q r : ℝ} (h : q ≤ r) : U.Berth h

variable {A : T.Atlas} (R : Retract A U)

namespace Retract

def step (h : q ≤ r) : U.Step h :=
  (Step.descend R.reg R.f R.g R.ret (R.berth h) _ (R.comp h)).choose.step R.reg

theorem to_spec (h : q ≤ r) : (A.step h).Respects (R.step h) R.f :=
  (Step.descend R.reg R.f R.g R.ret (R.berth h) _ (R.comp h)).choose_spec.1

theorem from_spec (h : q ≤ r) : (R.step h).Respects (A.step h) R.g :=
  (Step.descend R.reg R.f R.g R.ret (R.berth h) _ (R.comp h)).choose_spec.2

def atlas : U.Atlas where
  step := R.step
  nested h h' hq hr := by
    let p := (R.from_spec h).map ≫ A.proj h h' hq hr ≫ (R.to_spec h').map
    have hp : (R.step h).read.post p = (R.step h').read := by
      dsimp only [p]
      rw [← Form.post_post, (R.from_spec h).read_map, Form.pre_post, ← Form.post_post,
        post_proj, (R.to_spec h').read_map, Form.pre_pre, R.ret, Form.pre_id]
    exact ⟨p, fun t _ ha => congrArg (fun S => S.atE t ha) hp⟩

theorem read_at (h : q ≤ r) : (R.atlas.read h).atE r (R.berth h).hr = (R.berth h).π :=
  (Step.descend R.reg R.f R.g R.ret (R.berth h) _ (R.comp h)).choose.eq

theorem respects_f : A.Respects R.atlas R.f := fun h => R.to_spec h

theorem respects_g : R.atlas.Respects A R.g := fun h => R.from_spec h

end Retract

/-- Re-anchor the whole atlas, e.g. with fixed integral gauges. -/
def rebase (A : T.Atlas) (reg : T.Regular)
    (berth : ∀ {q r} (h : q ≤ r), T.Berth h) : Retract A T where
  f := 𝟙 _
  g := 𝟙 _
  ret := Category.id_comp _
  comp := by rw [Category.id_comp]; exact Respects.id A
  reg := reg
  berth := berth

end Atlas
end BSD.P4.Tide

end OAI.NumberTheory.BirchSwinnertonDyer
