module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RelaxedStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Calibrate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr

/-!
# Captured virtual projectives

The family version of coordinates. These representatives have pointwise raw
projectives definitionally the prescribed ones. They are calibrated, so
section maps in these representatives agree pointwise with the maps on raw
coordinates coming from the sighting comparison. Further, they are taken to
be saturated (so as to license concrete coordinates when compatible).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.VP
variable {I : Type} {R : Type*} [Ring R]
variable {L : Plot R} {b : Budget I} {S : I → Subring R}
variable (v : VP L b S) (D : I → Raw R)

@[instance_reducible] def copyRaw (e : v.raw = D) : VP L b S where
  raw := D
  over := e ▸ v.over
  license := e ▸ v.license
  has := by subst D; exact v.has
  supported := by subst D; exact v.supported
  compare := by subst D; exact v.compare
  license_pull := by subst D; exact v.license_pull

lemma copyRaw_eq (e : v.raw = D) : v.copyRaw D e = v := by subst D; rfl

open _root_.CategoryTheory CategoryTheory
lemma relaxedStrict_of_copy {v w : VP L b S} (t : v ≅ w) (h : v.IsConcrete)
    (e : ∀ i, v.raw i = w.raw i) (p : ∀ i, t.hom.raw i = eqToHom (e i)) :
    w.RelaxedStrict := by
  cases v; cases w; cases funext e
  intro q hq
  have a := t.hom.good h hq
  have b := t.inv.good hq h
  have k : t.hom.raw = (fun _ => 𝟙 _) := funext p
  have k' : t.inv.raw = (fun _ => 𝟙 _) := funext fun i => by
    have z := congrArg (fun f => VP.Hom.raw f i) t.hom_inv_id
    simp only [Hom.raw_comp,Hom.raw_id,k] at z
    exact (Category.id_comp _).symm.trans z
  rw [k] at a
  rw [k'] at b
  exact ⟨a,b⟩

end BSD.Log.VP
namespace BSD.P4.WX.Box.CapturesG

open Log _root_.CategoryTheory CategoryTheory P2 P2.Skip

variable {C : Context} {g : Glass C.R} {W V : WX C}
variable {x y : W.Box} {D E : W.α → Dress C}
variable (h : x.CapturesG g D)


lemma exists_calibrated :
    ∃ v : W.vpG g, v.Saturated ∧ ∃ r : RepBy (x.secG g) v, h.Calibrated r := by
  obtain ⟨v,⟨r⟩⟩ := RepBy.exists_repBy h.sound.repr
  let e := fun i => (h.sees i).cmp r
  let a := fun i => (h.sees i).cmp_over r
  let w := v.rename _ e a
  let t : v ≅ w.satObj := v.renameIso _ e a ≪≫ w.satIso
  refine ⟨w.satObj,w.sat_saturated,r.post t,h.calibrated_post r t (fun _ => rfl) (fun i => ?_)⟩
  exact (Category.comp_id _).symm.trans (Category.comp_id ((e i).hom ≫ 𝟙 _)).symm

/- We seal to avoid costly definitional comparisons penetrating choices
and license structures. -/

noncomputable opaque sealed :
    { v : W.vpG g // v.Saturated ∧ ∃ r : RepBy (x.secG g) v, h.Calibrated r } :=
  ⟨h.exists_calibrated.choose,h.exists_calibrated.choose_spec⟩

/-- Family representative. -/
@[instance_reducible] def vp : W.vpG g :=
  h.sealed.val.copyRaw (fun i => (D i).rawG g)
    (funext h.sealed.property.2.choose_spec.raw)

@[simp] lemma vp_raw (i) : h.vp.raw i = (D i).rawG g := rfl

lemma saturated : h.vp.Saturated := by
  unfold vp; rw [VP.copyRaw_eq]; exact h.sealed.property.1

lemma exists_rep :
    ∃ r : RepBy (x.secG g) h.vp, h.Calibrated r := by
  unfold vp; rw [VP.copyRaw_eq]; exact h.sealed.property.2

/-- Family representation. -/
def rep : RepBy (x.secG g) h.vp :=
  h.exists_rep.choose

lemma calibrated : h.Calibrated h.rep :=
  h.exists_rep.choose_spec

lemma ray (i) :
    (h.sees i).ray = h.rep.skip ≫ₛ repSkip (VP.eval i) (𝟙 _) :=
  h.calibrated.ray i

lemma change_eval (i) :
    h.rep.change (VP.eval i) = (h.sees i).see :=
  (RepBy.ray_inj _).mp ((RepBy.ray_change ..).trans (h.ray i).symm)


/-- Strictness of this capture. -/
abbrev Strict := h.vp.IsConcrete

lemma strict_of_calibrated {v : W.vpG g} {r : RepBy (x.secG g) v}
    (c : h.Calibrated r) (hv : v.IsConcrete) : h.Strict := by
  exact VP.Saturated.concrete h.saturated (VP.relaxedStrict_of_copy (r.cmp h.rep) hv c.raw (c.cmp h.calibrated))

lemma rel_raw {k : y.CapturesG g E}
    {f a} (u : h.rep.Rel k.rep f a) (i) :
    a.raw i = (h.sees i).send (k.sees i) f := by
  have e := h.calibrated.rel k.calibrated i u
  exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))

lemma send_raw (k : y.CapturesG g E)
    (f : x.secG g ⟶ y.secG g) (i) :
    (h.rep.send k.rep f).raw i = (h.sees i).send (k.sees i) f :=
  h.rel_raw (h.rep.rel_send ..) i

private lemma rel_pre_cmp {P : Type*} [Category* P] [Preadditive P]
    {A B : Obj P} {a b : P} (r : RepBy A a) (s : RepBy B b) (t : A ≅ B) :
    r.Rel s t.hom ((r.pre t.symm).cmp s).hom := by
  have p := (r.pre t.symm).rel_cmp s
  rw [RepBy.Rel, RepBy.pre_iso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.id_comp] at p
  rw [RepBy.Rel,p,t.hom_inv_id_assoc]

section Step

variable (s : W.Step V) {y : V.Box} (e : s.MatchBox x y) (hy : y.BlankG g)

/-- Comparison of family representatives across a step. -/
def stepIso : (s.pullG g).obj h.vp ≅ (h.step e hy).vp :=
  ((h.rep.change (s.pullG g)).pre (s.secIso h.sound.blank hy e).symm).cmp (h.step e hy).rep

lemma step_raw (j) : (h.stepIso s e hy).hom.raw j = 𝟙 _ :=
  (h.calibrated.step e hy).cmp (h.step e hy).calibrated j

lemma step_rel :
    (h.rep.change (s.pullG g)).Rel (h.step e hy).rep
      (s.secIso h.sound.blank hy e).hom (h.stepIso s e hy).hom :=
  rel_pre_cmp _ _ _


lemma strict_step (q : h.Strict) : (h.step e hy).Strict :=
  (h.step e hy).strict_of_calibrated (h.calibrated.step e hy)
    (h.vp.license_pull q s.r s.linLe.le)

end Step

variable (k : g.Over)

/-- Comparison of family representatives across coefficient change. -/
def moreIso : (k.pushVP W).obj h.vp ≅ (h.more k).vp :=
  ((h.rep.change (k.pushVP W)).pre (x.moreSec g k).symm).cmp (h.more k).rep

lemma more_raw (i) : (h.moreIso k).hom.raw i = 𝟙 _ :=
  (h.calibrated.more k).cmp (h.more k).calibrated i

lemma more_rel :
    (h.rep.change (k.pushVP W)).Rel (h.more k).rep
      (x.moreSec g k).hom (h.moreIso k).hom :=
  rel_pre_cmp _ _ _

lemma strict_more (q : h.Strict) : (h.more k).Strict :=
  (h.more k).strict_of_calibrated (h.calibrated.more k)
    (k.map.isConcrete _ q)

lemma strict_push (h : x.Captures D) (q : h.Strict) (g : Glass C.R) :
    (h.push g).Strict :=
  h.strict_more g q

end BSD.P4.WX.Box.CapturesG

end OAI.NumberTheory.BirchSwinnertonDyer
