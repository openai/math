module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SightSpec.SightResult

/-!
# Looking at dressed cells in windows: presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Skip

namespace SightSpec

noncomputable opaque chosen (C : Context) : {d : Data C // d.Valid} :=
  ⟨(exists_valid C).choose,(exists_valid C).choose_spec⟩

end SightSpec

namespace WX.Box.SeesG
variable {C : Context} {g : Glass C.R} {W V : WX C}
variable {x y : W.Box} {X Y : Dress C} {i : W.α}
variable (h : x.SeesG g i X)

/-- The presentation of evaluated sections by the dressed projective. -/
def see : RepBy ((W.test g i).obj (x.secG g)) (X.rawG g) :=
  (SightSpec.chosen C).val.rep h

/-- The corresponding comparison over evaluation. -/
abbrev ray := h.see.ray (VP.eval i)

lemma ray_base : h.ray.base = W.test g i := rfl

lemma tight : h.ray.Tight := h.see.ray_tight _

/-- Compatibility with window steps. -/
lemma step_ray (s : W.Step V) {j : V.α} {y : V.Box}
    (hx : x.SeesG g (s.r j) X) (hy : y.SeesG g j X) (e : s.MatchBox x y) :
    s.skip hx.blank hy.blank e ≫ₛ hy.ray = hx.ray :=
  (SightSpec.chosen C).property.step s hx hy e


/-- Compatibility with coefficient push. -/
lemma more_ray (k : g.Over) :
    x.skip g k ≫ₛ (h.more k).ray = h.ray ≫ₛ repSkip k.push (𝟙 _) :=
  (SightSpec.chosen C).property.more k h

/-- Calibration with the default basis. -/
lemma ray_basis :
    h.ray = h.defaultBasis.ray ≫ₛ here ((reps _).map (g.push.map X.basis.hom)) :=
  (SightSpec.chosen C).property.basis h

lemma regauge_ray {a : Gauge X.raw} (ha : a.Over (C.inBlock X.support)) :
    (h.regauge ha).ray = h.ray ≫ₛ here ((reps _).map (g.push.map a.hom)) := by
  rw [(h.regauge ha).ray_basis,h.ray_basis,Skip.assoc,← here_comp,← Functor.map_comp,
    ← Functor.map_comp]; rfl

/-- Change from a local presentation of the section. -/
def cmp {v : W.vpG g} (r : RepBy (x.secG g) v) : v.raw i ≅ X.rawG g :=
  (r.change (VP.eval i)).cmp h.see

lemma cmp_over {v : W.vpG g} (r : RepBy (x.secG g) v) :
    (h.cmp r).hom.over (g.live (W.support i)) ∧ (h.cmp r).inv.over (g.live (W.support i)) :=
  (SightSpec.chosen C).property.scale h r


private lemma post_cmp {P : Type*} [Category* P] [Preadditive P]
    {z : Obj P} {a b : P} (r : RepBy z a) (s : RepBy z b) :
    r.post (r.cmp s) = s :=
  RepBy.ext (Iso.ext ((r.rel_cmp s).hom.symm.trans (Category.id_comp _)))

lemma post_change_cmp {v : W.vpG g} (r : RepBy (x.secG g) v) :
    (r.change (VP.eval i)).post (h.cmp r) = h.see :=
  post_cmp _ _

lemma ray_cmp {v : W.vpG g} (r : RepBy (x.secG g) v) :
    h.ray = r.skip ≫ₛ repSkip (VP.eval i) (h.cmp r).hom := by
  rw [← RepBy.ray_post_change,h.post_change_cmp]


variable (k : y.SeesG g i Y)

/-- The map at this sighting, i.e. after pointwise evaluation and via `see`. -/
def send (f : x.secG g ⟶ y.secG g) : X.rawG g ⟶ Y.rawG g :=
  h.see.send k.see ((W.test g i).map f)

lemma send_over (f) : (h.send k f).over (g.live (W.support i)) :=
  (SightSpec.chosen C).property.support h k f

lemma send_eq {f a} :
    h.send k f = a ↔ h.see.Rel k.see ((W.test g i).map f) a :=
  RepBy.send_eq ..

lemma send_eq_iff_ray {f a} :
    h.send k f = a ↔ here f ≫ₛ k.ray = h.ray ≫ₛ here ((reps _).map a) :=
  (h.send_eq k).trans (RepBy.rel_iff_ray ..)


lemma send_ray (f) :
    here f ≫ₛ k.ray = h.ray ≫ₛ here ((reps _).map (h.send k f)) :=
  (h.send_eq_iff_ray k).mp rfl

lemma send_id : h.send h (𝟙 _) = 𝟙 _ := by
  rw [send,(W.test g i).map_id,RepBy.send_id]

lemma send_comp {z : W.Box} {Z : Dress C} (m : z.SeesG g i Z)
    (f : x.secG g ⟶ y.secG g) (a : y.secG g ⟶ z.secG g) :
    h.send m (f ≫ a) = h.send k f ≫ k.send m a := by
  rw [send,Functor.map_comp,RepBy.send_comp _ k.see]; rfl

lemma send_zero : h.send k 0 = 0 := by
  rw [send,Functor.map_zero,RepBy.send_zero]

lemma send_step (s : W.Step V) {j : V.α} {x' y' : V.Box}
    (hx : x.SeesG g (s.r j) X) (hy : y.SeesG g (s.r j) Y)
    (hx' : x'.SeesG g j X) (hy' : y'.SeesG g j Y)
    (a : s.MatchBox x x') (b : s.MatchBox y y')
    {f : x.secG g ⟶ y.secG g} {f' : x'.secG g ⟶ y'.secG g}
    (sq : here f ≫ₛ s.skip hy.blank hy'.blank b =
      s.skip hx.blank hx'.blank a ≫ₛ here f') :
    hx.send hy f = hx'.send hy' f' := by
  rw [send_eq_iff_ray, ← hy.step_ray s hy' b,reassoc sq, send_ray,
    reassoc' (hx.step_ray s hx' a)]


set_option backward.isDefEq.respectTransparency false in
lemma send_more (a : g.Over) {f f'}
    (sq : here f ≫ₛ y.skip g a = x.skip g a ≫ₛ here f') :
    a.push.map (h.send k f) = (h.more a).send (k.more a) f' := by
  symm
  rw [send_eq_iff_ray]
  apply (x.tight_skip g a).cancel
  · change 𝟭 _ ⋙ _ = _ ⋙ 𝟭 _
    rw [Functor.id_comp,Functor.comp_id]
  rw [← reassoc sq, k.more_ray, reassoc (h.send_ray k f),
      reassoc (h.more_ray a), repSkip_square_id]

lemma send_regauge
    {a : Gauge X.raw} {b : Gauge Y.raw}
    (ha : a.Over (C.inBlock X.support)) (hb : b.Over (C.inBlock Y.support)) (f) :
    h.send k f ≫ g.push.map b.hom =
      g.push.map a.hom ≫ (h.regauge ha).send (k.regauge hb) f := by
  apply (reps _).map_injective
  apply h.tight.injective_here
  rw [Functor.map_comp,Functor.map_comp,here_comp,here_comp,
    ← reassoc (h.send_ray k f), ← k.regauge_ray hb, send_ray, h.regauge_ray ha, Skip.assoc]

end WX.Box.SeesG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
