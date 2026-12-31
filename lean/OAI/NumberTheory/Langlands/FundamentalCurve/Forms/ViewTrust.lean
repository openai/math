module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewCover
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewClock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.LocalApproval
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockProof

/-!
# Common root decoration and approval reflection

At a closed test, agreement with any component coming from the root
descends to the views through which the root factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


namespace Oculus

section Compare

variable [HaveComponent k]

lemma component_ext {ι : Type} [Finite ι] {x : ι → R} (hx : Ideal.span (Set.range x) = ⊤)
    {a b : Component R} (h : ∀ i, a.map (toAway R (x i)) = b.map (toAway R (x i))) :
    a = b :=
  (terminal_cover hx).ext (Component.isSheaf _) h

omit [HaveComponent k] in
lemma local_clock_map {x : R} (v : Oculus R) (a : v.A) (e : v.f a = x)
    {b : Clock R} (b' : Clock v.A) (h : b'.map v.rf = b) :
    (b'.map (toAway _ a).hom.toRingHom).map (v.localView a e).rf =
      b.map (toAway R x).hom.toRingHom := by
  subst b
  exact congrArg (fun l => b'.map l.hom.toRingHom) (localView_comm v a e)

lemma compares_clock (hc : FppfClosed R) {b c : Clock R} (h : b.component = c.component) :
    ∀ᶠ v in views R, ∀ b' c' : Clock v.A, b'.map v.rf = b → c'.map v.rf = c →
      b'.component = c'.component := by
  obtain ⟨t,ht,H⟩ := Clock.paths hc h
  have hx : Ideal.span (Set.range fun x : t => x.val) = ⊤ := by simpa
  filter_upwards [around hx fun x => sees_path (H _ x.property _ (toAway_unit _ x.val))]
  rintro v ⟨a,e,ha,p⟩ b' c' hb hc
  refine component_ext ha (fun i => ?_)
  rw [Clock.map_component,Clock.map_component]
  exact (p i _ _ (v.local_clock_map _ (e i) _ hb) (v.local_clock_map _ (e i) _ hc)).component

lemma compares_generated (hc : FppfClosed R) {g : S ⟶ R} {c : Component S}
    {b : Clock R} (h : b.component = c.map g)
    {B} {l : S ⟶ B} (hl : Generated l) (hb : ∃ a, Clock.component a = c.map l)
    (e : ∃ j, l ≫ j = g) :
    ∀ᶠ v in views R, ∀ b' : Clock v.A, b'.map v.rf = b →
      ∀ g', g = g' ≫ v.f → b'.component = c.map g' := by
  obtain ⟨a,ha⟩ := hb
  obtain ⟨j,rfl⟩ := e
  rw [Component.map_comp,← ha, Clock.map_component] at h
  filter_upwards [compares_clock hc h,hl j]
  rintro v H J b' hb g' hg
  obtain ⟨j',hj,hj'⟩ := J _ hg
  rw [← hj', Component.map_comp,← ha, Clock.map_component]
  apply H _ _ hb
  rw [hj]
  rfl

lemma compares (hc : FppfClosed R) {g : S ⟶ R} {c : Component S}
    {b : Clock R} (h : b.component = c.map g) :
    ∀ᶠ v in views R, ∀ b' : Clock v.A, b'.map v.rf = b →
      ∀ g', g = g' ≫ v.f → b'.component = c.map g' := by
  obtain ⟨ι,_,x,hx,H⟩ := sprout (P := fun l => ∃ a, Clock.component a = c.map l) c.locally g hc
  choose B l hl hb e using H
  have hi i : (b.map (toAway R (x i)).hom.toRingHom).component = c.map (g ≫ toAway R (x i)) :=
    by rw [Component.map_comp,← Clock.map_component,h]
  filter_upwards [around hx fun i =>
    compares_generated ((principal_toAway ..).fppfClosed hc) (hi i) (hl i) (hb i) (e i)]
  rintro v ⟨a,z,ha,J⟩ b' hb' g' hg
  refine component_ext ha (fun i => ?_)
  rw [Clock.map_component, ← Component.map_comp]
  exact J i _ (local_clock_map _ _ (z i) _ hb') _ (local_factor _ _ (z i) _ hg)

private lemma compares_local (hc : FppfClosed R) {g : S ⟶ R} {C : Set (Component S)}
    {b : Clock R} (h : LocallyFrom C g b.component) :
    ∀ᶠ v in views R, ∀ b' : Clock v.A, b'.map v.rf = b →
      ∀ g', g = g' ≫ v.f → LocallyFrom C g' b'.component := by
  obtain ⟨U, hU, e⟩ := h.finset
  choose c hC eq using fun u : U => e _ u.prop
  have hx : Ideal.span (Set.range fun u : U => u.val) = ⊤ := by simpa
  simp_rw [Clock.map_component] at eq
  filter_upwards [around hx fun i =>
    compares ((principal_toAway ..).fppfClosed hc) (eq i)]
  rintro v ⟨a, z, ha, J⟩ b' hb g' hg
  refine LocallyFrom.of_cover ha fun i => ⟨_, hC i, ?_⟩
  rw [Clock.map_component]
  exact J i _ (local_clock_map _ _ (z i) _ hb) _ (local_factor _ _ (z i) _ hg)

end Compare

end Oculus

/-- Decorated closed test via stated root. -/
structure Rooted (d : Deco R) where
  closed : FppfClosed R
  B : CommAlgCat.{0} k
  o : Deco B
  approved : ∃ C, o.RootApproval C
  g : B ⟶ R
  pushed : o.push g = d

namespace Rooted
open Oculus

variable {d : Deco R} (r : Rooted d)

@[implicit_reducible] def localize (x : R) : Rooted (d.push (toAway R x)) where
  closed := (principal_toAway ..).fppfClosed r.closed
  B := r.B
  o := r.o
  approved := r.approved
  g := r.g ≫ toAway R x
  pushed := by rw [← Deco.push_push, r.pushed]

structure Lift (v : Oculus R) where
  g : r.B ⟶ v.A
  comm : r.g = g ≫ v.f
  dec : Deco v.A
  pushed : r.o.push g = dec

variable {r} {v : Oculus R}

lemma Lift.push (w : r.Lift v) : w.dec.push v.f = d := by
  rw [← w.pushed, Deco.push_push, ← w.comm, r.pushed]

lemma Lift.hom (w : r.Lift v) : w.dec.Hom d v.f := by
  have h := w.dec.hom_push v.f
  rwa [w.push] at h

@[implicit_reducible] def Lift.localize (w : r.Lift v) {x} (a : v.A) (e : v.f a = x) :
    (r.localize x).Lift (v.localView _ e) where
  g := w.g ≫ toAway _ a
  comm := local_factor _ _ _ _ w.comm
  dec := w.dec.push (toAway _ a)
  pushed := show r.o.push _ = _ from by rw [← Deco.push_push,w.pushed]

variable (r)

lemma sees_trust [HaveComponent k] {p : Mask R} (h : d.Trusted p) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, ∀ q : Mask v.A, q.map v.rf = p → w.dec.Trusted q := by
  rw [← r.pushed, Deco.push_trusted] at h
  obtain ⟨C,ha⟩ := r.approved
  rcases ha with hC | hC
  · obtain ⟨c,hc,b,rfl,h'⟩ := (hC _ _).mp h
    filter_upwards [compares r.closed h',sees_clock b]
    rintro v H ⟨b',hb⟩ w q eq
    rw [← w.pushed, Deco.push_trusted,hC]
    exact ⟨c,hc,b',mask_inj v ((congrArg Clock.mask hb).trans eq.symm),H _ hb _ w.comm⟩
  · obtain ⟨b,rfl,h'⟩ := (hC _ _).mp h
    filter_upwards [compares_local r.closed h',sees_clock b]
    rintro v H ⟨b',hb⟩ w q eq
    rw [← w.pushed, Deco.push_trusted,hC]
    exact ⟨b',mask_inj v ((congrArg Clock.mask hb).trans eq.symm),H _ hb _ w.comm⟩

lemma pushed_fractions {o : Deco S} {g : S ⟶ R} (h : o.push g = d) :
    Fractions d.mer (fun x : o.denom => g x.val) where
  unit x := d.mer_unit (by rw [← h]; exact (o.hom_push _).denom x.prop)
  cover z := by
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj d.denom (S := Localization d.denom) z
    have t : b.val ∈ (o.push g).denom := h.symm ▸ b.prop
    obtain ⟨x,hx,v,hv⟩ := t
    refine ⟨a * v, ⟨x,hx⟩, ?_⟩
    change z * d.mer (g x) = _
    change z * d.mer b.val = d.mer a at e
    rw [hv,map_mul,← mul_assoc,e,map_mul]
  zero a e := by
    obtain ⟨b,hb⟩ :=
      (IsLocalization.map_eq_zero_iff d.denom (Localization d.denom) a).mp e
    have t : b.val ∈ (o.push g).denom := h.symm ▸ b.prop
    obtain ⟨x,hx,v,hv⟩ := t
    exact ⟨⟨x,hx⟩, show g x * a = 0 from by rw [hv,mul_right_comm,hb,zero_mul]⟩

variable {r}

@[implicit_reducible] def Lift.merView (w : r.Lift v) : Oculus d.Mer where
  A := w.dec.Mer
  f := w.hom.merMap
  inj := (pushed_fractions r.pushed).injective v (pushed_fractions w.pushed) _
    w.hom.mer_merMap (fun i => ConcreteCategory.congr_hom w.comm.symm i.val)

variable (r)

lemma mer_event {P : Oculus d.Mer → Prop} (hp : ∀ᶠ v in views d.Mer, P v) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, P w.merView := by
  filter_upwards [Oculus.localize (pushed_fractions r.pushed) hp] with v H w
  exact H _ w.dec.mer _ (pushed_fractions w.pushed) w.hom.mer_merMap
    (fun i => ConcreteCategory.congr_hom w.comm.symm i.val)

end Rooted
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
