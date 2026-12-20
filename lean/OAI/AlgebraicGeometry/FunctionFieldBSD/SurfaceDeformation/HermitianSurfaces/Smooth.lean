module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Model
import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift
import Mathlib.NumberTheory.Multiplicity

/-!
# Smoothness of X and D

Via lifting of local ring points across square-zero ideals. Similar
method as `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CubicSmooth`, here we can
freely vary any lift of a unit coordinate and just lift d-th roots.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

section

variable {A B : Type} [CommRing A] [CommRing B]
    (f : B →+* A) [IsLocalHom f] (surj : Function.Surjective f)
    (sq0 : RingHom.ker f ^ 2 = ⊥)
include surj sq0

private lemma lift_root (hd : IsUnit (d : B))
    {x : A} (hx : IsUnit x) (c : B) (hc : x^d = f c) :
    ∃ b, f b = x ∧ b^d = c := by
  obtain ⟨b,rfl⟩ := surj x
  have dunit := (((isUnit_map_iff f b).mp hx).pow (d-1)).mul hd
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp dunit
  let a := (c-b^d)*u
  have ha : f a = 0 := by simp [a, hc]
  refine ⟨b+a, by rw [map_add, ha, add_zero], ?_⟩
  have hsq : a^2 = 0 := by
    rw [← Ideal.mem_bot, ← sq0]
    exact Ideal.pow_mem_pow ha _
  have h := sq_dvd_add_pow_sub_sub a b d
  rw [hsq, zero_dvd_iff] at h
  unfold a at *
  linear_combination h + (c-b^d)*hu

private lemma lift_form [Nontrivial A] (hd : IsUnit (d : B))
    {x y w t : A} (E : form d x y w t = 0)
    (h : IsUnit x ∨ IsUnit y ∨ IsUnit w) :
    ∃ x' y' w' t', f x' = x ∧ f y' = y ∧ f w' = w ∧ f t' = t ∧
      (x = 0 → x' = 0) ∧ form d x' y' w' t' = 0 := by
  obtain ⟨x',ex,z⟩ : ∃ x', f x' = x ∧ (x = 0 → x' = 0) := by
    by_cases h : x = 0
    · exact ⟨0, by rw [h, map_zero], fun _ => rfl⟩
    obtain ⟨a,e⟩ := surj x
    exact ⟨a,e, fun he => (h he).elim⟩
  subst x
  obtain ⟨y',rfl⟩ := surj y
  obtain ⟨w',rfl⟩ := surj w
  obtain ⟨t',rfl⟩ := surj t
  unfold form at *
  rcases h with h|h|h
  · obtain ⟨b,e,g⟩ := lift_root f surj sq0 hd h (t'^d + y'^d - (-w')^d) (by
      rw [map_sub, map_add, map_pow, map_pow, map_pow, map_neg]
      linear_combination -E)
    exact ⟨_,_,_,_,e,rfl,rfl,rfl,fun z => (h.ne_zero z).elim, by rw [g]; ring⟩
  · obtain ⟨b,e,g⟩ := lift_root f surj sq0 hd h (x'^d + (-w')^d - t'^d) (by
      rw [map_sub, map_add, map_pow, map_pow, map_pow, map_neg]
      linear_combination E)
    exact ⟨_,_,_,_,rfl,e,rfl,rfl,z, by rw [g]; ring⟩
  · obtain ⟨b,e,g⟩ := lift_root f surj sq0 hd h.neg (t'^d - x'^d + y'^d) (by
      rw [map_add, map_sub, map_pow, map_pow, map_pow]
      linear_combination -E)
    exact ⟨_,_,-b,_,rfl,rfl,by rw [map_neg,e,neg_neg],rfl,z, by rw [neg_neg,g]; ring⟩

private lemma lift_pt [IsLocalRing A] (M : Model k d) (hd : (d : k) ≠ 0)
    (r : (Sp k).pt B) (a : M.X.pt A) (e : r.map f = M.s.pt a) :
    ∃ b, b.map f = a ∧ M.s.pt b = r ∧
      (a.hom.rawMap M.Fg.x = 0 → b.hom.rawMap M.Fg.x = 0) := by
  have dunit : IsUnit (d : B) := by
    simpa using hd.isUnit.map r.toRingHom
  have u := M.eval_unit a
  obtain ⟨x,y,w,t,fx,fy,fw,ft,z,E⟩ := lift_form f surj sq0 dunit (M.form_eval a) u
  rw [← fx, ← fy, ← fw] at u
  simp only [isUnit_map_iff] at u
  obtain ⟨b,sb,hb⟩ := M.lift r (by
    intro p
    exact (u.imp (fun h => Pi.isUnit_iff.mp (h.map Sp.raw) p) (Or.imp
      (fun h => Pi.isUnit_iff.mp (h.map Sp.raw) p)
      (fun h => Pi.isUnit_iff.mp (h.map Sp.raw) p)))) E
  have ha := M.rep_eval a
  refine ⟨b, ?_, sb, by rwa [ha.x_zero,hb.x_zero]⟩
  have h := hb.map f
  rw [fx, fy, fw, ft] at h
  exact h.unique ha (by rw [Scheme.pt.pt_map,sb,e])

end

namespace Model

variable (M : Model k d) (hd : (d : k) ≠ 0)
open Scheme.Hom

lemma d_zero : M.i.rawMap M.Fg.x = 0 := by
  simpa only [pow_one] using (M.Fg.reg_x.thick 1).eq_zero

lemma d_lift {T : Scheme} (a : T ⟶ M.X) (h : a.rawMap M.Fg.x = 0) :
    ∃ b, b ≫ M.i = a := by
  have h' : a.rawMap (M.Fg.x ^ 1) = 0 := by rwa [pow_one]
  exact ⟨M.X.cutLift a h', M.X.cutLift_ι a h'⟩

include hd

lemma smooth : Smooth M.s := by
  have := M.cover.proper
  rw [smooth_iff_forall_smoothAt]
  refine fun x => (Coord.of_lift (fun _ : Empty => 0) (fpAt ..) ?_).smoothAt
  intro A B _ _ _ _ f _ surj sq0 r a _ e _ _
  obtain ⟨b,ba,br,_⟩ := lift_pt f surj sq0 M hd r a e
  exact ⟨b,ba,br,by rintro ⟨⟩⟩

lemma smooth_D : Smooth (M.i ≫ M.s) := by
  have := M.cover.proper
  rw [smooth_iff_forall_smoothAt]
  refine fun x => (Coord.of_lift (fun _ : Empty => 0) (fpAt ..) ?_).smoothAt
  intro A B _ _ _ _ f _ surj sq0 r a _ e _ _
  rw [Scheme.pt.pt_comp] at e
  obtain ⟨b,ba,br,bz⟩ := lift_pt f surj sq0 M hd r _ e
  obtain ⟨g,hg⟩ := M.d_lift b.hom (bz (by
    show (a.hom ≫ M.i).rawMap _ = 0
    rw [comp_rawMap, RingHom.comp_apply, M.d_zero, map_zero]))
  refine ⟨⟨g⟩, Scheme.pt.ext ((cancel_mono M.i).mp ?_), ?_,by rintro ⟨⟩⟩
  · show (Sp.map f ≫ g) ≫ _ = _
    rw [Category.assoc,hg]
    exact congrArg Scheme.pt.hom ba
  · rw [Scheme.pt.pt_comp, show M.i.pt ⟨g⟩ = b from Scheme.pt.ext hg, br]

end Model

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
