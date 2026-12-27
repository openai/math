module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CharacterLoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cameo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Stock

/-!
Evaluation of character against diagram cycles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark

open BSD.Plate Dia Character

variable {S T : QP ℚ} {r s : ℕ} {d e : ℤ}

section
universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]

namespace VRep.Rank

variable {F : VRep (still C S)} (g : F.Rank r)
    {D : Dia C} (z : D.Ink d) (b : D.Ends)

/-- Sandwich the character between cycle insertion and augmentation. -/
def stitch : M (of S) M.point :=
  z.pin S ≫ᵐ g.chi D ≫ᵐ b.outro (still C S)

theorem stitch_mult :
    (g.stitch z b).mult = z.pin S ≫ᵐ g.chi D ≫ᵐ b.pin S := by
  rw [stitch, ← b.pin_top S, ← M.assoc (g.chi D), ← M.assoc]
  apply M.mult_of_over
  exact (z.over_pin S).comp ((g.chi_over D (𝟙 _)).comp (b.over_pin S))

theorem stitch_add (z' : D.Ink d) :
    g.stitch (z+z') b = g.stitch z b + g.stitch z' b := by
  rw [stitch,Hom.pin_add,M.add_comp]; rfl

theorem stitch_fades (h : z.Fades) : g.stitch z b = 0 := by
  rw [stitch,z.pin_fades h,M.zero_comp]

theorem stitch_deg : (g.stitch z b).KDeg d := by
  simpa only [stitch,mul_zero,sub_neg_eq_add,zero_add,sub_zero,add_zero] using!
    (z.pure_pin S).kDeg.comp ((g.chi_deg D).comp (b.pure_outro _).kDeg)

theorem stitch_push {E : Dia C} (c : E.Ends) (u : D ⟶ᵈ E) :
    g.stitch (z.push u) c = g.stitch z (c.fetch u) := by
  rw [stitch,stitch,Intro.push,Hom.pin_post,M.assoc,c.fetch_outro]
  exact congrArg (z.pin S ≫ᵐ ·) ((g.chi_nat u).after _)

theorem stitch_pre {E : Dia J} (y : E.Ink d) (c : E.Ends) (K : J ⥤ C) :
    (g.pre K).stitch y c = g.stitch (y.tag K) (c.tag K) := rfl

theorem stitch_iso {H : VRep (still C S)} (h : H.Rank r) (i : F ≅ H) :
    g.stitch z b = h.stitch z b := by
  rw [stitch,stitch,g.chi_iso h i]

theorem stitch_pull (u : T ⟶ S) :
    (g.pull ((Functor.const C).map u)).stitch z b = M.of u ≫ᵐ g.stitch z b := by
  rw [stitch,stitch,← M.after₂ (z.pin_natural u),(g.chi_pull _ _).after,b.step_outro]

theorem stitch_prod {H : VRep (still C S)} (h : H.Rank s) :
    (g.prod h).stitch z b = g.stitch z b + h.stitch z b := by
  rw [stitch,chi_prod,M.add_comp,M.comp_add]; rfl

theorem chi_pin {E : Dia C} {k} (u : D.Hom E k) :
    (u.pin S).Sync (g.chi D) (g.chi E) :=
  g.chi_nat u

theorem stitch_tensor {H : VRep (still J S)} (h : H.Rank s)
    {E : Dia J} (w : E.Ink e) (c : E.Ends) :
    ((g.pre (CategoryTheory.Prod.fst C J)).tensor
      (h.pre (CategoryTheory.Prod.snd C J))).stitch (z.weave w) (b.weave c) =
      (g.stitch z b).cup (h.stitch w c) := by
  apply M.mult_injective
  rw [M.mult_cup,stitch_mult,stitch_mult,stitch_mult,
    (g.pre (CategoryTheory.Prod.fst C J)).chi_tensor (h.pre _),M.mul_def,
    g.chi_pre,h.chi_pre,Ink.pin_weave,Ends.pin_weave]
  simp only [M.assoc]
  rw [(g.chi_pin (w.skew D)).after,(h.chi_pin (b.shear E)).flip.after,
    M.after₂ (Ink.pin_interchange w b S)]

theorem pin_vanish (S : QP ℚ) (hd : d ≠ 0) :
    z.pin S ≫ᵐ b.pin S = 0 := by
  have hz : z ≫ᵈ b = 0 := by
    apply Dia.Hom.ext
    funext i
    exact ((z ≫ᵈ b).deg i).eq_zero fun _ h => hd (by change 0 = 0 + -d at h; omega)
  rw [← Hom.pin_post,hz,Hom.pin,Hom.here,Hom.map_zero,Hom.m_zero]

theorem stitch_constant {A : VRep (still (Discrete Unit) S)} (a : A.Rank r) (hd : d ≠ 0) :
    (a.pre ((Functor.const C).obj (Discrete.mk ()))).stitch z b = 0 := by
  rw [stitch,a.chi_pre,← b.pin_top S]
  change z.pin S ≫ᵐ a.chi D.bare ≫ᵐ _ = _
  rw [(a.chi_pin z).after,M.after (pin_vanish z b S hd),M.zero_comp,M.comp_zero]

end VRep.Rank
end

open Paint
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

@[elab_as_elim]
lemma Character.Skirt.induction {P : V C d → Prop} (x : V C d)
    (sample : ∀ (s : Skirt C) (z : s.D.Ink d), (∀ i, s.D.deg i ≤ d) → P (s.sample d z))
    (smul : ∀ (a : ℚ) (x), P x → P (a • x)) :
    P x := by
  obtain ⟨s,z,n,hn,h,k⟩ := Skirt.represents x
  rw [← inv_smul_smul₀ (show (n:ℚ) ≠ 0 by exact_mod_cast hn) x, ← h]
  exact smul _ _ (sample s z k)


namespace VRep.Rank

variable {F : VRep (still C S)} (g : F.Rank r)

theorem dressed (d : ℤ) :
    ∃ f : V C d →ₗ[ℚ] M (of S) M.point,
      ∀ (s : Skirt C) z, f (s.sample d z) = g.stitch z s.ends :=
  Skirt.sample_lift
    (fun s => AddMonoidHom.mk' (fun z => g.stitch z s.ends) (fun _ _ => stitch_add ..))
    (fun _ _ h => g.stitch_fades _ _ h)
    (fun {_ t} u h z =>
      (g.stitch_push z t.ends u).trans (congrArg (g.stitch z) h.ends))

/-- Evaluate the character on vertical (groupoid) homology. -/
def dress : V C d →ₗ[ℚ] M (of S) M.point :=
  (g.dressed d).choose

theorem dress_sample (s : Skirt C) (z : s.D.Ink d) :
    g.dress (s.sample d z) = g.stitch z s.ends :=
  (g.dressed d).choose_spec s z

theorem dress_deg (x : V C d) : (g.dress x).KDeg d := by
  induction x using Skirt.induction with
  | sample => rw [dress_sample]; exact stitch_deg ..
  | smul _ _ ih => rw [map_smul]; exact ih.smul _

theorem dress_pre (K : C' ⥤ C) (x : V C' d) :
    (g.pre K).dress x = g.dress (run K x) := by
  induction x using Skirt.induction with
  | sample => rw [dress_sample,← Skirt.sample_map,dress_sample]; rfl
  | smul _ _ ih => rw [map_smul,map_smul,map_smul,ih]

theorem dress_iso {H : VRep (still C S)} (h : H.Rank r) (i : F ≅ H) (x : V C d) :
    g.dress x = h.dress x := by
  induction x using Skirt.induction with
  | sample => rw [dress_sample,dress_sample,g.stitch_iso _ _ h i]
  | smul _ _ ih => rw [map_smul,map_smul,ih]

theorem dress_pull (u : T ⟶ S) (x : V C d) :
    (g.pull ((Functor.const C).map u)).dress x = M.of u ≫ᵐ g.dress x := by
  induction x using Skirt.induction with
  | sample => rw [dress_sample,dress_sample,g.stitch_pull]
  | smul _ _ ih => rw [map_smul,map_smul,ih,M.comp_smul]

theorem dress_prod {H : VRep (still C S)} (h : H.Rank s) (x : V C d) :
    (g.prod h).dress x = g.dress x + h.dress x := by
  induction x using Skirt.induction with
  | sample => rw [dress_sample,dress_sample,dress_sample,g.stitch_prod _ _ h]
  | smul _ _ ih => rw [map_smul,map_smul,map_smul,ih,smul_add]

theorem dress_tensor {H : VRep (still C' S)} (h : H.Rank s)
    (x : V C d) (y : V C' e) :
    ((g.pre (CategoryTheory.Prod.fst C C')).tensor
      (h.pre (CategoryTheory.Prod.snd C C'))).dress (outer x y) =
      (g.dress x).cup (h.dress y) := by
  induction x using Skirt.induction with
  | sample =>
    induction y using Skirt.induction with
    | sample =>
      rw [← Skirt.sample_box,dress_sample,dress_sample,dress_sample,Skirt.ends_box]
      exact stitch_tensor ..
    | smul _ _ ih => rw [map_smul,map_smul,map_smul,ih,M.cup_smul]
  | smul _ _ ih =>
    rw [map_smul outer,LinearMap.smul_apply,map_smul,map_smul,ih,M.smul_cup]

theorem dress_constant {A : VRep (still (Discrete Unit) S)} (a : A.Rank r)
    (hd : d ≠ 0) (x : V C d) :
    (a.pre ((Functor.const C).obj (Discrete.mk ()))).dress x = 0 := by
  induction x using Skirt.induction with
  | sample => rw [dress_sample,stitch_constant _ _ a hd]
  | smul _ _ ih => rw [map_smul,ih,smul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
