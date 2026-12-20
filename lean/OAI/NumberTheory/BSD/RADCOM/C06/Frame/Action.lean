module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-! Equivariant morphisms. Changing copy numbers. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet

variable {Ω Ω' : Set Pos} {T : Tower} {C : Sheet} {F G H : Frame T C}
variable {a b : HMat ℕ → C.Arr} {f g : C.Arr}

namespace Frame

open Arr

namespace Hom

lemma id : F.Hom Ω F (fun u => (F.obj u).id) where
  on _ := ⟨rfl,rfl⟩
  natural _ _ _ := by simp
  comm _ _ := by simp

lemma zero : F.Hom Ω G (fun u => (F.obj u).zero (G.obj u)) where
  on _ := ⟨rfl,rfl⟩
  natural _ _ _ := by simp
  comm _ _ := by simp

lemma comp (hb : G.Hom Ω H b) (ha : F.Hom Ω G a) :
    F.Hom Ω H (fun u => b u ⊚ a u) where
  on hu := (hb.on hu).comp (ha.on hu)
  natural hu hv hs := by
    rw [← comp_assoc, hb.natural hu hv hs, comp_assoc, ha.natural hu hv hs, comp_assoc]
  comm s hu := by
    rw [← comp_assoc, hb.comm s hu, comp_assoc, ha.comm s hu, comp_assoc]

lemma neg (ha : F.Hom Ω G a) : F.Hom Ω G (fun u => -a u) where
  on hu := (ha.on hu).neg
  natural hu hv hs := by rw [comp_neg, neg_comp, ha.natural hu hv hs]
  comm s hu := by rw [comp_neg, neg_comp, ha.comm s hu]

lemma par (ha : F.Hom Ω G a) (hb : F.Hom Ω G b) {u} (hu : Good Ω u) :
    (a u).Par (b u) :=
  (ha.on hu).par (hb.on hu)

lemma add (ha : F.Hom Ω G a) (hb : F.Hom Ω G b) : F.Hom Ω G (fun u => a u + b u) where
  on hu := ⟨(ha.on hu).src, (ha.on hu).tgt⟩
  natural hu hv hs := by
    rw [comp_add _ (ha.par hb hu), add_comp (ha.par hb hv),
      ha.natural hu hv hs, hb.natural hu hv hs]
  comm s hu := by
    rw [comp_add _ (ha.par hb hu), add_comp (ha.par hb (hu.swap s)),
      ha.comm s hu, hb.comm s hu]

lemma sub (ha : F.Hom Ω G a) (hb : F.Hom Ω G b) : F.Hom Ω G (fun u => a u - b u) :=
  ha.add hb.neg

lemma tensor [C.Tensor] (ha : F.Hom Ω G a) {X Y : C.Ob} (hf : f :ₒ X ⟶ Y) :
    (F.tensor X).Hom Ω (G.tensor Y) (fun u => a u * f) where
  on hu := (ha.on hu).mul hf
  natural hu hv hs := by
    rw [tensor_map, tensor_map, ← comp_mul_comp, ← comp_mul_comp, id_comp hf.tgt,
        comp_id hf.src, ha.natural hu hv hs]
    all_goals simp [(ha.on hu).tgt, (ha.on hv).src, hf.src, hf.tgt]
  comm s hu := by
    rw [tensor_sw, tensor_sw, ← comp_mul_comp, ← comp_mul_comp, id_comp hf.tgt,
        comp_id hf.src, ha.comm s hu]
    all_goals simp [(ha.on hu).tgt, (ha.on (hu.swap s)).src, hf.src, hf.tgt]

end Hom

namespace Ent

lemma on (hf : F.Ent Ω G f) : f :ₒ F.obj 0 ⟶ G.obj 0 := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact ha.on .zero

lemma id : F.Ent Ω F (F.obj 0).id := Hom.id.ent
lemma zero : F.Ent Ω G ((F.obj 0).zero (G.obj 0)) := Hom.zero.ent

lemma comp (hg : G.Ent Ω H g) (hf : F.Ent Ω G f) : F.Ent Ω H (g ⊚ f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  exact (hb.comp ha).ent

lemma neg (hf : F.Ent Ω G f) : F.Ent Ω G (-f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact ha.neg.ent

lemma add (hf : F.Ent Ω G f) (hg : F.Ent Ω G g) : F.Ent Ω G (f+g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  exact (ha.add hb).ent

lemma sub (hf : F.Ent Ω G f) (hg : F.Ent Ω G g) : F.Ent Ω G (f-g) :=
  hf.add hg.neg

lemma tensor [C.Tensor] (hf : F.Ent Ω G f) {X Y : C.Ob} (hg : g :ₒ X ⟶ Y) :
    (F.tensor X).Ent Ω (G.tensor Y) (f * g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact (ha.tensor hg).ent

end Ent

variable {p : Finset Pos}

lemma pd_eq_shift (F : Frame T C) (p) :
    F.pd p = (F.pen p).shift (-base p) := by
  refine Pen.ext rfl ?_ (by simp [Pen.shift, sub_eq_add_neg]) (by simp [Pen.shift, sub_eq_add_neg])
  · ext u
    simp only [Pen.shift, Pen.mem_slice, mem_pd_dom, mem_pen_dom, pen_supp,
      ← sub_eq_add_neg, ok_sub_base]
    exact (and_iff_right_of_imp HMat.PD.width).symm

lemma Valid.pd [C.Linear KB] (h : F.Valid Ω) (hp : (↑p : Set Pos) ⊆ Ω) :
    (F.pd p).PD (marks p) where
  toEx := by rw [pd_eq_shift]; exact (h.ex hp).shift _
  toLinear := by rw [pd_eq_shift]; exact (h.linear hp).shift _
  supp := rfl
  dom := rfl

lemma Hom.pd (ha : F.Hom Ω G a) (hp : (↑p : Set Pos) ⊆ Ω) :
    (F.pd p).Hom (G.pd p) (fun u => a (u - base p)) := by
  rw [pd_eq_shift, pd_eq_shift]
  simpa only [sub_eq_add_neg] using (ha.pen hp).shift (-base p)

end Frame

variable {σ : Equiv.Perm ℕ} {p : Finset Pos} {u : HMat ℕ}

lemma Sw.color {x y} (s : Sw Ω x y) (i) : color (swapAxes x y i) = color i :=
  axisMap_color (fun z => Pos.src_eq (Pos.kind_swap s.kind z)) _

lemma recopy_color (σ : Equiv.Perm ℕ) (i) : color (recopyAxes σ i) = color i :=
  axisMap_color (f := Pos.recopy σ) (fun _ => rfl) _

lemma recopy_image_sub (hm : Set.MapsTo (Pos.recopy σ) Ω Ω')
    (hp : (↑p : Set Pos) ⊆ Ω) :
    (↑(p.image (Pos.recopy σ)) : Set Pos) ⊆ Ω' := by
  rw [Finset.coe_image]
  exact (hm.mono_left hp).image_subset

lemma recopy_mapsTo_marks (σ : Equiv.Perm ℕ) (p : Finset Pos) :
    Set.MapsTo (recopyAxes σ) (marks p) (marks (p.image (Pos.recopy σ))) := by
  rw [marks_image]
  exact fun _ hi => Finset.mem_image_of_mem _ hi

lemma Sw.recopy {x y} (s : Sw Ω x y) (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    Sw Ω' (x.recopy σ) (y.recopy σ) :=
  ⟨hm s.left, hm s.right, Pos.kind_eq.mpr
    ⟨congrArg σ (Pos.copy_eq s.kind), Pos.src_eq (x:=x) (y:=y) s.kind⟩⟩

lemma ok_recopy :
    Ok (p.image (Pos.recopy σ)) (u.ren (recopyAxes σ)) ↔ Ok p u := by
  refine ⟨fun h => ?_, fun h => h.recopy σ⟩
  have := h.recopy σ.symm
  rw [HMat.ren_ren, recopyAxes_symm_comp] at this
  simpa [Finset.image_image, Function.comp_def] using this

lemma good_recopy (hm : Set.MapsTo (Pos.recopy σ) Ω Ω')
    (hm' : Set.MapsTo (Pos.recopy σ.symm) Ω' Ω) :
    Good Ω' (u.ren (recopyAxes σ)) ↔ Good Ω u := by
  refine ⟨fun h => ?_, fun h => h.recopy hm⟩
  simpa [HMat.ren_ren, recopyAxes_symm_comp] using h.recopy hm'

lemma Sample.v_recopy (s : Sample) (σ : Equiv.Perm ℕ) (u) :
    Sample.v (s.recopy σ) u = s.v (u.ren (recopyAxes σ)) := by
  by_cases h : u.Allowed
  · rw [Sample.v_of_allowed _ h]; rfl
  have h' : ¬ (u.ren (recopyAxes σ)).Allowed := by
    intro w
    apply h
    simpa [HMat.ren_ren, recopyAxes_symm_comp] using w.ren (recopy_color σ.symm)
  rw [Sample.v_of_not_allowed _ h, Sample.v_of_not_allowed _ h']

lemma recopy_cloud (σ : Equiv.Perm ℕ) (c : Set ℕ) :
    Set.MapsTo (Pos.recopy σ) (cloud (σ ⁻¹' c)) (cloud c) :=
  fun _ hx => hx

lemma recopy_cloud_symm (σ : Equiv.Perm ℕ) (c : Set ℕ) :
    Set.MapsTo (Pos.recopy σ.symm) (cloud c) (cloud (σ ⁻¹' c)) := by
  intro x hx
  simpa using hx

namespace Frame

lemma recopy_pen (F : Frame T C) (σ : Equiv.Perm ℕ) (p) :
    (F.recopy σ).pen p =
      (F.pen (p.image (Pos.recopy σ))).ren (marks p) (recopyAxes σ) := by
  refine Pen.ext rfl ?_ (fun _ => rfl) (fun _ _ _ => rfl)
  ext u
  rw [mem_pen_dom, Pen.mem_ren_dom, mem_pen_dom, ok_recopy]
  exact (and_iff_right_of_imp Ok.width).symm

lemma sample_recopy [C.Length] (F : Frame T C) (hm : Set.MapsTo (Pos.recopy σ) Ω Ω')
    (hm' : Set.MapsTo (Pos.recopy σ.symm) Ω' Ω) :
    (F.recopy σ).sample Ω = (F.sample Ω').recopy σ := by
  refine Sample.ext fun u => ?_
  rw [Sample.v_recopy]
  by_cases hu : Good Ω u
  · rw [v_sample _ hu, v_sample _ (hu.recopy hm)]
    rfl
  · rw [supported_sample _ _ hu,
        supported_sample _ _ (mt (good_recopy hm hm').mp hu)]

lemma Tame.recopy [C.Length] (h : F.Tame Ω') (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    (F.recopy σ).Tame Ω := by
  intro p hp t ht
  have hi := Pos.recopy_injective σ.injective
  change F.r ((radial p t).ren (recopyAxes σ)) = _ * F.r ((0:HMat ℕ).ren (recopyAxes σ))
  rw [ren_radial hi.injOn, HMat.ren_zero, h (recopy_image_sub hm hp) _ ht,
    Finset.card_image_of_injective _ hi]

variable [T.BasicLaws]

lemma Hom.recopy (h : F.Hom Ω' G a) (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    (F.recopy σ).Hom Ω (G.recopy σ) (fun u => a (u.ren (recopyAxes σ))) where
  on hu := h.on (hu.recopy hm)
  natural hu hv hs := h.natural (hu.recopy hm) (hv.recopy hm)
    (T.ren_mem_at hs (recopy_color σ))
  comm s hu := by
    simpa only [recopy_sw, HMat.ren_ren, swap_recopyAxes] using
      h.comm (s.recopy hm) (hu.recopy hm)

lemma Ent.recopy (h : F.Ent Ω' G f) (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    (F.recopy σ).Ent Ω (G.recopy σ) f := by
  obtain ⟨a, ha, rfl⟩ := h
  simpa using (ha.recopy hm).ent

lemma Valid.recopy [C.Linear KB] (h : F.Valid Ω') (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    (F.recopy σ).Valid Ω where
  ex hp := by
    rw [recopy_pen]
    exact (h.ex (recopy_image_sub hm hp)).ren
      (fun _ _ => recopy_color σ _) (recopy_mapsTo_marks ..)
  linear hp := by
    rw [recopy_pen]
    exact (h.linear (recopy_image_sub hm hp)).ren _ _
  sw_iso s hu := h.sw_iso (s.recopy hm) (hu.recopy hm)
  sw_nat s hu hv hs := by
    simpa only [recopy_sw, recopy_map, HMat.ren_ren,
      T.ren_ren hs (recopy_color σ) (s.recopy hm).color,
      T.ren_ren hs s.color (recopy_color σ), swap_recopyAxes] using
      h.sw_nat (s.recopy hm) (hu.recopy hm) (hv.recopy hm)
        (T.ren_mem_at hs (recopy_color σ))

variable [C.Linear KB] [C.Length]

lemma Ready.recopy (h : F.Ready Ω') (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    (F.recopy σ).Ready Ω :=
  ⟨h.valid.recopy hm, h.tame.recopy hm⟩

lemma Pure.recopy (h : F.Pure Ω') (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') :
    (F.recopy σ).Pure Ω := by
  refine ⟨h.ready.recopy hm, ?_, ?_⟩
  · simpa [Frame.r] using h.one
  intro p q hp hq d u v hu hv
  rw [v_sample _ ((hu.add hv d).good (union_sub hp hq)),
      v_sample _ (hu.good hp), v_sample _ (hv.good hq)]
  have hi := Pos.recopy_injective σ.injective
  change F.r ((u+v).ren (recopyAxes σ)) = _
  rw [HMat.ren_add]
  exact h.r_add (recopy_image_sub hm hp) (recopy_image_sub hm hq)
    ((Finset.disjoint_image hi).mpr d) (hu.recopy σ) (hv.recopy σ)

end Frame
end OAI.NumberTheory.BSD.RADCOM.SF
