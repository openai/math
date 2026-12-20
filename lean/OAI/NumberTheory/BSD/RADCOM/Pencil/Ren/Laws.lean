module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs

import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-! Further renaming laws. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {C : Sheet} (F : Pen T C)
variable {s t : Finset ℕ} {f g : ℕ → ℕ}

lemma ren_dom_congr (e : Set.EqOn f g s) :
    (F.ren s f).dom = (F.ren s g).dom := by
  ext u
  rw [mem_ren_dom,mem_ren_dom]
  exact and_congr_right fun hu => by rw [hu.on.ren_congr e]

lemma ren_id_dom (h : Widths s F.dom) :
    (F.ren s _root_.id).dom = F.dom := by
  ext u
  rw [mem_ren_dom,HMat.ren_id,and_iff_right_iff_imp]
  exact fun hu => h.width hu

lemma ren_ren_dom (cf : ∀ i ∈ s, color (f i) = color i)
    (hf : Set.MapsTo f s t) (g : ℕ → ℕ) :
    ((F.ren t g).ren s f).dom = (F.ren s (g ∘ f)).dom := by
  ext u
  rw [mem_ren_dom,mem_ren_dom,mem_ren_dom,HMat.ren_ren]
  exact and_congr_right fun hu => and_iff_right (hu.ren_of_mapsTo cf hf)

variable [T.BasicLaws] {D : Set (HMat ℕ)}

lemma ren_congr (e : Set.EqOn f g s) (h : Widths s D) :
    (F.ren s f).EqOn (F.ren s g) D where
  obj hu := by rw [ren_obj,ren_obj,(h.width hu).on.ren_congr e]
  map hu hv hs := by
    have a := (h.width hu).on
    have b := (h.width hv).on
    rw [ren_map,ren_map,T.ren_congr hs (b.sub a) e, a.ren_congr e, b.ren_congr e]

lemma ren_id (s D) : (F.ren s _root_.id).EqOn F D where
  obj _ := by rw [ren_obj,HMat.ren_id]
  map _ _ hs := by rw [ren_map,HMat.ren_id,HMat.ren_id,T.ren_id hs]

lemma ren_ren (cf : ∀ i ∈ s, color (f i) = color i)
    (hf : Set.MapsTo f s t) (cg : ∀ i ∈ t, color (g i) = color i)
    (h : Widths s D) :
    ((F.ren t g).ren s f).EqOn (F.ren s (g ∘ f)) D where
  obj _ := by simp
  map hu hv hs := by
    rw [ren_map,ren_map,ren_map,
        T.ren_ren_on hs ((h.width hv).on.sub (h.width hu).on)
          cf (fun i hi => cg _ (hf hi)),
        HMat.ren_ren,HMat.ren_ren]

variable {F} [C.Tensor] {G H : Pen T C}

lemma Joint.ren (j : H.Joint F G) (d : Disjoint s t)
    (cf : ∀ i ∈ s ∪ t, color (f i) = color i) :
    (H.ren (s ∪ t) f).Joint (F.ren s f) (G.ren t f) where
  supp := rfl
  disjoint := d
  mem hu hv := by
    rw [mem_ren_dom,HMat.ren_add]
    exact ⟨(hu.1.mono Finset.subset_union_left).add (hv.1.mono Finset.subset_union_right),
      j.mem hu.2 hv.2⟩
  obj hu hv := by rw [ren_obj, HMat.ren_add, j.obj hu.2 hv.2]; rfl
  map hu hu' hv hv' hs ht := by
    rw [ren_map, HMat.ren_add, HMat.ren_add, T.ren_mul hs ht]
    exact j.map hu.2 hu'.2 hv.2 hv'.2
      (T.ren_mem_on_at hs hu.1.on hu'.1.on (fun _ hi => cf _ (Finset.mem_union_left _ hi)))
      (T.ren_mem_on_at ht hv.1.on hv'.1.on (fun _ hi => cf _ (Finset.mem_union_right _ hi)))

end OAI.NumberTheory.BSD.RADCOM.Pen
