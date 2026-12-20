module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-! Basic renaming of pencils. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable {T : Tower} {C : Sheet} {F G : Pen T C}
variable {S : Finset ℕ} {f : ℕ → ℕ} {u v : HMat ℕ}

namespace Tower

variable (T) [T.BasicLaws] {s : T.A}

lemma ren_mem_on_at (hs : s ∈ T.H (v-u)) (hu : u.On S) (hv : v.On S)
    (hf : ∀ i ∈ S, color (f i) = color i) : T.ren f s ∈ T.H (v.ren f - u.ren f) := by
  rw [← HMat.ren_sub]
  exact T.ren_mem_on hs (hv.sub hu) hf

lemma ren_mem_at (hs : s ∈ T.H (v-u)) (hf : ∀ i, color (f i) = color i) :
    T.ren f s ∈ T.H (v.ren f - u.ren f) := by
  rw [← HMat.ren_sub]
  exact T.ren_mem hs hf

end Tower

namespace Pen

lemma renAdd_dom_eq_pull (F : Pen T C) (S f b) :
    (F.renAdd S f b).dom = (F.pull S (.selectOn S f) b).dom := by
  ext u
  rw [mem_renAdd_dom, mem_pull]
  exact and_congr_right fun hu => by rw [hu.on.ren_eq]

lemma All.renAdd {R} (h : F.All R) (S f b) : (F.renAdd S f b).All R :=
  fun _ hu => h hu.2

lemma All.ren {R} (h : F.All R) (S f) : (F.ren S f).All R :=
  fun _ hu => h hu.2

variable [T.BasicLaws]

lemma eqOn_renAdd_pull (F : Pen T C) (hf : ∀ i ∈ S, color (f i) = color i) (b) :
    (F.renAdd S f b).EqOn (F.pull S (.selectOn S f) b) (F.renAdd S f b).dom where
  obj hu := by rw [renAdd_obj, pull_obj, hu.1.on.ren_eq]
  map hu hv hs := by
    rw [renAdd_map, pull_map, T.ren_eq hs (hv.1.on.sub hu.1.on) hf, hu.1.on.ren_eq, hv.1.on.ren_eq]

lemma Linear.renAdd [C.Linear KB] (h : F.Linear) (S f b) :
    (F.renAdd S f b).Linear where
  map_sca hu a := by
    have : T.ren f (algebraMap KB T.A a) = algebraMap KB T.A a := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Tower.ren_one]
    rw [renAdd_map, this, h.map_sca hu.2, renAdd_obj]

lemma Linear.ren [C.Linear KB] (h : F.Linear) (S f) : (F.ren S f).Linear := by
  simpa using h.renAdd S f 0

lemma Act.renAdd (h : F.Act) (hf : ∀ i ∈ S, color (f i) = color i) (b) :
    (F.renAdd S f b).Act :=
  (F.eqOn_renAdd_pull hf b).act_congr (h.pull S (.selectOn hf) b) rfl (F.renAdd_dom_eq_pull ..)

lemma Act.ren (h : F.Act) (hf : ∀ i ∈ S, color (f i) = color i) :
    (F.ren S f).Act := by
  simpa using h.renAdd hf 0

lemma Lex.renAdd (h : F.Lex) (hf : ∀ i ∈ S, color (f i) = color i)
    (hm : Set.MapsTo f S F.supp) (b) : (F.renAdd S f b).Lex :=
  (F.eqOn_renAdd_pull hf b).lex_congr
    (h.pull (.of_cols (.selectOn hf) (QMat.cols_selectOn hm)) b)
    rfl (F.renAdd_dom_eq_pull ..)

lemma Lex.ren (h : F.Lex) (hf : ∀ i ∈ S, color (f i) = color i)
    (hm : Set.MapsTo f S F.supp) : (F.ren S f).Lex := by
  simpa using h.renAdd hf hm 0

lemma Ex.renAdd (h : F.Ex) (hf : ∀ i ∈ S, color (f i) = color i)
    (hm : Set.MapsTo f S F.supp) (b) : (F.renAdd S f b).Ex :=
  (F.eqOn_renAdd_pull hf b).ex_congr
    (h.pull (.of_cols (.selectOn hf) (QMat.cols_selectOn hm)) b)
    rfl (F.renAdd_dom_eq_pull ..)

lemma Ex.ren (h : F.Ex) (hf : ∀ i ∈ S, color (f i) = color i)
    (hm : Set.MapsTo f S F.supp) : (F.ren S f).Ex := by
  simpa using h.renAdd hf hm 0

variable {a : HMat ℕ → C.Arr} {D E : Set (HMat ℕ)}

lemma EqOn.renAdd (h : F.EqOn G D) (hf : ∀ i ∈ S, color (f i) = color i) (b)
    (hw : Widths S E) (he : ∀ ⦃u⦄, u ∈ E → u.ren f + b ∈ D) :
    (F.renAdd S f b).EqOn (G.renAdd S f b) E where
  obj hu := h.obj (he hu)
  map hu hv hs := h.map (he hu) (he hv)
    (by rw [add_sub_add_right_eq_sub]
        exact T.ren_mem_on_at hs (hw.width hu).on (hw.width hv).on hf)

lemma EqOn.ren (h : F.EqOn G D) (hf : ∀ i ∈ S, color (f i) = color i)
    (hw : Widths S E) (he : ∀ ⦃u⦄, u ∈ E → u.ren f ∈ D) :
    (F.ren S f).EqOn (G.ren S f) E := by
  simpa using h.renAdd hf 0 hw (by simpa)

lemma HomOn.renAdd (h : F.HomOn G a D) (hf : ∀ i ∈ S, color (f i) = color i) (b)
    (hw : Widths S E) (he : ∀ ⦃u⦄, u ∈ E → u.ren f + b ∈ D) :
    (F.renAdd S f b).HomOn (G.renAdd S f b) (fun u => a (u.ren f + b)) E where
  on hu := h.on (he hu)
  natural hu hv hs := h.natural (he hu) (he hv)
    (by rw [add_sub_add_right_eq_sub]
        exact T.ren_mem_on_at hs (hw.width hu).on (hw.width hv).on hf)

lemma HomOn.ren (h : F.HomOn G a D) (hf : ∀ i ∈ S, color (f i) = color i)
    (hw : Widths S E) (he : ∀ ⦃u⦄, u ∈ E → u.ren f ∈ D) :
    (F.ren S f).HomOn (G.ren S f) (fun u => a (u.ren f)) E := by
  simpa using h.renAdd hf 0 hw (by simpa)

lemma Hom.renAdd (h : F.Hom G a) (hf : ∀ i ∈ S, color (f i) = color i) (b) :
    (F.renAdd S f b).Hom (G.renAdd S f b) (fun u => a (u.ren f + b)) :=
  HomOn.renAdd h hf b ⟨fun hu => hu.1.1⟩ (fun _ hu => ⟨hu.1.2,hu.2.2⟩)

lemma Hom.ren (h : F.Hom G a) (hf : ∀ i ∈ S, color (f i) = color i) :
    (F.ren S f).Hom (G.ren S f) (fun u => a (u.ren f)) := by
  simpa using h.renAdd hf 0

lemma Iso.renAdd (h : F.Iso G a) (hf : ∀ i ∈ S, color (f i) = color i) (b) :
    (F.renAdd S f b).Iso (G.renAdd S f b) (fun u => a (u.ren f + b)) :=
  ⟨Hom.renAdd h.toHomOn hf b, fun hu => h.isIso ⟨hu.1.2,hu.2.2⟩⟩

lemma Iso.ren (h : F.Iso G a) (hf : ∀ i ∈ S, color (f i) = color i) :
    (F.ren S f).Iso (G.ren S f) (fun u => a (u.ren f)) := by
  simpa using h.renAdd hf 0

end Pen
end OAI.NumberTheory.BSD.RADCOM
