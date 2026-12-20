module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PECDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Image
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Splitting cuts by idempotents

Mask PEC ingredients. If an endomorphism of a pen generically
is idempotent preserving a PEC, join the PEC with the endomorphism
kernel to get another PEC: equivalently, take inverse image by
the idempotent. If the endomorphism also specializes, this operation
commutes with specialization. Specializability can itself be tested
at cofinal widths.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

lemma Sheet.Arr.Proj.comap_eq_sup_ker {C : Sheet} {X : C.Ob} {p : C.Arr} (hp : p.Proj X)
    {U : C.Cut} (hu : U ≤ X.full) (hs : p.map U ≤ U) :
    p.comap U = U ⊔ p.ker := by
  have h := p.comap_map U
  rw [hp.map_eq_inf hs, Arr.comap_inf, Arr.comap_im,
    inf_eq_left.mpr (Arr.comap_le_full ..), hp.src, inf_eq_left.mpr hu] at h
  exact h.trans (sup_comm ..)

namespace Coh.Place.Specializes

variable {W : Coh} [W.Strict] {v : W.Place} {d} {A : W.C.Ob}
  {p : W.G.Arr} {q : W.C.Arr} (s : v.Specializes d A A p q)
  (e : v.Extended) (hp : p.Proj (W.η.ob A))

include s e hp

lemma proj_of_proj : q.Proj (v.red d A) := by
  have h := s.comp s e
  rw [hp.idem] at h
  exact ⟨s.on', h.unique s⟩

lemma spec_sup_ker {U : W.G.Cut} (hu : U ≤ (W.η.ob A).full) (hs : p.map U ≤ U) :
    v.spec d A (U ⊔ p.ker) = q.comap (v.spec d A U) := by
  have du := e.dom ⟨s.left, hu⟩
  apply le_antisymm
  · rw [← hp.comap_eq_sup_ker hu hs]
    exact s.spec_comap_le e hu
  have hq := s.proj_of_proj e hp
  rw [hq.comap_eq_sup_ker (du.spec_le s.nonneg) (s.map_spec e hu hu hs)]
  have hk : p.ker ≤ (W.η.ob A).full := by wt
  have dk := e.dom (X := p.ker) ⟨s.left, hk⟩
  have dv := e.dom ⟨s.left, sup_le hu hk⟩
  refine sup_le (du.mono s.nonneg dv le_sup_left) ?_
  have t : v.Specializes d A A p.rest q.rest := by
    rw [Arr.rest, Arr.rest, hp.src, hq.src]
    exact (v.specializes_id s.nonneg s.left).sub s e
  apply le_trans _ (dk.mono s.nonneg dv le_sup_right)
  rw [← hp.im_rest, ← hq.im_rest]
  exact t.im_le_spec e

end Coh.Place.Specializes

namespace Pen

section

variable {T : Tower} [T.Laws] [Laws]
  {C : Sheet} [C.Reg] {F : Pen T C} {p : HMat ℕ → C.Arr}
  (hf : F.Ex) (hom : F.HomOn F p F.dom)
  (hp : ∀ {u}, u ∈ F.dom → (p u).Proj (F.obj u))

include hf hom hp

lemma FlatCut.sup_ker_proj {X} (hx : F.FlatCut X)
    (hs : ∀ {u}, u ∈ F.dom → (p u).map (X u) ≤ X u) :
    F.FlatCut (fun u => X u ⊔ (p u).ker) :=
  (hx.comap_idem hf.rawEx hom (fun _ hu => (hp hu).idem) (fun _ => hs)).congr
    (fun _ hu => (hp hu).comap_eq_sup_ker (hx.le hu) (hs hu))

lemma HomOn.flatCut_ker_proj : F.FlatCut (fun u => (p u).ker) :=
  (hf.toSeparated.flatCut_bot.sup_ker_proj hf hom hp (by simp)).congr (fun _ _ => bot_sup_eq _)

end

section

variable {T : Tower} [T.Laws] [Laws] {W : Coh} [W.Coords]
  {F : Pen T W.C} {D X} (hx : F.PEC D X)
  {p : HMat ℕ → W.G.Arr} (hom : F.gen.HomOn F.gen p F.dom)
  (hp : ∀ {u}, u ∈ F.dom → (p u).Proj (F.gen.obj u))
  (hs : ∀ {u}, u ∈ F.dom → (p u).map (X u) ≤ X u)
include hx hom hp hs

lemma PEC.sup_ker_proj : F.PEC D (fun u => X u ⊔ (p u).ker) := by
  have flat := hx.flat.sup_ker_proj hx.fine.ex ((hom.mono hx.subset).over D D)
    (fun hu => hp (hx.subset hu)) (fun hu => hs (hx.subset hu))
  exact {
    subset := hx.subset
    sound := hx.sound
    fine := hx.fine
    lex := (hx.lex.comap (Set.Subset.refl _) hom).congr
      fun _ hu => (hp hu).comap_eq_sup_ker (hx.lex.le hu) (hs hu)
    flat := flat
    quotient := ⟨flat.quot hx.fine.ex, hx.fine.linear.quot flat.toStable, hx.fine.nonempty⟩
  }

lemma SpecPEC.sup_ker_proj {v : W.Place} {d} (e : v.Extended)
    (sp : F.SpecPEC D X v d)
    (h : ∀ {u}, u ∈ F.dom → v.Specializable d (F.obj u) (F.obj u) (p u)) :
    F.SpecPEC D (fun u => X u ⊔ (p u).ker) v d := by
  let R := (F.over D).red v d
  let q := fun u => v.shadow d (F.obj u) (F.obj u) (p u)
  have S {u} (hu : u ∈ R.dom) := (h (hx.subset hu)).specializes
  have hq {u} (hu : u ∈ R.dom) : (q u).Proj (R.obj u) :=
    (S hu).proj_of_proj e (hp (hx.subset hu))
  have homq : R.HomOn R q R.dom := by
    refine ⟨fun hu => (S hu).on', ?_⟩
    intro u w r hu hw hr
    have m : v.Specializes d (F.obj u) (F.obj w) (F.gen.map u w r) (R.map u w r) :=
      v.specializes_arr (S hu).nonneg (S hu).left (S hw).left (F.map_on ..)
    have a := m.comp (S hu) e
    rw [hom.natural (hx.subset hu) (hx.subset hw) hr] at a
    exact a.unique ((S hw).comp m e)
  have flat : R.FlatCut (F.spec v d (fun u => X u ⊔ (p u).ker)) := by
    refine (sp.flat.comap_idem sp.fine.ex.rawEx homq (fun _ hu => (hq hu).idem)
      (fun _ hu => (S hu).map_spec e (hx.flat.le hu) (hx.flat.le hu)
        (hs (hx.subset hu)))).congr ?_
    exact fun _ hu => ((S hu).spec_sup_ker e (hp (hx.subset hu)) (hx.flat.le hu)
      (hs (hx.subset hu))).symm
  exact ⟨sp.fine, flat,
    flat.quot sp.fine.ex, sp.fine.linear.quot flat.toStable, sp.fine.nonempty⟩

end

/-- Generic endomorphism specializability from cofinal widths. -/
lemma HomOn.specializable_of_cofinal
    {T : Tower} [T.Laws] [Steps] {W : Coh} [W.Strict]
    {F : Pen T W.C} {p : HMat ℕ → W.G.Arr} (hom : F.gen.HomOn F.gen p F.dom)
    (hf : F.Ex) (hb : F.Bun) {v : W.Place} (e : v.Extended)
    {d D} (co : Cofinal F.supp D) (sub : D ⊆ F.dom)
    (h : ∀ {u}, u ∈ D → v.Specializable d (F.obj u) (F.obj u) (p u))
    {u} (hu : u ∈ F.dom) : v.Specializable d (F.obj u) (F.obj u) (p u) := by
  obtain ⟨_,ha,_,le⟩ := co u (hf.width hu)
  apply hf.walk_down (P := fun b => v.Specializable d (F.obj b) (F.obj b) (p b))
    hu (sub ha) le (h ha)
  intro a ma x hx step ih
  obtain ⟨r,s,g⟩ := T.exists_pencil step
  have b := hf.add_step ma hx step
  have m t := v.specializes_arr ih.nonneg (hb ma) (hb b) (F.map_on a _ t)
  have col : v.Specializes d (F.obj a) _ (F.gen.col a x r s) ((F.red v d).col a x r s) :=
    (m r).pair (m s) e
  apply col.specializable_of_mono e (hom.on ma) ((hf.red v d hb).exAt ma hx step g).mono
  rw [hom.col ma b g]
  exact ((ih.specializes.plus ih.specializes e).comp col e).specializable

end Pen
end OAI.NumberTheory.BSD.RADCOM
