module

public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.ZarSurj.ZarRed
import OAI.NumberTheory.Langlands.AG.RealCoeff
import OAI.NumberTheory.Langlands.AG.PicEquivalence
import OAI.NumberTheory.Langlands.AG.EQCDescent

/-!
# Weak cone along Zariski roof legs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

open scoped TensorProduct
variable {k : Type} [CommRing k] {X Y Z : Space k} {f : Y ⟶ X}

namespace GD

open Langlands

variable {G : GD X}

private lemma restrict_stable_endpoints {s : Set Y.Pt} (hs : (G.restrict f).Stable s)
    {a : G.arr.Pt} {x y : Y.Pt}
    (l : ptMap G.src a = ptMap f x) (r : ptMap G.tgt a = ptMap f y) :
    x ∈ s ↔ y ∈ s := by
  obtain ⟨b,rfl,rfl⟩ := (pb.isPullback ..).exists_pt a x l
  rw [← ptMap_comp] at r
  obtain ⟨c,rfl,rfl⟩ := (pb.isPullback ..).exists_pt b y r
  let m : pb (pb.fst G.src f ≫ G.tgt) f ⟶ (G.restrict f).arr := {
    app t := ⟨t.val.1.val.2,t.val.2,t.val.1.val.1, ⟨t.val.1.property, t.property⟩⟩
    naturality _ _ := rfl
  }
  have h := hs (ptMap m c)
  rw [← ptMap_comp, ← ptMap_comp] at h
  rw [← ptMap_comp]
  exact h

private lemma principal_restrict (hf : FpqcSurj f) {y : Y.Pt}
    (h : G.PrincipalPoint (ptMap f y)) : (G.restrict f).PrincipalPoint y := by
  intro s hc hs hy
  let t := ptMap f '' s
  have fs : ptMap f ⁻¹' t = s := by
    refine Subset.antisymm ?_ (subset_preimage_image ..)
    rintro u ⟨v,hv,e⟩
    refine (restrict_stable_endpoints (a := ptMap G.id (ptMap f v)) hs ?_ ?_).mp hv
    · have i : G.id ≫ G.src = 𝟙 _ := by ext; exact G.src_id _
      rw [←ptMap_comp,i,ptMap_id]
    · have i : G.id ≫ G.tgt = 𝟙 _ := by ext; exact G.tgt_id _
      rw [←ptMap_comp,i,ptMap_id,e]
  have ct : IsClosed t := by
    rwa [← hf.quotient_pt.isClosed_preimage, fs]
  have st : G.Stable t := by
    intro a
    obtain ⟨b,hb⟩ := hf.pt (ptMap G.src a)
    obtain ⟨d,hd⟩ := hf.pt (ptMap G.tgt a)
    rw [←hb,←hd,←mem_preimage,←mem_preimage,fs]
    exact restrict_stable_endpoints hs hb.symm hd.symm
  rw [←fs,h ct st (mem_image_of_mem _ hy), preimage_univ]

set_option backward.isDefEq.respectTransparency.types false in
private lemma invariant_descent {H : GD Y} (F : Map H G f) [(EQC.pull F).Full]
    {M : EQC G} {s : ((EQC.pull F).obj M).val.Sec}
    (hs : ((EQC.pull F).obj M).InvariantSec s) :
    ∃ t, M.InvariantSec t ∧ t.pull f = s := by
  let b : ((EQC.pull F).obj (EQC.unit G)) ⟶ (EQC.pull F).obj M := ⟨s.hom,by
    intro A x y α h v
    change (v : A) • s.eval y = ((EQC.pull F).obj M).act h ((v : A) • s.eval x)
    rw [map_smul, hs]⟩
  obtain ⟨a,e⟩ := (EQC.pull F).map_surjective b
  refine ⟨QC.Sec.ofHom a.hom, ?_, ?_⟩
  · intro A x y α h
    exact (a.app_act h (1:A)).symm
  · exact (congrArg (fun c => QC.Sec.ofHom c.hom) e).trans (QC.Sec.ofHom_hom _)

private lemma charge_up {H : GD Y} (F : Map H G f) [(EQC.pull F).Full]
    (hp : Function.Bijective (EPic.pull F))
    (y : Y.Pt) (r : G.lineR →ₗ[ℝ] ℝ)
    (hr : ∀ (L : ELine G) (s : L.sheaf.val.Sec),
      L.sheaf.InvariantSec s → ptMap f y ∈ s.nonvanishing → 0 ≤ r (RealCoeff.of L.cls)) :
    ∃ t : H.lineR →ₗ[ℝ] ℝ, (∀ u, t (linePull F u) = r u) ∧
      ∀ (L : ELine H) (s : L.sheaf.val.Sec),
      L.sheaf.InvariantSec s → y ∈ s.nonvanishing → 0 ≤ t (RealCoeff.of L.cls) := by
  let e := AddEquiv.ofBijective (EPic.pull F) hp
  let t := r.comp (RealCoeff.map e.symm.toAddMonoidHom)
  have ti : t.comp (linePull F) = r := by
    refine RealCoeff.ext fun a => ?_
    change r (RealCoeff.map _ (RealCoeff.map (EPic.pull F) _)) = _
    rw [RealCoeff.map_of, RealCoeff.map_of]
    exact congrArg (fun x => r (RealCoeff.of x)) (e.symm_apply_apply a)
  have et u : t (linePull F u) = r u := LinearMap.congr_fun ti u
  refine ⟨t, et, ?_⟩
  intro L s hs hy
  obtain ⟨a,h⟩ := hp.2 L.cls
  induction a using EPic.inductionOn with | cls M =>
    obtain ⟨i⟩ := (ELine.cls_eq_iff L (M.pull F)).mp h.symm
    let u := s.map i.hom.hom
    have hu : ((EQC.pull F).obj M.sheaf).InvariantSec u :=
      fun _ _ _ _ ed => (i.hom.app_act ed (s.eval _)).symm.trans (congrArg _ (hs ed))
    obtain ⟨v,hv,hp⟩ := invariant_descent F hu
    have hyu : y ∈ u.nonvanishing :=
      (s.nonvanishing_map_iso ((EQC.forget H).mapIso i)).symm ▸ hy
    have hyv : y ∈ (v.pull f).nonvanishing := hp.symm ▸ hyu
    rw [v.nonvanishing_pull M.isLine.isBundle] at hyv
    have hm : linePull F (RealCoeff.of M.cls) = RealCoeff.of L.cls :=
      (RealCoeff.map_of (EPic.pull F) _).trans (congrArg _ h)
    rw [←hm,et]
    exact hr M v hv hyv

private lemma pull_congr_aux {H : GD Y} {g : Y ⟶ X} (F : Map H G f) (F' : Map H G g)
    (ef : f = g) (ea : F.arr = F'.arr) : linePull F = linePull F' := by
  subst g
  cases F; cases F'
  cases ea
  rfl

lemma weak_restrict_iff (hf : ZarSurj f) {u : G.lineR} :
    linePull (G.restrictMap f) u ∈ (G.restrict f).weak ↔ u ∈ G.weak := by
  refine ⟨?_, fun h => weak_pull _ h⟩
  intro h b
  let V := ((pb b.f f).red univ).space
  let p : V ⟶ b.src := ((pb b.f f).red univ).ι ≫ pb.fst ..
  let q : V ⟶ Y := ((pb b.f f).red univ).ι ≫ pb.snd ..
  have e : q ≫ f = p ≫ b.f := by simp only [q,p,Category.assoc,pb.condition]
  have hp : FpqcSurj p := ZarSurj.red_cover (by
    intro A y
    refine (hf (b.f.app y)).mono ?_
    rintro B φ ⟨z,hz⟩
    exact ⟨⟨(b.src.map φ y, z), (b.f.naturality φ y).trans hz.symm⟩,rfl⟩) b.reduced
  obtain ⟨x,hx⟩ := hp.pt b.generic
  have hev := (b.groupoid.ff_restrict p).pull_isEquivalence hp
  obtain ⟨t,et,nt⟩ := charge_up (b.groupoid.restrictMap p) (EPic.pull_bijective _) x b.charge (by
    rw [hx]; exact b.nonneg)
  let P := b.groupoid.restrictMap p
  let Q := (P.trans b.map).lift q e
  let b' : (G.restrict f).Bill :=
    ⟨V, _, q, Q, reduced_red _, x,
     principal_restrict hp (by rw [hx]; exact b.principal),
     t, nt⟩

  have hh : 0 ≤ t (linePull Q (linePull (G.restrictMap f) u)) := h b'
  rw [← linePull_trans, pull_congr_aux _ (P.trans b.map) e rfl,
      linePull_trans] at hh
  exact (et _).symm ▸ hh

end GD
end OAI.NumberTheory.Langlands.AG
