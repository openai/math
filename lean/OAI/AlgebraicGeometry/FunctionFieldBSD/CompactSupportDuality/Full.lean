module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product

/-! # Full faithfulness of étale group scheme representation -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {X : Scheme.{0}} [IsLocallyNoetherian X] {A B : AGp X} [Etale A.alg.π]

local notation "ipt" => Scheme.Hom.pt (𝟙 X)

/-- Evaluate a natural transformation on the universal section. -/
private theorem universal (η : (A.et (𝟙 X)).Hom (B.et (𝟙 X))) :
    ∃ s : Sec B A.alg.π, ∀ x : X.GeomPt, ∀ a : A.pt (ipt x.locPoint),
      Sec.atPt a.val a.property s = η.app x a := by
  let U : X.EtChart := .of A.alg.π
  let u : Sec A (U.hom ≫ 𝟙 X) :=
    ⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  obtain ⟨s, hs⟩ := η.map (A.etSec _ U u).good
  refine ⟨⟨s.hom, s.over.trans (Category.comp_id _)⟩, fun x a => ?_⟩
  have e : a.val.hom ≫ U.hom = x.locMap :=
    (congrArg Scheme.pt.hom a.property).trans (Category.comp_id _)
  let t : x.Lift U.hom := ⟨x.locPt.hom ≫ a.val.hom, by rw [Category.assoc,e]; simp⟩
  have he := t.eq_span _ e rfl
  have ea : (A.etSec _ U u).app x t = a :=
    pt.ext (Scheme.pt.ext ((Category.comp_id t.span).trans he.symm))
  have hv : η.app x a = B.etGerm (𝟙 X) t s := ea ▸ hs x t
  rw [hv]
  exact pt.ext (Scheme.pt.ext (congrArg (· ≫ s.hom) he))


variable {P : AGp X} {R : Type} [CommRing R] {q : X.pt R}

private abbrev ev (s : Sec B P.alg.π) (a : P.pt q) := Sec.atPt a.val a.property s

omit [IsLocallyNoetherian X] in
private theorem ev_ext [Etale P.alg.π] {s t : Sec B P.alg.π}
    (h : ∀ x : X.GeomPt, ∀ a : P.pt (ipt x.locPoint), ev s a = ev t a) :
    s = t := by
  refine Sec.ext (EtSite.ext_span (.of P.alg.π) (fun x l => ?_))
  exact congrArg (fun b => b.val.hom)
    (h x ⟨l.spanPt, Scheme.pt.ext (l.span_fac.trans (Category.comp_id _).symm)⟩)

private abbrev pre (f : P ⟶ A) (s : Sec B A.alg.π) : Sec B P.alg.π :=
  Sec.pull _ f.alg.over s

omit [IsLocallyNoetherian X] [Etale A.alg.π] in
private theorem ev_pre (f : P ⟶ A) (s : Sec B A.alg.π) (a : P.pt q) :
    ev (pre f s) a = ev s (f.pt q a) :=
  pt.ext (by simp only [ev,pre,Sec.atPt_val,Sec.pull_hom,Scheme.pt.pt_comp,alg_val])

omit [IsLocallyNoetherian X] in
private theorem ev_add (s t : Sec B P.alg.π) (a : P.pt q) :
    ev (s+t) a = ev s a + ev t a := map_add (Sec.atPt ..) _ _

theorem et_full :
    Function.Surjective (fun f : A ⟶ B => f.et (𝟙 X)) := by
  intro η
  obtain ⟨s,h⟩ := universal η
  change ∀ x a, ev s a = η.app x a at h
  have : Etale (A.prod A).alg.π := by
    change Etale (Limits.pullback.fst A.alg.π A.alg.π ≫ A.alg.π)
    infer_instance
  have he : pre (fst A A + snd A A) s = pre (fst A A) s + pre (snd A A) s := by
    refine ev_ext (fun x a => ?_)
    rw [ev_pre, ev_add, ev_pre, ev_pre, h, h, h, add_pt, AddMonoidHom.add_apply, map_add]
  have hadd {R : Type} [CommRing R] {q : X.pt R} (a b : A.pt q) :
      ev s (a+b) = ev s a + ev s b := by
    have := congrArg (ev · (pairPt a b)) he
    simpa only [ev_add, ev_pre, add_pt, AddMonoidHom.add_apply, fst_pairPt, snd_pairPt] using this
  let f : A ⟶ B :=
    ⟨fun _ => .mk' (ev s) hadd, fun φ _ a => (Sec.map_atPt a.val a.property φ _ s).symm⟩
  exact ⟨f, AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext (h x))⟩

theorem et_faithful :
    Function.Injective (fun f : A ⟶ B => f.et (𝟙 X)) := by
  intro f g e
  let s : Sec B A.alg.π := ⟨_, f.alg.over⟩
  let t : Sec B A.alg.π := ⟨_, g.alg.over⟩
  suffices s = t from alg_injective (SFT.Hom.ext (congrArg Sec.hom this))
  refine ev_ext (fun x a => pt.ext ?_)
  change f.alg.hom.pt a.val = g.alg.hom.pt a.val
  rw [alg_val, alg_val]
  exact congrArg (fun k => (k.app x a).val) e

end OAI.NumberTheory.Transcendence.AGp
