module

public import OAI.NumberTheory.Langlands.AG.Gr.StageLamp
public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
public import OAI.NumberTheory.Langlands.AG.Rule
public import OAI.NumberTheory.Langlands.AG.SmoothModel
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.Gr.Ac.Quotient

/-! # Smooth models for the frame torsor -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space QC

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} {A : CommAlgCat.{0} k}

public lemma perfect_equiv_local [Zariski X] [ZariskiSep Y] (f : X ⟶ Y)
    (i : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p], Function.Injective (f.app (A := A)))
    (s : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (y : Y A),
      PLocal p A (fun φ => ∃ x, f.app x = Y.map φ y)) :
    PerfectEquiv p f := by
  let g := Y.coreProj p
  have h : PerfectRule.Valid (p := p) (fun z x => f.app x = g.app z) := by
    constructor
    · intro _ _ _ _ φ _ _ e
      rw [f.naturality,g.naturality,e]
    · exact fun e d => i _ (e.trans d.symm)
    · exact fun z => (s _ (g.app z)).mono fun φ => by rw [g.naturality]; exact id
  intro A _
  refine ⟨i A,fun y => ?_⟩
  obtain ⟨z,rfl⟩ : y ∈ Set.range g.app := by
    exact ⟨Y.map (inv (core.proj p A)) y,by rw [coreProj_app,← map_comp]; simp⟩
  exact ⟨h.lift.app z,(h.domain z).eq (by
    rintro _ _ φ ⟨x,e⟩
    rw [← f.naturality,← h.lift.naturality,h.lift_app e,e,g.naturality])⟩

private lemma strip {U V : Space k} [Zariski U] [Zariski V] (u : U ⟶ X)
    (v : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y) (e : u ≫ f = g ≫ v)
    (hf : PerfectEquiv p f) (s : ZarSurj u)
    (b : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : U A) (y : V A),
      v.app (g.app x) = v.app y → ∃! z, u.app z = u.app x ∧ g.app z = y) :
    PerfectEquiv p g := by
  have t {A} (x : U A) : v.app (g.app x) = f.app (u.app x) := congrArg (·.app x) e.symm
  apply perfect_equiv_local
  · intro A _ x z h
    have k : u.app x = u.app z := (hf A).1 (by rw [← t,← t,h])
    exact (b A z (g.app z) rfl).unique ⟨k,h⟩ ⟨rfl,rfl⟩
  · intro A _ y
    obtain ⟨x,h⟩ := (hf A).2 (v.app y)
    apply (s x).mono
    rintro B φ ⟨w,hw⟩ _
    obtain ⟨z,_,hz⟩ := (b B w (V.map φ y) (by rw [t,hw,f.naturality,h,v.naturality])).exists
    exact ⟨z,hz⟩



namespace lamp

variable [Zariski X] [Zariski Y]

private lemma scaling (L : Line X) (M : Line Y)
    (g : lamp L ⟶ lamp M) (f : X ⟶ Y)
    (hf : PerfectEquiv p f) (e : base L ≫ f = g ≫ base M)
    (c : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p],
      ∃ i : Aˣ ≃ Aˣ, ∀ a (x : lamp L A),
        g.app ((turn L).act a x) = (turn M).act (i a) (g.app x)) :
    PerfectEquiv p g := by
  apply strip p _ _ g f e hf (torsor L).surj
  intro A _ x y e
  obtain ⟨i,hi⟩ := c A
  obtain ⟨b,rfl⟩ := ((torsor M).unique _ _ e).exists
  obtain ⟨a,rfl⟩ := i.surjective b
  refine ⟨_,⟨(torsor L).inv a x,hi a x⟩,?_⟩
  rintro z ⟨h,d⟩
  obtain ⟨v,rfl⟩ := ((torsor L).unique _ _ h.symm).exists
  exact congrArg (fun t => (turn L).act t x)
    (i.injective ((torsor M).free ((hi v x).symm.trans d)))



omit [PerfectRing k p] in
private lemma knobs [PerfectRing A p] (n : ℕ) :
    ∃ i : Aˣ ≃ Aˣ, ∀ a, a ^ ((p:ℤ)^n) = i a := by
  induction n with
  | zero => exact ⟨.refl _,by simp⟩
  | succ n ih =>
    obtain ⟨i,h⟩ := ih
    let j := Units.mapEquiv (pfrobEquiv A p).toMulEquiv
    refine ⟨i.trans j.toEquiv, fun a => ?_⟩
    rw [pow_succ,zpow_mul,h,zpow_natCast]
    exact Units.ext rfl

private lemma power (L : Line X) (n : ℕ) :
    ∃ g : lamp L ⟶ lamp (L.pow ((p:ℤ)^n)), PerfectEquiv p g := by
  let g : lamp L ⟶ lamp (L.pow ((p:ℤ)^n)) :=
    { app x := ⟨_,x.2.pow _⟩
      naturality _ _ := congrArg (Sigma.mk _) (Line.Frame.pow_map ..).symm }
  refine ⟨g, scaling p _ _ g (𝟙 _) (fun _ _ => Function.bijective_id) rfl ?_⟩
  intro A _
  obtain ⟨i,h⟩ := knobs (A := A) p n
  exact ⟨i,fun a x => congrArg (Sigma.mk _) (by erw [← h]; exact x.2.pow_scale ..)⟩


private lemma pull (L : Line X) (M : Line Y) (f : X ⟶ Y) (hf : PerfectEquiv p f)
    (e : L.sheaf ≅ (M.pull f).sheaf) :
    ∃ g : lamp L ⟶ lamp M, PerfectEquiv p g := by
  let send {A} {x : X A} (u : L.Frame x) : M.Frame (f.app x) :=
    ⟨(Line.Frame.transport (L' := M.pull f) u e).coeffL⟩
  have vec {A} {x : X A} (u : L.Frame x) : (send u).vec = e.hom.app x u.vec :=
    Line.Frame.vec_transport (L' := M.pull f) u e
  let g : lamp L ⟶ lamp M :=
    { app x := ⟨_,send x.2⟩
      naturality φ x := by
        rw [map_mk φ (f.naturality φ x.1).symm]
        refine congrArg (Sigma.mk _) (Line.Frame.ext _ _ ?_)
        change (send (x.2.map φ rfl)).vec = _
        erw [Line.Frame.vec_map,vec,vec,Line.Frame.vec_map]
        exact e.hom.naturality φ rfl _ }
  refine ⟨g,scaling p _ _ g f hf rfl ?_⟩
  intro A _
  refine ⟨.refl _, fun a x => congrArg (Sigma.mk _) (Line.Frame.ext _ _ ?_)⟩
  change (send (x.2.scale a)).vec = ((send x.2).scale a).vec
  erw [Line.Frame.vec_scale,vec,vec,Line.Frame.vec_scale]
  exact e.hom.app_smul ..



omit [Zariski X] in
public lemma model [AmpleAPI] [PerfectAmpleAPI] {d} (L : Line X) (h : SmoothModel p X d) :
    ∃ n, SmoothModel p (lamp L) n := by
  obtain ⟨_,Y,q,s,r,f,hf⟩ := h
  obtain ⟨n,M,e⟩ := PerfectAmpleAPI.power p (L.pull f)
  obtain ⟨e⟩ := (Line.cls_eq_iff _ _).mp e.symm
  obtain ⟨_,i⟩ := pull p (L.pull f) L f hf (.refl _)
  obtain ⟨_,j⟩ := power p (L.pull f) n
  obtain ⟨_,m⟩ := pull p _ M _ (.proj p Y) e
  obtain ⟨_,s',_,r'⟩ := stadium M ⟨q,s,_,r⟩
  exact ⟨_,i.smoothModel_iff.mp ((j.comp m).smoothModel_iff.mpr (s'.smoothModel p r'))⟩

end OAI.NumberTheory.Langlands.AG.Gr.lamp
