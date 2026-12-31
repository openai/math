module

public import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
# Fpqc descent for tickets

Tickets on a spatial site admit fpqc descent. In particular a space
representing the tickets inherits the fpqc sheaf condition from the base.
The key special case is the mono of an fpqc sieve: on points it is
universally a quotient and injective, so locally constant choices descend.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site Filter Topology NumberTheory.Langlands.AG Space

namespace Tickets

variable {S : Site} [S.Spatial] {X U V : Spc} {I : Type 1}
variable (T : Tickets S X I) {u : U ⟶ X} {g : V ⟶ U}

lemma uniq_on {s t} (hs : T.Mem u s) (ht : T.Mem u t)
    (hg : FpqcSurj g) (w : ∀ p : S.Pt V, s (p.map g) = t (p.map g)) : s = t := by
  ext p
  obtain ⟨v,e⟩ := hg.pt p.loc
  obtain ⟨q,rfl⟩ := S.loc_surjective _ v
  rw [← Pt.loc_map] at e
  exact ((Pt.insep e).mem_open_iff (T.agree hs ht)).mp (w q)

private lemma descend_frame [Mono g] (hg : FpqcSurj g)
    {e} (he : T.Frame u e) {t} (ht : T.Mem (g ≫ u) t) :
    ∃ s, T.Mem u s ∧ ∀ p : S.Pt V, s (p.map g) = t p := by
  obtain ⟨a,ha,k⟩ := Site.descend_constant hg.quotient_pt (injective_ptMap g)
    (T.frame_coord (T.frame_pull he g) ht)
  refine ⟨_, T.frame_section he a ha, fun p => ?_⟩
  exact (e (p.map g)).eq_symm_apply.mp (k p)

/-- Universal descent of t along g. -/
private def Solves (g : V ⟶ U) (t : S.Pt V → I) {W} (f : W ⟶ U)
    (s : S.Pt W → I) : Prop :=
  ∀ p q, Pt.map p f = Pt.map q g → s p = t q

omit [S.Spatial] in
private lemma Solves.pull {t} {W} {f : W ⟶ U} {s : S.Pt W → I}
    (h : Solves g t f s) {Z} (w : Z ⟶ W) :
    Solves g t (w ≫ f) (fun p => s (p.map w)) :=
  fun p => h (p.map w)

lemma descend_mono [Mono g] (hg : FpqcSurj g) {t} (ht : T.Mem (g ≫ u) t) :
    ∃ s, T.Mem u s ∧ ∀ p : S.Pt V, s (p.map g) = t p := by
  have ex {W} (f : W ⟶ U) {e} (he : T.Frame (f ≫ u) e) :
      ∃ s, T.Mem (f ≫ u) s ∧ Solves g t f s := by
    have sq := pb.isPullback g f
    have := sq.mono_snd_of_mono
    have h := T.pull ht (pb.fst g f)
    rw [← Category.assoc, pb.condition] at h
    obtain ⟨s,a,b⟩ := T.descend_frame (hg.base sq) he h
    refine ⟨s,a,fun p q e => ?_⟩
    obtain ⟨r,rfl,rfl⟩ := Pt.through e.symm
    exact b r
  have ep (p : S.Pt U) :=
    ex p.x (T.frame_probe (p.map u)).choose_spec
  choose a ha k using ep
  let s p := a p (Pt.origin _)
  refine ⟨s,T.mem_local ?_,fun p => k _ (Pt.origin _) p rfl⟩
  intro p
  obtain ⟨_,f,hf,⟨_,he⟩,hr⟩ := T.frames u p
  obtain ⟨r,h,k'⟩ := ex f he
  refine ⟨_,_,hf,(congrArg (T.Mem _) (funext ?_)).mp h,hr⟩
  intro q
  exact congrFun (T.uniq_on (T.pull h q.x) (ha (q.map f))
    (hg.base (pb.isPullback g (q.x ≫ f))) (fun p => by
      have e : (p.map (pb.snd ..)).map (q.x ≫ f) = (p.map (pb.fst ..)).map g :=
        congrArg p.map (pb.condition ..).symm
      exact ((k'.pull q.x) _ _ e).trans (k (q.map f) _ _ e).symm)) (Pt.origin _)

lemma Display.ext_fpqc {T : Tickets S X I} (D : T.Display)
    (hg : FpqcSurj g) {a b : U ⟶ D.Y} (e : a ≫ D.f = b ≫ D.f)
    (k : g ≫ a = g ≫ b) : a = b := by
  have h := T.pull D.mem a
  rw [e] at h
  exact D.ext e (congrFun (T.uniq_on h (T.pull D.mem b) hg
    (fun p => congrArg (fun c => D.taut (p.map c)) k)))

lemma Display.fpqcSheaf {T : Tickets S X I} (D : T.Display) [FpqcSheaf X] :
    FpqcSheaf D.Y where
  existsUnique_glue {A} B h b := by
    have hg : FpqcSurj B.ι := fun _ y =>
      (h.base y).mono (fun _ hφ => ⟨⟨_,hφ⟩,rfl⟩)
    obtain ⟨x,hx,uniq⟩ := FpqcSheaf.existsUnique_glue B h (b ≫ D.f)
    have e : B.ι ≫ ofPoint x = b ≫ D.f := hom_ext fun _ t => hx _ t.property
    have m := T.pull D.mem b
    rw [← e] at m
    obtain ⟨t,ht,k⟩ := T.descend_mono hg m
    obtain ⟨a,ea,ta⟩ := D.lift ht
    have r : B.ι ≫ a = b := D.ext (by rw [Category.assoc,ea,e])
      (fun p => (ta (p.map B.ι)).trans (k p))
    refine ⟨a.app (𝟙 _), ?_, fun y hy => ?_⟩
    · intro _ φ p
      exact (a.naturality φ _).symm.trans (by rw [← r]; rfl)
    · have s : D.f.app y = x :=
        uniq _ fun _ φ p => (D.f.naturality φ _).symm.trans (by rw [hy φ p]; rfl)
      have ya : ofPoint y = a :=
        D.ext_fpqc hg (by rw [ea,ofPoint_comp,s])
          (by rw [r]; exact hom_ext fun _ z => hy _ z.property)
      rw [← ya]
      exact (D.Y.map_id _).symm

end Tickets
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
