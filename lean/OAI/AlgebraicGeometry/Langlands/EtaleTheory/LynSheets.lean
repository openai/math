module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Two integral sheets over P¹ -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Polynomial

variable {U V : Spc} {R K : Type} [CommRing R] [Field K]

noncomputable section

private def HasPair (g : U ⟶ spec R) : Prop :=
  ∃ (s t : Sheet U) (x : s.A) (y : t.A), s.Biar t x y ∧
    (s.eval g x).IsIntegral ∧ (t.eval g y).IsIntegral

private abbrev Pulls (f : V ⟶ U) (s : Sheet U) (t : Sheet V) (m : s.A →+* t.A) : Prop :=
  IsPullback t.u (sp m) f s.u

private lemma Pulls.exists {f : V ⟶ U} (hf : IntegralMap f) (s : Sheet U) :
    ∃ t m, Pulls f s t m := by
  obtain ⟨A,e⟩ := hf.affine (pb.isPullback f s.u)
  induction A using affCases with
  | ofAff R =>
    obtain ⟨i⟩ := e
    have sq : IsPullback (i.hom ≫ pb.fst f s.u) (i.hom ≫ pb.snd f s.u) f s.u :=
      (pb.isPullback ..).of_iso i.symm (.refl _) (.refl _) (.refl _)
        (by simp) (by simp) rfl rfl
    exact ⟨⟨R,_,s.op.base sq.flip⟩, ringOfSpec _, by unfold Pulls; rw [sp_ringOfSpec]; exact sq⟩

section
variable {f : V ⟶ U} {s : Sheet U} {t : Sheet V} {m : s.A →+* t.A}

private lemma Pulls.field (h : Pulls f s t m) (a : t.A →+* K) :
    (sp a ≫ t.u) ≫ f = sp (a.comp m) ≫ s.u := by
  rw [Category.assoc,h.w,sp_comp,Category.assoc]

private lemma Pulls.through (h : Pulls f s t m) {p : spec K ⟶ V}
    (e : s.Through (p ≫ f)) : t.Through p := by
  obtain ⟨a,e⟩ := e
  obtain ⟨u,w,-⟩ := h.exists_lift _ _ e.symm
  exact ⟨ringOfSpec u, by rwa [sp_ringOfSpec]⟩

private lemma Pulls.integral (h : Pulls f s t m) (hf : IntegralMap f)
    {g : U ⟶ spec R} {x : s.A} (hx : (s.eval g x).IsIntegral) :
    (t.eval (f ≫ g) (m x)).IsIntegral := by
  have e : t.eval (f ≫ g) (m x) = m.comp (s.eval g x) := by
    have b : t.base (f ≫ g) = m.comp (s.base g) := by
      apply sp_injective'
      rw [sp_comp,t.sp_base,s.sp_base,← Category.assoc,h.w,Category.assoc]
    apply ringHom_ext'
    · ext
      simp [Sheet.eval,b]
    · simp [Sheet.eval]
  rw [e]
  refine RingHom.IsIntegral.trans _ _ hx ?_
  exact (integralMap_spec _).mp (hf.base h)

end

private lemma HasPair.pull {g : U ⟶ spec R} (h : HasPair g)
    {f : V ⟶ U} (hf : IntegralMap f) : HasPair (f ≫ g) := by
  obtain ⟨s,t,x,y,b,hx,hy⟩ := h
  obtain ⟨_,_,l⟩ := Pulls.exists hf s
  obtain ⟨_,_,r⟩ := Pulls.exists hf t
  refine ⟨_,_,_,_,⟨?_,?_,?_,?_⟩, l.integral hf hx, r.integral hf hy⟩
  · exact fun p => (b.cover (p ≫ f)).imp l.through r.through
  · intro _ _ a nz
    apply r.through
    rw [l.field]
    exact b.left _ nz
  · intro _ _ a nz
    apply l.through
    rw [r.field]
    exact b.right _ nz
  · intro _ _ a c e
    exact b.inv _ _ (by rw [← l.field a, ← r.field c,e])

variable [LynFacts]

private def strip (R : Type) [CommRing R] (i : Fin 2) : Sheet (Lyn (spec R)) where
  A := R[X]
  u := Bar.ofSpec (aff R) ≫ Lyn.chart _ i
  op := (OpenImm.of_isIso (Bar.ofSpec (aff R))).comp ((Lyn.facts _).chart_open i)

private abbrev letter (R : Type) [CommRing R] (i : Fin 2) : (strip R i).A :=
  (X : R[X])

private lemma strip_int (i : Fin 2) :
    ((strip R i).eval (Lyn.π _) (letter R i)).IsIntegral := by
  have e : (strip R i).eval (Lyn.π _) (letter R i) = RingHom.id R[X] :=
    ringHom_ext' (RingHom.ext fun _ => eval₂_C _ _) (eval₂_X ..)
  rw [e]
  exact RingHom.isIntegral_of_surjective _ Function.surjective_id

private lemma overlap {i j : Fin 2} (ne : i ≠ j) (a b : R[X] →+* K) :
    sp a ≫ (strip R i).u = sp b ≫ (strip R j).u ↔
      a.comp C = b.comp C ∧ a X * b X = 1 := by
  have inj : Function.Injective
       (fun f : spec K ⟶ Lyn (spec R) => f.app (𝟙 _)) :=
    Function.LeftInverse.injective ofPoint_app_id
  rw [← inj.eq_iff]
  let bar (c : R[X] →+* K) : Bar (spec R) (aff K) :=
    (ofRingMap (c.comp C), fun _ => c X)
  change (Lyn.chart _ i).app (bar a) = (Lyn.chart _ j).app (bar b) ↔ _
  rw [Lyn.chart_overlap ne]
  refine and_congr ?_ Iff.rfl
  exact ⟨congrArg (fun f : aff R ⟶ aff K => f.hom.toRingHom), congrArg (@ofRingMap (aff R) (aff K))⟩

private lemma edge {i j : Fin 2} (ne : i ≠ j) (a : R[X] →+* K) (nz : a X ≠ 0) :
    (strip R j).Through (sp a ≫ (strip R i).u) := by
  refine ⟨eval₂RingHom (a.comp C) (a X)⁻¹, ((overlap ne a _).mpr ⟨?_,?_⟩).symm⟩
  · ext; simp
  · simp [nz]

private lemma both : HasPair (Lyn.π (spec R)) := by
  refine ⟨_,_,_,_,⟨?_,edge (by decide),edge (by decide),
    fun a b e => ((overlap (by decide) a b).mp e).2⟩,strip_int 0,strip_int 1⟩
  intro K _ p
  let z : (spec K).Pt := (ptSpec _).symm ⊥
  obtain ⟨i,y,e⟩ := (Lyn.facts _).cover (ptMap p z)
  have h : (strip R i).Through p := by
    rw [Sheet.through_iff _ _ z]
    change _ ∈ Set.range (ptMap (Bar.ofSpec (aff R) ≫ Lyn.chart _ i))
    refine ⟨ptMap (inv (Bar.ofSpec (aff R))) y, ?_⟩
    rw [← ptMap_comp,IsIso.inv_hom_id_assoc]
    exact e
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · exact .inl h
  · exact .inr h

public lemma lyn_sheets {f : U ⟶ Lyn (spec R)} (h : IntegralMap f) :
    ∃ (s t : Sheet U) (x : s.A) (y : t.A), s.Biar t x y ∧
      (s.eval (f ≫ Lyn.π _) x).IsIntegral ∧
      (t.eval (f ≫ Lyn.π _) y).IsIntegral :=
  both.pull h

end
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
