module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Law
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.ExactFour
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Locus

/-! # Laws at suitable sites -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Law

open La Sel

variable {p : ℕ} [Fact p.Prime] {A B D E : Album p}
  (f : Law A B) (g : Law B D) (k : Law D E)

def Short : Prop :=
  ∀ {R : Type} [CommRing R] [StrictHenselian R] {s : G p →+* R} (h : Seed s),
    Injective (f.act h) ∧ Exact (f.act h) (g.act h) ∧ Surjective (g.act h)

def Four : Prop :=
  ∀ {R : Type} [CommRing R] [StrictHenselian R] {s : G p →+* R} (h : Seed s),
    Injective (f.act h) ∧ Exact (f.act h) (g.act h) ∧
      Exact (g.act h) (k.act h) ∧ Surjective (k.act h)

section
variable {X : Scheme.{0}} {s : X ⟶ Sp (G p)} (h : Locus s) (x : X.GeomPt)

private lemma inj (m : Injective (f.act (h.rooted x))) :
    Injective ((f.et h).app x) :=
  fun _ _ e => (A.stamp _ _).injective (m (by rw [← f.stamp h, ← f.stamp h, e]))

private lemma surj (m : Surjective (f.act (h.rooted x))) :
    Surjective ((f.et h).app x) := by
  intro y
  obtain ⟨u,hu⟩ := m (B.stamp s x y)
  exact ⟨(A.stamp s x).symm u,(B.stamp s x).injective
    (by rw [stamp,AddEquiv.apply_symm_apply,hu])⟩

private lemma mid (m : Exact (f.act (h.rooted x)) (g.act (h.rooted x))) :
    Exact ((f.et h).app x) ((g.et h).app x) :=
  (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    (A.stamp s x).toAddMonoidHom (B.stamp s x).toAddMonoidHom (D.stamp s x).toAddMonoidHom
    (AddMonoidHom.ext fun _ => (f.stamp ..).symm)
    (AddMonoidHom.ext fun _ => (g.stamp ..).symm)
    (A.stamp s x).surjective (B.stamp s x).bijective (D.stamp s x).injective).mpr m

variable {f g k}

lemma Short.et (e : Short f g) : AbSh.ShortExact (f.et h) (g.et h) where
  inj x := inj _ _ x (e _).1
  exact x := mid _ _ _ x (e _).2.1
  surj x := surj _ _ x (e _).2.2

lemma Four.et (e : Four f g k) : AbSh.ExactFour (f.et h) (g.et h) (k.et h) where
  inj x := inj _ _ x (e _).1
  exact₁ x := mid _ _ _ x (e _).2.1
  exact₂ x := mid _ _ _ x (e _).2.2.1
  surj x := surj _ _ x (e _).2.2.2

end

variable {R : Type} [CommRing R] (s : G p →+* R)

def sections (A : Album p) (s : G p →+* R) :
    A.val s ≃+ (A.gp.et (Sp.pt s).hom).Sections :=
  (A.code s).symm.trans (A.gp.ptSections (Sp.pt s))


private def inc (x : (Sp R).GeomPt) : R →+* x.O :=
  x.locPoint.toRingHom

omit [Fact p.Prime] in
private lemma inc_e (x : (Sp R).GeomPt) :
    (Sp.pt s).map (inc x) = (Sp.pt s).hom.pt x.locPoint :=
  Scheme.pt.ext (congrArg (fun t : (Sp R).pt x.O => t.hom ≫ (Sp.pt s).hom)
    (Sp.pt_toRingHom x.locPoint))

omit [Fact p.Prime] in
private lemma inc_h (x : (Sp R).GeomPt) :
    (inc x).comp s = mark (Sp.pt s).hom x :=
  compatible rfl (marked ..) _ (inc_e ..)

private lemma eval_pt
    {S : Scheme.{0}} [IsLocallyNoetherian S]
    (Y : AGp S) (q : S.pt R)
    (a : Y.pt q) (x : (Sp R).GeomPt) (u : Unit)
    (e : q.map (inc x) = q.hom.pt x.locPoint) :
    (Y.ptSections q a).app x u = Y.map _ e a :=
  AGp.pt.ext (Scheme.pt.ext (congrArg (fun t : (Sp R).pt x.O => t.hom ≫ a.val.hom)
    (Sp.pt_toRingHom x.locPoint).symm))

private lemma stamp_code
    {X : Scheme.{0}} {t : X ⟶ Sp (G p)} (x : X.GeomPt) (φ : R →+* x.O)
    (e : (Sp.pt s).map φ = t.pt x.locPoint) (e' : φ.comp s = mark t x)
    (a : A.gp.atPt s) :
    A.stamp t x (A.gp.map φ e a) = A.move φ e' (A.code s a) :=
  A.lens_move rfl (marked ..) _ e e' a

private lemma eval_sections (a : A.val s) (x : (Sp R).GeomPt) (u : Unit) :
    A.stamp (Sp.pt s).hom x ((sections A s a).app x u) =
      A.move (inc x) (inc_h s x) a := by
  obtain ⟨a,rfl⟩ := (A.code s).surjective a
  rw [sections, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact Eq.trans
    (congrArg (A.stamp _ _) (eval_pt _ _ a x u (inc_e ..)))
    (stamp_code _ x _ (inc_e ..) (inc_h ..) a)

private lemma stamp_ext
    {X : Scheme.{0}} {t : X ⟶ Sp (G p)} (h : Locus t)
    (x : (A.gp.et t).Sections) (y : (B.gp.et t).Sections)
    (w : ∀ z u, f.act (h.rooted z) (A.stamp t z (x.app z u)) =
      B.stamp t z (y.app z u)) :
    (f.et h).arrow.onGlobal x = y :=
  Sheets.Hom.ext (funext fun z => funext fun u => (B.stamp t z).injective
    ((f.stamp h z (x.app z u)).trans (w z u)))

lemma section_pair (h : Locus (Sp.pt s).hom) (a : A.val s) (b : B.val s)
    (e : ∀ {S : Type} [CommRing S] [IsLocalRing S] {t : G p →+* S}
      (k : Seed t) (φ : R →+* S) (eq : φ.comp s = t),
      f.act k (A.move φ eq a) = B.move φ eq b) :
    (f.et h).arrow.onGlobal (sections A s a) = sections B s b := by
  refine stamp_ext _ _ _ _ (fun x u => ?_)
  rw [eval_sections, eval_sections]
  exact e ..

lemma section_local [IsLocalRing R] (k : Seed s)
    (h : Locus (Sp.pt s).hom) (a : A.val s) :
    (f.et h).arrow.onGlobal (sections A s a) = sections B s (f.act k a) :=
  f.section_pair _ _ _ _ (fun _ _ _ => f.move ..)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Law
