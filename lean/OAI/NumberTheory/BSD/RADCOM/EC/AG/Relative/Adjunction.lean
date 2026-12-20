module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Faithful

/-!
# Relative sections: adjunction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}
variable {U : Type} [CommRing U]
variable {n : Type} [Fintype n] [DecidableEq n]
variable {L : Line (T.prod Y)} {V : Bundle Y m} {W : Bundle Y n}
variable {e : Matrix Unit m (T.prod Y).Fn} {f : Matrix Unit n (T.prod Y).Fn}

namespace Line

/-- Compose a natural transformation with pointwise evaluation. -/
def atEval (u : V.fam.Hom L.sectionFam) :
    (V.pull (snd T Y)).fam.Hom L.bundle.fam where
  app q := (evalHom L).app q ∘ₗ u.app (q.post (snd T Y))
  natural q φ x := ((evalHom L).natural q φ _).trans
    (congrArg ((evalHom L).app (q.map φ)) (u.natural (q.post (snd T Y)) φ x))

lemma atEval_val (u : V.fam.Hom L.sectionFam) (q : FiberPt (T.prod Y) R)
    (s : V.fam (q.post (snd T Y))) :
    ((atEval u).app q s).val () () =
      (q.post (fst T Y)).y.comap (u.app (q.post (snd T Y)) s).val := rfl

lemma of_atEval_eq {u v : V.fam.Hom L.sectionFam} (h : atEval u = atEval v)
    (q : FiberPt Y R) (s : V.fam q) (t : pt R ⟶ T.base q.φ) :
    t.comap (u.app q s).val = t.comap (v.app q s).val := by
  let z : FiberPt (T.prod Y) R := ⟨q.φ, t.pair q.y⟩
  have h' : ((atEval u).app z s).val () () = ((atEval v).app z s).val () () := by rw [h]
  exact h'

lemma atEval_injective :
    Function.Injective (atEval (V := V) (L := L)) := by
  intro u v h
  refine LinFam.Hom.ext _ _ fun {R} _ q s => Subtype.ext (Fn.ext _ _ ?_)
  intro S x
  induction S, x using induction_point with
  | step S φ t =>
    have h' := of_atEval_eq h (q.map φ) (V.fam.map q φ s) t
    rw [← u.natural, ← v.natural] at h'
    exact congrArg (Fn.eval (show pt S (LR.self S) from ())) h'

lemma atEval_rowHom (he : e ∈ (V.pull (snd T Y)).hom L.bundle) :
    atEval (rowHom he) = Bundle.famMap he := by
  refine LinFam.Hom.ext _ _ fun q s => Subtype.ext (Matrix.ext fun _ _ => ?_)
  rw [atEval_val, rowHom_val, Bundle.famMap_val]
  have h := Matrix.map_mul (f := (q.post (fst T Y)).y.comap)
    (L := e.map ((q.post (snd T Y)).spec T))
    (M := s.val.map (toPt (T.base q.φ)).comap)
  exact Matrix.ext_iff.mpr h () ()

lemma rowHom_inj (he : e ∈ (V.pull (snd T Y)).hom L.bundle)
    {d} (hd : d ∈ (V.pull (snd T Y)).hom L.bundle)
    (h : rowHom he = rowHom hd) : e = d := by
  apply Bundle.famMap_inj he hd
  rw [← atEval_rowHom he, h, atEval_rowHom hd]

lemma rowHom_surj (u : V.fam.Hom L.sectionFam) :
    ∃ e, ∃ he : e ∈ (V.pull (snd T Y)).hom L.bundle, rowHom he = u := by
  obtain ⟨e, he, h⟩ := Bundle.famMap_surj (atEval u)
  exact ⟨e, he, atEval_injective ((atEval_rowHom he).trans h)⟩

lemma rowHom_comp (he : e ∈ (V.pull (snd T Y)).hom L.bundle)
    {a} (ha : a ∈ W.hom V) :
    rowHom (Bundle.mul_mem he (Bundle.comap_mem (snd T Y) ha)) =
      (rowHom he).comp (Bundle.famMap ha) := by
  refine LinFam.Hom.ext _ _ fun q s => Subtype.ext ?_
  change _ = ((rowHom he).app q ((Bundle.famMap ha).app q s)).val
  rw [rowHom_val, rowHom_val, Bundle.famMap_val, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
  rfl

/-- Construct a relative evaluation from an isomorphism of families. -/
lemma exists_relRow (i : V.fam.Iso L.sectionFam) :
    ∃ e, RelRow L V e := by
  obtain ⟨e, he, h⟩ := rowHom_surj i.hom
  refine ⟨e, he, fun q => ?_⟩
  change Function.Bijective ((rowHom he).app q)
  rw [h]
  exact (i.app q).bijective

end Line

namespace RelRow

variable (he : RelRow L V e)
include he

/-- Universal property of relative sections. -/
lemma lift (hf : f ∈ (W.pull (snd T Y)).hom L.bundle) :
    ∃ a ∈ W.hom V, e * a.map (snd T Y).comap = f := by
  obtain ⟨a, ha, h⟩ := Bundle.famMap_surj (he.iso.inv.comp (Line.rowHom hf))
  refine ⟨a, ha, Line.rowHom_inj (Bundle.mul_mem he.mem (Bundle.comap_mem _ ha)) hf ?_⟩
  rw [Line.rowHom_comp he.mem ha, h]
  exact LinFam.Hom.ext _ _ fun q s => (he.iso.app q).apply_symm_apply ((Line.rowHom hf).app q s)

omit he in
private lemma eq_of_rowEq (hf : f ∈ (W.pull (snd T Y)).hom L.bundle)
    {g} (hg : g ∈ (W.pull (snd T Y)).hom L.bundle) (h : f = g) :
    Line.rowHom hf = Line.rowHom hg := by subst g; rfl

lemma lift_unique {a b} (ha : a ∈ W.hom V) (hb : b ∈ W.hom V)
    (h : e * a.map (snd T Y).comap = e * b.map (snd T Y).comap) : a = b := by
  have h' : (Line.rowHom he.mem).comp (Bundle.famMap ha) =
      (Line.rowHom he.mem).comp (Bundle.famMap hb) := by
    rw [← Line.rowHom_comp he.mem ha, ← Line.rowHom_comp he.mem hb]
    apply eq_of_rowEq
    exact h
  refine Bundle.famMap_inj ha hb (LinFam.Hom.ext _ _ fun q s => (he.bijective q).1 ?_)
  exact (congrArg (fun u : W.fam.Hom L.sectionFam => u.app q s) h' : _)

lemma compare (hf : RelRow L W f) :
    ∃ a ∈ W.hom V, ∃ b ∈ V.hom W, a * b = 1 ∧ b * a = 1 ∧
      e * a.map (snd T Y).comap = f ∧ f * b.map (snd T Y).comap = e := by
  obtain ⟨a, ha, ea⟩ := he.lift hf.mem
  obtain ⟨b, hb, fb⟩ := hf.lift he.mem
  refine ⟨a, ha, b, hb, he.lift_unique (Bundle.mul_mem ha hb) V.one_mem ?_,
    hf.lift_unique (Bundle.mul_mem hb ha) W.one_mem ?_, ea, fb⟩
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, ea, fb, Mat.map_one, Matrix.mul_one]
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, fb, ea, Mat.map_one, Matrix.mul_one]

/-- Taking global sections. -/
def globalMap (he : RelRow L V e) : V.sects →ₗ[A] L.sects :=
  L.sectsEquiv.symm.toLinearMap ∘ₗ Bundle.Γmap he.mem ∘ₗ V.Γpull (snd T Y)

lemma globalMap_val (s : V.sects) :
    (he.globalMap s).val = (e * s.val.map (snd T Y).comap) () () := rfl

lemma global_bijective : Function.Bijective he.globalMap := by
  constructor
  · intro s t h
    refine Subtype.ext (he.lift_unique s.property t.property ?_)
    exact Matrix.ext fun _ _ => (congrArg Subtype.val h : _)
  · intro t
    obtain ⟨s, hs, h⟩ := he.lift (W := .free Y Unit) (L.sectsEquiv t).property
    exact ⟨⟨s, hs⟩, Subtype.ext (Matrix.ext_iff.mpr h () ())⟩

end RelRow

end OAI.NumberTheory.BSD.RADCOM.AG
