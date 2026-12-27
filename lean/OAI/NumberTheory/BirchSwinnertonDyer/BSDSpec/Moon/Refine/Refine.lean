module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open BSD.Common Filter

namespace Refine

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y W : Scheme.{0}}

/-- Finite presentation. -/
abbrev FP : MorphismProperty Scheme.{0} :=
  @LocallyOfFinitePresentation ⊓ (@QuasiCompact ⊓ @QuasiSeparated)

lemma fp (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    FP f :=
  ⟨inferInstance, inferInstance, inferInstance⟩

lemma sch_fp (X : Sch R) : FP X.scheme.hom ↔ X.FP := by
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, c⟩

lemma by_sch {f : X ⟶ Spec (.of R)} (hf : FP f) :
    ∃ (A : Sch R) (e : A.scheme.left ≅ X), A.FP ∧ e.hom ≫ f = A.scheme.hom := by
  obtain ⟨A, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := Sch.toOver R) (Over.mk f)
  let d : A.scheme.left ≅ X := (Over.forget _).mapIso e
  have w : d.hom ≫ f = A.scheme.hom := Over.w e.hom
  exact ⟨A, d, (sch_fp A).mp (by rwa [← w, FP.cancel_left_of_respectsIso]), w⟩

private lemma pull_bc (X : Sch R) (a : R →+* S) :
    Pulls (X.bc a).scheme.hom (spm a) X.scheme.hom :=
  ⟨_, X.isPullback_bc _⟩

/-- Object descent returning a strict model. -/
lemma descend (D : RingNet I S) {f : X ⟶ Spec (.of S)} (hf : FP f) :
    ∃ (i : I) (A : Sch (D.obj i)), A.FP ∧ Pulls f (spm (D.ι i)) A.scheme.hom := by
  obtain ⟨X', e, fp, he⟩ := by_sch hf
  obtain ⟨i, A, hA, ⟨d⟩⟩ := D.descend_obj X' fp
  have := (Sch.isIso_scheme_iff d.inv).mpr inferInstance
  refine ⟨i, A, hA, ((pull_bc A _).of_iso (asIso d.inv.scheme.left)
    (Over.w _)).of_iso e.symm ?_⟩
  exact e.inv_comp_eq.mpr he.symm

/-- The arrow w spreads. Given f, i, g, w (left column, lower rectangle),
we obtain the middle column:
```
      W -----u-----> W'
      |              |
      w              w'
      |              |
      v              v
      Y -----j-----> X' -----s-----> X
      |              |               |
      g              k               f
      |              |               |
      v              v               v
      B -----c-----> B' -----b-----> A
```
All squares cartesian. The top right vertical w' satisfies P.
Its composite down to B' satisfies Q. -/
def Success (P Q : MorphismProperty Scheme.{0}) {A B B' : Scheme.{0}}
    (f : X ⟶ A) (i : Y ⟶ X) (g : Y ⟶ B) (w : W ⟶ Y)
    (b : B' ⟶ A) (c : B ⟶ B') : Prop :=
  ∃ (X' W' : Scheme.{0}) (j : Y ⟶ X') (s : X' ⟶ X) (k : X' ⟶ B')
    (u : W ⟶ W') (w' : W' ⟶ X'),
    IsPullback j g k c ∧ IsPullback s k f b ∧ j ≫ s = i ∧ IsPullback u w w' j ∧
      P w' ∧ Q (w' ≫ k) ∧ FP (w' ≫ k)

variable {P Q : MorphismProperty Scheme.{0}}

-- Special case at one index; the arrow already spreads as an arrow between strict models.
private lemma success_bc {M N : Sch R} (hm : M.FP) {a : R →+* S}
    {i : Y ⟶ N.scheme.left} {g : Y ⟶ Spec (.of S)} {w : W ⟶ Y}
    {z : Y ⟶ (N.bc a).scheme.left} [IsIso z]
    (hz : z ≫ (N.bc a).scheme.hom = g) (hz' : z ≫ N.bcProj a = i)
    {r : W ⟶ (M.bc a).scheme.left} [IsIso r]
    {v : M.bc a ⟶ N.bc a}
    (hv : r ≫ v.scheme.left = w ≫ z)
    {b : R →+* T} {c : T →+* S} (h : c.comp b = a)
    {u : M.bc b ⟶ N.bc b} (lift : u.bcMap c h = v)
    (pu : P u.scheme.left) (q : Q (M.bc b).scheme.hom) :
    Success P Q N.scheme.hom i g w (spm b) (spm c) := by
  subst i a v
  refine ⟨_, _, z ≫ (N.bc b).bcProj c, _, _, _, u.scheme.left, ?_,
    N.isPullback_bc b, ?_, (IsPullback.of_horiz_isIso ⟨hv⟩).paste_horiz
      (Sch.isPullback_bcProj u c).flip, pu, ?_⟩
  · simpa only [Category.id_comp] using!
      (IsPullback.of_horiz_isIso ⟨hz.trans (Category.comp_id _).symm⟩).paste_horiz
        ((N.bc b).isPullback_bc c)
  · rw [Category.assoc, Sch.bcProj_comp]
  · rw [Over.w]
    exact ⟨q, (sch_fp _).mpr (hm.bc _)⟩

variable [P.RespectsIso] [Q.RespectsIso] {a : R →+* S} {D : RingNet I S}

/-- Fixed models over R. Spread P and Q simultaneously at late stages. -/
private lemma fixed (p : Spreadable P) (q : Spreadable Q) (b : D.Base a)
    {M N : Sch R} (hm : M.FP) (hn : N.FP)
    {i : Y ⟶ N.scheme.left} {g : Y ⟶ Spec (.of S)} {w : W ⟶ Y}
    (pb : IsPullback i g N.scheme.hom (spm a)) (pulls : Pulls (w ≫ g) (spm a) M.scheme.hom)
    (pw : P w) (qw : Q (w ≫ g)) :
    ∀ᶠ j in atTop, Success P Q N.scheme.hom i g w (spm (b.of j)) (spm (D.ι j)) := by
  -- Compare both schemes to the standard strict models.
  obtain ⟨z, hz, hz'⟩ : ∃ z : Y ≅ (N.bc a).scheme.left,
      z.hom ≫ _ = g ∧ z.hom ≫ _ = i :=
    ⟨_, pb.isoIsPullback_hom_snd _ _ (N.isPullback_bc a),
      pb.isoIsPullback_hom_fst _ _ (N.isPullback_bc a)⟩
  obtain ⟨r, hr⟩ := pulls.iso (pull_bc M a)
  -- Obtain the arrow in strict schemes.
  obtain ⟨v, hv⟩ : ∃ v : M.bc a ⟶ N.bc a,
      v.scheme.left = r.inv ≫ w ≫ z.hom := by
    have h : (r.inv ≫ w ≫ z.hom) ≫ (N.bc a).scheme.hom = (M.bc a).scheme.hom := by
      rw [Category.assoc, Category.assoc, hz, ← hr, Iso.inv_hom_id_assoc]
    obtain ⟨v, hv⟩ := (Sch.toOver S).map_surjective (X := M.bc a) (Y := N.bc a) (Over.homMk _ h)
    exact ⟨v, congrArg Over.Hom.left hv⟩
  have pv : P v.scheme.left := by
    rwa [hv, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
  have qm : Q (M.bc a).scheme.hom := by
    rwa [← Q.cancel_left_of_respectsIso r.hom, hr]
  filter_upwards [p.eventually_hom b hm hn v pv, q.obj b hm qm] with j hj qj
  obtain ⟨u, pu, lift⟩ := hj
  have e : r.hom ≫ v.scheme.left = w ≫ z.hom := by rw [hv, Iso.hom_inv_id_assoc]
  exact success_bc hm hz hz' e (b.ι_of j) lift pu qj

lemma sch_base_change {A : Scheme.{0}} {f : X ⟶ A} (hf : FP f) (p : Spec (.of R) ⟶ A) :
    ∃ N : Sch R, N.FP ∧ Pulls N.scheme.hom p f := by
  obtain ⟨N, e, hn, he⟩ := by_sch ((Pulls.pb f p).prop FP hf)
  exact ⟨_, hn, (Pulls.pb f p).of_iso e he⟩

/-- Spread an arrow, given its target already defined at the base. -/
theorem eventually_success (p : Spreadable P) (q : Spreadable Q) (b : D.Base a)
    {f : X ⟶ Spec (.of R)} {i : Y ⟶ X} {g : Y ⟶ Spec (.of S)} {w : W ⟶ Y}
    (pb : IsPullback i g f (spm a)) (hf : FP f) (hw : FP (w ≫ g))
    (pw : P w) (qw : Q (w ≫ g)) :
    ∀ᶠ j in atTop, Success P Q f i g w (spm (b.of j)) (spm (D.ι j)) := by
  obtain ⟨j, M, hm, pulls⟩ := descend D hw
  obtain ⟨N, hn, s, h⟩ := sch_base_change hf (spm (b.of j))
  rw [← b.ι_of j, spm_comp] at pb
  obtain ⟨z, rfl, hz⟩ := h.exists_lift i (g ≫ spm (D.ι j))
    (pb.w.trans (Category.assoc ..).symm)
  apply RingNet.Base.eventually_tail (i := j)
  refine (fixed p q (D.tailBase j) hm hn (pb.of_right hz h) pulls pw qw).mono ?_
  rintro k ⟨_, _, _, _, _, _, _, h₁, h₂, rfl, rest⟩
  rw [← b.map_of k.le, spm_comp]
  exact ⟨_, _, _, _, _, _, _, h₁, h₂.paste_horiz h, (Category.assoc ..).symm, rest⟩

/-- Plain spread. -/
theorem eventually_object (q : Spreadable Q) (D : RingNet I S)
    {f : X ⟶ Spec (.of S)} (hf : FP f) (qf : Q f) :
    ∀ᶠ j in atTop, ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (D.obj j))),
      FP g ∧ Q g ∧ Pulls f (spm (D.ι j)) g := by
  obtain ⟨j, M, hm, pulls⟩ := descend D hf
  apply RingNet.Base.eventually_tail (i := j)
  obtain ⟨e, he⟩ := (pull_bc M (D.ι j)).iso pulls
  have qM : Q (M.bc (D.ι j)).scheme.hom := by
    rwa [← he, Q.cancel_left_of_respectsIso]
  refine (q.obj (D.tailBase j) hm qM).mono ?_
  intro k h
  rw [← D.ι_map k.le, spm_comp] at pulls
  exact ⟨_, _, (sch_fp _).mpr (hm.bc _), h, pulls.of_comp (pull_bc ..)⟩

lemma same_iff {M N : Sch R} :
    SamePull M.scheme.hom (spm a) N.scheme.hom (spm a) ↔
      Nonempty (M.bc a ≅ N.bc a) := by
  rw [SamePull.iff_iso (pull_bc ..) (pull_bc ..)]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨(Sch.toOver S).preimageIso (Over.isoMk e he)⟩
  · rintro ⟨e⟩
    have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
    exact ⟨asIso e.hom.scheme.left, Over.w _⟩

/-- Families agreeing at the limit agree at some stage. -/
theorem eventually_same (b : D.Base a)
    {A B : Scheme.{0}} {f : X ⟶ A} {g : Y ⟶ B}
    (hf : FP f) (hg : FP g) (r : Spec (.of R) ⟶ A) (s : Spec (.of R) ⟶ B)
    (h : SamePull f (spm a ≫ r) g (spm a ≫ s)) :
    ∀ᶠ i in atTop, SamePull f (spm (b.of i) ≫ r) g (spm (b.of i) ≫ s) := by
  obtain ⟨M, ⟨_, _, _⟩, hm⟩ := sch_base_change hf r
  obtain ⟨N, ⟨_, _, _⟩, hn⟩ := sch_base_change hg s
  obtain ⟨e⟩ := same_iff.mp ((h.of_post hn).symm.of_post hm)
  refine (b.eventually_iso e).mono ?_
  rintro i ⟨u, -⟩
  exact ((same_iff.mpr ⟨u⟩).post hm).symm.post hn

end Refine

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
