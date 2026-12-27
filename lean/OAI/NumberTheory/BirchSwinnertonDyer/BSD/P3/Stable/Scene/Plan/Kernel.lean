module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.BeachAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx

/-!
# The kernel on the faces

On the short stars it is exactly the raw meromorphic section
space. We also track its projection to Laurent expansions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars Common P4 Raw Formal Push Beach

variable {C : Context} {S : Finset Nat.Primes} {P : Pulse} {I : Finset ℝ} {r : ℝ}

namespace Scene.Plan
local notation "T" => Splaces ℚ S
open Wide

private lemma align {A : Type*} [Category* A] [Abelian A]
    {L Y Z L' Y' Z' : A} {i : L ⟶ Y} {g : Y ⟶ Z} {j : L' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : IsSES i g) (s' : IsSES j g') (b : Y ≅ Y') (c : Z ⟶ Z') [IsIso c]
    (sq : b.hom ≫ g' = g ≫ c) :
    ∃ e : L' ≅ L, e.hom ≫ i ≫ b.hom = j := by
  have := s.mono
  have h : ExactPair (i ≫ b.hom) g' :=
    s.toExactPair.of_iso (Iso.refl _) b (asIso c) (Category.id_comp _) sq
  exact ⟨s'.isKernel.conePointUniqueUpToIso h.isKernel, s'.isKernel.conePointUniqueUpToIso_hom_comp
    h.isKernel WalkingParallelPair.zero⟩

variable {s : Scene C S P I r} {M : FRep (GalS ℚ S)} {q : SPlace ℚ S}
    (d : s.Plan M q) (D : Sheet C) (σ : FaceIx I)

abbrev w := (d.cut D).manifest

def kernelFaces : FaceIx I ⥤ PIP C := kernel (d.w D).arrow

abbrev face := (d.w D).post ((evaluation _ _).obj σ)

variable (v : SPlace ℚ S)

/-- Probe one Laurent slot at the given root. -/
def checkSlot : (d.w D).slot v ⟶ s.A.stars ⋙ actual D M v.val ⋙ guests C :=
  ((d.cut D).level v).mark.arrow ≫ Functor.whiskerLeft _ (β D M v.val)

def pointer : d.kernelFaces D ⟶ s.A.stars ⋙ actual D M v.val ⋙ guests C :=
  kernel.ι (d.w D).arrow ≫ (d.w D).parts.π v ≫ d.checkSlot D v

/-! ## On face σ -/

local notation "R" => X D M (s.here σ)
local notation "t" => depths T (poleAt d σ)

abbrev tailParts :
    Parts (fun v : SPlace ℚ S => ((R).band v.val).J (t v)) ((R).tails T t) :=
  Parts.pi _

lemma applies :
    (d.tailParts D σ).ι v ≫ (R).tailsY T t =
      ((R).band v.val).jetι (t v) ≫ component R v := by
  rw [component, tailsY, ← Category.assoc, ← Category.assoc,
    (((d.tailParts D σ).comm_ι_iff_comm_π (adeleParts R S) _
      (fun w : SPlace ℚ S => ((R).band w.val).jetι (t w))).mpr ((R).tailsIn_π T t))]

def unit :
    (guests C).obj (((R).band v.val).J (t v)) ≅ (d.face D σ).slot v :=
  jetIso D M v.val (s.here σ) (t v)

lemma unit_check :
    (d.unit D σ v).hom ≫ (d.checkSlot D v).app σ =
      (guests C).map (((R).band v.val).jetι (t v)) := by
  exact (jetIso_arrow_assoc D M v.val (s.here σ) (t v) ((β D M v.val).app _)).trans
    (jet_β D M v.val (s.here σ) (t v))

abbrev tailG := (d.tailParts D σ).map (guests C)

def box :
    (guests C).obj ((R).tails T t) ≅ (d.face D σ).sum :=
  (d.tailG D σ).diagIso (d.face D σ).parts (d.unit D σ)

lemma ι_box :
    (d.tailG D σ).ι v ≫ (d.box D σ).hom =
      (d.unit D σ v).hom ≫ (d.face D σ).parts.ι v :=
  Parts.ι_diag ..

lemma box_π :
    (d.box D σ).hom ≫ (d.face D σ).parts.π v =
      (d.tailG D σ).π v ≫ (d.unit D σ v).hom :=
  Parts.diag_π ..

private lemma walk {A : Type*} [Category* A]
    {P B B' Z Z' U L : A}
    {i : P ⟶ B} {b : B ⟶ B'} {a : B' ⟶ Z'} {g : B ⟶ Z} {c : Z ⟶ Z'}
    {u : P ⟶ U} {j : U ⟶ B'} {s : U ⟶ Z'}
    {p : U ⟶ L} {q : L ⟶ Z} {r : P ⟶ L}
    (ib : i ≫ b = u ≫ j)
    (ja : j ≫ a = s)
    (sm : s = p ≫ q ≫ c)
    (ig : i ≫ g = r ≫ q)
    (up : u ≫ p = r) :
    i ≫ b ≫ a = i ≫ g ≫ c := by
  rw [← Category.assoc, ib, Category.assoc, ja, sm, ← Category.assoc, up,
    ← Category.assoc i, ig, Category.assoc]

lemma square :
    ∃ c : (guests C).obj ((R).Y T) ⟶ (d.face D σ).Y,
      Epi c ∧ (small C S (s.here σ).val → IsIso c) ∧
      (d.box D σ).hom ≫ (d.face D σ).arrow =
        (guests C).map ((R).tailsY T t) ≫ c := by
  obtain ⟨c,epi,iso,e⟩ := cash D M (s.here σ)
  refine ⟨c,epi,iso,(d.tailG D σ).ι_ext fun v => ?_⟩
  have m : (d.face D σ).map v =
      (d.checkSlot D v).app σ ≫ (guests C).map (component R v) ≫ c := by
    change ((d.cut D).level v).mark.arrow.app σ ≫ ((coast D M).arrow v).app (s.here σ) =
      (_ ≫ _) ≫ _
    erw [← e]
    exact (Category.assoc ..).symm
  have l : (d.tailG D σ).ι v ≫ (guests C).map ((R).tailsY T t) =
      (guests C).map (((R).band v.val).jetι (t v)) ≫ (guests C).map (component R v) :=
    ((guests C).map_comp _ _).symm.trans
      ((congrArg (guests C).map (d.applies D σ v)).trans ((guests C).map_comp ..))
  exact walk (d.ι_box D σ v) ((d.face D σ).ι_arrow v) m l (d.unit_check D σ v)

lemma tailsSES (hi : (R).High (d.poleAt σ)) :
    IsSES ((guests C).map ((R).tailsRead T hi))
      ((guests C).map ((R).tailsY T t)) :=
  ((R).tails_high hi (d.supp _)).ses.map (guests C)

variable (hi : ∀ σ', (X D M (s.here σ')).High (d.poleAt σ'))
include hi

lemma epi : Epi (d.w D).arrow := by
  have ep (τ) : Epi ((d.w D).arrow.app τ) := by
    obtain ⟨c,h,_,sq⟩ := d.square D τ
    have := (d.tailsSES D τ (hi τ)).epi
    change Epi (d.face D τ).arrow
    exact epi_of_epi_fac sq
  exact NatTrans.epi_of_epi_app _

lemma aligned (short : small C S (s.here σ).val) :
    ∃ e : (d.kernelFaces D).obj σ ≅ (guests C).obj ((R).E (d.poleAt σ)),
      e.hom ≫ (guests C).map ((R).tailsRead T (hi σ)) ≫ (d.box D σ).hom =
        (kernel.ι (d.w D).arrow).app σ := by
  obtain ⟨c,_,i,sq⟩ := d.square D σ
  have := i short
  have := d.epi D hi
  have ses : IsSES ((kernel.ι (d.w D).arrow).app σ) (d.face D σ).arrow :=
    (IsSES.kernel (d.w D).arrow).app σ
  exact align (d.tailsSES D σ (hi σ)) ses
    (d.box D σ) c sq

omit hi in
private lemma finish {A : Type*} [Category* A]
    {E B B' Z U U' L T' : A}
    {e : Z ⟶ E} {i : E ⟶ B} {b : B ⟶ B'} {j : Z ⟶ B'}
    {p : B' ⟶ U'} {q : U' ⟶ L} {r : B ⟶ U} {u : U ⟶ U'} {v : U ⟶ L}
    {m : E ⟶ U} {g : E ⟶ T'} {x : T' ⟶ L}
    (eij : e ≫ i ≫ b = j)
    (bp : b ≫ p = r ≫ u)
    (uq : u ≫ q = v)
    (ir : i ≫ r = m)
    (gx : g ≫ x = m ≫ v) :
    e ≫ g ≫ x = j ≫ p ≫ q := by
  rw [gx, ← eij, Category.assoc, Category.assoc,
    ← Category.assoc b, bp, Category.assoc, uq, ← Category.assoc i, ir]

lemma inspect (short : small C S (s.here σ).val) :
    ∃ e : (d.kernelFaces D).obj σ ≅ (guests C).obj ((R).E (d.poleAt σ)),
      e.hom ≫ (guests C).map ((R).intoTotal (hi σ)) ≫
        (guests C).map ((R).expand v.val) = (d.pointer D v).app σ := by
  obtain ⟨e,h⟩ := d.aligned D σ hi short
  exact ⟨e, finish h (d.box_π D σ v) (d.unit_check D σ v)
    (((guests C).map_comp _ _).symm.trans
      (congrArg (guests C).map ((R).tailsRead_π T (hi σ) v)))
    (by rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ ((R).intoTotal_expand _ _ le_rfl))⟩

lemma inspect_at (short : small C S (s.here σ).val)
    (o) (ho : d.poleAt σ = o) (high : (R).High o) :
    ∃ e : (d.kernelFaces D).obj σ ≅ (guests C).obj ((R).E o),
      e.hom ≫ (guests C).map ((R).intoTotal high) ≫
        (guests C).map ((R).expand v.val) = (d.pointer D v).app σ := by
  subst o
  exact d.inspect D σ v hi short

end Scene.Plan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
