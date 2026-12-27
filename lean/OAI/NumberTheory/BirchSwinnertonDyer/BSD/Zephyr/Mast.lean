module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Air

/-!
# A new Alphabet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open _root_.CategoryTheory CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

open P3.Spec

variable {D : Plaza}

/-- Aligning the site definitionally. -/
abbrev align (L : Alphabet D) {S} (h : L.S = S) : Alphabet D where
  S := S
  F := by subst S; exact L.F
  full := by subst S; exact L.full
  faithful := by subst S; exact L.faithful
  reduced := by subst S; exact L.reduced
  onto := by subst S; exact L.onto
  lim := by subst S; exact L.lim
  colim := by subst S; exact L.colim
  entropy_zero := by subst S; exact L.entropy_zero
  entropy_iso := by subst S; exact L.entropy_iso
  entropy_exact := by subst S; exact L.entropy_exact
  q := by subst S; exact L.q
  ambient := by subst S; exact L.ambient
  cls := by subst S; exact L.cls
  kernel := by subst S; exact L.kernel
  coeff := by subst S; exact L.coeff
  pull := by subst S; exact L.pull
  locally := by subst S; exact L.locally
  group := by subst S; exact L.group
  readable := by subst S; exact L.readable
  entropy_group := by subst S; exact L.entropy_group
  meet := by subst S; exact L.meet

lemma align_eq (L : Alphabet D) {S} (h : L.S = S) : align L h = L := by
  subst S
  rfl

variable {P Q : Probe.{0}} [P.Saturated] [Q.Saturated]

structure Mast (D : Plaza) (P : Probe.{0}) [P.Saturated] where
  A : P.Stone
  label : Alphabet D
  eq : label.S = site A

namespace Mast
variable (m : Mast D P)

abbrev L : Alphabet D := align m.label m.eq

/-- Δ as reduced sheaves. -/
def deck : D.Δ ⥤ P.RAb where
  obj X := RAb.ofSheaf (m.L.F.obj X) (fun {U} h => m.L.reduced X U h)
  map f := PreAb.ofNat (m.L.F.map f).hom
  map_id _ := by rw [m.L.F.map_id]; rfl
  map_comp _ _ := by rw [Functor.map_comp]; rfl

instance : m.deck.IsEquivalence := by
  have : (m.deck ⋙ P.toSheaf).Full := m.L.full
  have : (m.deck ⋙ P.toSheaf).Faithful := m.L.faithful
  refine ⟨.of_comp _ P.toSheaf, .of_comp_faithful _ P.toSheaf, ⟨fun Y => ?_⟩⟩
  obtain ⟨X, ⟨e⟩⟩ := m.L.onto (P.toSheaf.obj Y) (fun _ => Y.reduced)
  exact ⟨X, ⟨P.toSheaf.preimageIso e⟩⟩

end Mast

def loud (S : TestSite) : S.Signal where
  bit _ := True
  full _ _ := trivial
  pull _ _ _ := trivial
  quiet _ _ := trivial
  closed _ _ := trivial

lemma read {S : TestSite} {p : S.Signal} (h : loud S ≤ p) {U A} (x : S.L U A) :
    p.read x := by
  classical
  intro u v e
  have := e (x.map fun a => decide (x u = a)) (h trivial)
  simpa [LocallyConstant.map_apply] using this

lemma read_loud {S : TestSite} {U A} (x : S.L U A) : (loud S).read x :=
  read (fun _ _ h => h) x

lemma info_zero {S : TestSite} (p : S.Signal) (A) : p.info (loud S) A = 0 :=
  nonpos_iff_eq_zero.mp (iSup_le fun U => iSup_le fun _ => iSup_le fun _ =>
    iInf_le_of_le U (iInf_le_of_le (𝟙 U)
      (iInf_le_of_le (read_loud _) (S.loss_iso (.refl U)).le)))

open scoped ZeroObject

variable (B : Q.Stone) (E : D.Δ ⥤ Q.RAb) [E.IsEquivalence]

lemma pen_zero (X) :
    (site B).entropy (Q.toSheaf.obj (E.obj X)) = 0 ↔ IsZero X := by
  rw [site_entropy, RAb.entropy_eq_zero]
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero] at *
    exact E.map_injective (by simpa using h)
  · exact fun h => E.map_isZero h

/-- With labels shut off—all bits quiet. -/
abbrev pen : Alphabet D where
  S := site B
  F := E ⋙ Q.toSheaf
  full := inferInstanceAs (E ⋙ Q.toSheaf).Full
  faithful := inferInstanceAs (E ⋙ Q.toSheaf).Faithful
  reduced X _ h := (E.obj X).reduced h
  onto Y h :=
    let Z := RAb.ofSheaf Y (fun {U} hu => h U hu)
    ⟨_, ⟨Q.toSheaf.mapIso (E.objObjPreimageIso Z)⟩⟩
  lim := inferInstanceAs (PreservesLimits (E ⋙ Q.toSheaf))
  colim := inferInstanceAs (PreservesColimits (E ⋙ Q.toSheaf))
  entropy_zero := pen_zero B E
  q := loud _
  ambient := (Functor.const _).obj 0
  cls _ := 0
  group _ _ := ⊤
  entropy_iso e := by
    simp only [CategoryTheory.Functor.comp_obj, site_entropy]
    exact RAb.entropy_iso (E.mapIso e)
  entropy_exact _ h := by
    simp only [CategoryTheory.Functor.comp_obj, site_entropy]
    exact RAb.entropy_exact (h.map_of_exact E)
  kernel _ _ _ := iff_of_true rfl (read_loud _)
  coeff _ _ _ := map_zero _
  pull _ _ _ _ _ := map_zero _
  locally _ _ _ :=
    ⟨⊤, (site B).J.top_mem _, fun _ _ _ => ⟨0,
      ((RAb.isZero_iff _).mp (E.map_isZero (isZero_zero _)) _).symm⟩⟩
  readable _ hp _ _ _ := iff_of_true (read hp _) ⟨0, map_zero _⟩
  entropy_group _ _ _ := by
    rw [info_zero]
    exact (pen_zero B E _).mpr (IsZero.of_mono (Subobject.arrow _) (isZero_zero _))
  meet _ _ _ _ := (inf_idem _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
