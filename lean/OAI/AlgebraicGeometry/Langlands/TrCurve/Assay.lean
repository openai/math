module
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Mark
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Extension
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon

/-!
Constructing exact tests by markings.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG.Space

variable {U X Y : Spc} {ℓ : ℕ} {j : U ⟶ X} {c : Clock etale Y}
  {g : X ⟶ Y} {h : etale.Embedded j}

structure Assay (ℓ : ℕ) (c : Clock etale Y) (g : X ⟶ Y) (h : etale.Embedded j) where
  ribbon : Ribbon ℓ j (pb.fst g c.p.x)
  finite (A : Entry ℓ etale U) :
    Finite (((A.F.extend h).pull (pb.fst g c.p.x)).H 1)
  zero (A : Entry ℓ etale U) :
    Subsingleton (((A.F.extend h).pull (pb.fst g c.p.x)).H 0)

lemma Entry.extend_finite (A : Entry ℓ etale U) (h : etale.Embedded j) (p) :
    Finite ((A.F.extend h).pt p) := by
  by_cases hp : p.Hit j
  · obtain ⟨q,rfl⟩ := hp
    have := A.lisse.finite q
    exact Finite.of_injective _ (A.F.bijective_unextend h q).1
  · have := A.F.supported_extend h p hp; infer_instance

lemma Entry.torsion (A : Entry ℓ etale U) (h : etale.Embedded j) :
    Ribbon.Torsion (A.F.extend h) ℓ :=
  ⟨_, A.small.extend h⟩

namespace Assay
variable (D : Assay ℓ c g h) {A B F : Entry ℓ etale U}

def mark (A : Entry ℓ etale U) : Mark where
  C := ((A.F.extend h).pull (pb.fst g c.p.x)).R
  M := D.ribbon.V (A.F.extend h)
  z := .mk' (fun x => (D.ribbon.cycle _ (A.torsion h) x).val)
    (fun x y => congrArg Subtype.val (map_add _ x y))
  dz x := (D.ribbon.cycle _ (A.torsion h) x).property

lemma sharp (A : Entry ℓ etale U) : (D.mark A).Sharp where
  zero := D.zero A
  two := D.ribbon.onto _ (A.torsion h)
    (A.lisse.of_bijective _ (A.F.bijective_unextend h))

def map (f : A.F.Hom B.F) : (D.mark A).Hom (D.mark B) where
  s := D.ribbon.map (f.extend h)
  f := ((f.extend h).pull (pb.fst g c.p.x)).R
  comm x := congrArg Subtype.val (D.ribbon.cycle_nat _ _ _ x).symm

def op (A : Entry ℓ etale U) : (D.mark A).Hom (D.mark A) where
  s := D.ribbon.op (c.spin_fst g) _ (A.torsion h)
  f := ((A.F.extend h).pull (pb.fst g c.p.x)).pullR (c.spin g)
  comm x := by
    have e := D.ribbon.cycle_op (c.spin_fst g) _ (A.torsion h) x
    erw [show (A.F.extend h).move (c.spin_fst g) =
      ((A.F.extend h).pull (pb.fst g c.p.x)).id from rfl, Sh.id_R] at e
    exact congrArg Subtype.val e.symm

lemma map_id (A : Entry ℓ etale U) : D.map A.F.id = (D.mark A).id := by
  apply Mark.Hom.ext <;> dsimp only [map]
  · rw [Sh.id_extend, D.ribbon.map_id]
    rfl
  · rw [Sh.id_extend]
    exact Sh.id_R

lemma map_comp (f : B.F.Hom F.F) (e : A.F.Hom B.F) :
    D.map (f.comp e) = (D.map f).comp (D.map e) := by
  apply Mark.Hom.ext <;> dsimp only [map]
  · rw [Sh.Hom.comp_extend, D.ribbon.map_comp]
    rfl
  · rw [Sh.Hom.comp_extend]
    exact Sh.Hom.comp_R ((f.extend h).pull _) ((e.extend h).pull _)

lemma map_add (f e : A.F.Hom B.F) :
    D.map (f + e) = D.map f + D.map e := by
  apply Mark.Hom.ext <;> dsimp only [map]
  · rw [Sh.Hom.add_extend, _root_.map_add]
    rfl
  · rw [Sh.Hom.add_extend]
    exact Sh.Hom.add_R ((f.extend h).pull _) ((e.extend h).pull _)

lemma natural (f : A.F.Hom B.F) :
    (D.op B).comp (D.map f) = (D.map f).comp (D.op A) := by
  apply Mark.Hom.ext
  · exact AddMonoidHom.ext fun x => D.ribbon.op_nat _ _ _ _ x
  · ext i x
    exact ((f.extend h).pull (pb.fst g c.p.x)).pullR (c.spin g) i x

def M : Test ℓ etale U where
  V A := (D.mark A).M
  finite A := D.ribbon.finite (A.extend_finite h)
  map f := (D.map f).s
  id A := congrArg Mark.Hom.s (D.map_id A)
  add f e := congrArg Mark.Hom.s (D.map_add f e)
  comp f e := congrArg Mark.Hom.s (D.map_comp f e)
  exact _ _ s :=
    ⟨D.ribbon.map_inj (fun p => (s.extend h p).inj),
     D.ribbon.map_exact (fun p => (s.extend h p).exact),
     D.ribbon.map_surj (fun p => (s.extend h p).surj)⟩
  op A := (D.op A).s
  natural f x := congrArg (fun t => t.s x) (D.natural f)

def E : Test ℓ etale U where
  V A := (D.mark A).E
  finite A :=
    haveI : Finite (D.mark A).M := D.M.finite A
    haveI : Finite ((D.mark A).C.H 1) := D.finite A
    (D.mark A).finite
  map f := (D.map f).map
  id A := by rw [map_id, Mark.Hom.map_id]
  add f e := by rw [map_add, Mark.Hom.map_add]
  comp f e := by rw [map_comp, Mark.Hom.map_comp]
  exact f e s := Mark.shortExact (D.sharp _) (D.sharp _) _ _
    (D.M.exact f e s) ((s.extend h).pullSES _).R
  op A := (D.op A).map
  natural f x := by
    have eq := congrArg Mark.Hom.map (D.natural f)
    rw [Mark.Hom.map_comp,Mark.Hom.map_comp] at eq
    exact DFunLike.congr_fun eq x

variable {L : Adic ℓ etale U}

abbrev Co (c : Clock etale Y) (g : X ⟶ Y) (h : etale.Embedded j)
    (L : Adic ℓ etale U) (i : ℕ) :=
  ((L.extend h).pull (pb.fst g c.p.x)).H i

def insert (l : Liss L) : (Co c g h L 1).Hom (D.E.tower l) where
  app n := (D.mark (l.level n)).insert
  comm n x := (D.map (l.step n)).insert x

def record (l : Liss L) : (D.E.tower l).Hom (D.M.tower l) where
  app n := (D.mark (l.level n)).record
  comm n x := ((D.map (l.step n)).record x).symm


def send (l : Liss L) : (D.M.tower l).Hom (Co c g h L 2) where
  app n := (D.mark (l.level n)).mark
  comm n x := (D.map (l.step n)).mark x

variable [Fact ℓ.Prime]

lemma trace (l : Liss L) (path : etale.PathBase U)
    {p : etale.Pt U} (s : (L.pt p).Sound)
    (bc : c.FiberOK g (L.extend h)) (a : L.Hom L) :
    c.globalTrace g _ (a.extend h) =
      ratTrace (D.M.twist l a) - ratTrace (D.E.twist l a) := by
  let t := c.fiberAction g _ (a.extend h)
  have hin : (D.insert l).comp (t 1) = (D.E.twist l a).comp (D.insert l) := by
    ext n x
    have o := ((D.op (l.level n)).insert x).symm
    exact ((D.map (l.app a n)).insert _).symm.trans
      (congrArg (D.map (l.app a n)).map o)
  have hmid : (D.record l).comp (D.E.twist l a) =
      (D.M.twist l a).comp (D.record l) := by
    ext n x
    exact ((D.map (l.app a n)).record _).trans
      (congrArg (D.map (l.app a n)).s ((D.op (l.level n)).record x))
  have hout : (D.send l).comp (D.M.twist l a) = (t 2).comp (D.send l) := by
    ext n x
    exact ((D.map (l.app a n)).mark _).symm.trans
      (congrArg ((D.map (l.app a n)).f.H 2) ((D.op (l.level n)).mark x).symm)
  have hs := D.M.sound l path s
  have hs' := D.E.sound l path s
  have := hs.fg.Q
  have := hs'.fg.Q
  have hz : Subsingleton (Co c g h L 0).Q := by
    rw [Tower.Q_zero_iff]
    intro x
    have : x = 0 := Tower.lim.ext' fun n => (D.zero (l.level n)).allEq _ _
    rw [this,map_zero]
  have zero : ratTrace (t 0) = 0 := by
    rw [ratTrace, show (t 0).Q = 0 from LinearMap.ext fun _ => hz.allEq _ _, map_zero]
  have tt := (link_Q hin).trace_add (link_Q hmid) (Tower.Exact.Q
    (fun n => (D.mark (l.level n)).exact_insert)
    (fun n => D.finite (l.level n)))
  rw [(link_Q hin).tr_of_injective (Tower.Hom.Injective.Q
    fun n => (D.mark (l.level n)).injective_insert)] at tt
  have uu := (link_Q hmid).trace_add (link_Q hout) (Tower.Exact.Q
    (fun n => (D.mark (l.level n)).exact_record)
    hs'.finiteLevels)
  rw [(link_Q hout).tr_of_surjective (Tower.Hom.Surjective.Q
    (fun n => (D.sharp (l.level n)).two) hs.finiteLevels)] at uu
  rw [Clock.globalTrace]
  simp only [c.fiber_eq g bc]
  rw [zero]
  unfold ratTrace
  rw [tt,uu]
  abel

variable [IsIso c.turn.σ] [Finite (c.Fixed g)]

lemma iff_test (l : Liss L) (path : etale.PathBase U)
    {p : etale.Pt U} (s : (L.pt p).Sound)
    (bc : c.FiberOK g (L.extend h))
    (fg : ∀ q, ((L.extend h).pt q).FG)
    (a : L.Hom L) :
    c.OpenEquation g h L a ↔ c.TestEquation (j ≫ g) D.M D.E l a := by
  rw [c.open_equation g h fg, D.trace l path s bc, Clock.TestEquation]

include D

theorem test (path : etale.PathBase U) (path' : etale.PathBase (pb (j ≫ g) c.p.x))
    (hc : c.Arithmetic) (side : etale.Embedded (c.side g j))
    (z : etale.Pt (pb (j ≫ g) c.p.x))
    (bc : ∀ A : Adic ℓ etale U, c.FiberOK g (A.extend h))
    (fg : ∀ (A : Adic ℓ etale U), Liss A →
      (A.pt (z.map (pb.fst _ _))).Sound → ∀ q, ((A.extend h).pt q).FG)
    (ok : ∀ {I : Type 1} [Finite I]
      (C : Carousel (z.map (pb.fst _ _)) I),
      c.OpenEquation g h (Permutation path C ℓ) (Permutation path C ℓ).id)
    (l : Liss L) (s : (L.pt (z.map (pb.fst _ _))).Sound) (a : L.Hom L) :
    c.OpenEquation g h L a := by
  have := c.finite_embedded g h
  rw [D.iff_test l path s (bc _) (fg _ l s)]
  refine Clock.test_permutations _ _ _ _ path ?_ l s a
  intro I _ C k hk
  obtain ⟨C',⟨t⟩⟩ := twist_permutation hc path path' z C k hk ℓ
  have l' := permutation_lisse path C ℓ
  have s' := permutation_sound path C ℓ (z.map (pb.fst _ _))
  rw [← D.iff_test l' path s' (bc _) (fg _ l' s'),
    c.twist_open g h side t (bc _) (bc _)]
  exact ok C'

end Assay
end OAI.AlgebraicGeometry.Langlands.TrCurve
