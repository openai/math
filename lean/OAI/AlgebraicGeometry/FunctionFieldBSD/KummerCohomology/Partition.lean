module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Level
import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
public import OAI.NumberTheory.Transcendence.Deep.Et.Slice
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-!
# Cohomology across disjoint open pieces
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


variable {I : Type*}
section
variable {S : Site} (U : I → Sh S) (t : ∀ i, (U i).Hom (Sh.const _ Unit))

lemma partition_sections (d : ∀ p, Unique (Σ i, U i p)) (A : AbSh S) :
    Bijective (fun x : A.Sections => fun i => A.res (t i) x) := by
  let pt (p) : Σ i, U i p := (d p).default
  constructor
  · intro x y e
    refine Sheets.Hom.ext (funext fun p => funext fun _ => ?_)
    exact congrArg (fun a => a.app p (pt p).2) (congrFun e (pt p).1)
  · intro x
    let run (p) (w : Σ i, U i p) := (x w.1).app p w.2
    let y p := run p (pt p)
    have eqn {p} (i) (z : U i p) : (x i).app p z = y p :=
      congrArg (run p) ((d p).uniq ⟨i,z⟩)
    refine ⟨A.sheets.mkGlobal y ?_, funext fun i =>
      Sheets.Hom.ext (funext fun _ => funext fun z => (eqn i z).symm)⟩
    intro V
    refine A.sheets.locality fun p w => ?_
    obtain ⟨i,z⟩ := pt p
    obtain ⟨W,v,r,hr,-⟩ := (U i).sheets.exists_good z
    obtain ⟨_,a,f,g,h,-⟩ := S.refine_pair w v
    exact ⟨_,a,f,h, (A.sheets.res g ((x i).map hr)).congr (fun _ _ => eqn i _)⟩

lemma partition_H (d : ∀ p, Unique (Σ i, U i p)) (A : AbSh S) (j : ℤ) :
    Bijective (fun x : A.H j => fun i => A.resH (t i) j x) :=
  Cx.pi.bijective_H (fun i => (A.single 0).god.res (t i))
    (fun n => partition_sections U t d ((A.single 0).god.term n)) _

end

section
variable {S : Site} {T : I → Site} {A : AbSh S} {B : ∀ i, AbSh (T i)}

lemma partition_arrow
    (u : ∀ i, A.Arrow (B i)) {U : I → Sh S}
    (d : ∀ p, Unique (Σ i, U i p))
    (k : ∀ i, Sh.Piece (u i).base (U i) (Sh.const _ Unit))
    (hk : ∀ i, (k i).IsSlice)
    (hb : ∀ i x, Bijective ((u i).app x))
    (j : ℤ) : Bijective (fun x => fun i => (u i).H j x) := by
  let t (i) : (U i).Hom (Sh.const _ Unit) :=
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩
  have e i : (u i).H j = ((u i).HOn (k i) j).comp (A.resH (t i) j) :=
    (u i).HOn_post (k i) (t i) j
  simp_rw [e, AddMonoidHom.comp_apply]
  exact (Equiv.piCongrRight (fun i => Equiv.ofBijective _ ( (u i).bijective_HOn_of_slice
    (hk i) (fun x _ => hb i x) j))).bijective.comp (partition_H U t d A j)

end

variable {X Y : Scheme.{0}}

lemma unitsMap_bijective (f : X ⟶ Y) [StrictUniqueLift f] (x : X.GeomPt) :
    Bijective ((unitsMap f).app x) :=
  Units.map_bijective (f := (x.mapO f).toMonoidHom) (x.bijective_mapO f)

variable (U : I → X.Opens)

private lemma partition_unique (hd : ∀ x : X, ∃! i, x ∈ U i) (x : X.GeomPt) :
    Nonempty (Unique (Σ i, x.Lift (U i).ι)) := by
  have t (i) : Nonempty (x.Lift (U i).ι) ↔ x.center ∈ U i := by
    rw [x.nonempty_lift_iff, Scheme.Opens.range_ι]
    rfl
  obtain ⟨i,h,uniq⟩ := hd x.center
  obtain ⟨a⟩ := (t i).mpr h
  refine ⟨⟨⟨⟨i,a⟩⟩, ?_⟩⟩
  rintro ⟨j,b⟩
  obtain rfl := uniq j ((t j).mp ⟨b⟩)
  rw [Subsingleton.elim b a]
  rfl

lemma pullU_partition (hd : ∀ x : X, ∃! i, x ∈ U i) (j : ℤ) :
    Bijective (fun x i => pullU j (U i).ι x) :=
  partition_arrow (fun i => unitsMap (U i).ι)
    (fun x => (partition_unique U hd x).some)
    (fun i => EtSite.tautPiece (U i).ι) (fun i => EtSite.isSlice_tautPiece (U i).ι)
    (fun i => unitsMap_bijective (U i).ι) j

lemma pull_partition (hd : ∀ x : X, ∃! i, x ∈ U i) {n} (h : Good n X) (j : ℤ) :
    Bijective (fun x i => pull n j (U i).ι x) :=
  partition_arrow (fun i => muMap n (U i).ι)
    (fun x => (partition_unique U hd x).some)
    (fun i => EtSite.tautPiece (U i).ι) (fun i => EtSite.isSlice_tautPiece (U i).ι)
    (fun i => muMap_bijective h (U i).ι) j

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
