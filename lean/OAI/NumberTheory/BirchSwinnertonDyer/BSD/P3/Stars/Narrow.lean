module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Put

/-!
# Large joins narrow back to the short domain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat
variable {ℓ : ℝ} {bw : ι → ℝ}

namespace Thread

structure Within (t : Thread q) (p : Aster ι G → Prop) : Prop where
  piece i : p (t.piece i).val
  overlap i : p (t.overlap i).val

variable (t : Thread q)

def narrow (h : t.Within p) : Thread p where
  len := t.len
  rail := {
    piece := fun i => ⟨_,h.piece i⟩
    overlap := fun i => ⟨_,h.overlap i⟩
    left := fun i => homOfLE (leOfHom (t.rail.left i))
    right := fun i => homOfLE (leOfHom (t.rail.right i))
  }
  weave := {
    face := t.face
    root := t.root
    piece_face := t.weave.piece_face
    piece_root := t.weave.piece_root
    overlap_face := t.weave.overlap_face
    overlap_root := t.weave.overlap_root
    inter := t.weave.inter
    consecutive := t.weave.consecutive
  }

lemma narrow_relax (h : t.Within p) (l : p ≤ q) :
    (t.narrow h).relax l = t := rfl

lemma relax_injective (l : p ≤ q) : Function.Injective (fun u : Thread p => u.relax l) := by
  have k (u : Thread p) : (u.relax l).Within p :=
    ⟨fun i => (u.piece i).property,fun i => (u.overlap i).property⟩
  have e (u v : Thread q) (eq : u = v) (a : u.Within p) (b : v.Within p) :
      u.narrow a = v.narrow b := by cases eq; rfl
  exact fun _ _ eq => e _ _ eq (k _) (k _)

end Thread


omit [Group G] in
lemma Insertion.within (hp : Stage b ℓ p) {J} (e : Insertion b.Valid J)
    (h : e.Large ℓ bw) (a : p e.base) (s) (l : s ⊆ J) :
    p (e.base.put e.w s) := by
  rcases hp.cases with rfl|⟨ℓ',w,rfl⟩
  · exact e.good s l
  · exact ⟨e.good s l, Aster.put_leaves (P:=fun _ => ShortWind ℓ')
      a.2 (fun i hi => (h i (l hi)).1.1.mono w)⟩

namespace Tape

variable (hp : Stage b ℓ p) {A : Subtype p} {J : Finset ι}
variable (t : Tape (widen hp.valid A) J)

def narrow (h : t.Large ℓ bw) : Tape A J :=
  { t with
    good_piece := fun i => (t.piece i).within hp (h.piece i) A.property
    good_overlap := fun i => (t.overlap i).within hp (h.overlap i) A.property }

lemma within (h : t.Large ℓ bw) (s) : (t.thread s).Within p :=
  ⟨fun i => (((t.narrow hp h).thread s).piece i).property,
   fun i => (((t.narrow hp h).thread s).overlap i).property⟩

end Tape

variable [LinearOrder ι] {A B : Sample p}

namespace Join
variable (hp : Stage b ℓ p)
variable (j : Join (A.relax hp.valid) (B.relax hp.valid))

lemma within (h : j.Large ℓ bw) (y) : (j.art y).Within p := by
  induction y using casesMix with
  | source s =>
    rw [art_source]
    exact ⟨fun _ => (A.stars.obj s).property,fun _ => (A.stars.obj s).property⟩
  | row a s =>
    rw [art_row]
    exact Tape.within hp (A:=B.stars.obj a) (j.tape a) (h a) s

def narrow (h : j.Large ℓ bw) : Join A B where
  tape a := Tape.narrow hp (j.tape a) (h a)
  art y := (j.art y).narrow (j.within hp h y)
  art_source s := Thread.relax_injective hp.valid (j.art_source s)
  art_row a s := Thread.relax_injective hp.valid (j.art_row a s)
  mono _ _ l := (Thread.relax_le hp.valid).mp (j.mono l)

lemma relax_narrow (h : j.Large ℓ bw) :
    (j.narrow hp h).relax hp.valid = j := rfl

lemma large_narrow (h : j.Large ℓ bw) :
    (j.narrow hp h).Large ℓ bw :=
  fun a => ⟨(h a).piece, (h a).overlap⟩

lemma fade_narrow {j'} (h : j.Large ℓ bw) (h' : Large j' ℓ bw) (f : j.Fade j') :
    (j.narrow hp h).Fade (j'.narrow hp h') := by
  intro a s
  have g := f a s
  exact ⟨g.len,g.piece,g.overlap,g.left,g.right,g.patch⟩

end Join

variable {Y : Subtype q ⥤ C}
variable (hp : Habitat b p) (x : Subdivision Y) (h : p ≤ q)

omit [LinearOrder ι] in
lemma Reading.res_shrink {t u : Thread p} (r : Reading Y (t.relax h))
    (s : Reading Y (u.relax h)) (l : t ≤ u) :
    (r.shrink hp x h).res (s.shrink hp x h) l =
      r.res s ((Thread.relax_le h).mpr l) := by
  refine (s.shrink hp x h).hom_ext (fun i => ?_)
  rw [Reading.res_π]
  exact (r.res_π s ((Thread.relax_le h).mpr l) i).symm

namespace Join.View

variable {j : Join A B}
variable (R : j.View ((restrict h).obj Y)) (S : (j.relax h).View Y)

/-- Comparison after relaxing domain. -/
def enlarge : R.diagram ⟶ S.diagram where
  app y := (R.read y).res ((S.read y).shrink hp x h) le_rfl
  naturality y z f := by
    have l := j.mono (leOfHom f)
    change (R.read y).res (R.read z) l ≫ _ =
      _ ≫ (S.read y).res (S.read z) ((Thread.relax_le h).mpr l)
    erw [← Reading.res_shrink hp x h (l:=l),Reading.res_comp,Reading.res_comp]

variable [Preadditive C] [HasFiniteBiproducts C] (r : ℤ)

def up : R.cochain r ⟶ S.cochain r :=
  ((Mix.cell _ _).offset r).cochainMap (R.enlarge hp x h S)

lemma up_source : R.up hp x h S r ≫ S.source r = R.source r :=
  ((Mix.sourceMap _ _).offset r).pre_resWith (X:=R.diagram) (X':=S.diagram)
    R.sourceIso.hom S.sourceIso.hom (R.enlarge hp x h S) (fun s =>
      (R.read _).res_proj ((S.read _).shrink hp x h) le_rfl _
        ((Thread.le_const ..).mp (j.art_source s).le))

lemma up_target : R.up hp x h S r ≫ S.target r = R.target r :=
  ((Mix.targetMap _ _).offset r).pre_resWith (X:=R.diagram) (X':=S.diagram)
    R.targetIso.hom S.targetIso.hom (R.enlarge hp x h S) (fun s =>
      (R.read _).res_proj ((S.read _).shrink hp x h) le_rfl _
        ((Thread.le_const ..).mp (j.art_target s).le))

end Join.View

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
