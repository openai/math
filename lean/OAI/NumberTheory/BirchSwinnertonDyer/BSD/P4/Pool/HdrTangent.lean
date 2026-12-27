module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnQuot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotTaut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Descending the horizontal knot to the tangent part

`JetQuot` is a condition specifying horizontal tangent coordinates on an AQ
quotient. We give both the columns and a tight knot with the tangent factor,
reading them.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Module Log

variable {C : Context} {V : Primary} {X Y Z : Raw C.R.W.AQ}

/-- Native columns supplied. -/
abbrev Stereo (C : Context) (V : Primary) (X Y : Raw C.R.W.AQ) :=
  ∀ p : Nat.Primes, Columns ℚ_[p] (V.dR p) (X.toFinite p) (Y.toFinite p)

abbrev Stereo.j (d : Stereo C V X Y) : Native C V X Y := fun p => (d p).row

/-- Y surjects to Z, as in dR→tangent. Includes a choice of section.
No support conditions here. -/
structure JetQuot (d : Stereo C V X Y) (π : Y ⟶ Z) (σ : Z ⟶ Y) : Prop where
  spl : σ ≫ π = 𝟙 _
  kill p (v : V.fil p) : (d p).col v ≫ π.toFinite p = 0
  take (p : Nat.Primes) (u : Dual ℚ_[p] (V.tangent p)) :
    π.toFinite p ≫ σ.toFinite p ≫ (d p).row (u.comp (V.tan p)) =
      (d p).row (u.comp (V.tan p))

variable {d : Stereo C V X Y} {π : Y ⟶ Z} {σ : Z ⟶ Y}

namespace JetQuot

variable (h : JetQuot d π σ) (p : Nat.Primes)
include h

theorem exists_t :
    ∃ t : Columns ℚ_[p] (V.tangent p) (X.toFinite p) (Z.toFinite p),
      ∀ v, (d p).col v ≫ π.toFinite p = t.col (V.tan p v) :=
  (d p).exists_quot _ (V.tan_surjective p) _ (σ.toFinite p)
    (by unfold Proj.Hom.toFinite; rw [← Functor.map_comp,h.spl,CategoryTheory.Functor.map_id])
    (fun v hv => h.kill p ⟨v,by rwa [← V.ker_tan p, LinearMap.mem_ker]⟩)
    (h.take p)

def t : Columns ℚ_[p] (V.tangent p) (X.toFinite p) (Z.toFinite p) :=
  (h.exists_t p).choose

@[reassoc] theorem col_proj (v) :
    (d p).col v ≫ π.toFinite p = (h.t p).col (V.tan p v) :=
  (h.exists_t p).choose_spec v

@[reassoc] theorem proj_row (u) :
    π.toFinite p ≫ (h.t p).row u = (d p).row (u.comp (V.tan p)) :=
  (d p).col_ext fun v => by rw [h.col_proj_assoc, Columns.col_row, Columns.col_row]; rfl

end JetQuot

open Knot

/-- Explicit knot via the horizontal knot. -/
def tether (P : Pool C) (d : Stereo C V X Y) (π : Y ⟶ Z) (σ : Z ⟶ Y) :
    Knot X (P.J V).rational Z where
  hom := grid (𝟙 X) (P.incJ V).rational ≫ (P.hdr d.j).hom ≫ π
  inv := σ ≫ (P.hdr d.j).inv ≫ grid (𝟙 X) (P.projJ V).rational

variable (P : Pool C)

theorem rational_incJ_over (V : Primary) :
    (P.incJ V).rational.over (C.R.paletteAQ.live P.supp) :=
  fun _ _ => C.R.aAQ_mem_aqSupport.mpr ((shows_incJ C V).over P _ _)

theorem rational_projJ_over (V : Primary) :
    (P.projJ V).rational.over (C.R.paletteAQ.live P.supp) :=
  fun _ _ => C.R.aAQ_mem_aqSupport.mpr ((shows_projJ C V).over P _ _)

variable {P} {s : Set ℝ}

theorem HdrLaw.tether_over (m : P.HdrLaw d.j s)
    (hπ : π.over (C.R.paletteAQ.live s)) (hσ : σ.over (C.R.paletteAQ.live s)) :
    (P.tether d π σ).Over (C.R.paletteAQ.live (s ∪ P.supp)) := by
  have c := C.R.paletteAQ.live.crossUnion m.disjoint
  exact ⟨(grid_over (fun _ _ => c.left (m.src.id ..)) (fun _ _ => c.right (P.rational_incJ_over ..))).comp
    (m.over.hom.comp fun _ _ => c.left (hπ ..)),
    Proj.Hom.over.comp (fun _ _ => c.left (hσ ..)) (m.over.inv.comp <|
      grid_over (fun _ _ => c.left (m.src.id ..)) (fun _ _ => c.right (P.rational_projJ_over ..)))⟩

variable (P V) in
@[reassoc] theorem projJ_jetJ (p : Nat.Primes) (u) :
    (P.projJ V).finite p ≫ (P.jetJ V p).row u =
      (P.jetD V p).row (u.comp (V.tan p)) :=
  (P.jetD V p).col_ext fun v => by rw [P.jetD_projJ_assoc, Columns.col_row, Columns.col_row]; rfl

namespace JetQuot

variable (h : JetQuot d π σ) (m : P.HdrLaw d.j s)
include h m

private theorem taut {r : Z ⟶ Y} (hr : r ≫ π = 𝟙 _) (p : Nat.Primes) :
    ((P.tether d π r).push (C.R.af p)).Taut (waist _ _) (P.jetJ V p) (h.t p) := by
  have α : ((P.tether d π r).push (C.R.af p)).hom =
      grid (𝟙 _) ((P.incJ V).finite p) ≫ ((P.hdr d.j).push (C.R.af p)).hom ≫ π.toFinite p := by
    apply Proj.Hom.ext_matrix
    rw [hom_push,tether]
    simp only [Proj.Hom.matrix_comp, grid_matrix, Matrix.map_mul]
    rw [push_mkron]
    rfl
  have β : ((P.tether d π r).push (C.R.af p)).inv =
      r.toFinite p ≫ ((P.hdr d.j).push (C.R.af p)).inv ≫ grid (𝟙 _) ((P.projJ V).finite p) := by
    apply Proj.Hom.ext_matrix
    rw [inv_push,tether]
    simp only [Proj.Hom.matrix_comp, grid_matrix, Matrix.map_mul]
    rw [push_mkron]
    rfl
  have πr : r.toFinite p ≫ π.toFinite p = 𝟙 _ := by
    unfold Proj.Hom.toFinite
    rw [← Functor.map_comp,hr,CategoryTheory.Functor.map_id]
  have j : (P.incJ V).finite p ≫ (P.projJ V).finite p = 𝟙 _ := by
    let F := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)
    change F.map _ ≫ F.map _ = _
    rw [← F.map_comp, incJ_projJ, F.map_id]
    rfl
  have c := (C.R.paletteFPlus p).live.crossUnion m.disjoint
  have x := (m.src.toFinitePlus p).id
  constructor
  · intro u
    rw [α, Category.assoc, Category.assoc, h.proj_row]
    erw [m.hom_row, grid_comp_assoc _ _ c x ((P.jetD_over V p).row _), Category.id_comp,
      ← projJ_jetJ, ← Category.assoc ((P.incJ V).finite p), j, Category.id_comp]
  · intro u
    rw [Knot.map, β, Category.assoc, Category.assoc,
      grid_comp_assoc _ _ c x ((P.jetJ_over V p).row _), Category.id_comp, projJ_jetJ,
      ← Knot.map, m.read]
    unfold Stereo.j
    erw [← h.proj_row p u, ← Category.assoc, πr, Category.id_comp]
  · have o : (P.J V).rational.over (C.R.paletteAQ.live P.supp) :=
      fun _ _ => C.R.aAQ_mem_aqSupport.mpr (P.overJ ..)
    rw [β, Category.assoc, Category.assoc, grid_comp _ _ c x (o.toFinitePlus p).id,
      Category.id_comp, Category.comp_id]

private theorem tight_of {r : Z ⟶ Y} (hr : r ≫ π = 𝟙 _) :
    (P.tether d π r).Tight := by
  let p : Nat.Primes := default
  exact .of_push ((h.taut m hr p).tight ((simple_unit_finite C p).tight _)
    ((C.R.paletteFPlus p).live.crossUnion m.disjoint) (m.src.toFinitePlus p)
    (P.jetJ_over V p)) (C.R.af_injective p)

theorem tether_tight : (P.tether d π σ).Tight :=
  h.tight_of m h.spl

theorem tether_row (p u) :
    ((P.tether d π σ).push (C.R.af p)).map (waist _ _) (𝟙 _) ((P.jetJ V p).row u) =
      (h.t p).row u :=
  (h.taut m h.spl p).read u

theorem tether_col (p v) :
    (waist _ _).map ((P.tether d π σ).push (C.R.af p)) (𝟙 _) ((P.jetJ V p).col v) =
      (h.t p).col v :=
  (h.taut m h.spl p).col ((simple_unit_finite C p).tight _)
    ((C.R.paletteFPlus p).live.crossUnion m.disjoint) (m.src.toFinitePlus p)
    (P.jetJ_over V p) v

theorem tether_eq {r : Z ⟶ Y} (hr : r ≫ π = 𝟙 _) :
    P.tether d π σ = P.tether d π r :=
  (h.tether_tight m).ext (h.tight_of m hr) rfl

end JetQuot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
