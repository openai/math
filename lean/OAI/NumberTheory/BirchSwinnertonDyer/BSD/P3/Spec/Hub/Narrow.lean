module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Stations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Rows.Narrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plain.Plain

/-!
# Face sections at shorter horizons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open Stars
section
variable {C : Type 1} [LargeCategory C] {G : Type} [Group G]
  {p q r : Aster ℝ G → Prop}
  {A : Type} [Preorder A] {V : A → C}
  {X : Subtype p ⥤ C}

private abbrev cutLens (L : Lens X V) (le : r ≤ p)
    {t : A → Prop} (h : ∀ a, t a ↔ r (L.e a).val) :
    Lens ((restrict le).obj X) (fun a : Subtype t => V a.val) where
  e a := ⟨(L.e a.val).val, (h _).mp a.prop⟩
  le := L.le
  onto := by
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := L.onto ⟨b, le _ hb⟩
    refine ⟨⟨a, (h a).mpr (by rw [ha]; exact hb)⟩, Subtype.ext ?_⟩
    exact congrArg (fun x : Subtype p => x.val) ha
  res h := L.res h
  pad a := L.pad a.val
  trim a := L.trim a.val
  cut a := L.cut _
  formula h := L.formula h

private theorem alsoFace [Abelian C] [HasFiniteBiproducts C]
    {J : Finset ℝ} {Y : Subtype q ⥤ C} {b b' b''}
    (hp : Domain b p) (hq : Domain b' q) (hJ : ↑J ⊆ b.axes)
    (le : p ≤ q) (L : Lens ((restrict le).obj Y) V)
    (x : FaceLimit Y) (hY : Subdivision Y)
    (hr : Domain b'' r) (rp : r ≤ p) (hrJ : ↑J ⊆ b''.axes)
    {t : A → Prop} (h : ∀ a, t a ↔ r (L.e a).val) :
    (rowsFace hp hq hJ le L x hY).Also t (fun a => (L.e a).val.root) := by
  let K := cutLens L rp h
  let rq := rp.trans le
  let c := x.toFaceCone.reduce rq
  have here (s : Faces J) : (c.here s.val).Represents :=
    (x.toFaceCone.represents_reduce_iff hr hq rq hY s.val
      (fun _ _ k => hrJ (s.prop.1 k))).mpr (x.complete.here _)
  have hz := hY.restrict rq
  exact
    { over s := K.cone _ (ofRepresents _
        ((c.represents_over_iff hr hz s.val s.prop.2).mpr (here s)))
      here s := K.cone _ (ofRepresents _ (here s))
      fixed s i hi := K.cone _ (ofRepresents _
        ((c.represents_fixed_iff hr hz s.val i hi).mpr (here s))) }
end

open Raw

theorem rows_narrow {C : P4.Context} {I J : Finset ℝ} {S : Finset Nat.Primes}
    (D : Sheet C) (live : ↑I ⊆ C.model.axes) {n : Node} (e : .glob S ≤ n)
    (X : Station n) (h : J ⊆ I) :
    (rows D live e X h).Narrow := by
  intro ℓ pos k
  let b := (Node.glob S).base ↑I
  constructor
  · refine alsoFace _ _ _ _ _ _ _ (.short b pos) (b.short_le k) h (fun a => ?_)
    exact ⟨fun v => ⟨(insertTool a).prop.valid,v⟩, fun v => v.2⟩
  · refine alsoFace _ _ _ _ _ _ _ (.short (Plain.base I) pos) (Plain.ok le_rfl k) h
      (fun _ => Plain.short_iff.symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
