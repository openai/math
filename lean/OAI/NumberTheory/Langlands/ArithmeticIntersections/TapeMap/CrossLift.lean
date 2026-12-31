module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.Cells
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases
import OAI.NumberTheory.Langlands.AF.Carries.CarriesDesc

import OAI.NumberTheory.Langlands.AFExact

/-!
# Lift crossings from lift of tape raw data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open scoped Ac
open Arith

section

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}
variable (he : F.Exact) (hf : F.Faithful)
variable {X Y Z : C} {X' Y' Z' : D}
variable {i : IsoA (F X) X'} {j : IsoA (F Y) Y'} {k : IsoA (F Z) Z'}

include he hf

private theorem descendRight
    {f : Mor X Y} {f' : Mor X' Y'} {g : Mor X Z} {g' : Mor X' Z'}
    (p : F.Carries i j f f') (q : F.Carries i k g g') (e : f'.Epic)
    {v : Mor Y' Z'} (h : f' ≫ₐ v = g') : ∃ u, F.Carries j k u v := by
  have ef : (F.map f).Epic := by
    rw [show F.map f = i.hom ≫ₐ f' ≫ₐ j.inv from ?_]
    · exact i.hom_isIso.epic.seq (e.seq j.inv_isIso.epic)
    · rw [← Mor.seq_assoc, ← p.comm, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  obtain ⟨u,hu⟩ := (p.desc_exists_iff q he hf (hf.of_map_epic ef) e).mpr ⟨_,h⟩
  exact ⟨u, p.desc q ef hu h⟩

omit he in
private theorem descendLeft
    {f : Mor Y Z} {f' : Mor Y' Z'} {g : Mor X Z} {g' : Mor X' Z'}
    (p : F.Carries j k f f') (q : F.Carries i k g g') (e : f'.IsIso)
    {v : Mor X' Y'} (h : v ≫ₐ f' = g') : ∃ u, F.Carries i j u v := by
  have ef := (p.isIso_iff hf).mp e
  have pf : F.Carries k j ef.iso.inv e.iso.inv := AF.Carries.inv p
  have ev : g' ≫ₐ e.iso.inv = v := by
    rw [← h, Mor.seq_assoc]
    exact (congrArg (v ≫ₐ ·) e.iso.hom_inv).trans (Mor.seq_aid _)
  exact ⟨_, ev ▸ q.seq pf⟩

end

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
variable {L} {u : Tape Q L}

/-- Access to crossing via high width. -/
def Accessible (u : Tape Q L) : Prop :=
  ∀ p ∈ u.uses, ∀ B C z a b,
    ∃ q ∈ u.uses, ∃ y, z ≤ y ∧ 0 ≤ y ∧
      ((Q.reduce p a b).map (u.ev B y)).Epic ∧
      ((Q.reduce p a b).map (u.radS q C z y)).IsIso

/-- No extra tokens needed to capture crossings: the comparison is forced
by evaluation at high width (cancel epi), then radix (cancel iso). -/
theorem exists_cross_lift (h : u.Valid) (ha : Accessible u)
    (T : ℝ → R.C) (X : Box L → ℝ → R.C)
    (i : ∀ y, IsoA (m.c (T y)) (u.T y).obj)
    (j : ∀ B y, IsoA (m.c (X B y)) (u.S B y).obj)
    (ev : ∀ B y, ∃ f, m.c.Carries (i y) (j B y) f (u.ev B y))
    (rad : ∀ q B z y, ∃ f, m.c.Carries (j B z) (j B y) f (u.radS q B z y))
    (red : ∀ p ∈ u.uses, Reduct m.toAddMap (P.place p) (Q.place p)) :
    ∃ cross : ∀ p B C z a b, Mor (P.reduce p a b (X B z)) (P.reduce p a b (X C z)),
      ∀ p B C z a b (hp : p ∈ u.uses) k, Cross p k B C a b →
        m.c.Carries ((red p hp).cmp a b (j B z)) ((red p hp).cmp a b (j C z))
          (cross p B C z a b) (u.cross p B C z a b) := by
  have aux (p B C z a b) : ∃ f, ∀ hp k, Cross p k B C a b →
      m.c.Carries ((red p hp).cmp a b (j B z)) ((red p hp).cmp a b (j C z))
        f (u.cross p B C z a b) := by
    by_cases hz : p ∈ u.uses ∧ ∃ k, Cross p k B C a b
    · obtain ⟨hp,k,hk⟩ := hz
      obtain ⟨q,hq,y,hzy,hy,he,hi⟩ := ha p hp B C z a b
      let e := red p hp
      obtain ⟨_,cu⟩ := ev B y
      obtain ⟨_,cv⟩ := ev C y
      obtain ⟨_,cl⟩ := rad q B z y
      obtain ⟨_,cr⟩ := rad q C z y
      obtain ⟨_,cg⟩ := descendRight m.exactC m.faithfulC (e.carries a b cu)
        (e.carries a b cv) he (h.ev_cross hp hk hy)
      obtain ⟨f,cf⟩ := descendLeft m.faithfulC (e.carries a b cr)
        ((e.carries a b cl).seq cg) hi (h.radS_cross hp hq hk hzy).symm
      exact ⟨f, fun _ _ _ => cf⟩
    · exact ⟨0, fun hp k hk => (hz ⟨hp,k,hk⟩).elim⟩
  choose f hf using aux
  exact ⟨f,hf⟩

variable {G : Type} [MeasurableSpace G]

/-- Logical lifting criterion for raw tape data, independent of the crossing field. -/
structure LiftData (m : Map R S) (u : Tape Q L) (l' : u.Label G) where
  T : ℝ → R.Bundle
  S : Box L → ℝ → R.Bundle
  i (y) : IsoA (m.c (T y).obj) (u.T y).obj
  j (B y) : IsoA (m.c (S B y).obj) (u.S B y).obj
  ev (B y) : ∃ f, m.c.Carries (i y) (j B y) f (u.ev B y)
  res (B C y) : ∃ f, m.c.Carries (j B y) (j C y) f (u.res B C y)
  radT (p z y) : ∃ f, m.c.Carries (i z) (i y) f (u.radT p z y)
  radS (p B z y) : ∃ f, m.c.Carries (j B z) (j B y) f (u.radS p B z y)
  cell (B y s) : MeasurableSet s → ∃ X,
    l'.cell B y s = m.subCmp (S B y) (u.S B y) (j B y) X

theorem LiftData.exists_change {l' : u.Label G} (d : LiftData m u l')
    (hm : m.Matches P Q u.uses) (h : u.Valid) (ha : Accessible u) :
    ∃ (t : Tape P L) (l : t.Label G) (x : Change m.toAddMap 1 t u), x.Cells l l' := by
  choose ev he using d.ev
  choose res hr using d.res
  choose rt ht using d.radT
  choose rs hs using d.radS
  choose! cell hc using d.cell
  obtain ⟨cross,hcross⟩ := exists_cross_lift (P := P) (m := m) h ha
    (fun y => (d.T y).obj) (fun B y => (d.S B y).obj)
    d.i d.j d.ev d.radS (fun _ hp => Reduct.map (hm.eq hp))
  let t : Tape P L :=
    { uses := u.uses
      mult := u.mult
      T := d.T
      S := d.S
      ev := ev
      res := res
      radT := rt
      radS := rs
      cross := cross }
  let x : Change m.toAddMap 1 t u :=
    { scales := m.dilates
      uses := rfl
      mult := (one_mul _).symm
      i := d.i
      j := d.j
      ev := he _ _
      res := hr _ _ _
      radT := ht _ _ _
      radS := hs _ _ _ _
      red := fun hp => Reduct.map (hm.eq hp)
      cross := fun hp _ _ _ _ _ _ h => hcross _ _ _ _ _ _ hp _ h }
  exact ⟨t,⟨cell⟩,x,hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
