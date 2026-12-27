module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Slice

/-!
# Termwise injectives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land} {A B I : Box X}

namespace Inj

theorem of_retract (h : I.Inj) (j : A.raw I) (p : I.raw A) (hp : p.comp j = rid A) :
    A.Inj where
  extend d m t := by
    obtain ⟨s,e⟩ := h.extend d m (j.comp t)
    exact ⟨p.comp s, by rw [raw.comp_assoc,e,← raw.comp_assoc,hp,raw.rid_comp]⟩

theorem slice (h : I.Inj) (i) : (I.slice i).Inj :=
  h.of_retract _ _ sliceProj_sliceIn

theorem raise (h : I.Inj) (i) : (I.raise i).Inj :=
  h.of_retract _ _ (raiser_lower ..)

theorem of_deg
    (h : ∀ {A B : Box X} {u : A.raw B}, (A.raw B).Deg 0 u → u.Monic →
      ∀ {k} {t}, (A.raw I).Deg k t → ∃ s : B.raw I, s.comp u = t) : I.Inj where
  extend d m t := by
    induction t using DG.induction with
    | deg _ _ dt => exact h d m dt
    | add _ _ a b =>
      obtain ⟨r,rfl⟩ := a
      obtain ⟨s,rfl⟩ := b
      exact ⟨r+s, raw.add_comp ..⟩

theorem of_slice (h : ∀ i, (I.slice i).Inj) : I.Inj := by
  apply of_deg
  intro A B u d m k t dt
  choose s ds e using fun i : ℤ =>
    (h (i+k)).extend_deg d m (raw.deg_comp (I.deg_sliceProj _) dt)
  let v := fun i => (I.sliceIn _).comp (s i)
  have dv : ∀ i, (B.raw I).Deg k (v i) := fun i =>
    (raw.deg_comp (I.deg_sliceIn _) (ds i)).cast (by omega)
  refine ⟨splice v dv, raw.ext' fun x a => ?_⟩
  induction a using DG.induction with
  | deg i a da =>
    have du := (raw.deg_iff'.mp d x da).cast (add_zero _)
    change splice v dv x (u x a) = _
    rw [splice_apply _ _ _ _ du]
    change I.sliceIn _ x ((s i).comp u x a) = _
    rw [e i]
    exact raw.deg_iff'.mp dt x da
  | add a b h k => rw [map_add,map_add,h,k]

theorem split (h : A.Inj) {u : A.raw B} (d : (A.raw B).Deg 0 u) (m : u.Monic) :
    ∃ p : B.raw A, (B.raw A).Deg 0 p ∧ p.comp u = rid A :=
  h.extend_deg d m (closed_rid A).deg

end Inj

theorem inj_iff_slice : I.Inj ↔ ∀ i, (I.slice i).Inj :=
  ⟨Inj.slice, Inj.of_slice⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
