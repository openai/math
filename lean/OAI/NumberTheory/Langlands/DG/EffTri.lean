module

public import OAI.NumberTheory.Langlands.DG.Eff
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.Thick
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Effaceability in triangles.
-/

namespace cpx

open _root_.CategoryTheory Limits

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {A B T : (cpx C).Obj} {k : ℤ}

theorem eff_isZero (h : IsZero A) : Eff A k :=
  fun x _ => ⟨x,𝟙 x,inferInstance,h.eq_of_tgt _ _⟩

theorem eff_shift {n} (s : (cpx C).Shift A n) : Eff s.obj k ↔ Eff A (k-n) := by
  rw [← eff_sh n (k := k)]
  let e := s.iso (tw.shift A n)
  exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

theorem eff_susp (s : (cpx C).triCat.susp A B) : Eff B k ↔ Eff A (k-1) := by
  rw [← eff_shift (tw.shift A 1)]
  obtain ⟨e⟩ := s.iso (tw.shift A 1).susp
  change B ≅ (tw.shift A 1).obj at e
  exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

theorem eff_ext (t : (cpx C).triCat.ext A B T) (a : Eff A k) (b : Eff T k) :
    Eff B k := by
  obtain ⟨i,p,t⟩ := t
  intro x f
  obtain ⟨y,g,eg,hg⟩ := b x (f ≫ p)
  rw [← Category.assoc] at hg
  obtain ⟨u,hu⟩ := t.lift hg
  obtain ⟨z,s,es,hs⟩ := a y u
  refine ⟨z,s ≫ g,inferInstance,?_⟩
  rw [Functor.map_comp,Category.assoc,← hu,← Category.assoc,hs,zero_comp]

theorem acyclic_susp (s : (cpx C).triCat.susp A B) : Acyclic B ↔ Acyclic A := by
  constructor
  · intro h k
    simpa only [add_sub_cancel_right] using (eff_susp s).mp (h (k+1))
  · intro h k
    exact (eff_susp s).mpr (h _)

/-- Acyclicity is thick. -/
theorem thick_acyclic : (cpx C).triCat.Thick Acyclic where
  toStable := .of_susp (fun _ => eff_isZero (isZero_zero _)) acyclic_susp
    (fun t a b k => eff_ext t (a k) (b k))
  retract := by
    change ∀ {A B : (cpx C).Obj}, Retract A B → Acyclic B → Acyclic A
    exact fun r h k => (h k).of_retract r.i r.r r.retract

theorem eff_iff_of_acyclic (t : (cpx C).triCat.ext A B T) (h : Acyclic T) :
    Eff A k ↔ Eff B k := by
  refine ⟨fun a => eff_ext t a (h k), fun b => ?_⟩
  obtain ⟨S,s⟩ := (cpx C).triCat.exists_loop T
  exact eff_ext (t.rot' s) ((acyclic_susp s).mp h k) b

end cpx
end OAI.NumberTheory.Langlands.DG
