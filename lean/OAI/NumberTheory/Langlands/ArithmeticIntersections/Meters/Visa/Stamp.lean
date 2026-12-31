module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Visa
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Cloth

/-!
# Single-story visas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Story Filter

namespace Visa

variable {D : Type} [Finite D]

@[instance_reducible] def heat (S : Shelf D) (M T : D → ℝ) : Visa S.flat where
  story := {
    P := Empty
    O := Empty
    H := D
    phys := Empty.elim
    box := Empty.elim
    heat := fun d => {
      lab := fun s => Lab.ofFinite (S.dec.drawer d s)
      M := M d
      T := T d
    }
  }
  see s := (S.dec.openAt s).trans {
    toFun := fun w => (fun i => i.elim, fun i => i.elim, w)
    invFun := fun w => w.2.2
    left_inv := fun _ => rfl
    right_inv := fun _ => Prod.ext (funext fun i => i.elim)
      (Prod.ext (funext fun i => i.elim) rfl)
  }

lemma bill_heat (S : Shelf D) (M T sch) :
    (heat S M T).story.bill sch = 0 := by
  simp [heat, bill, finsum_eq_sum_of_fintype]

lemma valid_heat (S : Shelf D) {M T} (h : 0 ≤ M) (k : 0 ≤ M + T) (sch E ε) :
    (heat S M T).story.Valid sch E haze.f ε := by
  refine ⟨fun i => i.elim, fun i => i.elim, fun d => ⟨h d, k d, ?_⟩⟩
  refine ⟨(S.dec.size d + 1)*2, ?_⟩
  filter_upwards [(S.dec.ok d).eventually (ge_mem_nhds (lt_add_one _))] with s hs
  rw [mul_assoc]
  exact (div_le_iff₀ (by have := scale_pos s; positivity)).mp hs

variable {X : ℕ → Type}

@[instance_reducible] def phys (r : Phys)
    (f : ∀ s, X s ≃ (r.copies.index s → r.r.lab)) :
    Visa X where
  story := {
    P := Unit
    O := Empty
    H := Empty
    phys := fun _ => r
    box := Empty.elim
    heat := Empty.elim
  }
  see s := (f s).trans {
    toFun := fun w => (fun _ => w, fun i => i.elim, fun i => i.elim)
    invFun := fun w => w.1 ()
    left_inv := fun _ => rfl
    right_inv := fun _ => Prod.ext rfl (Prod.ext (funext fun i => i.elim)
      (funext fun i => i.elim))
  }

@[instance_reducible] def box (r : Story.Box)
    (f : ∀ s, X s ≃ ((j : Fin r.J) → (r.copies j).index s → r.c.lab)) :
    Visa X where
  story := {
    P := Empty
    O := Unit
    H := Empty
    phys := Empty.elim
    box := fun _ => r
    heat := Empty.elim
  }
  see s := (f s).trans {
    toFun := fun w => (fun i => i.elim, fun _ => w, fun i => i.elim)
    invFun := fun w => w.2.1 ()
    left_inv := fun _ => rfl
    right_inv := fun _ => Prod.ext (funext fun i => i.elim)
      (Prod.ext rfl (funext fun i => i.elim))
  }

lemma bill_phys (r : Phys) (f sch) :
    (phys (X := X) r f).story.bill sch = r.bill := by simp [phys, bill, finsum_eq_sum_of_fintype]

lemma bill_box (r : Story.Box) (f sch) :
    (box (X := X) r f).story.bill sch = r.bill sch := by simp [box, bill, finsum_eq_sum_of_fintype]

lemma valid_phys {r : Phys} {l ε} (h : r.Valid l ε) (f sch E) :
    (phys (X := X) r f).story.Valid sch E l ε :=
  ⟨fun _ => h, fun i => i.elim, fun i => i.elim⟩

lemma valid_box {r : Story.Box} {sch E l} (h : r.Valid sch E l) (f ε) :
    (box (X := X) r f).story.Valid sch E l ε :=
  ⟨fun i => i.elim, fun _ => h, fun i => i.elim⟩

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]
variable (r : Epoch p N) (e : ℕ → Hopper p) [∀ s, Finite (X s)]

lemma show_heat (S : Shelf D) (M T u k) :
    (heat S M T).showAt r e u k = r.oven S (fun d => u * M d + k * T d) := by
  funext s
  rw [Epoch.oven, Epoch.weave_eq]
  simp only [showAt,word,Equiv.coe_trans,Function.comp_def,unpack]
  simp only [heat,iSup_of_empty, bot_sup_eq, Heat.ply]
  rfl

lemma show_phys (x : Phys) (f u k s) :
    (phys (X := X) x f).showAt r e u k s =
      ⨆ i, (x.ply (r.c s) r.ap (e s) s 0 u k).pull (fun w => f s w i) := by
  simp only [showAt,word,Equiv.coe_trans,Function.comp_def,unpack]
  simp only [phys,iSup_of_empty,sup_bot_eq,iSup_unique]
  rfl

lemma show_box (x : Story.Box) (f u k s) :
    (box (X := X) x f).showAt r e u k s =
      ⨆ j, ⨆ i, (x.ply (r.c s) r.ap (e s) s j 0 u k).pull (fun w => f s w j i) := by
  simp only [showAt,word,Equiv.coe_trans,Function.comp_def,unpack]
  simp only [box,iSup_of_empty,sup_bot_eq,bot_sup_eq,iSup_unique]
  rfl

end Visa

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
