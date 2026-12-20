module

public import OAI.NumberTheory.BSD.C06.Match.Wire
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Minimizing cylinder discrepancy

An auxiliary argument for quantitative descent, in the neutral Stage.
We remember two numbers: discrepancy and length. We minimize length
subject to minimizing discrepancy. By submodularity this ensures agreement
after any two placements of a spectator, ready to use the matching extension
with trivial conditioning.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Match

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.Full]
variable {A B X Y : C.Obj}

@[expose] def cost (W : (X ⊗ₒ Y).Cut) (V : (B ⊗ₒ X).Cut) :=
  dist (V.edge12 Y) (W.edge23 B)

variable (W : (X ⊗ₒ Y).Cut) (V : (B ⊗ₒ X).Cut)


omit [C.Tensor] in
private theorem dist_iso (e : X ≅ₒ Y) (u v : X.Cut) :
    dist (e.hom.map u) (e.hom.map v) = dist u v := by
  apply (e.hom.dist_map_le ..).antisymm
  simpa using e.symm.hom.dist_map_le (e.hom.map u) (e.hom.map v)

private theorem cost_assoc : cost W V =
    dist ((B.assoc X Y).hom.map (V ⊗ₛ ⊤)) (⊤ ⊗ₛ W) := by
  rw [cost, Cut.edge12, Cut.edge23, ← dist_iso (B.assoc X Y), Iso.hom_symm_map]

theorem cost_braid :
    cost W ((X.braid Y).hom.map W) = W.scatter := by
  rw [cost, Cut.scatter, Cut.edge13, ← dist_iso ((Y.braid X).tens (.refl Y))]
  simp [Cut.edge12]
  rw [← Hom.comp_map, braid_braid, Hom.id_map]

private theorem cost_iso (e : B ≅ₒ A) :
    cost W ((e.tens (.refl X)).hom.map V) = cost W V := by
  rw [cost_assoc, cost_assoc, ← dist_iso (e.tens (.refl (X ⊗ₒ Y)))]
  have t := congrArg (·.map (V ⊗ₛ ⊤)) (assoc_nat e.hom X.id Y.id)
  simp [Hom.comp_map] at t
  simp [t]

omit [C.Full] in
private theorem pent (A : C.Obj) :
    (A.assoc B (X ⊗ₒ Y)).hom.map
        (((A ⊗ₒ B).assoc X Y).hom.map (V.edge23 A ⊗ₛ ⊤)) =
      ⊤ ⊗ₛ (B.assoc X Y).hom.map (V ⊗ₛ ⊤) := by
  rw [← Hom.comp_map, ← pentagon]
  simp [Hom.comp_map, Cut.edge23]

variable [C.TensorVol] [C.TensorFlat]

private theorem dist_top_tens (u v : B.Cut) :
    dist ((⊤ : A.Cut) ⊗ₛ u) (⊤ ⊗ₛ v) = A.vol * dist u v := by
  simp only [dist_eq_d1, d1_eq_sub, ← Cut.tens_sup, ← Cut.tens_inf, Cut.len_top_tens, mul_sub]

theorem cost_edge23 (A : C.Obj) : cost W (V.edge23 A) = A.vol * cost W V := by
  rw [cost_assoc, cost_assoc, ← dist_iso (A.assoc B (X ⊗ₒ Y)),
    pent, map_assoc_top_tens, dist_top_tens]


theorem cost_edge13 (A : C.Obj) : cost W (V.edge13 A) = A.vol * cost W V :=
  (cost_iso W (V.edge23 A) (A.braid B)).trans (cost_edge23 W V A)

omit [C.TensorVol] in
private theorem cost_submod (V' : (B ⊗ₒ X).Cut) :
    cost W (V ⊓ V') + cost W (V ⊔ V') ≤ cost W V + cost W V' := by
  simpa only [cost, Cut.edge12, Cut.inf_tens, Cut.sup_tens, dist_eq_d1, inf_idem, sup_idem]
    using d1_sort (V.edge12 Y) (V'.edge12 Y) (W.edge23 B) (W.edge23 B)

/-- If `V` minimizes cost and then length (even just vs. candidates with
doubled spectator), both placements of the spectator give the same cut. -/
theorem mirror (hB : B.vol = 1)
    (minimal : ∀ V' : ((B ⊗ₒ B) ⊗ₒ X).Cut, cost W V ≤ cost W V')
    (small : ∀ V' : ((B ⊗ₒ B) ⊗ₒ X).Cut, cost W V = cost W V' → len V ≤ len V') :
    V.edge13 B = V.edge23 B := by
  have hm : cost W V = cost W (V.edge13 B ⊓ V.edge23 B) := by
    have t := cost_submod W (V.edge13 B) (V.edge23 B)
    rw [cost_edge13, cost_edge23, hB, one_mul] at t
    exact (minimal _).antisymm
      (le_of_add_le_add_right (t.trans (add_le_add_right (minimal _) _)))
  have h23 : len (V.edge23 B) = len V :=
    (Hom.len_map_of_injective (B.assoc B X).symm.injective _).trans
      ((Cut.len_top_tens V).trans (by rw [hB, one_mul]))
  have h13 : len (V.edge13 B) = len V :=
    (Hom.len_map_of_injective ((B.braid B).tens (.refl X)).injective _).trans h23
  have hd := small _ hm
  exact (eq_of_len_eq inf_le_left
    ((len_mono inf_le_left).antisymm (h13.trans_le hd))).symm.trans
    (eq_of_len_eq inf_le_right ((len_mono inf_le_right).antisymm (h23.trans_le hd)))

/-- Initial candidate, by reusing the second slot (after rescaling). -/
theorem seed_cost (hY : 0 < Y.vol) (A : C.Obj) (hA : A.vol = Y.vol⁻¹) :
    ∃ B : C.Obj, B.vol = 1 ∧ ∃ V : (B ⊗ₒ X).Cut, Y.vol * cost W V = W.scatter := by
  refine ⟨A ⊗ₒ Y, ?_, ((X.braid Y).hom.map W).edge23 A, ?_⟩
  · rw [TensorVol.vol_tens, hA, inv_mul_cancel₀ hY.ne']
  · rw [cost_edge23, cost_braid, hA, mul_inv_cancel_left₀ hY.ne']

end OAI.NumberTheory.BSD.C06.Match
