module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-!
# Coordinates from standard upward modifications
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane

open AG _root_.OAI.NumberTheory.Langlands.Witt LatticeModifications Lat

variable (p : ℕ) [Fact p.Prime] {n r : ℕ} {R S : Type}
  [CommRing R] [ZeroCast R p] [PerfectRing R p] [CommRing S] [ZeroCast S p] [PerfectRing S p]

variable (n R) in
def stdRes : (std p n R).Red ≃ₗ[R] (Fin n → R) :=
  ((std p n R).isBC_red.comp (IsBC.equiv (stdEquiv p n R))).compare
    (isBC n WittVector.constantCoeff)

lemma stdRes_apply (v : Fin n → WittVector p R) :
    stdRes p n R ((std p n R).red (stdEquiv p n R v)) =
      fun i => WittVector.constantCoeff (v i) :=
  ((std p n R).isBC_red.comp (IsBC.equiv (stdEquiv p n R))).compare_apply
    (isBC n WittVector.constantCoeff) v

lemma stdRes_map (f : R →+* S)
    (h : (Move.base p n f).act (std p n R) ≤ std p n S) (v : (std p n R).Red) :
    stdRes p n S ((Move.base p n f).redMap h v) = extend n f (stdRes p n R v) := by
  obtain ⟨v,rfl⟩ := (std p n R).surjective_red v
  obtain ⟨v,rfl⟩ := (stdEquiv p n R).surjective v
  have e : (Move.base p n f).restrict h (stdEquiv p n R v) =
      stdEquiv p n S (fun i => WittVector.map f (v i)) :=
    Subtype.ext (funext fun i => Ghost.map_witt f (v i))
  rw [Move.redMap_red, e, stdRes_apply, stdRes_apply]
  rfl

/-- Lattice `L` upwards from the standard one, with `pL` the kernel lift. -/
def upward (x : Plane n r R) : Lat p n R :=
  shrinkBy (-1) ((std p n R).modify ((equivQP (stdRes p n R)).symm x))

lemma shrink_upward (x : Plane n r R) :
    shrinkBy 1 (upward p x) = (std p n R).modify ((equivQP (stdRes p n R)).symm x) := by
  simp [upward, ← shrinkBy_add]

private lemma modify_inj (M : Lat p n R) {q q' : QuotientPoint R M.Red r}
    (h : M.modify q = M.modify q') : q = q' := by
  have H : ∀ {L L'}, L = L' → ∀ (a : Down r M L) (b : Down r M L'), a.point = b.point := by
    rintro _ _ rfl _ _; rfl
  exact (Lat.point_modify q).symm.trans ((H h _ _).trans (Lat.point_modify q'))

lemma upward_injective : Function.Injective (upward (R := R) (n := n) (r := r) p) := by
  intro x y h
  have e := congrArg (shrinkBy 1) h
  rw [shrink_upward, shrink_upward] at e
  exact (equivQP _).symm.injective (modify_inj _ _ e)

lemma mem_upward (hr : r ≤ n) (L : Lat p n R) :
    L ∈ Set.range (upward (r := n-r) p) ↔ Down r L (std p n R) := by
  rw [← down_reverse hr]
  constructor
  · rintro ⟨x,rfl⟩; rw [shrink_upward]; exact down_modify _
  · intro h
    exact ⟨equivQP (stdRes p n R) h.point, by
      rw [upward, Equiv.symm_apply_apply, Lat.modify_point]; simp [← shrinkBy_add]⟩

lemma map_upward (f : R →+* S) (x : Plane n r R) :
    (upward p x).map f = upward p (base f x) := by
  have h : (Move.base p n f).act (std p n R) = std p n S := map_std f
  rw [← Move.base_act, upward, Move.act_shrink, Move.act_modify _ _ h, upward]
  refine congrArg (shrinkBy _) (congrArg ((std p n S).modify) ?_)
  apply (equivQP (stdRes p n S)).injective
  rw [Equiv.apply_symm_apply, equivQP_commute _ _ _ (isBC n f) (stdRes_map p f h.le),
    Equiv.apply_symm_apply]; rfl

lemma upward_mem (x : Plane n r R) (v : Fin n → WittVector p R) :
    (stdEquiv p n R v).val ∈ (shrinkBy 1 (upward p x)).sub ↔
      (fun i => WittVector.constantCoeff (v i)) ∈ x.kernel := by
  rw [shrink_upward, Lat.mem_modify, ← stdRes_apply]
  change _ ∈ spanMap (stdRes p n R).symm.toLinearMap x.kernel ↔ _
  rw [spanMap_eq_map]
  constructor
  · rintro ⟨w,hw,h⟩
    simpa only [← h, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  · intro h; exact ⟨_,h,LinearEquiv.symm_apply_apply _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
