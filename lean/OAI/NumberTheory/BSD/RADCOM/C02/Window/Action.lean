module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Wire
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Gate

/-!
# Wires acting in models

A model is closed under images and preimages by wires. The three-step
factorization into rational, controlled gate, rational also gives
compatibility with invariants and (later) cylinders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02
open OAI.NumberTheory.HeckeWeil.G SlotsLA Wire

variable {F : Frame} {A : F} [Copies F] {W : Web F} [Lat W] [Blocks W]
  {d : Band} {I J K : Slots}

namespace Glass

variable (m : Glass W A d)

def rep : Entry A →ₐ[ℚ] Module.End ℚ m.V :=
  lift m.operate (LinearMap.ext m.operate_id)
    (fun g h => LinearMap.ext (m.operate_seq g h))

@[simp] lemma rep_bead (g : A ⟶ᵍ A) : m.rep (bead g) = m.operate g :=
  lift_bead ..

section
variable {ι κ τ : Type} [Fintype ι]

def play : Wire A ι κ →+ (ι → m.V) →ₗ[ℚ] κ → m.V where
  toFun f :=
    { toFun v j := ∑ i, m.rep (f j i) (v i)
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.smul_sum] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

lemma play_apply (f : Wire A ι κ) (v : ι → m.V) (j : κ) :
    m.play f v j = ∑ i, m.rep (f j i) (v i) := rfl

lemma play_mul [Fintype κ] (g : Wire A κ τ) (f : Wire A ι κ) :
    m.play (g * f) = (m.play g).comp (m.play f) := by
  apply LinearMap.ext
  intro v
  funext k
  simp only [LinearMap.comp_apply, play_apply, Matrix.mul_apply, map_sum,
    LinearMap.sum_apply, map_mul, Module.End.mul_apply]
  exact Finset.sum_comm

lemma play_one [DecidableEq ι] :
    m.play (1 : Wire A ι ι) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  rw [play_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma play_rat (x : Matrix κ ι ℚ) :
    m.play (rat A x) = expand m.V x.mulVecLin := by
  classical
  apply LinearMap.ext
  intro v
  funext j
  rw [play_apply, expand_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rat_apply, m.rep.commutes, Algebra.algebraMap_eq_smul_one]
  simp

lemma play_beads (g : ι → (A ⟶ᵍ A)) :
    m.play (beads g) = (m.lanes g).toLinearMap := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  rw [play_apply, Finset.sum_eq_single i]
  · rw [beads_apply, ite_eq_left rfl, m.rep_bead]
    rfl
  · intro j _ h
    simp [beads_apply, Ne.symm h]
  · simp

@[simp] lemma play_back (e : κ → ι) (v : ι → m.V) (j : κ) :
    m.play (back A e) v j = v (e j) := by
  classical
  rw [play_apply, Finset.sum_eq_single (e j)]
  · simp [back_apply]
  · intro i _ h
    simp [back_apply, h]
  · simp

lemma play_fwd (e : ι → κ) (h : Function.Injective e) (v : ι → m.V) (i : ι) :
    m.play (fwd A e) v (e i) = v i := by
  classical
  rw [play_apply, Finset.sum_eq_single i]
  · simp [fwd_apply]
  · intro j _ hj
    simp [fwd_apply, h.eq_iff, Ne.symm hj]
  · simp

lemma play_fwd_off (e : ι → κ) (v : ι → m.V) (j : κ) (h : j ∉ Set.range e) :
    m.play (fwd A e) v j = 0 := by
  classical
  rw [play_apply]
  exact Finset.sum_eq_zero fun i _ => by
    simp [fwd_apply, show j ≠ e i from fun h' => h ⟨i, h'.symm⟩]

lemma play_relabel (e : ι ≃ κ) :
    m.play (fwd A e) = (relabel m.V e).toLinearMap := by
  apply LinearMap.ext
  intro v
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [m.play_fwd _ e.injective]
  simp

end

end Glass

omit [Copies F] in
lemma Wire.induction_slots (p : ∀ {I J : Slots}, Wire A I J → Prop)
    (rat : ∀ {I J : Slots} (x : Matrix J I ℚ), p (rat A x))
    (beads : ∀ {I : Slots} (g : I → (A ⟶ᵍ A)), p (beads g))
    (mul : ∀ {I J K : Slots} (g : Wire A J K) (f : Wire A I J),
      p g → p f → p (g * f))
    (f : Wire A I J) : p f := by
  obtain ⟨τ, _, _, l, g, r, rfl⟩ := Wire.factor f
  exact mul (J := Slots.of τ) _ _ (rat _) (mul _ _ (beads _) (rat _))

namespace Glass

variable (m : Glass W A d)

lemma exists_push (f : Wire A I J) :
    ∀ x, ∃ y, m.read y = (m.read x).map (m.play f) := by
  refine Wire.induction_slots
    (fun f => ∀ x, ∃ y, m.read y = (m.read x).map (m.play f)) ?_ ?_ ?_ f
  · intro _ _ r x
    rw [m.play_rat]
    exact ⟨_, m.read_map _ x⟩
  · intro _ g x
    rw [m.play_beads]
    exact ⟨_, m.read_ctrl g x⟩
  · intro _ _ _ g h hg hh x
    obtain ⟨y, e⟩ := hh x
    rw [m.play_mul, Submodule.map_comp, ← e]
    exact hg y

lemma read_inv_ctrl (g : I → (A ⟶ᵍ A)) (y) :
    m.read (Pane.ctrl I (fun i => (g i)⁻¹ᵍ) y) =
      (m.read y).comap (m.lanes g).toLinearMap := by
  rw [m.read_ctrl]
  exact Submodule.map_equiv_eq_comap_symm (m.lanes g).symm _

lemma exists_pull (f : Wire A I J) :
    ∀ y, ∃ x, m.read x = (m.read y).comap (m.play f) := by
  refine Wire.induction_slots
    (fun f => ∀ y, ∃ x, m.read x = (m.read y).comap (m.play f)) ?_ ?_ ?_ f
  · intro _ _ r y
    rw [m.play_rat]
    exact ⟨_, m.read_comap _ y⟩
  · intro _ g y
    rw [m.play_beads]
    exact ⟨_, m.read_inv_ctrl g y⟩
  · intro _ _ _ g h hg hh y
    obtain ⟨x, e⟩ := hg y
    rw [m.play_mul, Submodule.comap_comp, ← e]
    exact hh x

def push (f : Wire A I J) (x : SlotPane W A d I) : SlotPane W A d J :=
  (m.exists_push f x).choose

def pull (f : Wire A I J) (y : SlotPane W A d J) : SlotPane W A d I :=
  (m.exists_pull f y).choose

lemma read_push (f : Wire A I J) (x) :
    m.read (m.push f x) = (m.read x).map (m.play f) :=
  (m.exists_push f x).choose_spec

lemma read_pull (f : Wire A I J) (y) :
    m.read (m.pull f y) = (m.read y).comap (m.play f) :=
  (m.exists_pull f y).choose_spec

lemma push_rat (f : Matrix J I ℚ) (x) :
    m.push (rat A f) x = m.map f.mulVecLin x := by
  apply m.injective
  rw [m.read_push, m.read_map, m.play_rat]

lemma pull_rat (f : Matrix J I ℚ) (y) :
    m.pull (rat A f) y = m.comap f.mulVecLin y := by
  apply m.injective
  rw [m.read_pull, m.read_comap, m.play_rat]

lemma push_beads (g : I → (A ⟶ᵍ A)) (x) :
    m.push (beads g) x = Pane.ctrl I g x := by
  apply m.injective
  rw [m.read_push, m.play_beads, m.read_ctrl]

lemma pull_beads (g : I → (A ⟶ᵍ A)) (y) :
    m.pull (beads g) y = Pane.ctrl I (fun i => (g i)⁻¹ᵍ) y := by
  apply m.injective
  rw [m.read_pull, m.play_beads, m.read_inv_ctrl]

lemma push_mul (g : Wire A J K) (f : Wire A I J) (x) :
    m.push (g * f) x = m.push g (m.push f x) := by
  apply m.injective
  rw [m.read_push, m.read_push, m.read_push, m.play_mul, Submodule.map_comp]

lemma pull_mul (g : Wire A J K) (f : Wire A I J) (y) :
    m.pull (g * f) y = m.pull f (m.pull g y) := by
  apply m.injective
  rw [m.read_pull, m.read_pull, m.read_pull, m.play_mul, Submodule.comap_comp]

lemma push_relabel (e : I ≃ J) (x) :
    m.push (fwd A e) x = (bandCell W A d).perm I J e x := by
  apply m.injective
  rw [m.read_push, m.read_perm, m.play_relabel]

end Glass

namespace Invariant
variable [Cell.ExactTheory] {p : ∀ A, W A → Prop} (h : Invariant d p) (m : Glass W A d)
include h

lemma push (f : Wire A I J) :
    ∀ x, p _ x.val → p _ (m.push f x).val := by
  refine Wire.induction_slots (fun f => ∀ x, p _ x.val → p _ (m.push f x).val) ?_ ?_ ?_ f
  · intro _ _ r x hx; rw [m.push_rat]; exact h.map m _ x hx
  · intro _ g x hx; rw [m.push_beads]; exact h.act _ hx
  · intro _ _ _ _ _ hg hi x hx; rw [m.push_mul]; exact hg _ (hi _ hx)

lemma pull (f : Wire A I J) :
    ∀ y, p _ y.val → p _ (m.pull f y).val := by
  refine Wire.induction_slots (fun f => ∀ y, p _ y.val → p _ (m.pull f y).val) ?_ ?_ ?_ f
  · intro _ _ r y hy; rw [m.pull_rat]; exact h.comap m _ y hy
  · intro _ g y hy; rw [m.pull_beads]; exact h.act _ hy
  · intro _ _ _ _ _ hg hi y hy; rw [m.pull_mul]; exact hi _ (hg _ hy)

end Invariant
end OAI.NumberTheory.BSD.RADCOM.C02
