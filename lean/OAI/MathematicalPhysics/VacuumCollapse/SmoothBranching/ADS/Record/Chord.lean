module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Slew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Spanning attainable jets

Proof that radial access implies full stable access to admissible jets.
This is the spanning step of ADp7. The polarizations are known through
leading terms. Their realizing attainable jets are themselves admissible
by Ward. In particular this gives the symbol conditions. By pure spanning
and triangular elimination we get the entire jet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Chord

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Future Polar

section Ward
open SmoothBranching.Extensions

@[expose] public def cell (i j : Fin 3) : Mat 3 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => T i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

variable {n : ℕ∞ω}

variable {x : V 3} {D : Set (V 3)} {T : V 3 → Mat 3 3}

lemma apply_sum {f : Fin 3 → V 3 → Mat 3 3} (j : Fin 3 → Fin 3)
    (l : List (Fin 3)) (c : ∀ i, ContDiffAt ℝ l.length (f i) x)
    (h : ∀ᶠ y in 𝓝 x, ∑ i, sign i * f i y i (j i) = 0) :
    ∑ i, sign i * pds l (f i) x i (j i) = 0 := by
  let L i := sign i • cell i (j i)
  have e : (∑ i, L i ∘ f i) =ᶠ[𝓝 x] 0 :=
    h.mono fun y t => by rw [Finset.sum_apply]; exact t
  have z : pds l (∑ i, L i ∘ f i) x = 0 := e.pds_eq.trans pds_zero
  rw [pds_sum (fun i _ =>
    (L i).contDiff.contDiffAt.comp x (c i))] at z
  exact (Finset.sum_congr rfl fun i _ =>
    (pds_clm_comp (L i) (c i)).symm).trans z

lemma slot_admissible (h : WardFlat n D T) (m : x ∈ D) (k : ℕ) (le : (k : ℕ∞ω) ≤ n) :
    Slot.Admissible (fun l : Idx k => pds (List.ofFn l) T x) := by
  have c := (h.cd.contDiffAt (h.isOpen.mem_nhds m)).of_le le
  have ev := h.isOpen.eventually_mem m
  refine ⟨fun σ l => pds_perm (σ.ofFn_comp_perm l) (c.of_le (by simp)), ?_,
    fun l => apply_sum (f := fun _ => T) id _ (fun _ => c.of_le (by simp))
      (ev.mono fun y => h.trace y), ?_⟩
  · intro l
    ext i j
    have e : cell j i ∘ T =ᶠ[𝓝 x] cell i j ∘ T :=
      ev.mono fun y t => (h.symm y t).apply ..
    change cell j i (pds _ T x) = cell i j (pds _ T x)
    rw [← pds_clm_comp _ (c.of_le (by simp)), ← pds_clm_comp _ (c.of_le (by simp))]
    exact e.pds_eq
  · cases k with
    | zero => trivial
    | succ k =>
      intro l j
      simp only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, pds_append, pds_cons,
        pds_nil]
      exact apply_sum (fun _ => j) _ (fun i => c.pd i (by simp))
        (ev.mono fun y t => h.div y t j)

public lemma admissible (h : WardFlat n D T) (x) (m : x ∈ D) (k : ℕ) (le : (k : ℕ∞ω) ≤ n) :
    jet k T x ∈ Ward k :=
  fun i => slot_admissible h m _ (le_trans (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) le)

end Ward

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {B : Submodule ℝ X} {F : ∀ m, X → Pages m} {x : X}

/-- Projection at order k after killing lower terms. -/
def below (m k : ℕ) : Submodule ℝ (Pages m) where
  carrier := {j | ∀ i : Fin (m+1), i.val < k → j i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' h g i l := by rw [Pi.add_apply, h i l, g i l, zero_add]
  smul_mem' _ _ h i l := by rw [Pi.smul_apply, h i l, smul_zero]

section

variable {M : Mode} (rad : Radial M B F x)
    (ward : ∀ m, M.Allows m → ∀ᶠ p in 𝓝 x, F m p ∈ Ward m)
include ward

lemma mem {m : ℕ} (ha : M.Allows m) : Slew.space B (F m) x ≤ Ward m :=
  fun _ a => Slew.in_closed a (Ward m).closed_of_finiteDimensional (ward m ha)

lemma symbol_slot {k : ℕ} {ξ T} {j : Pages k} (n : Notes k ξ T j)
    (ha : M.Allows k) (a : Attain B (F k) x j) : Slot.Admissible (pureSlot (k := k) ξ T) := by
  have e : pureSlot ξ T = j (Fin.last k) := funext fun _ => (n.2 _ rfl _).symm
  exact e.symm ▸ mem_ward.mp (mem ward ha a) (Fin.last k)

include rad

lemma project (m : ℕ) (ha : M.Allows m) (k : Fin (m+1)) {A : Slot k.val} (d : Slot.Admissible A) :
    A ∈ ((Slew.space B (F m) x) ⊓ below m k.val).map (LinearMap.proj k) := by
  have a₁ : M.Allows 1 := by
    unfold Mode.Allows Mode.reg Mode.level
    split <;> simp
  obtain ⟨W, w, h⟩ := rad (max 1 m)
    ((max_choice ..).elim (fun e => e.symm ▸ a₁) (fun e => e.symm ▸ ha))
  refine Polar.span w ?_ d
  intro ξ q
  obtain ⟨T, ind, t⟩ := h ξ q
  refine ⟨T, ind, fun i => ?_⟩
  obtain ⟨_, z, az⟩ := t i 0 0 le_rfl (Nat.zero_le _)
  obtain ⟨_, o, ao⟩ := t i 1 1 le_rfl (le_max_left ..)
  obtain ⟨j, l, al⟩ := t i m k.val (Nat.lt_succ_iff.mp k.isLt) (le_max_right ..)
  exact ⟨symbol_slot ward z (by simp [Mode.Allows]) az,
    symbol_slot ward o a₁ ao,
    j, ⟨al, l.1⟩, funext (l.2 k rfl)⟩

lemma all (m n : ℕ) (ha : M.Allows m) (le : n ≤ m+1) :
    (Ward m) ⊓ below m n ≤ Slew.space B (F m) x := by
  induction le using Nat.decreasingInduction with
  | self =>
    intro j a
    have z : j = 0 := funext fun i => a.2 i i.isLt
    exact z.symm ▸ Submodule.zero_mem _
  | of_succ n lt ih =>
    intro j a
    let k : Fin (m+1) := ⟨n, lt⟩
    obtain ⟨u, ⟨t, b⟩, e⟩ := project rad ward m ha k (mem_ward.mp a.1 k)
    rw [← sub_add_cancel j u]
    refine Submodule.add_mem _ (ih ⟨(Ward m).sub_mem a.1 (mem ward ha t), ?_⟩) t
    intro i hi
    rw [Pi.sub_apply, sub_eq_zero]
    obtain l | g := (Nat.lt_succ_iff.mp hi).lt_or_eq
    · rw [a.2 i l, b i l]
    · rw [show i = k from Fin.ext g]
      exact e.symm

public lemma ample (m : ℕ) (ha : M.Allows m) (j) (a : j ∈ Ward m) : Attain B (F m) x j :=
  all rad ward m 0 ha (Nat.zero_le _) ⟨a, fun _ h => (Nat.not_lt_zero _ h).elim⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Chord
