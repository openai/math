module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Lifting field jets to differential ring geometry

`J1` to `J5` package `Jet.Matches` at each component of a tensor field,
e.g., `J2 k x G g` says that for each matrix entry, the formal jet G
matches g to order k at x.

We need the formal algebra identities for a pair exactly inverse (and
symmetric), but we might have given fields to finite differentiability.
Main lemma `exists_pair`: lift the metric, then construct its inverse
as formal jets, which automatically match the actual inverse to the
same order.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false
open scoped Accelerate

open scoped TensRing

open Filter Topology

variable {d : ℕ}
local notation "I" => Fin d
local notation "J" => Jet I ℝ
local notation "Δ" => jet I ℝ

variable {k l : ℕ∞} {x : X d}

private theorem pd_apply_ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X d → I → F} (hf : CAt k f x) (hk : l + 1 ≤ k) (i a : I) :
    (fun y => pd i f y a) =ᶠ[𝓝 x] pd i (fun y => f y a) := by
  have hf' := hf.lower (le_add_self.trans hk)
  exact (hf'.ev (by simp)).mono fun _ hy => (pd_apply i hy.diff1 a).symm

-- Same proof at each rank; we spell it out instead of introducing type-level
-- machinery (we needn't even work at general rank). At rank 5, just .val.

def J1 (k : ℕ∞) (x : X d) (F : I → J)
    (f : X d → X d) : Prop :=
  ∀ a, Jet.Matches k x (F a) (fun y => f y a)

section

variable {F : Fin d → Jet (Fin d) ℝ}
  {f g : X d → X d}

theorem J1.lower (hf : J1 k x F f) (hl : l ≤ k := by decide) : J1 l x F f :=
  fun a => (hf a).lower hl

theorem J1.congr (hf : J1 k x F f) (he : g =ᶠ[𝓝 x] f) : J1 k x F g :=
  fun a => (hf a).congr (he.mono fun _ e => congrFun e a)

theorem J1.reg (hf : J1 k x F f) : CAt k f x :=
  CAt.pi_iff.mpr fun a => (hf a).reg

theorem J1.val (hf : J1 k x F f) :
    f x = fun a => (F a).coeff [] :=
  funext fun a => (hf a).val

theorem J1.pd (hf : J1 k x F f) (i : I) (hl : l + 1 ≤ k) :
    J1 l x (fun a => Δ i (F a)) (pd i f) :=
  fun a => ((hf a).pd i hl).congr (pd_apply_ev hf.reg hl i a)

theorem exists_J1 (hf : CAt k f x) : ∃ F, J1 k x F f :=
  ⟨fun a => jetAt (fun y => f y a) x, fun a => (CAt.pi_iff.mp hf a).matchesJet⟩

end

def J2 (k : ℕ∞) (x : X d) (F : I → I → J)
    (f : X d → Mat d) : Prop :=
  ∀ a, J1 k x (F a) (fun y => f y a)

section

variable {F : Fin d → Fin d → Jet (Fin d) ℝ}
  {f g : X d → Mat d}

theorem J2.lower (hf : J2 k x F f) (hl : l ≤ k := by decide) : J2 l x F f :=
  fun a => (hf a).lower hl

theorem J2.congr (hf : J2 k x F f) (he : g =ᶠ[𝓝 x] f) : J2 k x F g :=
  fun a => (hf a).congr (he.mono fun _ e => congrFun e a)

theorem J2.reg (hf : J2 k x F f) : CAt k f x :=
  CAt.pi_iff.mpr fun a => (hf a).reg

theorem J2.val (hf : J2 k x F f) :
    f x = fun a b => (F a b).coeff [] :=
  funext fun a => (hf a).val

theorem J2.pd (hf : J2 k x F f) (i : I) (hl : l + 1 ≤ k) :
    J2 l x (fun a b => Δ i (F a b)) (pd i f) :=
  fun a => ((hf a).pd i hl).congr (pd_apply_ev hf.reg hl i a)

theorem exists_J2 (hf : CAt k f x) : ∃ F, J2 k x F f := by
  choose F h using fun a => exists_J1 (CAt.pi_iff.mp hf a)
  exact ⟨F, h⟩

end

def J3 (k : ℕ∞) (x : X d) (F : I → I → I → J)
    (f : X d → Arr3 d) : Prop :=
  ∀ a, J2 k x (F a) (fun y => f y a)

section

variable {F : Fin d → Fin d → Fin d → Jet (Fin d) ℝ}
  {f g : X d → Arr3 d}

theorem J3.lower (hf : J3 k x F f) (hl : l ≤ k := by decide) : J3 l x F f :=
  fun a => (hf a).lower hl

theorem J3.congr (hf : J3 k x F f) (he : g =ᶠ[𝓝 x] f) : J3 k x F g :=
  fun a => (hf a).congr (he.mono fun _ e => congrFun e a)

theorem J3.reg (hf : J3 k x F f) : CAt k f x :=
  CAt.pi_iff.mpr fun a => (hf a).reg

theorem J3.val (hf : J3 k x F f) :
    f x = fun a b c => (F a b c).coeff [] :=
  funext fun a => (hf a).val

theorem J3.pd (hf : J3 k x F f) (i : I) (hl : l + 1 ≤ k) :
    J3 l x (fun a b c => Δ i (F a b c)) (pd i f) :=
  fun a => ((hf a).pd i hl).congr (pd_apply_ev hf.reg hl i a)

end

def J4 (k : ℕ∞) (x : X d) (F : I → I → I → I → J)
    (f : X d → Arr4 d) : Prop :=
  ∀ a, J3 k x (F a) (fun y => f y a)

section

variable {F : Fin d → Fin d → Fin d → Fin d → Jet (Fin d) ℝ}
  {f : X d → Arr4 d}

theorem J4.lower (hf : J4 k x F f) (hl : l ≤ k := by decide) : J4 l x F f :=
  fun a => (hf a).lower hl

theorem J4.reg (hf : J4 k x F f) : CAt k f x :=
  CAt.pi_iff.mpr fun a => (hf a).reg

theorem J4.val (hf : J4 k x F f) :
    f x = fun a b c u => (F a b c u).coeff [] :=
  funext fun a => (hf a).val

theorem J4.pd (hf : J4 k x F f) (i : I) (hl : l + 1 ≤ k) :
    J4 l x (fun a b c u => Δ i (F a b c u)) (pd i f) :=
  fun a => ((hf a).pd i hl).congr (pd_apply_ev hf.reg hl i a)

end

def J5 (k : ℕ∞) (x : X d) (F : I → I → I → I → I → J)
    (f : X d → I → Arr4 d) : Prop :=
  ∀ a, J4 k x (F a) (fun y => f y a)

theorem J5.val {F : I → I → I → I → I → J} {f : X d → I → Arr4 d} (hf : J5 k x F f) :
    f x = fun a b c u v => (F a b c u v).coeff [] :=
  funext fun a => (hf a).val

/-! ## Metric lifts -/

variable {g : X d → Mat d} {G Gi : Fin d → Fin d → Jet (Fin d) ℝ}

theorem exists_J2_symm (hg : CAt k g x) (hs : ∀ᶠ y in 𝓝 x, (g y).Symm) :
    ∃ G, J2 k x G g ∧ Symm G := by
  obtain ⟨G, hG⟩ := exists_J2 hg
  refine ⟨fun i j => G (min i j) (max i j),
    fun i j => (hG _ _).congr ?_, fun i j => by simp only [min_comm, max_comm]⟩
  filter_upwards [hs] with y hy
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, hy i j]

theorem J2.exists_pair (hg : J2 k x G g) (hs : Symm G) (hne : (g x).det ≠ 0) :
    ∃ Gi, Pair G Gi := by
  let e : J →+* ℝ := (Jet.eval₀ (S := ℝ)).toRingHom
  let A := Matrix.of G
  have hd : IsUnit A.det := by
    rw [Jet.isUnit_iff]
    change IsUnit (e A.det)
    rw [e.map_det]
    rw [hg.val] at hne
    exact isUnit_iff_ne_zero.mpr hne
  refine ⟨fun i j => A⁻¹ i j, hs, ?_, ?_⟩
  · intro i j
    have hsA : A.transpose = A := Matrix.ext (fun _ _ => hs ..)
    change A⁻¹.transpose j i = A⁻¹ j i
    rw [Matrix.transpose_nonsing_inv, hsA]
  · intro i j
    change (A * A⁻¹) i j = _
    rw [A.mul_nonsing_inv hd, Matrix.one_apply]

theorem J2.det_ne (hg : J2 k x G g) (hp : Pair G Gi) : (g x).det ≠ 0 := by
  let e : J →+* ℝ := (Jet.eval₀ (S := ℝ)).toRingHom
  apply Mat.det_ne_of_right_inv (B := fun i j => e (Gi i j))
  rw [hg.val]
  funext i j
  change ∑ a, e (G i a) * e (Gi a j) = if i = j then 1 else 0
  simpa only [map_sum, map_mul, apply_ite e, map_one, map_zero] using congrArg e (hp.mul i j)

theorem J2.inv (hg : J2 k x G g) (hp : Pair G Gi) :
    J2 k x Gi (fun y => (g y).inv) := by
  have hd := hg.det_ne hp
  obtain ⟨B, hB⟩ := exists_J2 (hg.reg.matInv hd)
  intro i j
  refine ⟨(hB i j).reg, fun w hw => ((hB i j).eq w hw).trans ?_⟩
  -- G * B agrees with identity up to the order in question, by matching.
  have hmul (a : I) :
      Jet.EqTo w.length (∑ b, G a b * B b j) (if a = j then 1 else 0) := by
    have left : Jet.Matches k x (∑ b, G a b * B b j) (fun _ => if a = j then 1 else 0) := by
      refine (Jet.Matches.sum Finset.univ fun b _ => (hg a b).mul (hB b j)).congr ?_
      filter_upwards [hg.reg.det.continuousAt.eventually_ne hd] with y hy
      exact (Mat.mm_inv_sum hy a j).symm
    have right : Jet.Matches k x (if a = j then (1 : J) else 0)
        (fun _ => if a = j then 1 else 0) := by
      split
      · exact Jet.Matches.const (1 : ℝ)
      · exact Jet.Matches.zero
    intro u hu
    have hu' := (Nat.cast_le (α := ℕ∞)).mpr hu |>.trans hw
    exact (left.eq u hu').symm.trans (right.eq u hu')
  -- Multiply by the given exact inverse Gi.
  have e : B i j = ∑ a, Gi i a * ∑ b, G a b * B b j := by
    tens_ring [hp.inv.mul]
  rw [e]
  calc
    _ = (∑ a, Gi i a * (if a = j then 1 else 0)).coeff w := by
      rw [Jet.coeff_sum, Jet.coeff_sum]
      exact Finset.sum_congr rfl fun a _ => (Jet.EqTo.refl _).mul (hmul a) w le_rfl
    _ = _ := by simp

theorem exists_pair (hg : MetricAt k g x) :
    ∃ G Gi, Pair G Gi ∧ J2 k x G g ∧ J2 k x Gi (fun y => (g y).inv) := by
  obtain ⟨G, hG, hs⟩ := exists_J2_symm hg.reg hg.symm
  obtain ⟨Gi, hp⟩ := hG.exists_pair hs hg.det
  exact ⟨G, Gi, hp, hG, hG.inv hp⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
