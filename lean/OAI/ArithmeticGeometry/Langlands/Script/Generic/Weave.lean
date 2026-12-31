module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Based
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Packet weaving by interpolation
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {X : Type} {U V W : Submodule K0 (X → K0)}

variable {C : Ac} [Scalar C] {A Y Z : C}

def catL : Mor A Y →ₗ[K0] Mor Y Z →ₗ[K0] Mor A Z where
  toFun f := {
    toFun := (f ≫ₐ ·)
    map_add' := Mor.seq_add f
    map_smul' := fun _ _ => Scalar.seq_smul ..
  }
  map_add' := by intros; ext; exact Mor.add_seq ..
  map_smul' := by intros; ext; exact Scalar.smul_seq ..

variable [Abel C]

private theorem vanishes {f : X → Mor A Y} (hf : Based U f) (p : Puncture U) (a : El A)
    (h : ∀ i : p.s, a ∈ (f i).ker) (x : X) : a ∈ (f x).ker := by
  rw [Mor.mem_ker, ← hf.interpolate p x, Mor.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Scalar.smul_act, Mor.mem_ker.mp (h i), smul_zero]

open bipro (proj lift lift_proj)

variable (p : Puncture U) (q : Puncture W) (f : X → Mor Y Z)

/-- Weave a family P in U solving the polynomial equation f,
with ranks recovered on any information set. -/
theorem weave (ℓ : Length C ℝ) (mul : ∀ a ∈ U, ∀ b ∈ V, a*b ∈ W)
    (inc : p.s ⊆ q.s) (hf : Based V f) :
    ∃ (O : C) (P : X → Mor O Y), Based U P ∧ (∀ x, P x ≫ₐ f x = 0) ∧
      ∀ {T : C} (g : Mor Y T) (t : Puncture U),
        (∑ i : p.s, ℓ.sb (g.push (f i).ker)) ≤
        (q.s.card - (p.s.card : ℝ)) * ℓ Z +
          ∑ i : t.s, ℓ.sb (P i ≫ₐ g).range := by
  classical
  let Yp (_ : p.s) := Y
  let H := ∑ i, blade (A := Mor (bipro Yp) Y) (p.L i).val (proj Yp i)
  have hH : Based U H := Based.sum fun _ _ => .leaf (p.L _).prop _
  have Hproj (i : p.s) : H i = proj Yp i := by
    unfold H; rw [ Finset.sum_apply]
    simp only [blade_def]
    rw [Fintype.sum_eq_single i (fun j h => by rw [p.L_of_ne h, zero_smul]),
        p.L_self, one_smul]
  let R x := H x ≫ₐ f x
  have hR : Based W R := hH.prod mul catL hf
  let d := q.s \ p.s
  let F := lift (fun i : d => R i)
  let S := Sb.prodPi (fun i : p.s => (f i).ker)
  let M := S ⊓ F.ker
  refine ⟨M.obj, fun x => M.incl ≫ₐ H x, hH.map (catL M.incl), fun x => ?_, ?_⟩
  · rw [Mor.seq_assoc]
    refine Mor.ext fun a => ?_
    rw [Mor.seq_apply, Mor.zero_apply]
    refine Mor.mem_ker.mp (vanishes hR q _ ?_ x)
    have ha := Sb.mem_inf.mp (M.incl_mem a)
    rintro ⟨i,hi⟩
    by_cases h : i ∈ p.s
    · let j : p.s := ⟨i,h⟩
      change _ ∈ (H j ≫ₐ _).ker
      rw [Hproj, Mor.mem_ker, Mor.seq_apply]
      exact Mor.mem_ker.mp (Sb.mem_prodPi.mp ha.1 j)
    · let j : d := ⟨i, Finset.mem_sdiff.mpr ⟨hi,h⟩⟩
      rw [show R _ = F ≫ₐ proj _ j from (lift_proj (fun k : d => R k) j).symm,
          Mor.mem_ker, Mor.seq_apply, Mor.mem_ker.mp ha.2]
      simp
  intro T g t
  let K x := H x ≫ₐ g
  have hK : Based U K := hH.map (catL.flip g)
  let G := lift (fun i : t.s => K i)
  have Gproj (i : t.s) : G ≫ₐ proj _ i = K i := lift_proj _ _
  have upper : G.push M ≤ Sb.prodPi (fun i : t.s => (K i).push M) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Mor.mem_push.mp hb
    refine Sb.mem_prodPi.mpr fun i => Mor.mem_push.mpr ⟨a,ha, ?_⟩
    rw [← Gproj, Mor.seq_apply]
  have lower : M ⊓ G.ker ≤ Sb.prodPi (fun i : p.s => (f i).ker ⊓ g.ker) := by
    intro a ha
    obtain ⟨ha,z⟩ := Sb.mem_inf.mp ha
    refine Sb.mem_prodPi.mpr fun i => Sb.mem_inf.mpr
      ⟨Sb.mem_prodPi.mp (Sb.mem_inf.mp ha).1 i, ?_⟩
    have v := vanishes hK t a (fun j => by
      rw [← Gproj, Mor.mem_ker, Mor.seq_apply, Mor.mem_ker.mp z]
      simp) i
    rw [Mor.mem_ker] at v
    rw [Mor.mem_ker, ← Hproj, ← Mor.seq_apply]
    exact v
  have col (x) : (M.incl ≫ₐ H x ≫ₐ g).range = (K x).push M := by
    rw [Mor.range_seq, Sb.range_incl]
  have budget : ℓ.sb (F.push S) ≤ (q.s.card - (p.s.card : ℝ)) * ℓ Z := by
    refine (ℓ.sb_le _).trans ?_
    simp [Length.apply_bipro, d, Finset.card_sdiff_of_subset inc,
      Nat.cast_sub (Finset.card_le_card inc)]
  simp only [Mor.seq_assoc,col]
  apply le_of_add_le_add_right (a := ∑ i : p.s, ℓ.sb ((f i).ker ⊓ g.ker))
  rw [← Finset.sum_add_distrib, add_assoc]
  simp_rw [ℓ.sb_push_add, ← Length.sb_prodPi]
  rw [← ℓ.sb_push_add F S]
  exact add_le_add budget ((ℓ.sb_push_add G M).ge.trans
    (add_le_add (ℓ.sb_mono upper) (ℓ.sb_mono lower)))

end OAI.ArithmeticGeometry.Langlands.Script.Generic
