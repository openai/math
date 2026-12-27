module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Prism
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# Residual test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat

section

open _root_.Matrix Matrix

variable {J I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [Fact n.Prime]
  {B : Type*} [AddCommGroup B]

private abbrev Row' (I : Type) (n : ℕ) := Matrix Unit I (ZMod n)

private lemma annihilate (a : J → Matrix I I (ZMod n)) (π : Row' I n)
    (test : ∀ v, π *ᵥ v = 0 → (∀ i, a i *ᵥ v = v) → v = 0)
    (f : Row' I n →+ B) (proj : f π = 0)
    (fix : ∀ i r, f (r * a i) = f r) (u) : f u = 0 := by
  let K : Submodule (ZMod n) (Row' I n) :=
    { f.ker with
      smul_mem' := by
        intro c x hx
        rw [← ZMod.natCast_zmod_val c]
        rw [Nat.cast_smul_eq_nsmul]
        exact f.ker.nsmul_mem hx _ }
  change u ∈ K
  by_contra hu
  obtain ⟨g,h,hK⟩ := K.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let v (j : I) := g (single () j 1)
  have repr (r : Row' I n) : (r *ᵥ v) () = g r := by
    have e : r = ∑ j, r () j • single () j 1 := by
      simpa using r.matrix_eq_sum_single
    change ∑ j, r () j * v j = _
    conv_rhs => rw [e]
    simp only [map_sum,map_smul]; rfl
  have vanish (r : Row' I n) (hr : f r = 0) : (r *ᵥ v) () = 0 := by
    rw [repr]
    exact Submodule.mem_bot _ |>.mp <| hK ▸ (show g r ∈ K.map g from ⟨r,hr,rfl⟩)
  suffices v = 0 by
    apply h
    rw [← repr,this,mulVec_zero]
    rfl
  apply test
  · exact funext fun | () => vanish π proj
  intro i
  funext j
  have w := vanish (single () j (1 : ZMod n) * a i - single () j 1) (by rw [map_sub,fix,sub_self])
  rw [sub_mulVec, ← mulVec_mulVec] at w
  simpa [-mulVec_mulVec,single_mulVec, sub_eq_zero] using w
end

open P3 Common _root_.Matrix Matrix Filter

variable (m : Msg) (ℓ : Nat.Primes)

abbrev k := ZMod (ℓ.val ^ 1)

def ρ : GQ →* Matrix m.shape m.shape (k ℓ) where
  toFun g := (m.A.obj.act ℓ g).map (PadicInt.toZModPow 1)
  map_one' := by rw [map_one]; simp
  map_mul' _ _ := by rw [map_mul,Matrix.map_mul]

namespace ToUnit
variable {m}
def Residual (a : m.ToUnit) (ℓ : Nat.Primes) : Prop :=
  ℓ ≠ m.p ∧ ∀ v : m.shape → k ℓ, a.πMatrix.castInt _ *ᵥ v = 0 →
    (∀ g, m.ρ ℓ ((ratPlace m.p).loc g) *ᵥ v = v) → v = 0

lemma π_ρ (a : m.ToUnit) (g) : a.πMatrix.castInt _ * m.ρ ℓ g = a.πMatrix.castInt _ := by
  let reduce := PadicInt.toZModPow (p := ℓ) 1
  have e : (a.πMatrix.castInt _).map reduce = a.πMatrix.castInt _ :=
    Matrix.ext fun _ _ => map_intCast reduce _
  rw [← e]
  change (a.πMatrix.castInt _).map reduce * (m.A.obj.act ℓ g).map reduce = _
  rw [← Matrix.map_mul]
  have h := a.projection.act ℓ g
  exact congrArg (·.map reduce) (h.symm.trans (Matrix.one_mul _))

variable {ℓ} {a : m.ToUnit}

lemma Residual.annihilate (h : a.Residual ℓ)
    {B : Type*} [AddCommGroup B] (f : Matrix Unit m.shape (k ℓ) →+ B)
    (t : GQ) (proj : f (a.πMatrix.castInt _) = 0)
    (fix : ∀ (g : GalAbs ℚ_[m.p]) u,
      f (u * m.ρ ℓ (t * (ratPlace m.p).loc g * t⁻¹)) = f u)
    (u) : f u = 0 := by
  let : Fact (Nat.Prime (ℓ.val ^ 1)) := ⟨by simpa using ℓ.2⟩
  refine Msg.annihilate _ _ ?_ _ proj fix u
  intro v hv e
  have z : m.ρ ℓ t⁻¹ *ᵥ v = 0 := by
    apply h.2
    · rwa [mulVec_mulVec,π_ρ]
    · intro g
      conv_rhs => rw [← e g]
      rw [mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,← mul_assoc t⁻¹,
        inv_mul_cancel_left]
  simpa [← map_mul] using congrArg (m.ρ ℓ t *ᵥ ·) z

end ToUnit

lemma level (m : Msg) (ℓ) :
    ∃ F : Level, Function.FactorsThrough (m.ρ ℓ) F.res := by
  have lc : Continuous (m.ρ ℓ) := by
    change Continuous (fun g => (m.A.obj.act ℓ g).map (PadicInt.toZModPow 1))
    have := m.A.obj.continuous_act ℓ
    exact continuous_matrix fun i j =>
      (PadicInt.continuous_toZModPow 1).comp (this.matrix_elem i j)
  have k : IsCompact {g | m.ρ ℓ g ≠ 1} :=
    ((isOpen_discrete ({1} : Set (Matrix _ _ _))).preimage lc).isClosed_compl.isCompact
  obtain ⟨F,e⟩ := k.elim_directed_cover (fun F : Level => {g | F.res g ≠ 1})
    (fun F => isOpen_ne_fun F.continuous_res continuous_const)
    (by
      intro g ne
      rw [Set.mem_iUnion]
      by_contra! h
      have hg : g = 1 := by
        ext x
        obtain ⟨F,hx⟩ := Level.exists_mem x
        have eq : F.res g = F.res 1 := by simpa using h F
        exact (Level.coe_res (F := F) g ⟨x,hx⟩).symm.trans (by rw [eq,Level.coe_res])
      exact ne (by rw [hg,map_one]))
    ((show Monotone (fun F : Level => {g | F.res g ≠ 1}) from fun _ _ l _ n a =>
      n (by simpa using congrArg (Level.restr l) a)).directed_le)
  refine ⟨F,fun g j eq => ?_⟩
  have : m.ρ ℓ (g / j) = 1 := not_ne_iff.mp fun n => e n
    (show F.res _ = 1 by simp [eq])
  conv_lhs => rw [← div_mul_cancel g j]
  rw [map_mul,this,one_mul]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
