module

public import OAI.NumberTheory.Langlands.FiniteRS.Pair
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.SimpleBin

/-!
# Passing Rankin equivariance by continuation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands

open Filter _root_.MeasureTheory MGL BZ
open Mirabolic (IsTrilin IsRS)
open scoped Matrix

section

variable {X : Type} [MeasurableSpace X]

/-- Participant in continuation of linear identities. -/
structure Part (l : Filter ℂ) (ν : Measure X) (s : ℂ) (f : ℂ → X → ℂ) (z : Mer) : Prop where
  reg : z ∈ Mer.Reg s
  val : ∀ᶠ t in l, Value ν f z t
  neBot : (l ⊓ cocountable).NeBot

variable {l : Filter ℂ} {ν : Measure X} {s : ℂ} {f g h : ℂ → X → ℂ} {p q r : Mer}

lemma Part.add (hf : Part l ν s f p) (hg : Part l ν s g q) (hh : Part l ν s h r)
    (e : ∀ t x, f t x = g t x + h t x) : p s = q s + r s := by
  have : p = q + r := by
    apply mer_ext hf.neBot
    filter_upwards [hf.val,hg.val,hh.val] with t a b c
    rw [Mer.add_apply b.reg c.reg, a.eq,b.eq,c.eq, ← integral_add b.integrable c.integrable]
    simp_rw [e]
  rw [this, Mer.add_apply hg.reg hh.reg]


lemma Part.factor (hf : Part l ν s f p) (hg : Part l ν s g q) {c : Mer}
    (hc : ∀ t, c ∈ Mer.Reg t)
    (e : ∀ t, Integrable (f t) ν → Integrable (g t) ν →
      ∫ x, f t x ∂ν = c t * ∫ x, g t x ∂ν) :
    p s = c s * q s := by
  have : p = c * q := by
    apply mer_ext hf.neBot
    filter_upwards [hf.val,hg.val] with t a b
    rw [Mer.mul_apply (hc t) b.reg,a.eq,b.eq,e t a.integrable b.integrable]
  rw [this, Mer.mul_apply (hc s) hg.reg]

lemma Part.scalar (hf : Part l ν s f p) (hg : Part l ν s g q) {c : ℂ}
    (e : ∀ t, Integrable (f t) ν → Integrable (g t) ν →
      ∫ x, f t x ∂ν = c * ∫ x, g t x ∂ν) : p s = c * q s :=
  hf.factor hg (c := Mer.const c) (fun _ => Mer.const_mem_Reg _ _) e

lemma Part.smul (hf : Part l ν s f p) (hg : Part l ν s g q) {c : ℂ}
    (e : ∀ t x, f t x = c * g t x) : p s = c * q s :=
  hf.scalar hg fun _ _ _ => by simp_rw [e]; rw [integral_const_mul]

lemma Part.eq (hf : Part l ν s f p) (hg : Part l ν s g q)
    (e : ∀ t, Integrable (f t) ν → Integrable (g t) ν →
      ∫ x, f t x ∂ν = ∫ x, g t x ∂ν) : p s = q s :=
  (hf.scalar hg (c := 1) (fun t x y => by rw [e t x y, one_mul])).trans (one_mul _)

end


variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ}

def nuMer (x : MGL m K) : Mer := Q (resCard K) ^ dg x

lemma nuMer_apply (x : MGL m K) (s : ℂ) : nuMer x s = nu s x := by
  rw [nuMer,Mer.zpow_apply,nu_dg]

lemma nuMer_reg (x : MGL m K) (s : ℂ) : nuMer x ∈ Mer.Reg s :=
  Mer.mem_Reg_of_ne_zero (by rw [nuMer_apply]; exact nu_ne_zero x s)

local notation "TestFn" => (Fin m → K) → ℂ

def columnMod (ψ : AddCharacter K) (Φ : TestFn) (A : Matrix (Fin m) (Fin d) K) :=
  modulate ψ Φ (A *ᵥ fstVec d K)

omit [LocalFld K] [IsUltrametricDist K] in
lemma columnMod_apply (ψ : AddCharacter K) (Φ : TestFn) (A : Matrix (Fin m) (Fin d) K)
    (hd : 0 < d) (y) : columnMod ψ Φ A y = ψ ((y ᵥ* A) ⟨0,hd⟩) * Φ y := by
  rw [columnMod, modulate, Matrix.dotProduct_mulVec, fstVec_single K (⟨0,hd⟩ : Fin d) rfl,
    dotProduct_single,mul_one]


variable {X : Type} [MeasurableSpace X] {ψ : AddCharacter K}
  {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}

/-- Identity of integrals assuming convergence of both. -/
def Rel (ν : Measure X) (f g : X → ℂ) (c : ℂ) : Prop :=
  Integrable f ν → Integrable g ν → ∫ x, f x ∂ν = c * ∫ x, g x ∂ν

theorem rs_continue (l : Filter ℂ) (ν : Measure X) (s : ℂ)
    {Z : π → τ → (TestFn) → Mer} (f : π → τ → (TestFn) → ℂ → X → ℂ)
    (p : ∀ ⦃Φ⦄, IsLocalSB Φ → ∀ v w, Part l ν s (f v w Φ) (Z v w Φ))
    (lin : ∀ t x, IsTrilin (fun v w Φ => f v w Φ t x))
    (diag : ∀ ⦃Φ⦄, IsLocalSB Φ → ∀ v w t g,
      Rel ν (f (π.ρ (ul d g) v) (τ.ρ g w) (vecT Φ g) t) (f v w Φ t) (nu (d/2-t) g))
    (tail : ∀ ⦃Φ⦄, IsLocalSB Φ → ∀ v w t ⦃u⦄, u ∈ unip d K →
      Rel ν (f (π.ρ (block₂ _ _ rfl (1,u)) v) w Φ t) (f v w Φ t) (ψ (simpleSum u)))

    (radic : ∀ ⦃Φ⦄, IsLocalSB Φ → 0 < d → ∀ v w t A,
      Rel ν (f (π.ρ (rad₂ _ _ rfl A) v) w Φ t) (f v w (columnMod ψ Φ A) t) 1) :
    IsRS ψ rfl π τ (d/2-s) (fun v w Φ => Z v w Φ s) where
  add_left h v v' w := (p h _ _).add (p h _ _) (p h _ _)
    fun t x => (lin t x).add_left h v v' w
  smul_left h c v w := (p h _ _).smul (p h _ _) fun t x => (lin t x).smul_left h c v w
  add_right h v w w' := (p h _ _).add (p h _ _) (p h _ _)
    fun t x => (lin t x).add_right h v w w'
  smul_right h c v w := (p h _ _).smul (p h _ _) fun t x => (lin t x).smul_right h c v w
  add_test h k v w := (p (h.add_ultra k) _ _).add (p h _ _) (p k _ _)
    fun t x => (lin t x).add_test h k v w
  smul_test h c v w := (p (h.smul_ultra c) _ _).smul (p h _ _)
    fun t x => (lin t x).smul_test h c v w

  equiv {Φ} h g v w := by
    let c := Mer.reflect (d/2) (nuMer g)
    have e (t) : c t = nu (d/2-t) g := nuMer_apply _ _
    simp only [Mirabolic.nu,normPow_det,← e]
    refine (p (sb_vecT h g) _ _).factor (p h _ _)
      (fun t => (Mer.reflect_mem_Reg ..).mpr (nuMer_reg ..)) (fun t => ?_)
    rw [show (Mer.reflect (d/2) (nuMer g)) t = _ from e t]
    exact diag h v w t g
  unip {Φ} h {u} hu v w := (p h _ _).scalar (p h _ _) (fun t => tail h v w t hu)
  rad hd {Φ} h A v w := by
    rw [← show columnMod ψ Φ A = _ from funext (columnMod_apply ψ Φ A hd)]
    have hc : IsLocalSB (columnMod ψ Φ A) := sb_modulate ψ h _
    exact ((p h _ _).scalar (p hc _ _) (fun t => radic h hd v w t A)).trans (one_mul _)


omit [LocalFld K] [IsUltrametricDist K] in
lemma trilin_wh (L : wh ψ π) (M : wh ψ⁻¹ τ) (g : MGL (m+d) K) (h : MGL m K)
    (ev : (TestFn) → ℂ) (c : ℂ)
    (add : ∀ ⦃Φ Φ'⦄, IsLocalSB Φ → IsLocalSB Φ' → ev (Φ+Φ') = ev Φ + ev Φ')
    (smul : ∀ ⦃Φ⦄, IsLocalSB Φ → ∀ b : ℂ, ev (b • Φ) = b * ev Φ) :
    IsTrilin (fun v w Φ => whFn L v g * whFn M w h * ev Φ * c) := by
  constructor
  · intros; simp [add_mul]
  · intros; simp [mul_assoc]
  · intros; simp [add_mul, mul_add]
  · intros; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
  · intro Φ Φ' a b v w; rw [add a b]; ring
  · intro Φ a z v w; rw [smul a]; ring

omit [LocalFld K] [IsUltrametricDist K] in
lemma testsFn (L : wh ψ π) (M : wh ψ⁻¹ τ) {Φ} (h : IsLocalSB Φ) (v : π) (w : τ) :
    Tests ψ π τ (whFn L v) (whFn M w) Φ :=
  ⟨whFn_mem _ _,whFn_mem _ _,h⟩


omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_block_left {n : ℕ} (e : m+d=n) {W : MGL n K → ℂ} (hw : ψ.IsWhittaker W)
    {u v} (hu : u ∈ unip m K) (hv : v ∈ unip d K) (g : MGL n K) :
    W (block₂ m d e (u,v) * g) = ψ (simpleSum u + simpleSum v) * W g := by
  rw [hw.eq ((block₂_mem_unip ..).mpr ⟨hu,hv⟩), simpleSum_block₂]

omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_block_both {W : MGL (m+d) K → ℂ} (hw : ψ.IsWhittaker W)
    (g : MGL m K) {u} (hu : u ∈ unip d K) :
    W (ul d g * block₂ m d rfl (1,u)) = ψ (simpleSum u) * W (ul d g) := by
  have e : ul d g * block₂ m d rfl (1,u) = block₂ m d rfl (1,u) * ul d g := by
    rw [ul_eq,← map_mul,← map_mul]; simp
  rw [e, wh_block_left _ hw (Subgroup.one_mem _) hu]; simp

omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_ul_rad (hm : 0 < m) (hd : 0 < d)
    {W : MGL (m+d) K → ℂ} (hw : ψ.IsWhittaker W)
    (A : Matrix (Fin m) (Fin d) K) (g : MGL m K) :
    W (ul d g * rad₂ _ _ rfl A) = ψ ((lastRow g ᵥ* A) ⟨0,hd⟩) * W (ul d g) := by

  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [ul_eq, block₂_mul_rad₂, hw.eq (rad₂_mem_unip ..),
    simpleSum_rad₂ _ _ (Fin.last n) ⟨0,hd⟩ rfl rfl]
  simp only [inv_one,Units.val_one, Matrix.mul_one,
    show lastRow g = _ from funext (lastRow_apply g)]
  rfl


lemma Rel.pointwise {ν : Measure X} {f g : X → ℂ} {c : ℂ}
    (h : ∀ x, f x = c * g x) : Rel ν f g c := by
  intro _ _
  simp_rw [h]
  exact integral_const_mul _ _

variable [Analysis] [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

lemma Good.primal_rs (p : Good ψ π τ μ) (L : wh ψ π) (M : wh ψ⁻¹ τ) :
    ∀ᶠ s in leftHalf, IsRS ψ rfl π τ (d/2-s)
      (fun v w Φ => primalZ μ (whFn L v) (whFn M w) Φ s) := by
  filter_upwards [p.reg_left] with s hs
  apply rs_continue rightHalf μ s (fun v w => primal (whFn L v) (whFn M w))
  · intro Φ h v w
    have t := testsFn L M h v w
    exact ⟨hs t,p.primal_right.mono fun _ e => e t,right_neBot⟩
  · intro z x
    exact trilin_wh _ _ _ _ (fun Φ => Φ (lastRow x)) _ (by intros; rfl) (by intros; rfl)
  · intro Φ h v w z g _ _
    have t := testsFn L M h v w
    have i := p.measure.right (t.primal_lc z).continuous.measurable (t.primal_inv z) g
    rw [whFn_ρ, whFn_ρ, ← i.integral_eq, ← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only
    rw [primal_mul, show (d:ℂ)/2-z = -(z-d/2) by ring, nu_neg,
      mul_comm _ (nu _ _), inv_mul_cancel_left₀ (nu_ne_zero _ _)]

  · intro Φ _ v w z u hu
    refine Rel.pointwise (fun x => ?_)
    unfold primal
    rw [whFn_ρ]
    dsimp only
    rw [wh_block_both (Whittaker_isWhittaker (whFn_mem L v)) x hu]
    simp only [mul_assoc, ul]
  · intro Φ _ hd v w z A
    refine Rel.pointwise (fun x => ?_)
    unfold primal
    rw [whFn_ρ, one_mul, columnMod_apply ψ Φ A hd]
    dsimp only
    rw [wh_ul_rad p.pos hd (Whittaker_isWhittaker (whFn_mem L v)) A x]
    unfold ul
    ring

end OAI.NumberTheory.Langlands.FiniteRS
