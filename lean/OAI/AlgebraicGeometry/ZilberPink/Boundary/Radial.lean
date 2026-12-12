module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Jacobi

/-!
# Radial geometry of J

J splits into unipotent and Levi parts. We exhibit the weight cocharacter
`w`, the Levi retraction `lev` it contracts to, and the central line `u`.

`open scoped OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed` for some simp reductions.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri
open scoped QGrp

/-- Levi sub. -/
def L : S.G.Hom S.J where
  hom := {
    toFun := S.pack 0 0
    map_one' := S.pack_one
    map_mul' := by intro g g'; simp [S.pack_mul]
  }
  regular := S.pack_regular regular_const regular_const regular_id
  gal σ g := by
    change S.pack .. = S.J.gal σ (S.pack 0 0 g)
    rw [S.pack_gal, twist_zero, map_zero]

lemma L_eq (g) : S.L g = S.pack 0 0 g := rfl

lemma run_L (g x v y) :
    run (S.L g).val (tri x v y) = tri x (run g.val v) ((S.m g:ℂ)*y) := by
  simp [S.L_eq,S.run_pack]

lemma P_L (g) : S.P (S.L g) = g := S.P_pack ..

lemma L_inj : Function.Injective S.L := Function.LeftInverse.injective S.P_L

lemma P_surj : Function.Surjective S.P := fun g => ⟨_,S.P_L g⟩

lemma mj_L (g) : S.mj (S.L g) = S.m g := S.mj_pack ..

attribute [scoped simp] pack_eq pack_one P_pack mj_pack V_pack Z_pack P_L mj_L

/-- Levi retraction. -/
def lev : S.J.Hom S.J := S.L.comp S.P

lemma lev_eq (j) : S.lev j = S.L (S.P j) := rfl

lemma lev_L (g) : S.lev (S.L g) = S.L g := by simp [S.lev_eq]

lemma P_lev (j) : S.P (S.lev j) = S.P j := S.P_L _

lemma mj_lev (j) : S.mj (S.lev j) = S.mj j := by simp [S.lev_eq,S.m_P]

lemma lev_lev (j) : S.lev (S.lev j) = S.lev j := S.lev_L _

lemma lev_one (j) : S.lev j = 1 ↔ S.P j = 1 := (S.L_inj.eq_iff' (map_one _))

attribute [scoped simp] lev_L P_lev mj_lev lev_lev

/-- Weight. -/
def w : ℂˣ →* S.J := S.L.hom.comp S.scal

lemma w_eq (t) : S.w t = S.L (S.scal t) := rfl

lemma w_regular : Regular S.w := S.L.regular.comp S.scal_regular

lemma w_gal (σ t) : S.w (twist σ t) = S.J.gal σ (S.w t) := by
  rw [S.w_eq,S.w_eq,S.scal_gal,S.L.gal]

lemma run_w (t x v y) :
    run (S.w t).val (tri x v y) = tri x ((t:ℂ) • v) ((t:ℂ)^2*y) := by
  simp [S.w_eq,S.run_L,S.run_scal,S.m_scal]

lemma lev_w (t) : S.lev (S.w t) = S.w t := S.lev_L _

lemma P_w (t) : S.P (S.w t) = S.scal t := S.P_L _

lemma mj_w (t) : S.mj (S.w t) = t ^ 2 := by simp [S.w_eq,S.m_scal]

lemma commute_w (t g) : Commute (S.w t) (S.L g) :=
  (S.commute_scal t g).map S.L.hom

attribute [scoped simp] lev_w P_w mj_w

/-- Unipotent coordinates. -/
def N (v : n → ℂ) (z : ℂ) : S.J := S.pack v z 1

lemma N_regular {X : Type} [Preaffine X] [Affine X]
    {v : X → n → ℂ} {z : X → ℂ} (hv : Regular v) (hz : Regular z) :
    Regular (fun x => S.N (v x) (z x)) := S.pack_regular hv hz regular_const

lemma N_gal (σ v z) : S.J.gal σ (S.N v z) = S.N (twist σ v) (σ z) := by
  have e : S.G.gal σ 1 = 1 := Subtype.ext (twist_one _)
  rw [N,S.pack_gal,e]
  rfl

lemma run_N (v z x b y) :
    run (S.N v z).val (tri x b y) = tri x (x • v + b) (z*x + S.E v b + y) := by
  simp [N,S.run_pack,run_one]

lemma N_zero : S.N 0 0 = 1 := S.pack_one

lemma N_eq (v z v' z') : S.N v z = S.N v' z' ↔ v = v' ∧ z = z' := by simp [N]

lemma N_mul (v z v' z') :
    S.N v z * S.N v' z' = S.N (v+v') (z+z'+S.E v v') := by
  simp [N,S.pack_mul,run_one,add_right_comm]

lemma N_inv (v z) : (S.N v z)⁻¹ = S.N (-v) (-z) := by
  rw [inv_eq_of_mul_eq_one_right (b := S.N (-v) (-z)) (by simp [S.N_mul, S.alt, S.N_zero])]

lemma P_N (v z) : S.P (S.N v z) = 1 := S.P_pack ..

lemma mj_N (v z) : S.mj (S.N v z) = 1 := by simp [N]

lemma lev_N (v z) : S.lev (S.N v z) = 1 := (S.lev_one _).mpr (S.P_N ..)

lemma V_N (v z) : S.V (S.N v z) = v := S.V_pack ..

lemma Z_N (v z) : S.Z (S.N v z) = z := S.Z_pack ..

attribute [scoped simp] N_zero N_eq P_N mj_N lev_N V_N Z_N

lemma N_L (v z g) : S.N v z * S.L g = S.pack v z g := by
  simp [N,S.L_eq,S.pack_mul]

lemma radial (j) : S.N (S.V j) (S.Z j) * S.lev j = j :=
  (S.N_L ..).trans (S.repack j)

lemma eq_N {j} (h : S.lev j = 1) : j = S.N (S.V j) (S.Z j) := by
  simpa [h] using (S.radial j).symm

lemma L_conj (g v z) :
    S.L g * S.N v z * (S.L g)⁻¹ = S.N (run g.val v) ((S.m g:ℂ)*z) := by
  rw [mul_inv_eq_iff_eq_mul, S.N_L]
  simp [N,S.L_eq,S.pack_mul]

lemma w_conj (t v z) :
    S.w t * S.N v z * (S.w t)⁻¹ = S.N ((t:ℂ) • v) ((t:ℂ)^2*z) := by
  simp [S.w_eq,S.L_conj,S.run_scal,S.m_scal]

lemma w_conj_pack (t v z g) :
    S.w t * S.pack v z g * (S.w t)⁻¹ =
    S.pack ((t:ℂ) • v) ((t:ℂ)^2*z) g := by
  rw [← S.N_L, ← mul_assoc, mul_assoc, (S.commute_w ..).inv_left.eq.symm,
      ← mul_assoc, S.w_conj, S.N_L]

lemma shrink (j) : ∃ f : ℂ → S.J, Regular f ∧ f 0 = S.lev j ∧
    ∀ t : ℂˣ, f t = S.w t * j * (S.w t)⁻¹ := by
  induction j using casesPack with | _ v z g =>
  refine ⟨_, S.pack_regular (regular_id.smul (regular_const (y := v)))
    ((regular_id.pow 2).mul (regular_const (y := z))) (regular_const (y := g)),
    ?_, fun t => (S.w_conj_pack ..).symm⟩
  simp [S.lev_eq,S.L_eq]

lemma N_conj (b t v z) :
    S.N b t * S.N v z * (S.N b t)⁻¹ = S.N v (z + 2*S.E b v) := by
  rw [mul_inv_eq_iff_eq_mul, S.N_mul, S.N_mul, add_comm b, S.skew v b]
  congr 1
  ring

lemma conj_N (j v z) :
    j * S.N v z * j⁻¹ = S.N (run (S.P j).val v)
      ((S.mj j:ℂ)*z + 2*S.E (S.V j) (run (S.P j).val v)) := by
  induction j using casesPack
  rw [S.P_pack,S.V_pack,S.mj_pack, ← S.N_L, mul_inv_rev, mul_assoc _ (S.L _),
      ← mul_assoc, mul_assoc (S.N ..), S.L_conj, S.N_conj]

/-- Central line in the unipotent radical. -/
def u (z : ℂ) : S.J := S.N 0 z

lemma run_u (z x b y) :
    run (S.u z).val (tri x b y) = tri x b (z*x + y) := by
  simp [u, S.run_N]

lemma u_regular : Regular S.u := S.N_regular regular_const regular_id

lemma u_gal (σ z) : S.u (σ z) = S.J.gal σ (S.u z) := by
  simp [u,S.N_gal]

lemma u_zero : S.u 0 = 1 := S.N_zero

lemma u_add (x y) : S.u (x+y) = S.u x * S.u y := by simp [u,S.N_mul]

lemma u_inj : Function.Injective S.u := fun _ _ h => ((S.N_eq ..).mp h).2

lemma conj_u (j z) : j * S.u z * j⁻¹ = S.u ((S.mj j:ℂ)*z) := by simp [u,S.conj_N]

lemma lev_u (z) : S.lev (S.u z) = 1 := S.lev_N ..

lemma u_N (x v z) : S.u x * S.N v z = S.N v (x+z) := by simp [u,S.N_mul]

lemma centralizer {j} (h : ∀ v, Commute j (S.N v 0)) : j ∈ range S.u := by
  have conj (v) : j * S.N v 0 * j⁻¹ = S.N v 0 := by
    rw [mul_inv_eq_iff_eq_mul,(h v).eq]
  simp only [S.conj_N, mul_zero, zero_add, N_eq] at conj
  have hg : S.P j = 1 := run_ext_sub fun v => by
    rw [Subgroup.coe_one,run_one,(conj v).1]

  have hz : S.V j = 0 := S.separating fun v => by
    simpa [hg,run_one] using (conj v).2
  exact ⟨S.Z j, by rw [u,← hz,← S.eq_N ((S.lev_one _).mpr hg)]⟩

lemma mj_surj : Function.Surjective S.mj := fun t =>
  ⟨S.L (S.hG (t,1)),by rw [S.mj_L,S.m_hG,mul_one]⟩

lemma centerless : S.J.Centerless := by
  refine bot_unique fun j hj => ?_
  rw [Subgroup.mem_center_iff] at hj
  obtain ⟨z,rfl⟩ := S.centralizer (j := j) (fun _ => (hj _).symm)
  obtain ⟨g,hg⟩ := S.mj_surj (-1)
  have h := hj g
  rw [← mul_inv_eq_iff_eq_mul, S.conj_u,hg] at h
  have : -z = z := by simpa using S.u_inj h
  have : z = 0 := by linear_combination -this/2
  rw [this,S.u_zero]
  exact Subgroup.one_mem _

lemma normal (H : Subgroup S.J) (hH : H.Normal) (hn : H ≠ ⊥) (x) : S.u x ∈ H := by
  by_cases hx : x = 0
  · rw [hx,S.u_zero]; exact H.one_mem
  by_contra hb
  have meet {z} (hz : S.u z ∈ H) : z = 0 := by
    by_contra e
    obtain ⟨j,hj⟩ := S.mj_surj (Units.mk0 (x/z) (div_ne_zero hx e))
    exact hb (by simpa [S.conj_u,hj,e] using hH.conj_mem _ hz j)
  have meet' {j} (hj : j ∈ H) (hl : S.lev j = 1) : j = 1 := by
    suffices ∀ {v z}, S.N v z ∈ H → S.N v z = 1 by
      rw [S.eq_N hl] at hj ⊢
      exact this hj
    intro v z hj
    have hv : v = 0 := S.separating fun w => by
      have he := hH.conj_mem _ hj (S.N w 0)
      rw [S.N_conj,add_comm,← S.u_N,H.mul_mem_cancel_right hj] at he
      rw [S.skew v]
      simpa using meet he
    subst v
    rw [meet hj,S.N_zero]
  apply hn
  refine bot_unique fun j hj => ?_
  change j = 1
  obtain ⟨z,rfl⟩ := S.centralizer (j := j) (fun v => by
    symm
    rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one]
    exact meet' (H.mul_mem (hH.conj_mem _ hj _) (H.inv_mem hj)) (by simp))
  rw [meet hj,S.u_zero]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
