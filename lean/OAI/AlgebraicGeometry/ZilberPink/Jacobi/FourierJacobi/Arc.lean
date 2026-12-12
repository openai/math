module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Height
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLift

/-!
# Jacobi arcs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

lemma tube_high (x) : ∀ᶠ z in high, (x,z) ∈ c.tube :=
  let ⟨t,h⟩ := c.dom.tube_high x
  high_iff.mpr ⟨t,h.self_of_nhds⟩

lemma arc_hol {x z} (h : (x,z) ∈ c.tube) :
    HolAt (Function.uncurry c.arc) (x,z) :=
  c.dom.arc_hol h

lemma arc_slice {x z} (h : (x,z) ∈ c.tube) : HolAt (c.arc x) z :=
  (c.arc_hol h).comp (regAt_const.prodMk regAt_id)

lemma arc_gamma {g} (hg : g ∈ J.Gamma KJ) {x z} (h : (x,z) ∈ c.tube) :
    (J.act g x,z) ∈ c.tube ∧
    c.arc (J.act g x) z = B.act (c.I g) (c.arc x z) := by
  simpa [c.level.m_eq hg] using c.dom.arc_act
    (J.Gamma_moves KJ hg) (B.Gamma_moves KB (c.level.I_mem hg)) h

def nHom : Multiplicative ℂ →* J.P where
  toFun := c.n ∘ Multiplicative.toAdd
  map_one' := c.grp.n_zero
  map_mul' _ _ := c.grp.n_add ..

lemma n_neg (z) : c.n (-z) = (c.n z)⁻¹ := map_inv c.nHom (Multiplicative.ofAdd z)

lemma n_int_mem (k : ℤ) : c.n k ∈ J.Gamma KJ := by
  rw [show (k:ℂ) = k • (1:ℂ) by simp]
  have h : c.n (k • (1:ℂ)) = c.n 1 ^ k := map_zpow c.nHom (Multiplicative.ofAdd 1) k
  rw [h]; exact (J.Gamma KJ).zpow_mem c.level.n_mem k

lemma arc_add {x z u} (hu : c.n u ∈ J.Gamma KJ) (h : (x,z) ∈ c.tube) :
    (x,z+u) ∈ c.tube ∧
    c.arc x (z+u) = B.act (c.I (c.n u)) (c.arc x z) := by
  obtain ⟨ht,e⟩ := c.arc_gamma hu h
  obtain ⟨h',e'⟩ := c.dom.shift (-u) (z:=z+u) (by simpa using ht)
  simp only [← PointedDomain.act_mul (c.dom.n_moves _) (c.dom.n_moves _), ← c.grp.n_add,
    neg_add_cancel,c.grp.n_zero, PointedDomain.act_one, add_neg_cancel_right] at h' e'
  exact ⟨h',e'.trans e⟩

variable [DomainLaws] [PureDomainLaws]
abbrev stage := c.primeB.stage
abbrev venue := c.primeB.venue s c.crispB

def stride : c.stage.G := ⟨_, B.Gamma_moves KB (c.level.I_mem c.level.n_mem)⟩
lemma stride_mem : c.stride ∈ c.venue.Γ := c.level.I_mem c.level.n_mem

lemma arc_step {x z} (h : (x,z) ∈ c.tube) :
    c.arc x (z+1) = c.stride • c.arc x z :=
  (c.arc_add c.level.n_mem h).2

lemma arc_pair (x) (f : ℂ → B.dom)
    (hf : ∀ᶠ z in high, HolAt f z)
    (he : ∀ᶠ z in high, c.venue.p (c.arc x z) = c.venue.p (f z)) :
    ∃ g ∈ c.venue.Γ, ∀ᶠ z in high, g • c.arc x z = f z := by
  obtain ⟨t,h⟩ := high_iff.mp ((c.tube_high x).and (hf.and he))
  have cv : Convex ℝ {z : ℂ | t < z.im} := convex_halfSpace_gt Complex.imCLM.isLinear t
  obtain ⟨g,hg,e⟩ := c.venue.eqOn cv.isPreconnected
    (fun z hz => (c.arc_slice (h z hz).1).continuousAt.continuousWithinAt)
    (fun z hz => (h z hz).2.1.continuousAt.continuousWithinAt)
    (fun z hz => (h z hz).2.2)
  exact ⟨g,hg,(high_gt t).mono fun _ hz => e hz⟩

omit [DomainLaws] [PureDomainLaws] in
lemma high_add (u : ℂ) : Tendsto (fun z => z + u) high high := by
  refine tendsto_comap_iff.mpr ?_
  simp only [Function.comp_def,Complex.add_im]
  exact tendsto_atTop_add_const_right _ _ tendsto_comap

lemma arc_sep {x y}
    (he : ∀ᶠ z in high, c.venue.p (c.arc x z) = c.venue.p (c.arc y z)) :
    J.proj s KJ x = J.proj s KJ y := by
  obtain ⟨g,hg,e⟩ := c.arc_pair x _ ((c.tube_high y).mono fun _ => c.arc_slice) he
  obtain ⟨z,h,k,a,b⟩ := (e.and (((high_add 1).eventually e).and
    ((c.tube_high x).and (c.tube_high y)))).exists
  rw [c.arc_step a,c.arc_step b,← h,← mul_smul,← mul_smul] at k
  have comm := c.venue.smul_inj (c.venue.Γ.mul_mem hg c.stride_mem)
    (c.venue.Γ.mul_mem c.stride_mem hg) k
  exact c.level.proj_eq (b:=g.val) hg (congrArg Subtype.val comm) a b h

lemma arc_varies (x) (p) : ¬ ∀ᶠ z in high, c.venue.p (c.arc x z) = p := by
  obtain ⟨y,rfl⟩ := c.venue.surj p
  intro e
  obtain ⟨g,-,e⟩ := c.arc_pair x _ (.of_forall fun _ => regAt_const) e
  obtain ⟨z,h,k,a⟩ := (e.and (((high_add 1).eventually e).and (c.tube_high x))).exists
  rw [c.arc_step a] at k
  have eq := c.venue.free _ c.stride_mem _ (smul_left_cancel g (k.trans h.symm))
  refine one_ne_zero (c.grp.n_inj (c.grp.I_inj ?_))
  rw [c.grp.n_zero, map_one]
  exact congrArg Subtype.val eq

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
