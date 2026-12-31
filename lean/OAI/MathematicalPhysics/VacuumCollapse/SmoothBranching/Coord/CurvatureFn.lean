module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Curvature as a function of jets

Utilities for estimates on the far strip in double null gauge. Here we
record smooth dependence of coordinate curvature components on raw
coordinate metric jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

abbrev J1 (n : ℕ) := Mat n n × (Fin n → Mat n n)
abbrev J2 (n : ℕ) := Mat n n × (Fin n → Mat n n) × (Fin n → Fin n → Mat n n)

variable {n : ℕ}

def j1 (g : V n → Mat n n) (x : V n) : J1 n :=
  (g x, fun i => pd i g x)

def j2 (g : V n → Mat n n) (x : V n) : J2 n :=
  (g x, (fun i => pd i g x), fun i j => pd i (pd j g) x)

def christ (r : J1 n) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, r.1⁻¹ i l * (r.2 j k l + r.2 k j l - r.2 l j k)

def lower (p : J2 n) : J1 n := (p.1, p.2.1)

def dLower (p : J2 n) (i : Fin n) : J1 n :=
  (p.2.1 i, p.2.2 i)

def dChrist (p : J2 n) (i : Fin n) : T3 n :=
  fderiv ℝ christ (lower p) (dLower p i)

def upr (γ : T3 n) (dγ : Fin n → T3 n) : T4 n :=
  fun i j k l => dγ k i l j - dγ l i k j +
    ∑ a, (γ i k a * γ a l j - γ i l a * γ a k j)

def riemannUp (p : J2 n) : T4 n :=
  upr (christ (lower p)) (dChrist p)

def riemann (p : J2 n) : T4 n :=
  fun i j k l => ∑ a, p.1 i a * riemannUp p a j k l

def ricci (p : J2 n) : Mat n n :=
  Matrix.of fun j l => ∑ i, riemannUp p i j i l

def scalar (p : J2 n) : ℝ :=
  ∑ i, ∑ j, p.1⁻¹ i j * ricci p i j

def schouten (p : J2 4) : Mat 4 4 :=
  (1/2 : ℝ) • (ricci p - (scalar p / 6) • p.1)

def weyl (p : J2 4) : T4 4 :=
  riemann p - kulkarni p.1 (schouten p)

variable {k : ℕ∞ω} {g : V n → Mat n n} {x : V n}

theorem cd_j1 (hg : ContDiffAt ℝ (k+1) g x) :
    ContDiffAt ℝ k (j1 g) x :=
  (hg.of_le (le_self_add ..)).prodMk (contDiffAt_pi.mpr fun i => hg.pd i le_rfl)

theorem cd_j2 (hg : ContDiffAt ℝ (k+1+1) g x) :
    ContDiffAt ℝ k (j2 g) x := by
  have h := cd_j1 (k := k) (hg.of_le (le_self_add ..))
  exact h.fst.prodMk (h.snd.prodMk (contDiffAt_pi.mpr fun i =>
    contDiffAt_pi.mpr fun j => (hg.pd j le_rfl).pd i le_rfl))

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}

lemma cd3 {v : E → T3 n} :
    ContDiffAt ℝ k v e ↔ ∀ i j l, ContDiffAt ℝ k (fun p => v p i j l) e := by
  simp only [contDiffAt_pi]

lemma cd4 {v : E → T4 n} :
    ContDiffAt ℝ k v e ↔ ∀ i j l a, ContDiffAt ℝ k (fun p => v p i j l a) e := by
  simp only [contDiffAt_pi]

end

theorem cd_christ {r : J1 n} (h : r.1.det ≠ 0) :
    ContDiffAt ℝ k christ r := by
  have hs : ContDiffAt ℝ k Prod.snd r := contDiffAt_snd
  have hd (a b c) := (contDiffAt_pi.mp hs a).matrix_elem b c
  have hi : ContDiffAt ℝ k (fun p => p.1⁻¹) r := contDiffAt_fst.matrix_inv h
  exact cd3.mpr fun i j l => contDiffAt_const.mul
    (ContDiffAt.sum fun a _ =>
      (hi.matrix_elem i a).mul (((hd j l a).add (hd l j a)).sub (hd a j l)))

theorem cd_lower : ContDiff ℝ k (lower (n := n)) :=
  contDiff_fst.prodMk contDiff_snd.fst

theorem cd_dLower (i : Fin n) :
    ContDiff ℝ k (fun p => dLower p i) :=
  (contDiff_pi.mp contDiff_snd.fst i).prodMk (contDiff_pi.mp contDiff_snd.snd i)

variable {p : J2 n}

theorem cd_dChrist (h : p.1.det ≠ 0) : ContDiffAt ℝ k dChrist p := by
  have h1 : ContDiffAt ℝ (k+1) christ (lower p) := cd_christ h
  have h2 : ContDiffAt ℝ k (fderiv ℝ christ ∘ lower) p :=
    (h1.fderiv_right le_rfl).comp p cd_lower.contDiffAt
  exact contDiffAt_pi.mpr fun i => h2.clm_apply (cd_dLower i).contDiffAt

theorem cd_riemannUp (h : p.1.det ≠ 0) : ContDiffAt ℝ k riemannUp p := by
  have h1 : ContDiffAt ℝ k christ (lower p) := cd_christ h
  have hc := cd3.mp (h1.comp p cd_lower.contDiffAt)
  have hd := cd4.mp (cd_dChrist (k := k) h)
  exact cd4.mpr fun i j a b =>
    ((hd a i b j).sub (hd b i a j)).add (ContDiffAt.sum fun l _ =>
      ((hc i a l).mul (hc l b j)).sub ((hc i b l).mul (hc l a j)))

theorem cd_riemann (h : p.1.det ≠ 0) : ContDiffAt ℝ k riemann p := by
  have hu := cd4.mp (cd_riemannUp (k := k) h)
  exact cd4.mpr fun i j a b => ContDiffAt.sum fun l _ =>
    (contDiffAt_fst.matrix_elem i l).mul (hu l j a b)

theorem cd_ricci (h : p.1.det ≠ 0) : ContDiffAt ℝ k ricci p :=
  contDiffAt_matrix.mpr fun j l =>
    show ContDiffAt ℝ k (fun p => ∑ i, riemannUp p i j i l) p from
      ContDiffAt.sum fun i _ => cd4.mp (cd_riemannUp h) i j i l

theorem cd_scalar (h : p.1.det ≠ 0) : ContDiffAt ℝ k scalar p := by
  have hi : ContDiffAt ℝ k (fun p => p.1⁻¹) p := contDiffAt_fst.matrix_inv h
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hi.matrix_elem i j).mul ((cd_ricci h).matrix_elem i j)

theorem cd_schouten {p : J2 4} (h : p.1.det ≠ 0) : ContDiffAt ℝ k schouten p :=
  (show ContDiffAt ℝ k (fun _ => (1/2 : ℝ)) p from contDiffAt_const).smul
    ((cd_ricci h).sub (((cd_scalar h).div_const 6).smul contDiffAt_fst))

theorem cd_weyl {p : J2 4} (h : p.1.det ≠ 0) : ContDiffAt ℝ k weyl p := by
  have hm : ContDiffAt ℝ k Prod.fst p := contDiffAt_fst
  have hs := cd_schouten (k := k) h
  have hk : ContDiffAt ℝ k (fun p => kulkarni p.1 (schouten p)) p :=
    cd4.mpr fun i j a b =>
      ((((hm.matrix_elem i a).mul (hs.matrix_elem j b)).add
        ((hs.matrix_elem i a).mul (hm.matrix_elem j b))).sub
        ((hm.matrix_elem i b).mul (hs.matrix_elem j a))).sub
        ((hs.matrix_elem i b).mul (hm.matrix_elem j a))
  exact (cd_riemann h).sub hk

theorem christ_j1 (g : V n → Mat n n) (x : V n) :
    christ (j1 g x) = Coord.christ g x := rfl

theorem dLower_j2 (hg : ContDiffAt ℝ 2 g x) (i : Fin n) :
    dLower (j2 g x) i = pd i (j1 g) x := by
  have hd (j : Fin n) : DifferentiableAt ℝ (pd j g) x :=
    (hg.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have h : DifferentiableAt ℝ (fun y j => pd j g y) x := differentiableAt_pi.mpr hd
  unfold j1
  rw [pd_prodMk (hg.differentiableAt (by decide)) h, pd_pi hd]
  rfl

theorem dChrist_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    dChrist (j2 g x) = fun i => pd i (Coord.christ g) x := by
  have h : ContDiffAt ℝ 1 christ (j1 g x) := cd_christ hd
  funext i
  change dChrist (j2 g x) i = pd i (christ ∘ j1 g) x
  rw [pd_comp (h.differentiableAt one_ne_zero)
        ((cd_j1 (k := 1) hg).differentiableAt one_ne_zero),
      dChrist, dLower_j2 hg]
  rfl

theorem riemannUp_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    riemannUp (j2 g x) = Coord.riemannUp g x := by
  rw [riemannUp, dChrist_j2 hg hd]
  rfl

theorem riemann_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    riemann (j2 g x) = Coord.riemann g x := by
  unfold riemann
  rw [riemannUp_j2 hg hd]
  rfl

theorem ricci_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    ricci (j2 g x) = Coord.ricci g x := by
  rw [ricci, riemannUp_j2 hg hd]
  rfl

theorem scalar_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    scalar (j2 g x) = Coord.scalar g x := by
  rw [scalar, ricci_j2 hg hd]
  rfl

variable {g : V 4 → Mat 4 4} {x : V 4}

theorem schouten_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    schouten (j2 g x) = Coord.schouten g x := by
  rw [schouten, ricci_j2 hg hd, scalar_j2 hg hd]
  rfl

theorem weyl_j2 (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    weyl (j2 g x) = Coord.weyl g x := by
  rw [weyl, riemann_j2 hg hd, schouten_j2 hg hd]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn
