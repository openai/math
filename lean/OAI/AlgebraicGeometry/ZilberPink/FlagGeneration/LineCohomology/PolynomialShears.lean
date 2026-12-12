module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.SmoothLoops
public import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Polynomial motions suffice

Uniform SA family of planar maps containing homeomorphisms
matching any two finite configurations. Elementary Lagrange
interpolation written inline to exploit SA-friendliness. Use
Cuts for projection. Shears and quarter turns.
-/
open OAI.NumberTheory.Transcendence Geo

namespace PlaneShears
variable {d : ℕ}

abbrev Param (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

def slide (p : Param d) (x : ℝ) :=
  ∑ i, p.2 i * ∏ j ∈ Finset.univ.erase i, (x - p.1 j)

lemma slides {s : Fin d → ℝ} (h : Function.Injective s) (v : Fin d → ℝ) :
    ∃ p, ∀ i, slide (d := d) p (s i) = v i := by
  refine ⟨(s, fun i => v i / ∏ j ∈ Finset.univ.erase i, (s i-s j)), fun i => ?_⟩
  unfold slide
  dsimp only
  rw [Finset.sum_eq_single i]
  · exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j m =>
      sub_ne_zero.mpr (h.ne (Finset.ne_of_mem_erase m).symm))
  · intro j _ n
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨n.symm, Finset.mem_univ i⟩) (sub_self _))
  · simp

/-- Shear and turn. -/
def planeShear (p : Param d) (z : ℂ) : ℂ :=
  (slide p z.re : ℂ) + Complex.I * z

def shearHomeomorph (p : Param d) : ℂ ≃ₜ ℂ where
  toFun := planeShear p
  invFun z := Complex.I * ((slide p z.im : ℂ)-z)
  left_inv := by intro z; apply Complex.ext <;> simp [planeShear]
  right_inv := by intro z; apply Complex.ext <;> simp [planeShear]
  continuous_toFun := by unfold planeShear slide; fun_prop
  continuous_invFun := by unfold slide; fun_prop

abbrev Space (d : ℕ) := (ℂ × ℂ) × (Param d × Param d)

def motion (p : Space d) (z : ℂ) :=
  p.1.2 * planeShear p.2.2 (planeShear p.2.1 (p.1.1 * z))

lemma motion_sa : SA Set.univ (fun v : Space d × ℂ => motion v.1 v.2) := by
  unfold motion planeShear slide; sadef

lemma motion_smooth : ContDiff ℝ 1 (fun v : Space d × ℂ => motion v.1 v.2) := by
  unfold motion planeShear slide
  simp only [← Complex.ofRealCLM_apply, ← Complex.reCLM_apply]
  fun_prop

lemma project {x : Fin d → ℂ} (h : Function.Injective x) :
    ∃ c : ℂ, c ≠ 0 ∧ Function.Injective (fun i => (c*x i).re) := by
  obtain ⟨a⟩ := Curves.Bipartite.Cuts.exists_cuts h
  refine ⟨_,a.c_ne, fun i j e => ?_⟩
  by_contra n
  have q := a.sep i j n
  dsimp only at e
  rw [e,dist_self] at q
  linarith [a.pos]

lemma matchPoints {x y : Fin d → ℂ} (h : Function.Injective x) (k : Function.Injective y) :
    ∃ (p : Space d) (f : ℂ ≃ₜ ℂ), motion p = f ∧ ∀ i, f (x i) = y i := by
  obtain ⟨c,u,a⟩ := project h
  obtain ⟨c',v',b⟩ := project k
  let g := Complex.I * c'
  have v : g ≠ 0 := mul_ne_zero Complex.I_ne_zero v'
  obtain ⟨p,r⟩ := slides a fun i => (c'*y i).re + (c*x i).im
  obtain ⟨q,s⟩ := slides b fun i => (g*y i).re + (c*x i).re
  refine ⟨((c,g⁻¹),p,q), (Homeomorph.mulLeft₀ c u).trans
    ((shearHomeomorph p).trans ((shearHomeomorph q).trans (Homeomorph.mulLeft₀ _ (inv_ne_zero v)))),
    rfl, fun i => ?_⟩
  have m : (planeShear p (c*x i)).re = (c'*y i).re := by
    rw [planeShear,Complex.add_re,Complex.ofReal_re,r]
    simp; abel
  have n (p : Param d) (z : ℂ) : (planeShear p z).im = z.re := by simp [planeShear]
  change g⁻¹ * planeShear q (planeShear p (c*x i)) = y i
  rw [inv_mul_eq_iff_eq_mul₀ v]
  apply Complex.ext
  · rw [planeShear,Complex.add_re,Complex.ofReal_re,m,s,Complex.mul_re Complex.I,n]
    simp only [Complex.I_re,Complex.I_im,zero_mul,one_mul]; abel
  · rw [n,m]; simp [g,mul_assoc]

lemma matchSets (t : 0 < d) {A B : Set ℂ} (a : Aᶜ.ncard = d) (b : Bᶜ.ncard = d) :
    ∃ (p : Space d) (f : A ≃ₜ B), ∀ z : A, motion p z = f z := by
  have e (S : Set ℂ) (h : S.ncard = d) : Nonempty (Fin d ≃ S) := by
    let := (Set.finite_of_ncard_pos (h.symm ▸ t)).fintype
    exact ⟨(Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard _).trans h)).symm⟩
  obtain ⟨x⟩ := e _ a
  obtain ⟨y⟩ := e _ b
  obtain ⟨p,f,m,s⟩ := matchPoints (Subtype.val_injective.comp x.injective)
    (Subtype.val_injective.comp y.injective)
  refine ⟨p, f.subtype ?_, fun _ => congrFun m _⟩
  intro z; rw [← not_iff_not]
  constructor
  · intro h
    rw [show z = x (x.symm ⟨z,h⟩) from by simp]
    have r (i) : f (x i) = y i := s i
    rw [r]; exact (y _).prop
  · intro h
    have r : (x (y.symm ⟨f z,h⟩)).val = z :=
      f.injective ((s _).trans (congrArg Subtype.val (y.apply_symm_apply _)))
    exact r ▸ (x _).prop
