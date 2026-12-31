module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compress

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Trace identities from a diagonal spike kernel. -/
structure Kernel (f : Form (ST ι)) (a b : Route) (p q : ℝ) : Prop where
  value i j : f (a.atV (spike i)) (b.atV (spike j)) =
    q + if i=j then p-q else 0

namespace Kernel

variable {f : Form (ST ι)} {a b : Route} {p q : ℝ}

lemma part (h : Kernel f a b p q) (P Q : Finset ι) :
    f (a.part P) (b.part Q) =
      P.card * Q.card * q + ((P ∩ Q).card : ℝ) * (p-q) := by
  simp only [Route.part,f.sum1,f.sum2,h.value,Finset.sum_add_distrib]
  simp [mul_sub,mul_assoc]

lemma total_part (h : Kernel f a b p q) (P : Finset ι) :
    f (a.total ι) (b.part P) = P.card * (Fintype.card ι * q + (p-q)) := by
  rw [Route.total,h.part,Finset.univ_inter,Finset.card_univ]
  ring

lemma total (h : Kernel f a b p q) :
    f (a.total ι) (b.total ι) = Fintype.card ι * (Fintype.card ι * q + (p-q)) := by
  simpa [Route.total] using h.total_part Finset.univ

lemma avg [Nonempty ι] (h : Kernel f a b p q) :
    f (a.avg ι) (b.avg ι) = q + (p-q)/(Fintype.card ι) := by
  have hp := card_pos_real ι
  rw [Route.avg, Route.avg, f.smul1,f.smul2,h.total]
  field_simp


end Kernel

lemma kernel_template (g h : Lane) :
    Kernel (template ι) (route g) (route h) (if g.2=h.2 then 1 else -1) 0 := by
  constructor
  intro i j
  change template ι (probe g.1 (atSign g.2 (spike i))) (probe h.1 (atSign h.2 (spike j))) = _
  by_cases e : i = j
  · simp [e]
  · simp [e,Ne.symm e]

lemma kernel_templateE (κ) (g h : Lane) :
    Kernel (templateE κ ι) (route g) (route h)
      ((if g.2=h.2 then 1 else -1) - if g=h then κ g.1 else 0)
      (if g=h then -κ g.1 / 2 else 0) := by
  constructor
  intro i j
  change templateE κ ι (probe g.1 (atSign g.2 (spike i))) (probe h.1 (atSign h.2 (spike j))) = _
  rw [templateE_atSign]
  by_cases e : g=h
  · subst h
    by_cases t : i=j
    · simp [t]
    · simp [t,Ne.symm t]; ring
  · have he : ¬(g.1=h.1 ∧ g.2=h.2) := fun h => e (Prod.ext h.1 h.2)
    by_cases t : i=j
    · simp [t,he,e]
    · simp [t, Ne.symm t,he,e]

lemma template_lane_part (g : Lane) (P Q : Finset ι) :
    template ι ((route g).part P) ((route g).part Q) = (P ∩ Q).card := by
  simp [(kernel_template g g).part]

omit [Fintype ι] in
lemma moment_one : moment (1 : ST ι) = 0 := by
  ext
  simp [moment_apply,one_apply]

lemma template_one (Y) : template ι 1 Y = 0 := by simp [template_apply,moment_one]

omit [DecidableEq ι] in
lemma dot_atSign (d) (x y : ι → ℝ) : atSign d x ⬝ᵥ atSign d y = x ⬝ᵥ y := by
  fin_cases d <;>
    simp [dotProduct,Signed,Fintype.sum_prod_type,atSign_apply]

omit [DecidableEq ι] in
lemma mass_lane (g : Lane) (x : ι → ℝ) : mass ((route g).atV x) = x ⬝ᵥ x := by
  change mass (probe g.1 (atSign g.2 x)) = _
  rw [mass_probe,dot_atSign]

lemma mass_lane_part (g : Lane) (P : Finset ι) :
    mass ((route g).part P) = P.card := by simp [Route.part,mass_lane]

lemma mass_lane_avg [Nonempty ι] (g : Lane) :
    mass ((route g).avg ι) = 1 := by
  simp only [Route.avg,Route.total,map_smul,mass_lane_part,smul_eq_mul,Finset.card_univ]
  exact inv_mul_cancel₀ (card_pos_real ι).ne'

lemma Legal.w_one {s : SS ι} (h : Legal (tests _) s) {b : ℝ}
    (hL : ∀ g, s.w ((route g).total ι) ≤ b) : s.w 1 ≤ 16*b := by
  let X (g : Lane) := (route g).total ι
  have e : (1 : ST ι) = (X (0,0) + X (0,1)) + (X (1,0) + X (1,1)) := by
    rw [←sum_lane_total]
    convert Fintype.sum_prod_type X using 1
    simp [Fin.sum_univ_two]
  have hx (g) : X g ∈ tests _ := (route g).total_mem
  have hx2 (d) := (tests_cone _).add (hx (d,0)) (hx (d,1))
  have hb (d) : s.w (X (d,0)+X (d,1)) ≤ 4*b := (h.w_add (tests_cone _) (hx _) (hx _)).trans (by
    linear_combination 2*hL (d,0) + 2*hL (d,1))
  rw [e]
  exact (h.w_add (tests_cone _) (hx2 _) (hx2 _)).trans (by linarith [hb 0,hb 1])

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
