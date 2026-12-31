module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD

/-! # Locality of the equations -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open Filter Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : ℝ} {s t : Pt → E} {p : Pt}

/-- First order agreement tested on components and in directions indexed by I.
Used to handle jet congruence (assuming differentiability), germ congruence
(without regularity), and intrinsic constraints involving only tangential
derivatives. -/
public structure FirstAgree (I : Set (Fin 4)) (e : ℝ) (s t : Pt → E) (p : Pt) : Prop where
  val : s p = t p
  de : ∀ (L : E →L[ℝ] ℂ) (i), i ∈ I → D e (L ∘ s) p i = D e (L ∘ t) p i

theorem agree_germ (h : s =ᶠ[𝓝 p] t) : FirstAgree Set.univ e s t p :=
  ⟨h.self_of_nhds, fun L _ _ => by rw [D_Drow, D_Drow, (h.fun_comp L).fderiv_eq]⟩

theorem agree_jet (hs : DifferentiableAt ℝ s p) (ht : DifferentiableAt ℝ t p)
    (v : s p = t p) (d : fderiv ℝ s p = fderiv ℝ t p) : FirstAgree Set.univ e s t p :=
  ⟨v, fun L _ _ => by
    rw [D_Drow, D_Drow, (L.hasFDerivAt.comp p hs.hasFDerivAt).fderiv, d,
      (L.hasFDerivAt.comp p ht.hasFDerivAt).fderiv]⟩

theorem FirstAgree.ce {I} (h : FirstAgree I e s t p)
    (L : E →L[ℝ] Row) {i j} (hi : i ∈ I) (hj : j ∈ I) :
    curl e (L ∘ s) p i j = curl e (L ∘ t) p i j :=
  congrArg₂ (· - ·) (h.de ((ContinuousLinearMap.proj j).comp L) i hi)
    (h.de ((ContinuousLinearMap.proj i).comp L) j hj)

end

variable {e : ℝ} {l l' : Pt → ℝ} {s s' : Pt → State} {p : Pt}

namespace FirstAgree

public theorem F_slot {I} (hs : FirstAgree I e s s' p) (hl : FirstAgree I e l l' p)
    {i j} (hi : i ∈ I) (hj : j ∈ I) :
    F e l s p i j = F e l' s' p i j := by
  funext k
  simp only [F, Fa, Fb, Fc, Ft, Fq, Fy, hs.val, hl.val]
  exact if_congr .rfl (congrArg (· + _) (hs.ce State.aL hi hj)) <|
    if_congr .rfl (congrArg (· + _) (hs.ce State.bL hi hj)) <|
    if_congr .rfl (congrArg (· + _) (hs.ce State.cL hi hj)) <|
    if_congr .rfl (congrArg (· + _) (hs.ce State.tL hi hj)) <|
    if_congr .rfl (congrArg (· + _) (hs.ce State.qL hi hj))
      (congrArg (· + _) (hl.ce yL hi hj))

public theorem nab_slot {I} (hs : FirstAgree I e s s' p) (j) {i} (hi : i ∈ I) :
    nab e s p j i = nab e s' p j i := by
  rw [nab, nab, hs.val]
  exact congrArg (· + _) (hs.de (State.ψL j) i hi)

theorem full (hs : FirstAgree Set.univ e s s' p) (hl : FirstAgree Set.univ e l l' p)
    (h : FullAt e l s p) : FullAt e l' s' p := by
  have n : nab e s p = nab e s' p := funext fun _ => funext fun _ => hs.nab_slot _ trivial
  constructor
  · rw [← hs.val, ← hl.val]; exact h.good
  · intro i j
    rw [← hs.F_slot hl trivial trivial, h.curv]
  · intro j hj
    rw [← h.a j hj, A, A, n, hs.val]
  · intro j hj
    rw [← h.b j hj, B, B, n, hs.val, hl.val]

end FirstAgree

public section

theorem F_congr (hs : s =ᶠ[𝓝 p] s') (hl : l =ᶠ[𝓝 p] l') :
    F e l s p = F e l' s' p :=
  funext fun _ => funext fun _ => (agree_germ hs).F_slot (agree_germ hl) trivial trivial

theorem FullAt.congr (h : FullAt e l s p) (hs : s =ᶠ[𝓝 p] s') (hl : l =ᶠ[𝓝 p] l') :
    FullAt e l' s' p :=
  (agree_germ hs).full (agree_germ hl) h

theorem FullAt.congr_fderiv (h : FullAt e l s p)
    (hs : DifferentiableAt ℝ s p) (hs' : DifferentiableAt ℝ s' p)
    (hl : DifferentiableAt ℝ l p) (hl' : DifferentiableAt ℝ l' p)
    (sv : s p = s' p) (sd : fderiv ℝ s p = fderiv ℝ s' p)
    (lv : l p = l' p) (ld : fderiv ℝ l p = fderiv ℝ l' p) :
    FullAt e l' s' p :=
  (agree_jet hs hs' sv sd).full (agree_jet hl hl' lv ld) h

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
