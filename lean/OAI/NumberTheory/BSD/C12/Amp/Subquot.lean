module
public import OAI.NumberTheory.BSD.C12.Amp.Rank
public import OAI.NumberTheory.BSD.AG.Pos.Generated
public import OAI.NumberTheory.BSD.AG.VB.Twist

/-!
# Generation and VB subquotients of powers of a line

If lines cogenerate, every VB is a subquotient of a direct sum of
copies of *any* chosen line.
-/

public section

namespace OAI.NumberTheory.BSD.AG

open VB

variable {X : Space} {L : Line X}

theorem Line.Generated.covers (h : L.Generated) (V : VB X) :
    Covers V (V.twist L) := by
  obtain ⟨n, s, hs, hp⟩ := Line.generated_iff.mp h
  refine ⟨Fin n, inferInstance, fun i => (hs i).act V, ?_⟩
  intro p
  obtain ⟨i, hi⟩ := hp p
  use i
  exact hi.smul_bijective

namespace VB

variable {v : VB X → ℝ}

theorem InjGrowth.twist (h : InjGrowth v) (V : VB X) (hg : L.Generated) :
    v V ≤ v (V.twist L) :=
  h.covers (hg.covers V)

theorem SurjGrowth.twist (h : SurjGrowth v) (V : VB X) (hg : L.Generated) :
    v (V.twist L) ≤ v V :=
  h.covers (hg.covers V)

variable {V W : VB X}

theorem Covers.quot (h : Covers V W) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (p : VB.pi (fun _ : ι => V) ⟶ᵥ W), p.Surj := by
  classical
  obtain ⟨ι, fin, f, hf⟩ := h
  cases nonempty_fintype ι
  refine ⟨ι, inferInstance, inferInstance, Hom.copi f, ?_⟩
  intro x y
  obtain ⟨i,hi⟩ := hf x
  obtain ⟨z,rfl⟩ := hi.surjective y
  exact ⟨_, congrArg (fun g => g.fiber x z) (Hom.copi_single f i)⟩

private theorem copies_embed
    (I : Type) [Fintype I] [DecidableEq I]
    {J : Type} [Fintype J] [DecidableEq J]
    {f : V ⟶ᵥ VB.pi (fun _ : J => W)} (hf : f.Inj) :
    ∃ g : VB.pi (fun _ : I => V) ⟶ᵥ VB.pi (fun _ : I × J => W), g.Inj := by
  refine ⟨Hom.pi fun ij =>
    (proj _ ij.2).comp (f.comp (proj _ ij.1)), ?_⟩
  intro p x y h
  apply (piFiber _ p).injective
  funext i
  apply hf p
  apply (piFiber _ p).injective
  funext j
  exact congrArg (fun z => piFiber _ p z (i,j)) h

end VB

namespace Space.HasLines

theorem diff_gen (hX : X.HasLines) (L : Line X) :
    ∃ M N : Line X, M.Generated ∧ N.Generated ∧ L = M - N := by
  obtain ⟨M,n,f,hf⟩ := hX ((0 : Line X).vb.prod L.vb)
  have hM := Line.Generated.sub_of_inj (hf.comp (inj_inl _ _))
  rw [sub_zero] at hM
  exact ⟨M, M - L, hM, Line.Generated.sub_of_inj (hf.comp (inj_inr _ _)), by abel⟩

theorem subquot (hX : X.HasLines) (V : VB X) (L : Line X) :
    ∃ (W : VB X) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (i : W ⟶ᵥ VB.pi (fun _ : ι => L.vb)) (p : W ⟶ᵥ V), i.Inj ∧ p.Surj := by
  obtain ⟨M,n,f,hf⟩ := hX (V.prod L.vb)
  have hgen := Line.Generated.sub_of_inj (hf.comp (inj_inr _ _))
  let U := V.twist (-(M - L))
  have hc : Covers U V := by
    have := hgen.covers U
    change Covers U ((V.twist _).twist _) at this
    rwa [twist_twist, neg_add_cancel, twist_zero] at this
  obtain ⟨g,hg⟩ : ∃ g : U ⟶ᵥ VB.pi (fun _ : Fin n => L.vb), g.Inj := by
    have he : (VB.pi (fun _ : Fin n => M.vb)).twist (-(M - L)) =
        VB.pi (fun _ : Fin n => L.vb) := by
      rw [pi_twist, line_twist, show M + -(M - L) = L by abel]
    rw [← he]
    exact ⟨(f.comp (inl _ _)).twist _, hf.comp (inj_inl _ _)⟩
  obtain ⟨I, fin, dec, p, hp⟩ := hc.quot
  obtain ⟨i,hi⟩ := copies_embed I hg
  exact ⟨_, I × Fin n, inferInstance, inferInstance, i, p, hi, hp⟩

end Space.HasLines
end OAI.NumberTheory.BSD.AG
