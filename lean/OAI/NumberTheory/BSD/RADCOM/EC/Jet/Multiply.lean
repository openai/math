module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rational
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Line Curve Function Module

variable [Unary] [CubeLaw]
  {E : Curve} {F : Type} [Field F] [E.Smooth F]
  {L M N : Line (E.X F)} {d e n : ℤ} {p q r : E.Point F}

theorem AG.Bpf.split_unary {s t : (E.X F).Fn}
    (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    (hl : L.HasDiv d p) (hm : M.HasDiv e q) (hn : N.HasDiv n r)
    (hn₀ : 0 < n) (hd : d < n) (he : e < n) (hde : d+e < n)
    {x} (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = s*a + t*b := by
  have h₁ := hn.sub hl
  have h₂ := hn.sub hm
  have h₃ := h₁.sub hm
  have := hn.finite
  have := h₁.finite
  have := h₂.finite
  have := h₃.finite
  apply h.split_dim hs ht _ hx
  rw [hn.finrank_pos hn₀, h₁.finrank_pos (by omega), h₂.finrank_pos (by omega),
    h₃.finrank_pos (by omega)]
  omega

variable [JetDivision]

theorem AG.Line.HasDiv.exists_eval_one (h : L.HasDiv d p) (hd : 1 < d)
    (Q : E.Proj F) :
    ∃ s : L.sects, s.val (R := LR.self F) Q = 1 := by
  obtain ⟨s,hs⟩ := h.eval_surjective (fun _ : Unit => (E.project F).symm Q)
    (injective_of_subsingleton _) (by simpa) (fun _ => 1)
  exact ⟨s, by simpa using congrFun hs ()⟩

variable [IsAlgClosed F]

theorem AG.Line.HasDiv.exists_bpf_of_two (h : L.HasDiv 2 p) :
    ∃ s ∈ L.sects, ∃ t ∈ L.sects, Bpf s t := by
  have := h.finite
  let b := finBasisOfFinrankEq F L.sects (show finrank F L.sects = 2 from h.finrank_pos (by decide))
  refine ⟨_, (b 0).property, _, (b 1).property, ?_⟩
  rw [bpf_iff_point (b 0).property (b 1).property]
  intro Q h₁ h₂
  obtain ⟨s,hs⟩ := h.exists_eval_one (by decide) Q
  rw [← b.sum_repr s, Fin.sum_univ_two] at hs
  simp [h₁,h₂] at hs

namespace Curve

open scoped Pointwise

variable {P : E.Proj F}

omit [Unary] [CubeLaw] [JetDivision] [IsAlgClosed F] in
theorem zAt_pow_mul_mem_VanSub (i n : ℕ) {s}
    (hs : s ∈ (n • E.theta F - i • E.thetaAt P).sects) :
    E.zAt P ^ i * s ∈ E.VanSub P i n :=
  mem_VanSub.mpr ⟨by simpa using mul_mem (pow_mem (E.zAt_mem P) i) hs,
    van_zAt_pow.mul_right _⟩

omit [Unary] [CubeLaw] [JetDivision] [IsAlgClosed F] in
theorem VanSub_mul_le (i j m n : ℕ) :
    E.VanSub P i m * E.VanSub P j n ≤ E.VanSub P (i+j) (m+n) := by
  rw [Submodule.mul_le]
  simp only [mem_VanSub, add_smul]
  exact fun _ h _ k => ⟨mul_mem h.1 k.1, h.2.mul k.2⟩

omit [Unary] [JetDivision] [IsAlgClosed F] in
theorem residual_hasDiv (P : E.Proj F) (i n : ℕ) :
    (n • E.theta F - i • E.thetaAt P).HasDiv (n-i : ℤ)
      (-(i • ((E.project F).symm P))) := by
  have hp (q : E.Point F) : (E.thetaAt q.toProj).HasDiv 1 q :=
    HasDiv.translate_theta_neg q
  simpa using (HasDiv.nsmul_theta n).sub ((hp ((E.project F).symm P)).nsmul i)

theorem VanSub_mul (P : E.Proj F) (i j n : ℕ) (hj : j+2 < n) :
    E.VanSub P i (i+2) * E.VanSub P j n = E.VanSub P (i+j) (i+2+n) := by
  refine le_antisymm (VanSub_mul_le ..) ?_
  have hd := residual_hasDiv P i (i+2)
  rw [show (↑(i+2) : ℤ) - i = 2 by omega] at hd
  obtain ⟨s,hs,t,ht,h⟩ := hd.exists_bpf_of_two
  intro x hx
  obtain ⟨hx,hv⟩ := mem_VanSub.mp hx
  obtain ⟨y,hy,rfl⟩ := hv.divide hx
  obtain ⟨a,ha,b,hb,rfl⟩ := h.split_unary hs ht hd hd (residual_hasDiv P (i+j) (i+2+n))
    (by omega) (by omega) (by omega) (by omega) hy
  have e : ((i+2+n) • E.theta F - (i+j) • E.thetaAt P) -
      ((i+2) • E.theta F - i • E.thetaAt P) =
      n • E.theta F - j • E.thetaAt P := by
    rw [add_smul (i+2), add_smul i j]
    abel
  rw [e] at ha hb
  rw [pow_add, mul_add, mul_mul_mul_comm _ _ s, mul_mul_mul_comm _ _ t]
  exact add_mem
    (Submodule.mul_mem_mul (zAt_pow_mul_mem_VanSub _ _ hs) (zAt_pow_mul_mem_VanSub _ _ ha))
    (Submodule.mul_mem_mul (zAt_pow_mul_mem_VanSub _ _ ht) (zAt_pow_mul_mem_VanSub _ _ hb))

omit [IsAlgClosed F] [Unary] [CubeLaw] in
theorem vanSub_equiv (P : E.Proj F) (i n : ℕ) :
    Nonempty ((n • E.theta F - i • E.thetaAt P).sects ≃ₗ[F] E.VanSub P i n) := by
  let f : (n • E.theta F - i • E.thetaAt P).sects →ₗ[F] E.VanSub P i n :=
    { toFun := fun s => ⟨_, zAt_pow_mul_mem_VanSub _ _ s.property⟩
      map_add' := fun s t => Subtype.ext (mul_add _ s.val t.val)
      map_smul' := fun c s => Subtype.ext (mul_smul_comm c _ s.val) }
  refine ⟨LinearEquiv.ofBijective f ⟨fun s t e => ?_, ?_⟩⟩
  · exact Subtype.ext (((monic_zAt P).pow i).cancel s.property t.property (congrArg Subtype.val e))
  · rintro ⟨s,hs⟩
    obtain ⟨t,ht,e⟩ := (mem_VanSub.mp hs).2.divide (mem_VanSub.mp hs).1
    exact ⟨⟨t,ht⟩, Subtype.ext e.symm⟩

omit [IsAlgClosed F] in
theorem finrank_VanSub (P : E.Proj F) {i n : ℕ} (hi : i < n) :
    finrank F (E.VanSub P i n) = n-i := by
  obtain ⟨e⟩ := vanSub_equiv P i n
  rw [← e.finrank_eq, (residual_hasDiv P i n).finrank_pos (by omega)]
  omega

end Curve
end OAI.NumberTheory.BSD.RADCOM
