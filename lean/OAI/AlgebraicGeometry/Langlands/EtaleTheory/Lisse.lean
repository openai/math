module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Twist

/-! # Lissity under twist -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

variable {X : Spc} {n : ℕ} [NeZero n] (hn : InvertibleOn X n) {F : Sh etale X}

include hn in
lemma Mu.finLisse : (Mu X n).FinLisse := by
  apply Sh.FinLisse.local_chart
  intro p
  refine (near_basis p (hn p)).mono ?_
  rintro U u ⟨b⟩
  exact Sh.Framed.lisse ⟨Ab.residue n, inferInstance, fun i q => b.scale q i.down,
    fun i => b.mem_scale _, b.bijective_from⟩

lemma NegTwist.killed : (NegTwist hn F).Killed n := by
  intro p
  change ∀ g : Mu.Fiber n p →+ F.pt p, n • g = 0
  intro g
  ext x
  change _ = (0 : F.pt p)
  rw [AddMonoidHom.nsmul_apply, ← map_nsmul, Mu.killed, map_zero]

lemma NegTwist.finLisse (l : F.FinLisse) (h : F.Killed n) :
    (NegTwist hn F).FinLisse := by
  apply Sh.FinLisse.local_chart
  intro p
  refine (Mu.near_basis p (hn p)).mono ?_
  rintro U u ⟨b⟩
  exact (l.pull u).of_bijective _ (eval_bijective (hn.pull u) _ b (h.pull u))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
