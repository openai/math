module

public import OAI.NumberTheory.EllipticRank.LEX.Blank
public import OAI.NumberTheory.EllipticRank.LEX.Gain

/-! Echoes of larger charts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Chart

variable {c d : E.Chart}

section
variable [DecidableEq E.Spot] (g : Disjoint c d)

lemma join_iso :
    ∃ L, (c.reel.prod d.reel).Iso (reel (c ∪ d)) (join g).send L :=
  ⟨_, (Kit.prod_zero_iso c.ctx d.ctx).symm.trans ((join g).iso 0)⟩
end

/-- Keeping the c-port on d. Useful when wanting total height
to count only c. -/
def mirror (c d : E.Chart) := d.reel.screen (c.read ∘ d.emb)

lemma echo (l : c ⊆ d) : (mirror c d).Echo c.reel := by
  classical
  rw [← Finset.sdiff_union_of_subset l]
  generalize hg : d \ c = k
  have g : Disjoint k c := hg ▸ Finset.sdiff_disjoint
  obtain ⟨_,i⟩ := join_iso g
  have e : c.read ∘ emb (k ∪ c) = Prod.snd ∘ (join g).send.symm := by
    funext a
    obtain ⟨b,rfl⟩ := (join g).send.surjective a
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun (join_snd g) b
  rw [mirror,e]
  exact i.symm.echo k.reel_ready.toStock c.reel_ready

lemma ht {s : Finset E.Root} (w : c.Within s) (g : c.Sound) :
    c.reel_ready.ht / E.Z ≤ ∑ r ∈ s, r.ht := by
  classical
  let f (p : E.Spot) := p.st.ready.ht
  have zero {p} (m : p ∈ c) (n : p ∉ roots s) : f p = 0 := by
    cases p with
    | root r => exact (n (mem_roots.mpr (w _ m))).elim
    | key a => exact (g _ m).1.height
  have le : ∑ p ∈ c, f p ≤ ∑ p ∈ roots s, f p := calc
    _ = ∑ p ∈ c ∩ roots s, f p :=
      (Finset.sum_subset Finset.inter_subset_left (fun _ m n =>
        zero m (fun l => n (Finset.mem_inter.mpr ⟨m,l⟩)))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p _ _ => p.st.ready.ht_nonneg)
  have claim : c.reel_ready.ht ≤ ∑ p ∈ c, f p := by
    let h (i) := (Kit.item c.ctx i).ready
    rw [c.reel_ready.ht_iso (Reel.Ready.pi h) (Kit.rig_zero_iso _), ← Finset.sum_attach]
    exact Reel.ht_pi h
  refine (div_le_div_of_nonneg_right (claim.trans le) E.Z_pos.le).trans_eq ?_
  rw [roots,Finset.sum_map,Finset.sum_div]
  rfl

attribute [local instance] Kit.flow_laws

lemma rate_eq (c : E.Chart) : c.reel.e * (E.D / E.Z) = ∑ p ∈ c, p.e := by
  rw [Reel.e, reel, ← Kit.ent_eq, c.ctx.ent_id, Finset.sum_mul, ← Finset.sum_attach c]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Kit.flow_e]
  rfl

lemma roots_rate (s : Finset E.Root) :
    (roots s).reel.e * (E.D / E.Z) = ∑ r ∈ s, r.e := by
  rw [rate_eq,roots,Finset.sum_map]
  rfl

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
