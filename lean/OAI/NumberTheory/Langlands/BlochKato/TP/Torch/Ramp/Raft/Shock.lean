module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Raft.RaftNear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Raft.RaftFar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Grove
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BlendIff

/-!
# Pin approximation as a bare dial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Raft

variable {d : Pin} {r δ : ℝ} (R : Raft a d r δ)

def shock (j : Fin R.N) : Dial μ :=
  (R.P.tree (root j)).plus (R.P.tree (R.y j))

/-- Truncate, take the min over centers, and shift down a little. -/
def ramp : Dial μ :=
  .shift (-δ) (.min (.const r) (.scale R.h (grove ⟨0,R.many⟩ R.shock)))

theorem bare : R.ramp.Bare :=
  ⟨trivial,grove_bare _ _ (fun _ => ⟨Plank.tree_bare ..,Plank.tree_bare ..⟩)⟩

variable {t : ℝ}

private theorem lit_ramp :
    R.ramp.lit u F p a t =
      (if t+δ ≤ r then deck u F p a else ⊥) ⊓
      ⨅ j, (R.shock j).lit u F p a ((t+δ) / R.h) := by
  rw [ramp,Dial.lit_shift,sub_neg_eq_add,Dial.lit_min,Dial.lit_const,Dial.lit_scale R.hp,lit_grove]

private theorem lit_shock_le {s k : ℝ} (j : Fin R.N) (le : s + k < t) :
    (R.shock j).lit u F p a t ≤
      (deck u F p a ⊓ R.P.wood u (root j) s) ⊔ (deck u F p a ⊓ R.P.wood u (R.y j) k) := by
  obtain ⟨s',hs,hs'⟩ := exists_between (show s < t - k by linarith)
  obtain ⟨k',hk,hk'⟩ := exists_between (show k < t - s' by linarith)
  unfold shock
  refine (Dial.lit_plus_triangle (show s'+k'<t by linarith)).trans ?_
  rw [Plank.lit_tree _ (root_ne j), Plank.lit_tree _ (R.partners.ne j)]
  exact sup_le_sup (inf_le_inf le_rfl (Plank.leaf_le hs)) (inf_le_inf le_rfl (Plank.leaf_le hk))

theorem literal_le (hu : (u : Filter ℕ) ≤ atTop) :
    R.ramp.lit u F p a t ≤ deck u F (tuck p d t) a := by
  rcases le_total t 0 with ht|ht
  · rw [tuck_nonpos ht]; exact Dial.lit_le
  rw [tuck,max_eq_left ht,lit_ramp]
  split
  · rename_i h
    obtain ⟨s,k,le,g⟩ := R.pair_far (p:=p) (F:=F) hu ht h
    exact inf_le_right.trans ((iInf_mono fun j => R.lit_shock_le j le).trans g)
  · exact inf_le_left.trans bot_le

theorem literal_low (ht : t ≤ -δ) : deck u F p a ≤ R.ramp.lit u F p a t := by
  rw [lit_ramp, ite_eq_left (by linarith [R.pos,R.lt])]
  refine le_inf le_rfl (le_iInf fun j => ?_)
  rw [shock,Dial.lit_plus]
  refine le_trans ?_ (Edge.le_blend _ _ (show (t+δ)/R.h ≤ 0 + 0 by
    simpa using div_nonpos_of_nonpos_of_nonneg (show t+δ ≤ 0 by linarith) R.hp.le))
  rw [Plank.lit_tree _ (root_ne j), Plank.lit_tree _ (R.partners.ne j),
    Plank.leaf_low le_rfl,Plank.leaf_low le_rfl,inf_top_eq,inf_idem]

theorem literal_cover [Finite μ] [BookAPI] (hu : (u : Filter ℕ) ≤ atTop)
    (hy : ∀ j, R.y j ∈ F.subfield) (ht : -δ ≤ t) (ht' : t ≤ r-δ) :
    deck u F (p - (t+δ+δ) • d - δ • Pin.H) a ≤ R.ramp.lit u F p a t := by
  have h : 0 ≤ t+δ := by linarith
  have h' : t+δ ≤ r := by linarith
  rw [lit_ramp, ite_eq_left h']
  refine le_inf (deck_mono (R.drop_le p h)) (le_iInf fun j => ?_)
  rw [shock,Dial.le_lit_plus_iff hu]
  intro s k hs
  rw [Plank.lit_tree _ (root_ne j), Plank.lit_tree _ (R.partners.ne j)]
  exact (R.pair_near hu h h' j (hy j) hs.le).trans
    (sup_le_sup (inf_le_inf le_rfl Plank.le_leaf) (inf_le_inf le_rfl Plank.le_leaf))

end Raft

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
