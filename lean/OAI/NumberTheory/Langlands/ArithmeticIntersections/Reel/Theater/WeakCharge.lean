module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
public import OAI.NumberTheory.Langlands.Jensen.WeakOn

/-!
# Charging weak expressions

For d₁ limits within the positive or negative expression.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater

open BLine Set Filter Topology Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
variable {T : Theater K S} {A : Row C} {P N F u : K → S A}

lemma lit_of_cont_rdist
    (hc : ∀ z, pt z ∈ T.U → Tendsto (fun t => rdist (u t) (u z)) (𝓝 z) (𝓝 0))
    (hb : ∀ y ∈ T.U, ∃ d, ∀ᶠ z in y.cn, Between (u z) d) :
    T.Lit u :=
  ⟨BoxClosure.reg_of_cont_rdist hc (fun y hy => (hb y hy).elim fun _ h => ⟨_, _, h⟩), hb⟩

variable [IsAlgClosed K]

lemma lit_of_weak (h : IsOpen T.U) {i}
    (hu : WeakOn S T.U (T.gens T.U) i u)
    (hb : ∀ y ∈ T.U, ∃ d, ∀ᶠ z in y.cn, Between (u z) d) :
    T.Lit u :=
  lit_of_cont_rdist (hu.cont_rdist h) hb

lemma lit_crop_of_weak (h : IsOpen T.U)
    (p : WeakOn S T.U (T.gens T.U) .pos P)
    (n : WeakOn S T.U (T.gens T.U) .neg N)
    (f : WeakOn S T.U (T.gens T.U) .pos F)
    (e : ∀ z, pt z ∈ T.U → u z = (P z ⊓ N z) ⊔ F z)
    (hb : ∀ y ∈ T.U, ∃ d, ∀ᶠ z in y.cn, Between (u z) d) :
    T.Lit u := by
  refine lit_of_cont_rdist (fun z hz => ?_) hb
  have h' := ((p.cont_rdist h z hz).add (n.cont_rdist h z hz)).add (f.cont_rdist h z hz)
  simp only [add_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun _ => rdist_nonneg ..) ?_ h'
  have ho := (tendsto_pt_cn _).eventually (h.mem_nhds hz)
  rw [cn_pt] at ho
  filter_upwards [ho] with t ht
  rw [e z hz, e t ht]
  exact (BoxClosure.rdist_sup_le ..).trans (add_le_add (BoxClosure.rdist_inf_le ..) le_rfl)

lemma charge_of_weak (h : T.Valid)
    (p : WeakOn S T.U (T.gens T.U) .pos P)
    (n : WeakOn S T.U (T.gens T.U) .neg N)
    (f : WeakOn S T.U (T.gens T.U) .pos F)
    {m : K → ℝ}
    (e : ∀ z, pt z ∈ T.U → u z = (P z ⊓ N z) ⊔ F z ∧ m z = gap (P z) (N z)) :
    T.Charge u m := by
  intro y hy
  obtain ⟨b, hy, hb⟩ := exists_box (h.isOpen.mem_nhds hy)
  have hV := interior_subset.trans hb
  have hg := h.anti hV
  refine ⟨_, isOpen_interior, hy, hV, fun ε hε => ?_⟩
  have d : 0 < ε / 3 := by positivity
  obtain ⟨P', hp, pe⟩ := p.approx b hb _ d
  obtain ⟨N', hn, ne⟩ := n.approx b hb _ d
  obtain ⟨F', hf, fe⟩ := f.approx b hb _ d
  refine ⟨_, _, _, (hp.mono interior_subset).of_le hg,
    (hn.mono interior_subset).of_le hg, (hf.mono interior_subset).of_le hg, fun z hz => ?_⟩
  rw [(e z (hV hz)).1, (e z (hV hz)).2]
  replace hz := interior_subset hz
  have hpn := add_le_add (pe z hz) (ne z hz)
  have hε' : rdist ((P z ⊓ N z) ⊔ F z) ((P' z ⊓ N' z) ⊔ F' z) ≤ ε :=
    (BoxClosure.rdist_sup_le ..).trans ((add_le_add ((BoxClosure.rdist_inf_le ..).trans hpn)
      (fe z hz)).trans_eq (by ring))
  exact ⟨(gap_le_rdist ..).trans ((rdist_comm ..).trans_le hε'),
    (gap_le_rdist ..).trans hε', (BoxClosure.gap_le ..).trans (hpn.trans (by linarith))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater
