module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.ProbeLine
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic
public import Mathlib.Order.Filter.Curry

/-!
# Internal projection lift

For centered internal projection use an iterated limit: center the
`κ`-plus-probe subgraph first so its volume at probe width `b` vanishes in
the inner limit (the multiplying budget is independent of those inner
parameters). Adjust the effective widths on `κ` to cancel the deletion
bonus exactly.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

namespace Sky.Lift

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw]

section

variable {ι κ α : Type} [Fintype ι] [Fintype κ]

/-- Residue term of internal projection, at width b. -/
def residue (B : Edges (ι ⊕ κ) Packet) (k : ι ⊕ κ → ℝ)
    (p : ι ⊕ κ → Packet) (b : ℝ) : ℝ :=
  let w := fun i : ι => k (.inl i) + B.fee (.inl i) + (p (.inl i)).comass
  let E := (B.aug p).submatrix (Sum.map (Sum.inr (α := ι)) id)
  let l := fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass
  budget w * S.v E (vaug l b)

/-- Effective widths compensated for bonus. -/
def compensated (g : ι → κ → Packet) (l : κ → ℝ) : κ → ℝ :=
  l - fun j => ∑ i, (g i j).mass

omit [S.BaseLaw] in
lemma residue_block (B : Edges ι Packet) (C : Edges κ Packet)
    (g : ι → κ → Packet) (k : ι → ℝ) (l : κ → ℝ)
    (p : ι → Packet) (q : κ → Packet) (b : ℝ) :
    residue S (B.block C g) (Sum.elim k (compensated g l)) (Sum.elim p q) b =
      budget (fun i => k i + (B.fee i + ∑ j, (g i j).comass) + (p i).comass) *
        S.v (C.aug q) (vaug l b) := by
  have he : ((B.block C g).aug (Sum.elim p q)).submatrix
      (Sum.map (Sum.inr (α := ι)) id) = C.aug q := by
    ext i j
    cases i <;> cases j <;> rfl
  simp [residue, compensated, he, Edges.fee_block_inl]

private lemma of_recovery
      (D : HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      {l : Filter α} [l.NeBot] {r : ι ⊕ κ → ℕ}
      {R : α → Edges (ι ⊕ κ) Packet} {k : α → ι ⊕ κ → ℝ}
      {s : ℕ} {p : α → ι ⊕ κ → Packet}
      (hrs : ∀ i, s ≤ r (.inl i))
      (h : Centering a l r R k D) (hp : ProbeLines l r s p x)
      (hz : Tendsto (fun n => residue S (R n) (k n) (p n) b) l (𝓝 0)) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (D.aug x (t/a)) - S.center (B.aug 0) (D'.aug x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')
    := by
  intro D' B
  have h' := h.shift_sub (tendsto_const_nhds (x := Sum.elim d 0))
  have hc : Tendsto (fun n => ∑ i : ι, (p n (.inl i)).mass) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => (hp (.inl i)).mass (hrs i))
  have hy := ((((hc.const_add t).sub_const b).mul ((h.vol0 S).sub (h'.vol S B))).add hz)
  rw [add_zero, add_zero] at hy
  refine le_of_tendsto_of_tendsto
    (((h.probe hp t).vol0 S).sub (h'.probe_vol hp t S B)) hy ?_
  have hk : ∀ᶠ n in l, ∀ i, 0 < k n i :=
    eventually_all.mpr fun i =>
      (tendsto_pi_nhds.mp (h.tendsto_widths S.pos) i).eventually (lt_mem_nhds (hD i))
  filter_upwards [hk] with n hn
  rw [add_comm B (R n)]
  exact Laws.internal _ _ hn _ _ hd _ hb ht

end

private lemma two_ranks (ι κ : Type) [Finite ι] [Finite κ] :
    ∃ (r : ι → ℕ) (u : κ → ℕ), r.Injective ∧ u.Injective ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < u j) ∧ (∀ i j, u j < r i) := by
  obtain ⟨r, hr⟩ := exists_injective_rank ι
  obtain ⟨u, hu⟩ := exists_injective_rank κ
  obtain ⟨v, hv⟩ := exists_higher_rank u
  refine ⟨fun i => r i + v + 1, fun j => u j + 1, ?_, ?_,
    fun _ => Nat.succ_pos _, fun _ => Nat.succ_pos _, fun i j => ?_⟩
  · exact fun _ _ e => hr (Nat.add_right_cancel (Nat.add_right_cancel e))
  · exact fun _ _ e => hu (Nat.add_right_cancel e)
  · exact Nat.succ_lt_succ ((hv j).trans_le (Nat.le_add_left ..))

lemma center_internal {ι κ : Type} [Finite ι] [Finite κ]
      (D : HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      (hzero : S.center 0 (D.lr.aug x.bot (b/a)) = 0) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (D.aug x (t/a)) - S.center (B.aug 0) (D'.aug x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')
    := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨r,u,hr,hu,hr',hu',hru⟩ := two_ranks ι κ
  obtain ⟨p,hp⟩ := ProbeLines.exists_backward x.top hr'
  obtain ⟨q,hq⟩ := ProbeLines.exists_backward x.bot hu'
  let B := Edges.recover r D.ul
  let C := Edges.recover u D.lr
  let g n i j := star (Packet.recover (D.ur i j) n)
  let k := widths a D.ul
  let l := widths a D.lr
  let m : Filter (ℕ × ℕ) := atTop.curry atTop
  have hf : Tendsto Prod.fst m atTop := tendsto_fst.mono_left curry_le_prod
  have hs : Tendsto Prod.snd m atTop := tendsto_snd.mono_left curry_le_prod
  have hC := Edges.centering_recover S.pos hu D.lr
  have hg i j : ProbeLine m (r i) (u j) (fun n => g n.1 i j) (D.ur i j) :=
    (ProbeLine.recover_star (hru i j) _).comp hf
  have hc : Centering a m u (fun n => C n.2)
      (fun n => compensated (g n.1) l) D.lr := by
    have H : Tendsto (fun n j => ∑ i, (g n.1 i j).mass) m (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro j
      simpa using tendsto_finsetSum Finset.univ (fun i _ => (hg i j).mass (hru i j).le)
    simpa only [wdiag_zero, sub_zero] using! (hC.comp hs).shift_sub H
  have h : Centering a m (Sum.elim r u) (fun n => (B n.1).block (C n.2) (g n.1))
      (fun n => Sum.elim k (compensated (g n.1) l)) D := by
    simpa only [HMat.block_parts] using
      ((Edges.centering_recover S.pos hr D.ul).comp hf).block hc D.ur
        (p := fun n => g n.1)
        (fun i j => (hg i j).entry) (fun i j => (hg i j).error)
        (fun i j => (hg i j).comass) (fun i j => (hg i j).mass)
  have hp' : ProbeLines m (Sum.elim r u) 0 (fun n => Sum.elim (p n.1) (q n.2)) x := by
    rintro (i|j)
    · exact (hp i).comp hf
    · exact (hq j).comp hs
  have : m.NeBot := by
    constructor
    intro hh
    have e : ∅ ∈ m := by simp [hh]
    obtain ⟨i,hi⟩ := (mem_curry_iff.mp e).exists
    obtain ⟨j,hj⟩ := hi.exists
    exact hj
  refine of_recovery S D hD A d hd x hb ht (fun _ => Nat.zero_le _) h hp' ?_
  simp_rw [residue_block]
  intro s hs'
  rw [mem_map, mem_curry_iff]
  apply Eventually.of_forall
  intro n
  let w i := k i + ((B n).fee i + ∑ j, (g n i j).comass) + (p n i).comass
  have H := ((hC.probe hq b).vol0 S).const_mul (budget w)
  rw [hzero, mul_zero] at H
  exact H.eventually hs'

end Sky.Lift
end OAI.NumberTheory.BSD.RADCOM.C09
