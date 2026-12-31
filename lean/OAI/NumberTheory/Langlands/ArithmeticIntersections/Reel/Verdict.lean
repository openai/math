module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Offer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Branch
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.AvgBasis
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Snapshot comparison from a ticket

Given box, center and ticket we'd like to estimate the extension of
the billed objective at all vertices from below. We can exploit the
section/surrogate property if we choose traps at all vertices.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater

open Combinatorics.Langlands

open BLine Set Filter Topology MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

private lemma trap {b : Box K} {x : K} {f : K → ℝ} {L : ℝ}
    {W : Set K} {s : BLine K → ℝ} (hx : pt x ∈ b.set)
    (hf : ∀ v ∈ b.bd, ∃ d : Disk K, d.g = v ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in v.cn, pt z ∈ d.opened → z ∈ W ∧ f z ≤ s v + ε)
    (hyp : ∀ ε : ℝ, 0 < ε → ∃ V, IsOpen V ∧ b.set ⊆ V ∧
      ∃ r, (∀ z ∈ V, BoundedAt z r) ∧
        ∀ H : Set K, H ⊆ W → IsCompact H → x ∉ H → pt '' H ⊆ V →
          ∃ g, WPSHOn V g ∧ (∀ z, pt z ∈ V → g z ≤ r z) ∧
            (∀ z ∈ H, g z ≤ f z + ε) ∧ L ≤ b.avg (extend g) (pt x) + ε) :
    L ≤ b.avg s (pt x) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨V, ho, hb, r, hr, h⟩ := hyp ε hε
  have hne : ∀ z : ↥b.bd, pt x ≠ (z : BLine K) := by
    have := b.pt_mem_interior hx
    rw [b.interior_set] at this
    exact fun z he => this.2 (he.symm ▸ z.property)
  choose H hw hc he hs ht using fun z : ↥b.bd =>
    branch_trap ho (hb (b.bd_subset z.property)) (hne z)
      (by obtain ⟨_, e, h⟩ := hf _ z.property; exact ⟨_, e, h ε hε⟩)
      (hr _ (hb (b.bd_subset z.property))) hε
  obtain ⟨g, hg, hgr, hgf, hL⟩ := h (⋃ z, H z) (iUnion_subset hw) (isCompact_iUnion hc)
    (by simpa using he) (by rw [image_iUnion]; exact iUnion_subset hs)
  calc
    L ≤ b.avg (fun z => s z + 3 * ε) (pt x) + ε := by
      refine hL.trans (add_le_add (b.avg_le hx (fun z hz => ?_)) le_rfl)
      exact ht ⟨z, hz⟩ _ hg hgr (fun _ hy => hgf _ (mem_iUnion.mpr ⟨_, hy⟩))
    _ = _ := by rw [b.avg_add, b.avg_const hx]; dsimp [ε]; ring

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
variable {T : Theater K S} {A : Row C} {u G : K → S A} {m : K → ℝ}

omit [IsAlgClosed K] [CompleteSpace K] in
private lemma obj_bound (hu : Jensen.RegOn T.U u)
    (hG : Jensen.RegOn T.U G) (hm : WPSHOn T.U m) :
    ∀ z ∈ T.U, BoundedAt z (fun w => rk (u w ⊔ G w) + m w) := by
  intro z hz
  obtain ⟨d, hd⟩ := (hu.sup hG).rank.bounded z hz
  obtain ⟨e, he⟩ := (hm z hz).boundedAt
  refine ⟨d + e, ?_⟩
  filter_upwards [hd, he] with w hd he
  refine (abs_add_le ..).trans (add_le_add ?_ he)
  simpa using hd

variable [Rack.NatTransferWorks.{0,0}]

theorem TicketOn.directional {W} {x b} {g : ℝ} {r e F : S A} {p}
    (t : T.TicketOn W x (Measure.dirac (-g)) r e p u m)
    (tv : T.Valid)
    (hb : T.study.Expandable b) (hsub : b.set ⊆ T.U) (hx : pt x ∈ b.set)
    (hF : shift r g ≤ F) (hG : T.Pos G) {s : BLine K → ℝ}
    (dir : ∀ v ∈ b.bd, ∃ d : Disk K, d.g = v ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in v.cn, pt z ∈ d.opened → z ∈ W ∧ rk (u z ⊔ G z) + m z ≤ s v + ε) :
    rk (e ⊔ F) + p - gap F (G x) ≤ b.avg s (pt x) := by
  refine trap (f := fun z => rk (u z ⊔ G z) + m z) hx dir ?_
  intro ε hε
  obtain ⟨V, ho, hbV, hV, d, h⟩ :=
    t.approx (by infer_instance) b hb hsub hx ε hε
  let a : K → S A := fun _ => shift 0 d
  have ha : Jensen.RegOn T.U a := .const _
  refine ⟨V, ho, hbV, _, fun z hz => obj_bound ha hG.reg t.bill z (hV hz), ?_⟩
  intro H hw hH hxH hHV
  obtain ⟨J, s, hs, hd, htrap, hpay⟩ := h H hw hH hxH hHV
  let v := fun z => rk (s z ⊔ S.mul (G z) 0)
  have hv : WPSHOn V v := by
    have g' := (hG.mono hV).of_le (tv.anti hV)
    exact (hs.sup (g'.mul (.const 0))).rank ho (tv.joint _ ho hV)
  have pad (x : S A) : rk (S.mul x (0 : S J)) = rk x := by simp [S.rk_mul]
  refine ⟨_, hv.add (t.bill.mono hV), ?_, ?_, ?_⟩
  · intro z hz
    refine add_le_add ?_ le_rfl
    rw [← pad (a z ⊔ G z), S.mul_sup_left]
    refine rk_mono (sup_le_sup ?_ le_rfl)
    dsimp [a]
    rw [S.shift_mul, S.mul_zero_zero]
    exact (hd z hz).2
  · intro z hz
    rw [add_right_comm _ _ ε, ← pad (u z ⊔ G z), S.mul_sup_left]
    refine add_le_add ?_ le_rfl
    rw [add_comm _ ε, ← sub_le_iff_le_add]
    refine (sub_rk_le_gap ..).trans ((gap_sup₂ ..).trans ?_)
    rw [gap_self, add_zero]
    exact htrap z hz
  · calc
      _ ≤ v x + b.avg (extend m) (pt x) + ε := by
        rw [tab_dirac, neg_neg] at hpay
        have hr : shift (S.mul r (0 : S J)) g ≤ S.mul F 0 := by
          rw [← S.shift_mul]
          exact S.mul_mono hF le_rfl
        have he := rank_le_add_debit hr (S.mul (G x) 0) (S.mul e 0) (s x)
        rw [← S.mul_sup_left, pad, S.gap_mul_left] at he
        dsimp only [v]
        linarith only [he, hpay]
      _ ≤ b.avg (extend v) (pt x) + b.avg (extend m) (pt x) + ε := by
        rw [← (hv _ (hbV hx)).extend_pt]
        exact add_le_add (add_le_add ((hv.mono hbV).extend_le_sum hx) le_rfl) le_rfl
      _ = _ := by
        rw [← b.avg_add]
        congr 1
        exact b.avg_congr (fun z hz => ((hv z (hbV (b.bd_subset hz))).extend_add
          (t.bill z (hsub (b.bd_subset hz)))).symm)

theorem TicketOn.compare {x b} {g : ℝ} {r e F : S A} {p}
    (t : T.Ticket x (Measure.dirac (-g)) r e p u m)
    (tv : T.Valid)
    (hb : T.study.Expandable b) (hsub : b.set ⊆ T.U) (hx : pt x ∈ b.set)
    (hF : shift r g ≤ F) (hG : T.Pos G) :
    rk (e ⊔ F) + p - gap F (G x) ≤
      b.avg (extend (fun z => rk (u z ⊔ G z) + m z)) (pt x) := by
  refine t.directional tv hb hsub hx hF hG (fun v hv => ?_)
  obtain ⟨d, hd⟩ : ∃ d : Disk K, d.g = v := by
    rcases b.mem_bd.mp hv with rfl | ⟨d, _, rfl⟩ <;> exact ⟨_, rfl⟩
  have k := obj_bound t.lit.reg hG.reg t.bill v (hsub (b.bd_subset hv))
  exact ⟨d, hd, fun ε hε => (k.eventually_lt (lt_add_of_pos_right _ hε)).mono
    (fun _ h _ => ⟨trivial, h.le⟩)⟩

theorem billed_wpsh (tv : T.Valid) (hG : T.Pos G)
    (h : ∀ x, pt x ∈ T.U → ∃ (g : ℝ) (r : S A), shift r g ≤ G x ∧
      T.Ticket x (Measure.dirac (-g)) r (u x) (m x) u m) :
    WPSHOn T.U (fun z => rk (u z ⊔ G z) + m z) := by
  refine wpshOn_of_basis_classical tv.isOpen ?_ ?_ ?_
  · intro z hz
    have h' : ∀ᶠ x in z.cn, pt x ∈ T.U := tendsto_pt_cn z (tv.isOpen.mem_nhds hz)
    obtain ⟨x, hx⟩ := h'.exists
    obtain ⟨_, _, _, t⟩ := h x hx
    exact obj_bound t.lit.reg hG.reg t.bill z hz
  · intro z hz
    obtain ⟨_, _, _, t⟩ := h z hz
    have hc := (t.lit.reg.sup hG.reg).rank.cont z hz
    exact hc.upperSemicontinuousAt.add (t.bill _ hz).upper_pt
  · intro z hz V hV
    obtain ⟨b, hb, hs, he⟩ := (tv.adm z (tv.sub hz)).expand _
      (inter_mem hV (tv.isOpen.mem_nhds hz))
    refine ⟨b, mem_interior_iff_mem_nhds.mpr hb, hs.trans inter_subset_left, ?_⟩
    intro x hx
    obtain ⟨_, _, hr, t⟩ := h x (hs hx).2
    simpa using t.compare tv he (hs.trans inter_subset_right) hx hr hG

lemma Valid.pass (tv : T.Valid) : T.Pass where
  pass := ticket_pass tv
  tensor h k := h.tensor k tv
  sup h k := h.sup k tv
  act i h := h.act i
  shiftBy h k := h.slide k tv
  raise h k := h.raise k
  snapshot hb s hx h := h.compare tv hb s hx
  directional hb s hx h hF hG dir := h.directional tv hb s hx hF hG dir
  tensor_wpsh := billed_wpsh tv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

theorem SnapshotAPI.proved [Rack.NatTransferWorks.{0,0}] : SnapshotAPI where
  rules := Theater.Valid.pass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
