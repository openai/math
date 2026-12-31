module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Relative
public import OAI.NumberTheory.Langlands.BlochKato.Square.BottomTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Relative cutter multiplication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {M : Age.Score G} {f : Age G}

/-- Cutters available. -/
def HasCutters (A : Slots G ι S) (f : Age G) : Prop :=
  ∀ ⦃P Q : Post G ι⦄, Q.w = P.w - Surface.moment f → Q.Pos → ∃ a, Cutter A f P Q a

namespace Cutter

private theorem stack (j : ι) (s u : Strip G) (e : s.cell = u.cell) :
    (Finsupp.single j (Strip.profile ⟨s.cell,s.age+u.age,add_pos s.pos u.pos⟩) : MP G ι) =
      Finsupp.single j u.profile + Finsupp.single j s.profile := by
  rw [← Finsupp.single_add]
  congr 1
  ext z
  by_cases hz : z ∈ u.cell.set <;> simp [Strip.profile_apply,e,hz,add_comm]

variable (h : Payload A M) (hf : 0 ≤ f)
include h hf

theorem bottom [Infinite ι] (ha : Cutter A f P Q a) (g : Age G) :
    Bottom A P (a.rev.image (Q.triAge A g)) (f + g) := by
  have ha' := ha.hom
  refine Probes.add (probes_active f) (probes_active g) ?_ ?_ ?_
  · intro s t st j
    refine (P.tile_le_triAge _ j st).trans ?_
    rw [← ha.ker]
    have e := ha.rel.rev.image_lo
    rw [Cut.mulVal_rev] at e
    exact e.ge.trans (Cut.image_mono_right (Q.has_triAge ..).1)
  · intro s t st j
    exact (ha'.image_le_iff (P.has_tile ..) (Q.has_triAge ..)).mp
      ((ha.tile h.toSeams ..).trans (Q.tile_le_triAge _ j st))
  · intro s u t st ut e j
    rw [← ha'.image_le_iff (P.has_tile ..) (Q.has_triAge ..)]
    apply le_trans _ (Q.tile_le_triAge _ j ut)
    rw [Q.tile_eq,Q.panel_eq h.toSeams]
    apply le_inf
    · apply le_trans (Cut.image_mono_right _) (ha.slot ..)
      rw [P.tile_eq,P.panel_eq h.toSeams]
      exact inf_le_left
    change _ ≤ Q.slot A false _
    let U : MP G ι := .single j u.profile
    let F : Packets G ι := Pi.single false U
    rw [← Q.kernel_single h.toSeams,
      ha'.image_le_iff (P.has_tile ..) (Q.has_kernel h.toSeams _),
      ha.preimage_kernel h hf,sup_comm,ha.ker,← P.triAge_cut h.toSeams]
    apply le_trans _ ((P.cut F).tile_le_triAge _ j st)
    rw [P.tile_eq,(P.cut F).tile_eq,P.panel_comm,(P.cut F).panel_comm,
      stack j s u e,Bool.not_true,P.panel_cut h.toSeams]
    exact le_sup_left

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι] (c : HasCutters A f)
include c

omit h [SecondCountableTopology G] in
private theorem larger (ha : Cutter A f P Q a) (b : ℝ) :
    ∃ R T d, Cutter A f R T d ∧
      R.w false = P.w false ∧ T.w false = Q.w false ∧
      b ≤ R.w true ∧ b ≤ T.w true := by
  obtain ⟨T,wt⟩ := Post.exists_w G ι (wp true (max b 1) (Q.w false))
  have tp : T.Pos := by
    intro i
    rw [wt]
    cases i
    · exact ha.pos false
    · exact zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨R,wr⟩ := Post.exists_w G ι (T.w + Surface.moment f)
  obtain ⟨d,hd⟩ := c (P := R) (by rw [wr,add_sub_cancel_right]) tp
  refine ⟨R,T,d,hd,?_,?_,?_,?_⟩
  · rw [wr,wt,ha.width]
    exact sub_add_cancel ..
  · rw [wt]; rfl
  · rw [wr,wt]
    exact (le_max_left ..).trans (le_add_of_nonneg_right (Age.V_nonneg hf))
  · rw [wt]
    exact le_max_left ..

variable (t : HasTwins A)
include t

private theorem lower (ha : Cutter A f P Q a) (g) :
    a.image (P.triAge A (f + g)) ≤ Q.triAge A g := by
  rw [ha.hom.image_le_iff (P.has_triAge ..) (Q.has_triAge ..)]
  refine triAge_le_of_bottom h (ha.rel.rev.has_image _).1 ?_
  intro b
  obtain ⟨R,T,_,hd,e,-,hb,-⟩ := larger hf c ha b
  exact ⟨R,_,e,hb,ha.fork_preimage h hf t hd g,hd.pos_in hf,
    hd.rel.rev.has_image _,hd.bottom h hf g⟩

omit h hf c t [T2Space G] [SecondCountableTopology G] [Uncountable ι] in
private theorem ker_le (ha : Cutter A f P Q a) {g} (hg : 0 ≤ g) :
    a.ker ≤ P.triAge A (f + g) := by
  rw [ha.ker]
  exact P.triAge_mono A (le_add_of_nonneg_right hg)

private theorem gap (ha : Cutter A f P Q a) {g} (hg : 0 ≤ g) :
    (Q.triAge A g).gap (a.image (P.triAge A (f + g))) ≤ M.Q g := by
  rw [(Q.box A).gap_eq_size_sub_size, inf_eq_right.mpr (lower h hf c t ha g),
    ha.hom.size_image (P.has_triAge ..),inf_eq_right.mpr (ker_le ha hg),
    ha.size_ker h.toSeams]
  have l := h.triAge_lower P (add_nonneg hf hg)
  rw [map_add, ← sub_sub, ← ha.width] at l
  linarith [h.triAge_upper Q hg]

theorem add (ha : Cutter A f P Q a) {g} (hg : 0 ≤ g) :
    a.rev.image (Q.triAge A g) = P.triAge A (f + g) := by
  have e : a.image (P.triAge A (f + g)) = Q.triAge A g := by
    refine le_antisymm (lower h hf c t ha g)
      (triAge_le_of_fork h.toSeams (ha.rel.has_image _).1 (M.Q g) ?_)
    intro b
    obtain ⟨R,T,_,hd,-,e,-,hb⟩ := larger hf c ha b
    exact ⟨T,_,e,hb,ha.fork_image h hf t hd _,gap h hf c t hd hg⟩
  rw [← e,ha.hom.rev_image_image (P.has_triAge ..),sup_eq_left.mpr (ker_le ha hg)]

end Cutter

namespace Post

theorem box_zero (h : A.Seams) (hp : ¬ P.Pos) : (P.box A).lo = (P.box A).hi := by
  unfold Pos at hp
  push Not at hp
  obtain ⟨i,hp⟩ := hp
  symm
  rw [← Ivl.rk_eq_zero,P.rk_box h,vol_eq i,max_eq_right hp,zero_mul]

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι]

theorem triAge_sup (h : Payload A M) (t : HasTwins A) (P : Post G ι) (f g) :
    P.triAge A (f ⊔ g) = P.triAge A f ⊔ P.triAge A g := by
  refine le_antisymm ?_ (sup_le (P.triAge_mono _ le_sup_left) (P.triAge_mono _ le_sup_right))
  have l := ((P.has_triAge A f).sup (P.has_triAge A g)).1
  by_cases hp : ¬ P.Pos
  · exact (P.has_triAge ..).2.trans ((box_zero h.toSeams hp).ge.trans l)
  refine triAge_le_of_bottom h l ?_
  intro b
  obtain ⟨Q,e⟩ := Post.exists_w G ι (wp true (max b 1) (P.w false))
  refine ⟨Q,_,by rw [e];rfl,by rw [e]; exact le_max_left ..,?_,?_,
    (Q.has_triAge A f).sup (Q.has_triAge A g),
    .sup ((Bottom.triangle ..).mono le_sup_left) ((Bottom.triangle ..).mono le_sup_right)⟩
  · intro F e'
    obtain ⟨a,ha⟩ := t e'
    refine ⟨a,ha,?_⟩
    have k := (Q.epic_proj h.toSeams F).seq ha.epic
    rw [k.hom.image_sup (Q.has_triAge ..)]
    exact sup_le_sup (k.triAge h.toSeams _) (k.triAge h.toSeams _)
  · intro i
    rw [e]
    cases i
    · exact not_not.mp hp false
    · exact zero_lt_one.trans_le (le_max_right ..)

end Post

end OAI.NumberTheory.Langlands.BlochKato.Square
