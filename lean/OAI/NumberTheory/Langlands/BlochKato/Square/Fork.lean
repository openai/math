module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Fork detection by packing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open Set

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Along every cut from width Q down to width P there is a comparison to
P carrying y into x. -/
def Fork (A : Slots G ι S) (P : Post G ι) (x : Cut S) (Q : Post G ι) (y : Cut S) : Prop :=
  ∀ F : Packets G ι, (Q.cut F).w = P.w →
    ∃ a, Twin A (Q.cut F) P a ∧ (Q.proj A F ≫ₖ a).image y ≤ x

/-- Fork detection conclusion: defect grows linearly with width i. -/
def Growing (A : Slots G ι S) (P : Post G ι) (x : Cut S)
    (i : Bool) (target : Post G ι → Cut S) : Prop :=
  ∃ c > (0 : ℝ), ∃ b₀ : ℝ, ∀ (Q : Post G ι) (y : Cut S),
    b₀ ≤ Q.w i → Q.w (!i) = P.w (!i) → Fork A P x Q y →
    c * Q.w i ≤ (target Q).gap y

namespace Growing

open Langlands

variable {A : Slots G ι S} {P : Post G ι} {x : Cut S} {i : Bool} {tr : Post G ι → Cut S}

theorem mono (h : Growing A P x i tr) {tr'} (le : ∀ Q, tr Q ≤ tr' Q) :
    Growing A P x i tr' :=
  let ⟨c,hc,b,k⟩ := h
  ⟨c,hc,b, fun Q y e f g => (k Q y e f g).trans (Cut.gap_mono_left (le Q) _)⟩

/-- A candidate piece for packing at epoch j. -/
structure Piece (A : Slots G ι S) (P : Post G ι) (i : Bool) (tr : Post G ι → Cut S) (j : ι) where
  v : MP G ι
  z : Post G ι → Cut S
  has (Q : Post G ι) : (Q.box A).Has (z Q)
  le Q : z Q ≤ tr Q
  slot Q : z Q ≤ Q.slot A i v
  lifts (Q : Post G ι) (u : MP G ι) (hu : u j = 0)
      (hw : (Q.cut (Pi.single i u)).w = P.w)
      (a : Cut S) (ha : Twin A (Q.cut (Pi.single i u)) P a) :
    z P ≤ (Q.proj A (Pi.single i u) ≫ₖ a).image (z Q)

variable [Uncountable ι]

private theorem uniform
    (h : ∀ E : Set ι, E.Infinite → ∃ j ∈ E, ∃ p : Piece A P i tr j, ¬ p.z P ≤ x) :
    ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ s : Finset ι, ∃ j ∉ s,
      ∃ p : Piece A P i tr j, p.v.mass ≤ C ∧ γ ≤ (p.z P).gap x := by
  let E (n : ℕ) : Set ι := {j | ∃ p : Piece A P i tr j,
    p.v.mass ≤ n + (1 : ℝ) ∧ 1 / (n + 1) ≤ (p.z P).gap x}
  suffices ∃ n, (E n).Infinite by
    obtain ⟨n,hn⟩ := this
    refine ⟨n+1,by positivity, 1/(n+1),by positivity,fun s => ?_⟩
    obtain ⟨j,hj,hjs⟩ := hn.exists_notMem_finset s
    exact ⟨j,hjs,hj⟩
  by_contra! k
  have c : (⋃ n, E n).Countable := countable_iUnion fun n => (k n).countable
  have k : (⋃ n, E n)ᶜ.Infinite := by
    intro f
    have := c.union f.countable
    rw [Set.union_compl_self] at this
    exact not_countable_univ this
  obtain ⟨j,hj,p,hp⟩ := h _ k
  have hp' : 0 < (p.z P).gap x := lt_of_not_ge (by rwa [Cut.gap_nonpos])
  obtain ⟨n,hn⟩ := exists_nat_gt (max p.v.mass (1 / (p.z P).gap x))
  rw [max_lt_iff, div_lt_iff₀ hp'] at hn
  refine hj (mem_iUnion.mpr ⟨n,p,by linarith,?_⟩)
  rw [div_le_iff₀ (by positivity)]
  linarith

variable [T2Space G]

private theorem pad (v : MP G ι) {w : ℝ} (hw : v.mass ≤ w) {j : ι} (hv : v j = 0) :
    ∃ u : MP G ι, v ≤ u ∧ u j = 0 ∧ u.mass = w := by
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨f,e,-,h⟩ := Post.exists_mp G k (sub_nonneg.mpr hw)
  exact ⟨v+f,le_self_add, by simp [hv,h j hk.symm],by rw [MP.mass_add,e]; ring⟩

omit [Uncountable ι] [T2Space G] in
private theorem cut_w {Q : Post G ι} (e : Q.w (!i) = P.w (!i))
    {u : MP G ι} (hu : u.mass = Q.w i - P.w i) :
    (Q.cut (Pi.single i u)).w = P.w := by
  rw [Post.w_cut]
  cases i <;> funext j <;> cases j <;> simp_all [weight]

private theorem stack (h : A.Seams)
    {Q : Post G ι} (e : Q.w (!i) = P.w (!i)) {y} (fork : Fork A P x Q y)
    {C γ : ℝ} (hc : 0 < C)
    (g : ∀ s : Finset ι, ∃ j ∉ s, ∃ p : Piece A P i tr j,
      p.v.mass ≤ C ∧ γ ≤ (p.z P).gap x)
    (n : ℕ) (hn : (n-1 : ℝ)*C ≤ Q.w i - P.w i) :
    ∃ z : Cut S, (Q.box A).Has z ∧ z ≤ tr Q ∧ n*γ ≤ z.gap y ∧
      ∃ v, z ≤ Q.slot A i v ∧ v.mass ≤ n*C := by
  induction n with
  | zero =>
    obtain ⟨_,_,p,-⟩ := g ∅
    refine ⟨_,(Q.box A).has_lo,(p.has Q).1.trans (p.le Q),?_,0,?_,?_⟩
    · simpa using Cut.gap_nonneg _ _
    · rw [Q.slot_zero]
    · simp
  | succ n ih =>
    rw [Nat.cast_succ,add_sub_cancel_right] at hn
    obtain ⟨z,hz,zt,zg,v,zv,hv⟩ := ih (by linarith)
    obtain ⟨j,hj,p,c,m⟩ := g v.support
    obtain ⟨u,uv,uj,um⟩ := pad v (hv.trans hn) (Finsupp.notMem_support_iff.mp hj)
    let F : Packets G ι := Pi.single i u
    have hw := cut_w e um
    obtain ⟨a,ha,ay⟩ := fork F hw
    let b := Q.proj A F ≫ₖ a
    have hb := (Q.epic_proj h F).seq ha.epic
    have uv' : z ≤ Q.kernel A F := by
      rw [Q.kernel_single h]
      exact zv.trans (Q.slot_mono h _ uv)
    have hi : b.image (z ⊔ y) ≤ x := by
      rw [hb.hom.image_sup hz]
      refine sup_le ?_ ay
      rw [Cut.image_seq,Q.image_proj h F hz,sup_eq_right.mpr uv',
        show Q.kernel A F = ((Q.cut F).box A).lo from rfl, ha.hom.image_lo]
      exact (hb.rel.has_image y).1.trans ay
    have low := m.trans ((Cut.gap_mono (p.lifts Q u uj hw a ha) hi).trans
      (Cut.gap_image_right b ..))
    rw [Nat.cast_succ]
    refine ⟨_,(p.has Q).sup hz,sup_le (p.le Q) zt,?_,p.v+v,?_,?_⟩
    · rw [Cut.gap_eq,sup_assoc,Cut.rk_sup_eq,Cut.rk_sup_eq]
      linarith
    · exact sup_le ((p.slot Q).trans (Q.slot_mono h _ le_self_add))
        (zv.trans (Q.slot_mono h _ le_add_self))
    · rw [MP.mass_add]
      linarith

theorem of_piece (h : A.Seams)
    (pieces : ∀ E : Set ι, E.Infinite → ∃ j ∈ E, ∃ p : Piece A P i tr j, ¬ p.z P ≤ x) :
    Growing A P x i tr := by
  obtain ⟨C,hc,γ,hg,g⟩ := uniform pieces
  refine ⟨(1/2)/C*γ,by positivity,max (P.w i) (2*P.w i),?_⟩
  intro Q y hy e fork
  rw [max_le_iff] at hy
  have d : 0 ≤ Q.w i - P.w i := sub_nonneg.mpr hy.1
  let b := (Q.w i - P.w i)/C
  let n := ⌊b⌋₊
  obtain ⟨_, -, le,low,-⟩ := stack h e fork hc g (n+1) (by
    rw [Nat.cast_succ,add_sub_cancel_right, ← le_div_iff₀ hc]
    exact Nat.floor_le (div_nonneg d hc.le))
  apply le_trans _ (low.trans (Cut.gap_mono_left le y))
  rw [Nat.cast_succ,mul_right_comm, div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.lt_floor_add_one b).le) hg.le
  exact div_le_div_of_nonneg_right (by linarith) hc.le

end Growing

end OAI.NumberTheory.Langlands.BlochKato.Square
