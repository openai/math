module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Stage
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Exact
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic

/-!
# Replacement to lower total vertical depth

* One-step discount, in the presence of a spectator. Uses the
  distributivity consequence `Exact.project`.
* Staircase: interpolate along the whole discount parameter,
  using a little slack.
* Iterate, processing one pair at a time (`replace_aux`).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage
open OAI.NumberTheory.HeckeWeil.AR Set

variable {L : Type*} [RankLat L]

theorem staircase {T X : L} {h ε : ℝ} (hh : 0 ≤ h) (he : 0 < ε)
    (A B : ℝ → L) (ma : Monotone A) (mb : Antitone B)
    (start : A 0 ≤ X)
    (bound : ∀ t ∈ Icc 0 h, A t ⊓ B t ≤ X)
    (adjacent : ∀ a b, 0 ≤ a → a ≤ b → b ≤ h → b - a ≤ ε → T ≤ A a ⊔ B b)
    (finish : T ≤ A h) :
    T ≤ X := by
  refine (le_inf finish le_sup_right).trans
    (advance (P := fun t => A t ⊓ (B t ⊔ T) ≤ X) hh he
      (inf_le_left.trans start) ?_)
  intro a b ha ab bh gap ih
  have early : A a ⊓ (B b ⊔ T) ≤ X :=
    (inf_le_inf le_rfl (sup_le_sup (mb ab) le_rfl)).trans ih
  have le : B b ⊔ T ≤ A a ⊔ B b :=
    sup_le le_sup_right (adjacent a b ha ab bh gap)
  calc
    _ ≤ ((A a ⊔ B b) ⊓ A b) ⊓ (B b ⊔ T) :=
      le_inf (le_inf (inf_le_right.trans le) inf_le_left) inf_le_right
    _ = (A b ⊓ B b) ⊔ (A a ⊓ (B b ⊔ T)) := by
      rw [sup_inf_assoc_of_le _ (ma ab), sup_comm, inf_comm (B b),
        sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left)]
    _ ≤ X := sup_le (bound b ⟨ha.trans ab,bh⟩) early

variable {Λ : Type*} [Infinite Λ] (S : Stage Λ L) {i : ℕ} {J : Finset ℕ}
  {Q : Price} {r : Grant Λ} {W : L}

theorem spec_y (hj : J ⊆ S.p.s) (hi : i ∈ S.p.s) (hn : i ∉ J) (g d) :
    S.Spec J (S.n.y i g d) :=
  (S.law.sideline_packet (S.law.pairing.axes hj)
    (Shape.inl_axes.mpr (S.law.pairing.left hi))
    (mt Pairing.inl_axes.mp hn) g d).invariant

omit [Infinite Λ] in
theorem single_discount (hi : i ∈ S.p.s) (hr : r.Valid S.B {i}) {d : ℝ}
    (hd : d ∈ Icc 0 (S.a i / 4)) (vq : Q.Valid S.B.band)
    (small : ∀ x ∈ S.B.cell.closed, Q.surplus x ≤ S.H i x.1 / 4)
    (paid : Pays {i} (Single.bump Q .vert d) r) :
    S.n.y i (r.g i) d ⊓ S.cone {i} Q ≤ S.rect {i} r := by
  have sz : Single.VerticalSmall Q d S.B.cell (S.a i) := by
    intro x hx
    have pos : 0 < S.H i x.1 := S.law.cap_pos hi _
    have qle : Q.q x ≤ S.H i x.1 / 4 :=
      max_le (small x hx) (div_nonneg pos.le (by norm_num))
    have lt : S.H i x.1 < Real.exp x.1 * S.a i :=
      cap_lt_vert (S.a_pos hi) (S.c_pos hi) x.1
    linarith only [qle, lt, mul_le_mul_of_nonneg_left hd.2 (Real.exp_pos x.1).le]
  have reg := S.law.regular hi
  have le := ((S.law.single hi).vertical le_rfl vq (r.g i) hd.1 sz).1
  have slab : (S.n.frame S.p i).slab .vert (r.g i) d S.B = S.n.y i (r.g i) d := by
    change S.box S.B ⊔ S.n.y i (r.g i) d = _
    rw [S.box_root, bot_sup_eq]
  rw [Single.Frame.Discount, reg.nested_cone.onCell_cell reg.grid le_rfl,
    reg.nested_slab.onCell_cell reg.grid le_rfl,
    reg.nested_triangle.onCell_cell reg.grid le_rfl, slab] at le
  rw [inf_comm, cone, Net.cone_singleton _ _ _ vq, rect, Net.rect_frame]
  refine le.trans (reg.triangle_le_rect le_rfl hr.sub
    ⟨hr.y i (by simp),hr.z i (by simp),?_⟩)
  intro v hv
  rw [← Grant.cost_singleton]
  exact paid (v,r.b.h) ⟨hv, r.b.h_nonneg, le_rfl⟩


theorem discount {P : Price} {d : ℝ}
    (hj : J ⊆ S.p.s) (hi : i ∈ S.p.s) (hn : i ∉ J)
    (hr : r.Valid S.B {i}) (hw : S.Spec {i} W)
    (hd : d ∈ Icc 0 (S.a i / 4)) (vq : Q.Valid S.B.band)
    (small : ∀ x ∈ S.B.cell.closed, Q.surplus x ≤ S.H i x.1 / 4)
    (bound : ∀ x, P.surplus x + r.cost {i} x.1 ≤ Q.surplus x + Real.exp x.1 * d) :
    (W ⊔ S.n.y i (r.g i) d) ⊓ (W ⊔ S.cone (insert i J) Q) ≤
      W ⊔ (S.block {i} r ⊔ S.cone J P) := by
  let D := S.n.y i (r.g i) d
  let q : S.Zoom := ⟨i,hi,r.g i,d,hd.1,hd.2,univ,infinite_univ⟩
  have dj : Disjoint J {i} := by simpa
  let C := S.cone (insert i J) Q
  -- projection distributes
  have proj : (W ⊓ D) ⊔ (C ⊓ D) = (W ⊔ C) ⊓ D :=
    (q.constant hw).project (q.exact_cone hj hn vq (fun _ => small))
  change (W ⊔ D) ⊓ (W ⊔ C) ≤ _
  rw [sup_inf_assoc_of_le _ le_sup_left, inf_comm D, ← proj, ← sup_assoc,
    sup_inf_self, inf_comm C]
  refine sup_le_sup le_rfl (S.le_block_cone q.sub hj dj.symm hr ?_)
  intro v hv hp
  let R := Q.sub (v.cost J)
  have cut : C ≤ S.block J v ⊔ S.cone {i} R := by
    unfold C
    rw [show insert i J = J ∪ {i} by simp]
    exact S.cone_le_block hj q.sub dj hv
  let w : Grant Λ := {r with b := v.b}
  calc
    _ ≤ S.block J v ⊔ (D ⊓ S.cone {i} R) := by
      rw [(S.split_block hj hv).inf (S.spec_y hj hi hn (r.g i) d)
        (S.spec_cone (P := R) q.sub hj dj.symm)]
      exact inf_le_inf le_sup_right cut
    _ ≤ S.block J v ⊔ S.rect {i} w := by
      refine sup_le_sup le_rfl (S.single_discount (r := w) hi ⟨hv.sub,hr.y,hr.z⟩ hd
        (vq.sub (v.continuous_cost J)) ?_ ?_)
      · intro x hx
        rw [Price.surplus_sub]
        exact (sub_le_self _ (hv.cost_nonneg _)).trans (small x hx)
      · intro x hx
        change r.cost {i} x.1 ≤ (Single.bump R .vert d).surplus x
        rw [Single.bump_surplus, Price.surplus_sub]
        change _ ≤ _ + Real.exp x.1 * d
        have h : v.cost J x.1 ≤ P.surplus x := hp x hx
        linarith only [bound x,h]
    _ = _ := by
      rw [S.rect_eq, S.rect_eq, sup_left_comm]
      rfl


/-! ### State induction -/

def remaining (r : Grant Λ) (P : Price) (ε : ℝ) (k : Finset ℕ) (D : ℝ) :=
  P.sub fun v => (∑ i ∈ k, r.z i) + Real.exp v * (D + k.card * ε)

omit [Infinite Λ] in
theorem remaining_anti {r : Grant Λ} {P : Price} {ε : ℝ} {k : Finset ℕ}
    {d d' : ℝ} (le : d ≤ d') (x) :
    (remaining r P ε k d').surplus x ≤ (remaining r P ε k d).surplus x := by
  rw [remaining, remaining, Price.surplus_sub, Price.surplus_sub]
  gcongr

/-- Vertical drop condition on all axes still remaining, by
an upper bounds criterion to avoid explicit finite joins. -/
def DropTarget (r : Grant Λ) (k : Finset ℕ) (D : ℝ) (T W : L) : Prop :=
  ∀ d, Net.Drops k r.y D d →
    ∀ x, W ≤ x → (∀ i ∈ k, S.n.y i (r.g i) (d i) ≤ x) → T ≤ x

variable {k : Finset ℕ} {T : L} {D ε : ℝ}

omit [Infinite Λ] in
theorem drop_step (hn : i ∉ k)
    (h : S.DropTarget r (insert i k) D T W) {a : ℝ} (ha : a ∈ Icc 0 (r.y i)) :
    S.DropTarget r k (D-a) T (W ⊔ S.n.y i (r.g i) (r.y i - a)) := by
  intro d hd x lx yx
  let f := Function.update d i (r.y i - a)
  have fi : f i = _ := Function.update_self ..
  have fk {j} (hj : j ∈ k) : f j = d j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hn) ..
  refine h f ⟨?_,?_,?_⟩ x (le_sup_left.trans lx) ?_
  · rw [Finset.forall_mem_insert,fi]
    exact ⟨sub_nonneg.mpr ha.2, fun _ hj => (hd.1 _ hj).trans (fk hj).ge⟩
  · rw [Finset.forall_mem_insert,fi]
    exact ⟨sub_le_self _ ha.1, fun _ hj => (fk hj).le.trans (hd.2.1 _ hj)⟩
  · rw [Finset.sum_insert hn, fi, sub_sub_cancel,
      Finset.sum_congr rfl (g := fun j => r.y j - d j) (fun _ hj => by rw [fk hj])]
    exact sub_le_iff_le_add'.mp hd.2.2
  · rw [Finset.forall_mem_insert,fi]
    exact ⟨le_sup_right.trans lx, fun j hj => by rw [fk hj]; exact yx j hj⟩

omit [Infinite Λ] in
theorem drop_zero (h : S.DropTarget r k 0 T W) (hr : r.Valid S.B k) :
    T ≤ W ⊔ S.block k r :=
  h _ ⟨hr.y,fun _ _ => le_rfl,by simp⟩ _ le_sup_left
    (fun _ hi => le_sup_of_le_right (Net.y_le_rect (r := {r with b := S.B}) hi))

variable {t : Test}
  (ht : t.Valid S.B S.p.s)
  (small : ∀ i ∈ t.s, ∀ x ∈ S.B.cell.closed, t.price.surplus x ≤ S.H i x.1 / 4)
  (hr : r.Valid S.B t.s)
  (hy : ∀ i ∈ t.s, r.y i ≤ S.a i / 4)
include ht small hr hy

/-- Process the pairs one by one; induct on remaining pairs k.
J is processed. W carries the box and vertical restrictions
on processed pairs. It suffices it is a spectator; we take D to
be the total drop still due from remaining axes. -/
theorem replace_aux (he : 0 < ε) (target : T ≤ S.cone t.s t.price)
    (dj : Disjoint k J) (eq : k ∪ J = t.s)
    (hw : S.Spec k W) (hd : 0 ≤ D)
    (drop : S.DropTarget r k D T W) :
    T ≤ W ⊔ S.block k r ⊔ S.cone J (remaining r t.price ε k D) := by
  induction k using Finset.induction_on generalizing J W D with
  | empty =>
    rw [Finset.empty_union] at eq
    subst J
    apply target.trans
    refine le_sup_of_le_right (S.cone_anti fun x _ => ?_)
    simpa [remaining] using mul_nonneg (Real.exp_pos x.1).le hd
  | insert i k hn ih =>
    have ins : insert i k ⊆ t.s := eq ▸ Finset.subset_union_left
    have isub := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i k)
    have it := isub.trans ins
    have hi := ins (Finset.mem_insert_self i k)
    have ip := ht.sub hi
    have jp : J ⊆ S.p.s := (show J ⊆ t.s by rw [← eq]; exact Finset.subset_union_right).trans ht.sub
    have nj := Finset.disjoint_left.mp dj (Finset.mem_insert_self i k)
    have kt := (Finset.subset_insert i k).trans ins
    have kp := kt.trans ht.sub
    have rk := hr.mono kt
    let P := remaining r t.price ε
    let y a := S.n.y i (r.g i) (r.y i - a)
    let V := W ⊔ S.block k r
    have v : S.Spec {i} V :=
      (hw.mono isub).sup (S.spec_block kp (it.trans ht.sub) (by simpa) rk)
    have bk : S.block (insert i k) r = S.block k r ⊔ S.block {i} r := by
      rw [← S.block_union]
      simp
    rw [bk, ← sup_assoc, sup_assoc (_ ⊔ _)]
    change T ≤ V ⊔ (S.block {i} r ⊔ S.cone J (P (insert i k) D))
    have nonneg := le_min (hr.y i hi) hd
    refine staircase nonneg he (fun a => V ⊔ y a)
      (fun a => V ⊔ S.cone (insert i J) (P k (D-a+ε))) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ le => sup_le_sup le_rfl ((S.law.vert ip).anti _ (sub_le_sub_left le _))
    · exact fun _ _ le => sup_le_sup le_rfl (S.cone_anti fun _ _ =>
        remaining_anti (add_le_add (sub_le_sub_left le _) le_rfl) _)
    · refine sup_le_sup le_rfl (le_sup_of_le_left ?_)
      rw [S.block_singleton]
      simp [y]
    · intro a ha
      obtain ⟨ay,ad⟩ := le_min_iff.mp ha.2
      refine S.discount jp ip nj (hr.mono it) v
        ⟨sub_nonneg.mpr ay, (sub_le_self _ ha.1).trans (hy i hi)⟩ ?_ ?_ ?_
      · exact ht.price.sub (by fun_prop)
      · intro x hx
        apply le_trans _ (small i hi x hx)
        unfold P remaining
        rw [Price.surplus_sub]
        have z := sub_nonneg.mpr ad
        exact sub_le_self _ (add_nonneg (Finset.sum_nonneg rk.z) (by positivity))
      · intro x
        unfold P remaining
        rw [Price.surplus_sub, Price.surplus_sub, Grant.cost_singleton, Finset.sum_insert hn,
          Finset.card_insert_of_notMem hn]
        push_cast
        exact le_of_eq (by ring)
    · intro a b ha ab hb gap
      obtain ⟨ay,ad⟩ := le_min_iff.mp (ab.trans hb)
      refine (ih (J := insert i J) ?_ ?_ ?_ (sub_nonneg.mpr ad)
        (S.drop_step hn drop ⟨ha,ay⟩)).trans ?_
      · exact Finset.disjoint_insert_right.mpr ⟨hn,dj.mono_left (Finset.subset_insert ..)⟩
      · simpa using eq
      · exact (hw.mono (Finset.subset_insert ..)).sup (S.spec_y kp ip hn _ _)
      · refine sup_le_sup ?_ (le_sup_of_le_right (S.cone_anti fun _ _ =>
          remaining_anti (by linarith only [gap]) _))
        exact (sup_right_comm ..).le
    · rcases le_total (r.y i) D with le|le
      · unfold y
        rw [min_eq_left le, sub_self, (S.law.vert ip).zero, S.hi, sup_top_eq]
        exact le_top
      · rw [min_eq_right le]
        have dr := S.drop_step hn drop ⟨hd,le⟩
        rw [sub_self] at dr
        exact (S.drop_zero dr rk).trans (sup_right_comm ..).le


public theorem replacement {D' : ℝ} (hd : 0 < D) (gap : D < D')
    (bound : ∀ x ∈ r.b.cell.closed,
      (∑ i ∈ t.s, r.z i) + Real.exp x.1 * D' ≤ t.price.surplus x) :
    S.n.cone S.B S.p t ⊓ S.n.drop t.s r D ≤ S.rect t.s r := by
  let ε := (D'-D) / (t.s.card+1 : ℝ)
  have pos : (0:ℝ) < t.s.card + 1 := by positivity
  have he : 0 < ε := div_pos (sub_pos.mpr gap) pos
  have le : D + t.s.card * ε ≤ D' := by
    have h : ((t.s.card:ℝ)+1) * ε = D'-D := mul_div_cancel₀ _ pos.ne'
    linarith only [h,he]
  refine (S.replace_aux ht small hr hy he inf_le_left
    (J := ∅) (by simp) (by simp) (S.law.invariant_box ht.sub hr.sub) hd.le ?_).trans ?_
  · intro d h x bx yx
    have err : S.n.drop t.s r D ≤ S.n.vertical r.b t.s r.g d :=
      sInf_le (.inr ⟨d,h,rfl⟩)
    exact inf_le_right.trans (err.trans (fjoin_le bx yx))
  · refine sup_le (sup_le Net.box_le_rect S.block_le) ?_
    apply le_trans _ Net.box_le_rect
    refine S.cone_le (hr.mono (Finset.empty_subset _)) ?_
    intro x hx
    simpa [remaining] using (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left le (Real.exp_pos x.1).le)).trans (bound x hx)

end OAI.NumberTheory.BSD.RADCOM.Cones.Stage
