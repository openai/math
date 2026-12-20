module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Stage

/-!
# Pasting grants on disjoint pairs

In particular express a cone via cones on fewer pairs by freezing
rectangles on some of the pairs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory


variable {Λ : Type*}

/-- Grant coordinates agree on a set of pairs. -/
structure Agree (r q : Grant Λ) (s : Finset ℕ) : Prop where
  g ⦃i⦄ : i ∈ s → r.g i = q.g i
  y ⦃i⦄ : i ∈ s → r.y i = q.y i
  z ⦃i⦄ : i ∈ s → r.z i = q.z i

variable {s t : Finset ℕ} {r q : Grant Λ} {i : ℕ}

theorem Agree.mono (h : Agree r q s) (hs : t ⊆ s) : Agree r q t :=
  ⟨fun _ hi => h.g (hs hi), fun _ hi => h.y (hs hi), fun _ hi => h.z (hs hi)⟩

theorem Agree.cost (h : Agree r q s) (v) : r.cost s v = q.cost s v :=
  Grant.cost_congr (fun _ hi => h.y hi) (fun _ hi => h.z hi) v

theorem paste (r q : Grant Λ) (hd : Disjoint s t) (b : Box) :
    ∃ w, Agree w r s ∧ Agree w q t ∧ w.b = b :=
  ⟨⟨b,
    fun i => if i ∈ s then r.g i else q.g i,
    fun i => if i ∈ s then r.y i else q.y i,
    fun i => if i ∈ s then r.z i else q.z i⟩,
   ⟨fun _ hi => ite_eq_left hi, fun _ hi => ite_eq_left hi, fun _ hi => ite_eq_left hi⟩,
   ⟨fun _ hi => ite_eq_right (Finset.disjoint_right.mp hd hi),
    fun _ hi => ite_eq_right (Finset.disjoint_right.mp hd hi),
    fun _ hi => ite_eq_right (Finset.disjoint_right.mp hd hi)⟩,
   rfl⟩

theorem pays_union {P : Price} (hp : Pays (s ∪ t) P r) (hd : Disjoint s t) :
    Pays t (P.sub (r.cost s)) r := by
  intro x hx
  rw [Price.surplus_sub, le_sub_iff_add_le', ← Grant.cost_union hd]
  exact hp x hx

variable {L : Type*} [RankLat L] (S : Stage Λ L) {x : L} {P Q : Price}

/-- Ignore box. -/
def block (s : Finset ℕ) (r : Grant Λ) := S.rect s {r with b := S.B}

theorem rect_eq (s : Finset ℕ) (r : Grant Λ) :
    S.rect s r = S.block s r ⊔ S.box r.b := by
  apply le_antisymm
  · exact Net.rect_le le_sup_right
      (fun _ hi => le_sup_of_le_left (Net.y_le_rect (r := {r with b := S.B}) hi))
      (fun _ hi => le_sup_of_le_left (Net.z_le_rect (r := {r with b := S.B}) hi))
  · exact sup_le (Net.rect_le (S.box_root.le.trans bot_le)
      (fun _ hi => Net.y_le_rect (r := r) hi)
      (fun _ hi => Net.z_le_rect (r := r) hi)) Net.box_le_rect

theorem block_le : S.block s r ≤ S.rect s r := by rw [S.rect_eq]; exact le_sup_left

theorem Agree.block (h : Agree r q s) : S.block s r = S.block s q :=
  Net.rect_congr rfl (fun _ hi => h.g hi) (fun _ hi => h.y hi) (fun _ hi => h.z hi)

theorem block_union : S.block (s ∪ t) r = S.block s r ⊔ S.block t r :=
  Net.rect_union

theorem block_singleton :
    S.block {i} r = S.n.y i (r.g i) (r.y i) ⊔
      S.n.z (S.p.j i) (S.p.tag i (r.g i)) (r.z i) := by
  simp [block, rect, Net.rect_singleton, show S.n.box S.B = _ from S.box_root]

theorem rect_union : S.rect (s ∪ t) r = S.block s r ⊔ S.rect t r := by
  rw [S.rect_eq, S.block_union, sup_assoc, ← S.rect_eq]

theorem le_rect_rect (hr : r.Valid S.B s) (hq : q.Valid S.B t) (hd : Disjoint s t)
    (h : ∀ w : Grant Λ, w.Valid S.B (s ∪ t) →
      Agree w r s → Agree w q t → w.b ≤ r.b → w.b ≤ q.b →
      x ≤ S.rect (s ∪ t) w) :
    x ≤ S.rect s r ⊔ S.rect t q := by
  rw [S.rect_eq, S.rect_eq, sup_sup_sup_comm]
  rcases S.law.grid.sup_box_cases hr.sub hq.sub with eq|⟨b,br,bq,eq⟩
  · unfold box
    rw [eq, S.hi, sup_top_eq]
    exact le_top
  obtain ⟨w,wr,wq,rfl⟩ := paste r q hd b
  change S.box _ ⊔ S.box _ = S.box _ at eq
  rw [eq, ← wr.block, ← wq.block, ← S.block_union, ← S.rect_eq]
  refine h _ ⟨br.trans hr.sub, ?_, ?_⟩ wr wq br bq
  · intro i hi
    exact (Finset.mem_union.mp hi).elim
      (fun hi => (hr.y i hi).trans (wr.y hi).ge) (fun hi => (hq.y i hi).trans (wq.y hi).ge)
  · intro i hi
    exact (Finset.mem_union.mp hi).elim
      (fun hi => (hr.z i hi).trans (wr.z hi).ge) (fun hi => (hq.z i hi).trans (wq.z hi).ge)

theorem le_block_rect (hr : r.Valid S.B s) (hq : q.Valid S.B t) (hd : Disjoint s t)
    (h : ∀ w : Grant Λ, w.Valid S.B (s ∪ t) →
      Agree w r s → Agree w q t → w.b ≤ q.b →
      x ≤ S.rect (s ∪ t) w) :
    x ≤ S.block s r ⊔ S.rect t q :=
  S.le_rect_rect ⟨le_rfl,hr.y,hr.z⟩ hq hd (fun w hw wr wq _ =>
    h w hw ⟨wr.g,wr.y,wr.z⟩ wq)

theorem cone_anti (h : ∀ v ∈ S.B.cell.closed, P.surplus v ≤ Q.surplus v) :
    S.cone s Q ≤ S.cone s P :=
  S.le_cone (fun _ hr hp => S.cone_le hr (fun v hv =>
    (hp v hv).trans (h v (Cell.closed_mono (Box.le_cell.mpr hr.sub) hv))))

variable [Infinite Λ]

theorem split_block (hs : s ⊆ S.p.s) (hr : r.Valid S.B s) :
    Splitter (S.Spec s) (S.block s r) :=
  S.split_rect hs ⟨le_rfl,hr.y,hr.z⟩ rfl

theorem spec_block (hs : s ⊆ S.p.s) (ht : t ⊆ S.p.s) (hd : Disjoint s t)
    (hr : r.Valid S.B s) :
    S.Spec t (S.block s r) :=
  S.law.invariant_rect ht hs hd ⟨le_rfl,hr.y,hr.z⟩

theorem spec_cone (hs : s ⊆ S.p.s) (ht : t ⊆ S.p.s) (hd : Disjoint s t) :
    S.Spec t (S.cone s P) :=
  S.law.invariant_cone ht hs hd le_rfl

theorem le_block_cone (hs : s ⊆ S.p.s) (ht : t ⊆ S.p.s)
    (hd : Disjoint s t) (hr : r.Valid S.B s)
    (h : ∀ q : Grant Λ, q.Valid S.B t → Pays t P q →
      x ≤ S.block s r ⊔ S.rect t q) :
    x ≤ S.block s r ⊔ S.cone t P :=
  (S.split_block hs hr).le_cone S
    (fun q hq hp => ⟨S.law.invariant_rect hs ht hd.symm hq,h q hq hp⟩)


theorem cone_le_block (hs : s ⊆ S.p.s) (ht : t ⊆ S.p.s)
    (hd : Disjoint s t) (hr : r.Valid S.B s) :
    S.cone (s ∪ t) P ≤ S.block s r ⊔ S.cone t (P.sub (r.cost s)) := by
  refine S.le_block_cone hs ht hd hr fun q hq hp => S.le_block_rect hr hq hd ?_
  intro w hw wr wq hb
  refine S.cone_le hw ?_
  intro v hv
  rw [Grant.cost_union hd, wr.cost, wq.cost]
  have p := hp v (Cell.closed_mono (Box.le_cell.mpr hb) hv)
  rw [Price.surplus_sub] at p
  exact le_sub_iff_add_le'.mp p

theorem cone_union (hs : s ⊆ S.p.s) (ht : t ⊆ S.p.s)
    (hd : Disjoint s t) (P : Price) :
    S.cone (s ∪ t) P = ⨅ r : {r : Grant Λ // r.Valid S.B s},
      S.block s r.val ⊔ S.cone t (P.sub (r.val.cost s)) := by
  refine (le_iInf (fun r => S.cone_le_block hs ht hd r.property)).antisymm ?_
  refine S.le_cone ?_
  intro r hr hp
  rw [S.rect_union]
  exact iInf_le_of_le ⟨r,hr.mono Finset.subset_union_left⟩ (sup_le_sup le_rfl
    (S.cone_le (hr.mono Finset.subset_union_right) (pays_union hp hd)))

end OAI.NumberTheory.BSD.RADCOM.Cones.Stage
