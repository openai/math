module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Ask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Mask

/-!
## Dynamic masked exchange

Transfer payload bundles along a permutation, paying like the number
of active bits. This works given both sender and receiver masks.
We organize packets into lanes (one child tag's worth of packets
per lane).
In `Kit.exchange` each sender packs its active bits into a prefix.
We send the packed coordinates along the original permutation so each
receiver knows where to find its packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit

open Fintype (card)

variable (s : Kit)

def lanes := s.B^12

abbrev Lane := Fin s.lanes
abbrev Cell := s.Lane × s.Raw
abbrev Packet := Fin s.v → Bool

theorem card_Cell : card s.Cell = s.lanes * s.N := by simp [Cell,Lane,Base.Raw]

theorem thinPacket : Thin s.v s.Packet := (thinBits _).mono (by simp)

theorem thinLane : Thin s.g s.Lane := Thin.fin (by kit_bounds s (unfold := [lanes]))

theorem thinCell : Thin (s.g+s.g) s.Cell :=
  s.thinLane.prod (Thin.fin le_rfl)

theorem cardCell_cap : card s.Cell < 2^s.high := by
  kit_bounds s (unfold := [lanes]) [s.card_Cell]

theorem cardCell_cap' : card s.Cell < 2^s.v :=
  s.cardCell_cap.trans_le (Nat.pow_le_pow_right (by decide) (by kit_bounds s))

variable {Ω : Type} {Γ : Info Ω}

/-- Fiberwise permutation on the right factor. -/
def slices {I J : Type} (f : Equiv.Perm (I × J)) (h : ∀ x, (f x).1 = x.1)
    (i : I) : Equiv.Perm J where
  toFun j := (f (i,j)).2
  invFun j := (f.symm (i,j)).2
  left_inv j := by
    dsimp only
    rw [show (i, (f (i,j)).2) = f (i,j) from Prod.ext (h (i,j)).symm rfl,
      f.symm_apply_apply]
  right_inv j := by
    have e := h (f.symm (i,j))
    rw [f.apply_symm_apply] at e
    dsimp only
    rw [show (i, (f.symm (i,j)).2) = f.symm (i,j) from Prod.ext e rfl,
      f.apply_symm_apply]

theorem slices_eq {I J : Type} (f : Equiv.Perm (I × J)) (h : ∀ x, (f x).1 = x.1)
    (i : I) (j : J) :
    (i, slices f h i j) = f (i,j) :=
  Prod.ext (h (i,j)).symm rfl

/-- Given address array of any desired permutation of cells, we can bill
by active sender lanes (inactive lane required to have all zero data).
Indeed, color-match to arrange receivers by which lane they need.
One tape per lane, enabled only for active lanes. -/
private theorem laneRoute
    (π : Ω → Equiv.Perm s.Cell)
    (addr : Pay Γ 0 (fun ω i ↦ π ω i))
    {on : Ω → s.Lane → Bool} {data : Ω → s.Cell → s.Packet}
    (flag : Pay Γ 0 on) (msg : Pay Γ 0 data)
    (off : ∀ ω i, on ω i = false → ∀ j b, data ω (i,j) b = false) :
    Ask s.g s.v Γ (s.n^4*s.R) s.lanes (fun ω ↦ pop (on ω))
      (fun ω i ↦ data ω (π ω i)) := by
  let a ω i := (π ω i).1
  have bal (ω) : SameColors (a ω) Prod.fst :=
    sameColors_of (π ω) (fun _ ↦ rfl)
  let p ω := (colorPerm (bal ω)).symm.trans (π ω)
  have fixed (ω) : ∀ i, (p ω i).1 = i.1 := colorPerm_symm_key (bal ω)
  let route ω := slices (p ω) (fixed ω)
  have thin : Thin s.v s.Lane := s.thinLane.mono (by kit_bounds s)
  have k : Pay Γ 0 a := .all fun i ↦ (addr.app i).fst
  apply Ask.start
  buy hp := k.colorsBack (.const Prod.fst) bal addr thin
    (s.thinCell.mono (by kit_bounds s)) s.cardCell_cap'
  query got := Ask.pi fun i : s.Lane ↦
    Ask.sendIf (fun ω ↦ route ω i)
      (.all fun j ↦ (hp.app (i,j)).snd)
      (flag.app i)
      (.all fun j ↦ msg.app (i,j))
      s.thinPacket
      (fun ω z j j' ↦ funext fun b ↦ (off ω i z j b).trans (off ω i z j' b).symm)
  have atPos : Pay Γ 0 (fun ω i ↦ data ω (p ω i)) := by
    refine .all ?_
    rintro ⟨i,j⟩
    exact ((got.app i).app j).congr fun ω ↦
      congrArg (data ω) (slices_eq (p ω) (fixed ω) i j)
  refine .finish ((k.colors (.const _) bal atPos thin s.thinPacket s.cardCell_cap').congr ?_) ?_
  · simp [p]
  refine ⟨?_, by simp [Lane], by simp [pop]⟩
  rw [s.card_Cell]
  simp only [Lane, Fintype.card_fin,zero_add]
  kit_bounds s (unfold := [lanes,routeCost])

/-- First pack all packets and activate the resulting lanes.
To get addresses after packing, transfer the packed coordinates
using one tape (coordinates being much smaller than packets). -/
private theorem packetRoute
    (σ : Ω → Equiv.Perm s.Raw)
    (addr : Pay Γ 0 (fun ω i ↦ σ ω i))
    {m : Ω → s.Cell → Bool} {data : Ω → s.Cell → s.Packet}
    (mask : Pay Γ 0 m) (msg : Pay Γ 0 data)
    (off : ∀ ω i, m ω i = false → ∀ b, data ω i b = false) :
    Ask s.g s.v Γ (s.n^6*s.R) (1+s.lanes)
      (fun ω ↦ 1 + pop (blocks s.lanes s.N (pop (m ω))))
      (fun ω i j ↦ data ω (i,σ ω j)) := by
  let p ω := pack finProdFinEquiv (m ω)
  let π ω := (Equiv.prodCongr (Equiv.refl _) (σ ω)).trans (p ω)
  have thin : Thin s.v (s.Lane → s.Cell) :=
    (thinArr _ s.thinCell).mono (by
      simp only [Lane,Fintype.card_fin]
      kit_bounds s (unfold := [lanes]))
  apply Ask.start
  buy coord := mask.pack finProdFinEquiv (.const id)
    (s.thinCell.mono (by kit_bounds s)) s.cardCell_cap'
  query atRecv := Ask.send σ addr
    (.all fun j ↦ .all fun i ↦ coord.app (i,j)) thin
  have r : Pay Γ 0 (fun ω i ↦ π ω i) :=
    .all fun ij ↦ (atRecv.app ij.2).app ij.1
  buy payload := mask.pack finProdFinEquiv msg s.thinPacket s.cardCell_cap'
  buy lanesOn := (mask.pop s.high s.cardCell_cap).blocks s.lanes s.N s.high
    (s.card_Cell ▸ s.cardCell_cap) (fun _ ↦ (pop_le _).trans_lt s.cardCell_cap)
  query got := s.laneRoute π r lanesOn payload
    (fun ω i z j ↦ off ω _ (pack_off (m ω) z j))
  refine .finish (.all fun i ↦ .all fun j ↦ (got.app (i,j)).congr ?_) ?_
  · intro ω; simp [π,p]
  refine ⟨?_,by omega,by simp⟩
  simp only [s.card_Cell,zero_add,add_zero]
  kit_bounds s (unfold := [lanes,routeCost])

variable {P : Type} [Fintype P]

variable {J : Type} [Fintype J]

def packetCount (m : J → P → Bool) :=
  ∑ j, pop (blocks s.lanes s.v (pop (m j)))

def exchangeBill (m : J → P → Bool) :=
  1 + pop (blocks s.lanes s.N (s.packetCount m))

theorem exchangeBill_le (m : J → P → Bool) :
    s.exchangeBill m ≤ 1 + s.lanes :=
  Nat.add_le_add_left ((pop_le _).trans (by simp)) _

theorem exchangeBill_cost (n : card J = s.N) (m : J → P → Bool) :
    s.R * s.exchangeBill m ≤ (∑ j, pop (m j)) + 3*s.R := by
  have k : s.v * s.packetCount m ≤ (∑ j, pop (m j)) + s.R := by
    unfold packetCount
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _ ↦ pop_blocks_mul s.lanes s.v (pop (m j)))).trans
      (by simp [Finset.sum_add_distrib,n,Base.R])
  have h := Nat.mul_le_mul_left s.v (pop_blocks_mul s.lanes s.N (s.packetCount m))
  rw [← mul_assoc, mul_add, mul_comm s.v s.N] at h
  rw [exchangeBill,mul_add,mul_one]
  unfold Base.R at *
  omega

theorem exchangeBill_scatter {Q : Type} [Fintype Q]
    (j : P ↪ Q) (m : J → P → Bool) :
    s.exchangeBill (fun i ↦ scatter j (m i)) = s.exchangeBill m := by
  simp [exchangeBill,packetCount]

private abbrev Bundle := s.Lane × Fin s.v

private theorem bundleRoute
    (σ : Ω → Equiv.Perm s.Raw)
    (addr : Pay Γ 0 (fun ω i ↦ σ ω i))
    {m data : Ω → s.Raw → s.Bundle → Bool}
    (mask : Pay Γ 0 m)
    (mask' : Pay Γ 0 (fun ω j ↦ m ω (σ ω j)))
    (msg : Pay Γ 0 data)
    (can : ∀ ω j, Canon (m ω j) (data ω j)) :
    Ask s.g s.v Γ (s.n^8*s.R) (1+s.lanes) (fun ω ↦ s.exchangeBill (m ω))
      (fun ω j ↦ data ω (σ ω j)) := by
  have n : card s.Bundle = s.lanes*s.v := by simp [Bundle,Lane]
  have cap : card s.Bundle < 2^s.low := by rw [n]; kit_bounds s (unfold := [lanes])
  have thin : Thin s.low Bool := Thin.bool.mono (by kit_bounds s)
  let active ω j := blocks s.lanes s.v (pop (m ω j))
  let m' ω (ij : s.Cell) := active ω ij.2 ij.1
  have count (ω) : pop (m' ω) = s.packetCount (m ω) := by
    rw [pop_prod]
    unfold pop
    rw [Finset.sum_comm]; rfl
  apply Ask.start
  buy lanesOn := Pay.pi fun j ↦ ((mask.app j).pop s.low cap).blocks s.lanes s.v s.low
    (n ▸ cap) (fun _ ↦ (pop_le _).trans_lt cap)
  buy packed := Pay.pi fun j ↦ (mask.app j).pack finProdFinEquiv (msg.app j) thin cap
  have mask2 : Pay Γ 0 m' := .all fun ij ↦ (lanesOn.app ij.2).app ij.1
  query got := s.packetRoute σ addr mask2
    (.all fun ij ↦ .all fun b ↦ (packed.app ij.2).app (ij.1,b)) ?_
  · rintro ω ⟨i,j⟩ z b
    have h := pack_off (m ω j) (i := i) z b
    rw [← Bool.not_eq_true]
    exact fun t ↦ Bool.false_ne_true (h.symm.trans (can ω j _ t))
  refine .finish (Pay.pi fun j ↦
    (mask'.app j).unpack finProdFinEquiv
      (.all fun ib ↦ ((got.app ib.1).app j).app ib.2) thin cap) ?_
  refine ⟨?_,by omega,by simp [exchangeBill,count]⟩
  have r : card s.Raw = s.N := Fintype.card_fin _
  simp only [n,r,zero_add]
  change _ ≤ (_ : ℕ)
  kit_bounds s (unfold := [lanes,routeCost])

theorem exchangeCanonical
    (σ : Ω → Equiv.Perm s.Raw)
    (addr : Pay Γ 0 (fun ω i ↦ σ ω i))
    (capacity : card P ≤ s.lanes*s.v)
    {m data : Ω → s.Raw → P → Bool}
    (mask : Pay Γ 0 m)
    (mask' : Pay Γ 0 (fun ω j ↦ m ω (σ ω j)))
    (msg : Pay Γ 0 data)
    (can : ∀ ω j, Canon (m ω j) (data ω j)) :
    Ask s.g s.v Γ (s.n^8*s.R) (1+s.lanes) (fun ω ↦ s.exchangeBill (m ω))
      (fun ω j ↦ data ω (σ ω j)) := by
  obtain ⟨j⟩ : Nonempty (P ↪ s.Bundle) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Bundle,Lane])
  apply Ask.start
  query got := s.bundleRoute σ addr
    (.all fun i ↦ (mask.app i).map (wired_scatter j))
    (.all fun i ↦ (mask'.app i).map (wired_scatter j))
    (.all fun i ↦ (msg.app i).map (wired_scatter j))
    (fun ω i ↦ (can ω i).scatter j)
  refine .finish (.all fun i ↦ .all fun k ↦ ((got.app i).app (j k)).congr ?_) ?_
  · exact fun _ ↦ scatter_at ..
  · simp [exchangeBill_scatter]

theorem exchangeBill_reindex {K : Type} [Fintype K] (e : K ≃ J) (m : J → P → Bool) :
    s.exchangeBill (fun i ↦ m (e i)) = s.exchangeBill m := by
  have eq : s.packetCount (fun i ↦ m (e i)) = s.packetCount m :=
    e.sum_comp (fun i ↦ pop (blocks _ _ (pop (m i))))
  unfold exchangeBill
  rw [eq]

/-- Dynamic masked exchange.

At each of N slots, indexed by J (fixed coding e),
an array of data bits, with a mask known at sender and receiver.
Permutation given by addresses at receiver. Transfer masked data.
Bill depends only on masks. -/
theorem exchange
    (e : J ≃ s.Raw)
    (σ : Ω → Equiv.Perm J)
    (addr : Pay Γ 0 (fun ω i ↦ e (σ ω i)))
    (capacity : card P ≤ s.lanes*s.v)
    {m data : Ω → J → P → Bool}
    (mask : Pay Γ 0 m)
    (mask' : Pay Γ 0 (fun ω j ↦ m ω (σ ω j)))
    (msg : Pay Γ 0 data) :
    Ask s.g s.v Γ (s.n^10*s.R) (1+s.lanes) (fun ω ↦ s.exchangeBill (m ω))
      (fun ω j ↦ restrict (m ω (σ ω j)) (data ω (σ ω j))) := by
  let π ω := e.symm.trans ((σ ω).trans e)
  apply Ask.start
  buy localData := Pay.pi fun i ↦ (mask.app i).restrict (msg.app i)
  query got := s.exchangeCanonical π (addr.reindex e.symm) capacity
    (mask.reindex e.symm) ((mask'.reindex e.symm).congr ?_)
    (localData.reindex e.symm) (fun _ _ ↦ canon_restrict _ _)
  · intro ω; simp [π]
  refine .finish ((got.reindex e).congr (by simp [π])) ?_
  refine ⟨?_, by simp, by simp [exchangeBill_reindex]⟩
  have n : card J = s.N := by simp [Fintype.card_congr e,Base.Raw]
  change _ ≤ (_ : ℕ)
  kit_bounds s (unfold := [lanes]) [capacity,n]

omit [Fintype J] in
/-- A complementary use of an exchange tape: backward propagation
with feedback, rather than masked forward data. Suppose each receiver
word is either known input or feeds back from a lower-rank sender
slot, and the transfers preserve rank. -/
theorem backward
    {W : Type} [View W]
    (e : J ≃ s.Raw) (σ : Ω → Equiv.Perm J)
    (addr : Pay Γ 0 (fun ω i ↦ e (σ ω i)))
    (thin : Thin s.v W)
    (send recv : Ω → J → W)
    (transfer : ∀ ω i, recv ω i = send ω (σ ω i))
    (rank : J → ℕ)
    (pres : ∀ ω i, rank (σ ω i) = rank i)
    (given : ∀ i, Pay Γ 0 (fun ω ↦ recv ω i) ∨
      ∃ j, (∀ ω, recv ω i = send ω j) ∧ rank j < rank i) :
    Ask s.g s.v Γ (6*(s.N*s.v)) 1 (fun _ ↦ 1)
      (fun ω ↦ (send ω, recv ω)) := by
  let π ω := e.symm.trans ((σ ω).trans e)
  let x ω i := send ω (e.symm i)
  let y ω i := recv ω (e.symm i)
  suffices h : Ask s.g s.v Γ (6*(s.N*s.v)) 1 (fun _ ↦ 1) (fun ω ↦ (x ω,y ω)) by
    let u (p : (s.Raw → W) × (s.Raw → W)) := (fun i ↦ p.1 (e i), fun i ↦ p.2 (e i))
    have w : Wired u :=
      .pair (.pi fun i ↦ Wired.id.fst.app _) (.pi fun i ↦ Wired.id.snd.app _)
    exact (h.map w).congr (by simp [u,x,y])
  refine Ask.feedback π (addr.reindex e.symm) (.const true) thin
    (show ∀ ω i, y ω i = x ω (π ω i) from by simp [x,y,π,transfer]) (by simp) ?_
  intro ω f agr link
  suffices h : ∀ i, f.Same (.trueAt ω) (fun θ ↦ send θ i) from
    (f.same_pi ..).mpr fun _ ↦ h _
  intro i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    obtain ⟨j,rfl⟩ := (σ ω).surjective i
    have l :
        f.Same (.trueAt ω) (fun θ ↦ y θ (e j)) ↔
        f.Same (.trueAt ω) (fun θ ↦ x θ (π ω (e j))) :=
      link (e j)
    simp only [x,y,π,Equiv.trans_apply,Equiv.symm_apply_apply] at l
    apply l.mp
    rcases given j with h|⟨k,h,lt⟩
    · exact h.same agr
    · rw [funext h]
      exact ih k (show rank k < rank (σ ω j) from by rwa [pres])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
