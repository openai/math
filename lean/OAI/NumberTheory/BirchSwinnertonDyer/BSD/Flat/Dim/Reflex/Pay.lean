module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.HW.Hardware
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-! Hardware adequacy. The counts here use the small h-power margins. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

open Params HW Fintype Filter

set_option synthInstance.maxSize 8192
variable (p : Params)

@[expose] public section

/-- Per-worker packet budget, a little more than the per-level allowance. -/
def budget := allowance p * hpow p.n (p.a/8)

public structure SmallMachine : Prop where
  cap_le (i) : cap p i ≤ p.h ^ 2
  slots : card (Slot p) ≤ budget p
  sites : card (Site p) ≤ budget p

end

lemma crange (u : reserve p ≤ p.h ^ 2) (i) : Allowed p (cap p i) := by
  refine ⟨le_max_left ..,max_le u ?_⟩
  rw [Params.h,← pow_mul,mul_comm p.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.1.2)

lemma ctotal : ∑ i, cap p i ≤ (2*p.n+1) * allowance p := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Level p, allowance p := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      simpa [cap] using Nat.div_mul_le_self (allowance p) (capacity p l)
    _ = _ := by simp [Level]

lemma nslots : card (Slot p) ≤ (2*p.n+1) * allowance p := by
  apply le_trans _ (ctotal p)
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    show 1 ≤ cap p i from le_trans (Nat.pow_pos (by decide)) (le_max_right ..))


lemma npages (h : p.portCount*p.sbits ≤ reserve p) :
    card (Σ i, Page p (cap p i)) ≤ ((2*p.n+1) * allowance p)*2 := by
  rw [card_sigma]
  apply le_trans _ (Nat.mul_le_mul_right _ (ctotal p))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [card_sum,card_prod,card_fin,card_fin,card_fin,mul_two]
  exact Nat.add_le_add_right (h.trans (le_max_left ..)) _

local macro "prices" : tactic => `(tactic|
  grow [budget,allowance,portCount,sbits,Stream.descSize,headerBits,reserve,
    calls,Stream.bw,fee,width,price,
    railRows,tapeRows,instrRows,cableRows,litRows])

local macro "terminal_price" : tactic => `(tactic|
  (simp only [Terminal,Clip,CableLocal,CableBase,Worker,Jack,EndPt,RailLocal,RailBase,
     Spool,TapeLocal,TapeBase,LitLocal,LitBase,card_sum,card_prod,card_fin,card_bool,
     Hi,Binary.card]; prices))

variable (k s c : ℕ) (a : ℚ) (ha : 0 < a) (ha' : a < 1/10000)

lemma sites_card : card (Site p) = card (Terminal p) * p.w + card (Σ i,Page p (cap p i)) := by
  simp only [Site,Spot,Twin,Panel,Terminal,Clip,card_sum,card_prod,WordPage,card_fin]
  ring

set_option maxHeartbeats 800000
include ha ha'

public theorem small_machine : ∀ᶠ n in large, SmallMachine (Params.mk k a s c n) := by
  abegin n =>
    let p := Params.mk k a s c n
    constructor
    · exact fun i ↦ (crange p (by prices) i).2
    · exact (nslots p).trans (by prices)
    · rw [sites_card]
      exact (Nat.add_le_add_left (npages p (by prices)) _).trans (by terminal_price)

public theorem adequate : ∀ᶠ n in large, Adequate (Params.mk k a s c n) := by
  abegin n 20 =>
    let p := Params.mk k a s c n
    have sm : SmallMachine p := by abig; exact small_machine k s c a ha ha'
    have slot : SlotOK p := by abig; exact slot_ok k s c a ha ha'
    have cap := crange p (by prices)
    have tot := ctotal p
    have qix : card (QIx p) ≤ ((2*p.n+1) * allowance p)*calls p := by
      apply le_trans _ (Nat.mul_le_mul_right _ tot)
      rw [card_sigma,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [card_fin]
      exact slot.capacity (cap i)
    have rix : card (RIx p) ≤ (budget p+1)*(p.q / p.h + 1) := by
      rw [card_prod,card_option,card_fin]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right sm.sites 1)
    have key := slot.key.card
    have store : storeBits p ≤ 2^(p.h/4)*2 := Nat.mul_le_mul_right _ key
    have ink : inkBits p ≤ budget p * (2*p.h) := Nat.mul_le_mul_right _ sm.sites
    have file : fileBits p ≤ budget p * Stream.descSize p := Nat.mul_le_mul_right _ sm.slots
    change Adequate p
    refine ⟨slot,cap,by prices,by prices,?_,?_,?_⟩
    · exact (Nat.add_le_add (Nat.add_le_add rix key) qix).trans (by prices)
    · rw [base,busBits,← Finset.sum_mul]
      refine (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add_left (Nat.add_le_add ink store) _)
        (Nat.mul_le_mul_right _ tot)) _).trans ?_
      terminal_price

    · rw [card_prod,card_fin,Binary.card]
      exact (Nat.add_le_add_left (Nat.add_le_add ink (Nat.add_le_add store file)) _).trans
        (by prices)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex
