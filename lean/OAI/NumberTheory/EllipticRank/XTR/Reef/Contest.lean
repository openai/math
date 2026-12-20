module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ramp
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open scoped Classical

def toe (r : G.R) := min 1 r.val / Q 0

/-- Radius at index n (grows as a large power until saturation). -/
def radius (r : G.R) (n : ℕˢ) := min 1 (max 0 (toe r * flex n))

@[trop_trigger radius] theorem radius_range (r : G.R) (n : ℕˢ) :
    0 ≤ radius r n ∧ radius r n ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

def share (S : Mask) (n : ℕˢ) : ℝˢ :=
  ((n:ℝˢ) + 1/Q 0)^2 / ((HFinset.card S:ℝˢ)+1)^3

@[trop_trigger share] theorem share_value (S : Mask) (n : ℕˢ) :
    share S n = ((n:ℝˢ) + 1/Q 0)^2 / ((HFinset.card S:ℝˢ)+1)^3 := rfl

/-- Excess statistic. -/
def echo (Z : Cube V) (r : G.R) (S : Mask) (n : ℕˢ) :=
  ex (Z S) (Z ∅) (G.res (radius r n))

def prize (Z : Cube V) (r : G.R) (S : Mask) (n : ℕˢ) :=
  G.res (share S n) * echo Z r S n ^ 2

abbrev Candidate := Mask ×ᵢ HFin (bank+1)

instance : root.Small (HFin (bank+1)) := Scale.small_hFin (by push_cast; trop)

theorem contest (coarse : ledgerD ≤ G) {Z : Cube V} (lz : Legal Z) (r : G.R) :
    ∃ S n, S ⊆ deck ∧ n ≤ bank ∧ ∀ T, T ⊆ deck → ∀ m, m ≤ bank →
      prize Z r T m ≤ prize Z r S n := by
  let ok (S : Mask) := if S ⊆ deck then S else ∅
  have lok : Legal ok := by legal
  have : Nonempty Candidate := by unfold Candidate Mask; standardize; infer_instance
  let offer (c : Candidate) := prize Z r (ok (ifst c)) (hval (isnd c))
  have ms (S : Mask) (n : HFin (bank+1)) : G.Mod (share S (hval n)) := by
    have h : hval n ≤ bank := by standardize; omega
    xrtrop +cash only [coarse,h]
  have ofr : Legal offer := by
    have ls : Legal share := by unfold share; legal
    have lr : Legal (radius r) := by unfold radius; legal
    have me n : G.Mod (radius r n) := by trop
    change Legal (fun c : Candidate =>
      G.res' _ (ms (ok (ifst c)) (isnd c)) *
        ex (Z (ok (ifst c))) (Z ∅) (G.res' _ (me (hval (isnd c)))) ^ 2)
    legal
  obtain ⟨c,k⟩ := ofr.exists_max
  refine ⟨ok (ifst c),hval (isnd c),?_,?_,fun T t m h => ?_⟩
  · exact show ok (ifst c) ⊆ deck from by unfold ok; split; assumption; standardize; simp
  · exact show hval (isnd c) ≤ bank from by standardize; omega
  · obtain ⟨p,rfl⟩ : ∃ p : HFin (bank+1), hval p = m := by standardize with h; exact ⟨⟨_,by omega⟩,rfl⟩
    simpa [offer,ok,t] using k (ipair T p)

/-- Tilt maximizer, with data for zooming in at the winning radius. -/
structure Winner (V : C.Obj) (f : File) where
  Z : Cube V
  r : G.R
  S : Mask
  n : ℕˢ
  coarse : ledgerD ≤ G
  raw : Raw f Z r
  subset : S ⊆ deck
  cap : n ≤ bank
  best : ∀ T, T ⊆ deck → ∀ m, m ≤ bank → prize Z r T m ≤ prize Z r S n

theorem winner (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V) (f : File) :
    ∃ W, Stack V W ∧ Nonempty (Winner W f) := by
  obtain ⟨W,Z,r,s,h⟩ := raw coarse go np f
  obtain ⟨S,n,d,b,m⟩ := contest coarse h.legal r
  exact ⟨W,s,⟨⟨_,_,_,_,coarse,h,d,b,m⟩⟩⟩
