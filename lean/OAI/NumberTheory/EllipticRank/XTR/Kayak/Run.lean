module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Board

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

abbrev Run (V : C.Obj) := ℕˢ → Stream → Mask → World → V.Flag

/-- Small fee per update. -/
def fee (r : G.R) := r / G.res cols ^ 10

/-- Second midpoint program, starting on the padded flags. Combine by
adjoining the left or right block to a reading set, then taking an approximate
midpoint. Exact dependence constraints (on deck, only read S-columns of input;
stream uses only earlier draws). -/
structure Good (f : File) (X : Vertex → V.Flag) (r : G.R) (Y : Run V) : Prop where
  charge : Charge f X r
  legal : Legal Y
  unit : ∀ t w S z, (Y t w S z).Within 0 1
  reads : ∀ t w S x x' y,
    (∀ r i, (i ∈ deck → i ∈ S) → x r i = x' r i) →
      Y t w S (ipair x y) = Y t w S (ipair x' y)
  start : ∀ w S z, Y 0 w S z = X (pad S z)
  wipe : ∀ t w, Y t (wipe t w) = Y t w
  step : ∀ t < rounds, ∀ w S z,
    (Y (t+1) w S z).d ((Y t w (S ∪ left t (peek t w)) z).mid
      (Y t w (S ∪ rhs t (peek t w)) z)) ≤ fee r

def blank (S : Mask) (z : World) :=
  ipair (mask (S ∪ oppSet deck) (ifst z)) (isnd z)
@[legal] theorem legal_blank : Legal blank := by unfold blank; legal

theorem blank_sq (S z) : blank S (blank S z) = blank S z := by
  unfold blank; standardize; ext <;> simp

theorem blank_join {S T} (m : ∀ i, i ∈ deck → i ∉ T) :
    blank (S ∪ T) = blank S := by
  have : S ∪ T ∪ oppSet deck = S ∪ oppSet deck := HFinset.ext (by
    intro i; simp; specialize m i; tauto)
  unfold blank; simp [this]

theorem play {f} {X : Vertex → V.Flag} {r} (h : Charge f X r) (go : Gossip V) :
    ∃ Y, Good f X r Y := by
  have hn : rounds ≤ iterCap := by unfold iterCap; xrtrop +cash
  have lx : Legal X := h.lx
  have u := root_le_ledger.trans h.coarse
  have pf : 0 < fee r := by unfold fee; rtrop only [h.pos,u]
  obtain ⟨Z,lz,wz,z0,m,step⟩ := route go hn
    (fun t (p : Stream ×ᵢ Mask ×ᵢ World) => ipair (wipe t (ifst p))
      (ipair (ifst (isnd p)) (blank (ifst (isnd p)) (isnd (isnd p)))))
    (fun t p => ipair (ifst p) (ipair
      (ifst (isnd p) ∪ left t (peek t (ifst p))) (isnd (isnd p))))
    (fun t p => ipair (ifst p) (ipair
      (ifst (isnd p) ∪ rhs t (peek t (ifst p))) (isnd (isnd p))))
    (fun p => X (pad (ifst (isnd p)) (isnd (isnd p))))
    (fun _ => h.unit _) (by simp [blank_sq]) pf
  let Y t w S z := Z t (ipair w (ipair S z))
  have e t w S z : Y t (wipe t w) S (blank S z) = Y t w S z := by
    simpa [Y] using m t (ipair w (ipair S z))
  refine ⟨Y,h,by legal,fun _ _ _ _ => wz _ _, ?_, ?_, ?_, ?_⟩
  · intro t w S x x' y eq
    have a : blank S (ipair x y) = blank S (ipair x' y) := by
      unfold blank; standardize with eq
      ext r i <;> dsimp
      split
      · next hi => simp at hi; exact eq r i (by tauto)
      rfl
    rw [← e,a,e]
  · intro w S z
    unfold Y; rw [z0]
    have a : pad S (blank S z) = pad S z := by
      unfold blank; standardize; funext r i
      by_cases iS : i ∈ S <;> simp [iS]
    simp [a]
  · intro t w; funext S z; rw [← e,wipe_idem,e]
  · intro t l w S z
    have clear (T) (m : T ⊆ past (t+1) \ past t) :
        Z t (ipair (wipe (t+1) w) (ipair (S ∪ T) (blank S z))) = Y t w (S ∪ T) z := by
      have a : blank (S ∪ T) = blank S :=
        blank_join (fun i d b => deck_clear d _ (HFinset.mem_sdiff.mp (m b)).1)
      change Y t _ _ _ = _
      rw [← e, wipe_step,a,blank_sq,← a,e]
    simpa only [ifst_ipair,isnd_ipair,peek_step,clear _ (blocks t (peek t w)).1,
      clear _ (blocks t (peek t w)).2.1] using step t l (ipair w (ipair S z))
