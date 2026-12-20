module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Track
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Keys
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Pack
public import OAI.NumberTheory.EllipticRank.XTR.Play.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Dither
variable {I R : NSA.Obj.{0}} [HFinite I] [HFinite R]

/-- Act on packets at every replica throughout the tape. -/
@[internal] def perform (k : Seats I) (p : HPerm (Packet I)) :
    HPerm (Samples (Tape Dot R)) :=
  Stock.repeatOn (align (echo (place k) p))

namespace Stock

variable [Testable (Tape Dot R)] {V : C.Obj} {pos : 0 < V.dim}
    (z : Stock (Tape Dot R) pos)
    {source : Menu I} {menu : Menu Dot} {d : Deck z.tray.lab}
    (base : d.base = z.call) (key : Keyed (rich G) menu z.pool)

include key

omit [Deep G] in
theorem X_spin (p : HPerm Pairing) (r : Reads) :
    (z.X (himage p r)).pull (align (sew (raise pointPatch p))) ≈ᵣ[rich G] z.X r := by
  have t := key.perm (ink r) (raise pointPatch p)
  rw [point_image] at t; exact t

theorem d_spin (base : d.base = z.call) (p : HPerm Pairing) (u b) :
    z.tray.Follows (peak G) (repeatOn (align (sew (raise pointPatch p))))
      (d.x (p u) b) (d.x u b) := by
  simp only [Deck.x,base, call]
  apply follows
  · simpa only [image_full] using z.X_spin key p full
  rcases signs b with rfl|rfl
  · simpa only [readSign_plus,image_one] using z.X_spin key p {u}
  · simpa only [readSign_minus,image_compl,image_one] using z.X_spin key p (oppSet {u})

variable (script : Scripts source menu tracks)
    (small : accuracy.Mod (hcard I)) (k : Seats I)
include script small

omit [HFinite I] in
theorem invariant (p) (req : p ∈ source) (l) (ok : Preserves p l) (r) (hit : Matches k r l) :
    (z.X r).pull (align (echo (place k) p)) ≈ᵣ[rich G] z.X r :=
  key.echo_key script (by rtrop only [cost small]) req _ _ _
    (fun j i => by rw [place_slot,mem_ink]; exact hit j i) ok (by xtrop +cash) (by rtrop)

theorem full_inv (p) (req : p ∈ source) :
    (z.X full).pull (align (echo (place k) p)) ≈ᵣ[rich G] z.X full :=
  z.invariant key script small k p req _ (preserves_all p) _ (by
    intro j i
    rw [mem_oppSet]
    simp
    standardize; simp)

include base

/-- Symmetries at launch tray. -/
theorem marked : Marked k source (perform k) d := by
  constructor
  · exact fun p => ⟨_, z.d_spin key base p⟩
  · intro p u b; rw [perform,sew_place]; exact z.d_spin key base _ _ _
  · intro p w l ok r hit
    rw [base,call,readSign_plus]
    exact z.follows _ _ _ _ (z.full_inv key script small k p w)
      (z.invariant key script small k p w _ ok _ hit)
  · intro p w l ok r hit
    rw [base,call,readSign_minus]
    exact z.follows _ _ _ _ (z.full_inv key script small k p w)
      (z.invariant key script small k p w _ ok _ (fun j i => by
        rw [mem_oppSet,mem_oppSet,hit]))
