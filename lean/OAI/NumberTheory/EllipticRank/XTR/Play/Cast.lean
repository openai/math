module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Run

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain
namespace Deck
variable {D : Lab C} {d : Deck E} {e : Deck D}

theorem Gain_pair (g : Gain) (X Y : E.Ray) :
    (g.on X).pair (g.on Y) = g.cash G ^ 2 * X.pair Y := by
  rw [Gain.pair, X.pair_comm,Gain.pair,Y.pair_comm]
  ring

omit [Deep G] in
private theorem mixed {p : G.R} {F : Bay E p} {X Y Z}
    (x : F.Cal X) (y : F.Cal Y) (z : F.Span Z) :
    X.d2 (Y+Z) =ₐ[p]
      X.energy + (Y.energy + Z.energy + 2*Y.pair Z) - 2*(Y.pair X + Z.pair X) := by
  rw [Ray.d2_formula,Ray.energy_add,X.pair_comm]
  trop only [z.add_pair y x]

theorem First.cast (h : d.First) (g : Glass E D (peak G))
    (w : d.Wed g.cable e) (cost : d.Expense e 1) : e.First := by
  have pair (r t) : (e.Y r plus).pair (e.Y t plus) =ₐ[peak G]
      (d.Y r plus).pair (d.Y t plus) := by
    unfold Y base
    rw [Gain_pair,Gain_pair]
    have p (s t) := g.pair (w (ipair (readName s) plus)) (w (ipair (readName t) plus))
    have : cool.cash G ^ 2 ≼ₐ[peak G] 1 := by rtrop
    xtrop only [this,p r t]
  have py (r) : (e.Y r plus).energy =ₐ[peak G] (d.Y r plus).energy := pair r r
  have px (u) : (e.X u plus).energy =ₐ[peak G] (d.X u plus).energy := py {u}
  have burn_le u b : (burn (e.X u plus) b).val ≤ₐ[polish.v]
      1 * (burn (d.X u plus) b).val := cost.excess _ _ _
  have xy (r s t) :
      (e.Y r plus).d2 (e.Y s plus + e.Y t plus) =ₐ[peak G]
        (d.Y r plus).d2 (d.Y s plus + d.Y t plus) := by
    trop only [mixed (d.Y_beam r plus).fst (d.Y_beam s plus).fst (d.Y_beam t plus).span,
      mixed (e.Y_beam r plus).fst (e.Y_beam s plus).fst (e.Y_beam t plus).span,
      py r,py s,py t,pair s t,pair s r,pair t r]
  constructor
  · intro r u k
    have : (e.Y (markMore r u) plus).d2 (e.Y r plus + e.X u plus) =ₐ[peak G]
        (d.Y (markMore r u) plus).d2 (d.Y r plus + d.X u plus) := xy _ r {u}
    rtrop only [this,h.add r u k]
  · rw [Ray.near_zero]; rtrop only [py ∅,Ray.near_zero.mp h.zero]
  · intro u; rtrop only [px u,h.low u]
  · intro u; rtrop only [px u,h.high u]
  · intro r
    have s := h.short r
    rw [Ray.near_zero,Gain.energy] at s ⊢
    xrtrop only [s,py r]
  · intro u; xrtrop only [burn_le u clip,h.tail u]
  · intro u; xrtrop only [burn_le u warm,h.warm_tail u]

end Deck

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {I : NSA.Obj.{0}} [HFinite I]
variable {s : Tray (room Ω pos)} {d : Deck s.lab}
variable {k : Seats I} {m : Menu I} {act : HPerm (Packet I) → HPerm Ω}

/-- Correspondence at replicated live bits. -/
def Matches (k : Seats I) (r : Reads) (l : HFinset I) :=
  ∀ j i, ipair live (k (ipair j i)) ∈ r ↔ i ∈ l

/-- Symmetries by dither's bit matching. -/
structure Marked (k : Seats I) (m : Menu I) (act : HPerm (Packet I) → HPerm Ω)
    (d : Deck s.lab) : Prop where
  spin (p : HPerm Pairing) : ∃ g, ∀ u b,
    s.Follows (peak G) g (d.x (p u) b) (d.x u b)
  rotate (p : HPerm I) (u b) :
    s.Follows (peak G) (act (sew p)) (d.x (engage (bankSpin k p) u) b) (d.x u b)
  pos (p) (want : p ∈ m) (l) (ok : Preserves p l) (r) (hit : Matches k r l) :
    s.Follows (peak G) (act p) (d.base r plus) (d.base r plus)
  neg (p) (want : p ∈ m) (l) (ok : Preserves p (oppSet l)) (r) (hit : Matches k r l) :
    s.Follows (peak G) (act p) (d.base r minus) (d.base r minus)

omit [HFinite I] in
theorem preserves_empty (p : HPerm (Packet I)) : Preserves p ∅ := by
  unfold Preserves; standardize; simp

theorem preserves_all (p : HPerm (Packet I)) : Preserves p (oppSet ∅) := by
  unfold Preserves; standardize; intro x y
  simp [← funext_iff]

open Dither

theorem Marked.transfer [Cloudy Ω] (marked : Marked k m act d)
    (A : Projector (peak G) s (tilt G)) {e : Deck A.lab}
    (w : d.Wed A.glass.cable e) :
    e.Even ∧ e.Accent k m (fun p => every _ (act p)) := by
  have turn (g r r' b) (a : s.Follows (peak G) g (d.base r b) (d.base r' b)) :
      (e.base r b).pull (every _ g) ≈ᵣ[peak G] e.base r' b :=
    A.follow (w _) (w _) a
  have spin (p u) : e.Spot (every _ (act (sew p))) (engage (bankSpin k p) u) u :=
    fun b => turn _ _ _ _ (marked.rotate p u b)
  constructor
  · intro p
    obtain ⟨g,y⟩ := marked.spin p
    exact ⟨every _ g,fun u b => turn _ _ _ _ (y u b)⟩
  constructor
  · intro p i; rw [← engage_live]; exact spin _ _
  · intro p w l ok
    exact turn _ _ _ _ (marked.pos p w l ok _ (shelf_at k l))
  · intro p w l ok
    exact turn _ _ _ _ (marked.neg p w l ok _ (shelf_at k l))
  · intro p i; simpa [engage_spare] using spin p (ipair spare i)
  · intro p w i b
    have hit : Matches k {ipair spare i} ∅ := by
      unfold Matches; standardize; simp
    rcases signs b with rfl|rfl
    · exact turn _ _ _ _ (marked.pos p w _ (preserves_empty p) _ hit)
    · exact turn _ _ _ _ (marked.neg p w _ (preserves_all p) _ hit)

variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}

/-- Finish from launch via first dither and `Deck.play`. Applied in `Second`. -/
theorem finale [Cloudy Ω] {O : C.Obj} {P : Recipient B}
    (fields : Fields O P) (store : Solid O V) (size : Seating k)
    (pack : s.Packed (peak G)) (big : (tilt G).B⁻¹ ≺ₐ[peak G] s.share)
    (box : d.Box rawRad) (first : d.First) (mark : Marked k m act d)
    (r : Sampling (fun p => every (tilt G).Col (every (tilt G).Col (act p)))) :
    Show P m := by
  obtain ⟨A⟩ := screen pack big
  obtain ⟨e,w,b,cost⟩ := Deck.flash box (by xtrop +cash) (by xtrop +cash) A.glass
  obtain ⟨ev,ac⟩ := mark.transfer A w
  exact Deck.play fields (store.project A big) size r
    (first.cast A.glass w cost) ev ac b

end OAI.NumberTheory.RankCircuits.XTR.Player
