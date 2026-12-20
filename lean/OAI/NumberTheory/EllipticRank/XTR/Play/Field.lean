module
public import OAI.NumberTheory.EllipticRank.XTR.Play.CLT
public import OAI.NumberTheory.EllipticRank.XTR.Play.Linear
public import OAI.NumberTheory.EllipticRank.XTR.Play.Target
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tail

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

namespace Deck
variable {I : NSA.Obj.{0}}

open Classical in
/-- Temperature flag family (ray per temperature): run quantized
program; literal zero at zero. -/
def field (d : Deck E) (e : Seats I) (f : Fuel) (v : Temp I) : E.Ray :=
  if v = tempZero I then 0 else d.line (jump f) (stamp e (quant v)) plus N

@[legal] theorem legal_field (d : Deck E) (e : Seats I) (f) :
    Legal (d.field e f) := by unfold field; legal

variable {d : Deck E}

theorem Plays.field (p : d.Plays) (e : Seats I) (f) (v) :
    d.field e f v ≈ᵣ[peak G] d.line (jump f) (stamp e (quant v)) plus N := by
  unfold Deck.field; split
  · subst v; exact (p.line_zero _ _ (stamp_zero e)).symm
  · rfl

theorem Safe.on {ok} (s : d.Safe ok) (t) (g : Gain) (w i) :
    ok w ((g.on (d.tok t) w).cut i) := by
  obtain ⟨j,h⟩ := Ray.bend_cuts (d.duo t).fst (g.curve G) i
  change ok w (((d.tok t).bend (g.curve G)).cut i w)
  rw [h]; exact s ..

/-- Cuts selected among token cuts. -/
theorem Safe.field {ok} (s : d.Safe ok) (e : Seats I) (f) (v w i) :
    ok w ((d.field e f v w).cut i) := by
  unfold Deck.field; split
  · let g : Gain := ⟨0,le_rfl,by trop⟩
    let t := ipair (readName ∅) plus
    have : g.on (d.tok t) = 0 := by
      pilot E; intro z; stage (d.tok t z) (d.tok t z); intros; simp [curve,g]
    rw [← this]; exact s.on ..
  · exact s.on ..

theorem Box.field (box : d.Box maxRad) (e : Seats I) (f) (v w) :
    (d.field e f v w).box certRadius := by
  have k (t : Tok) :
      ((jump f * cool).on (d.tok t) w).box certRadius := by
    dsimp [labEval,HX.Obj.Flag.box]
    stage (d.tok t w) (d.tok t w) [box t w]
    intros; dsimp [curve]; xtrop +cash
  unfold Deck.field; split
  · rw [Ray.zero_val]
    unfold HX.Obj.Flag.box
    stage ((E.const 1) w) ((E.const 1) w); intros; trop
  · exact k _

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open _root_.OAI.NumberTheory.RankCircuits.Normal

/-- Displacement: program difference by linearity;
apply CLT to difference. Thus displaced tail law by continuity. -/
theorem Late.field [HFinite I] {e : Seats I} {f : Fuel} {d : Deck (room Ω pos)}
    (l : d.Late f) (free : d.Free) (h : Seating e)
    {v w : Temp I} {a}
    (mv : ∀ i, accuracy.Mod (v i)) (mw : ∀ i, accuracy.Mod (w i)) (ma : accuracy.Mod a) :
    ((d.field e f v).tail2 (d.field e f w) (G.res a)).val =ₐ[accuracy.v]
      htail (sigma v w) a ^ 2 := by
  have add := l.plays.line_add (jump f)
    (stamp_valid e v) (stamp_valid e w) (stamp_change_valid e v w) (stamp_change e _ _)
  set X := d.line (jump f) (stamp e (changeBy (quant v) (quant w))) plus N
  have near : d.field e f v ≈ᵣ[aim G] d.field e f w + X :=
    (((l.plays.field e f v).trans add).trans
      ((l.plays.field e f w).symm.add (.refl X))).mono (by rtrop)
  have clt : (X.tail2 0 (G.res a)).val =ₐ[accuracy.v] htail (sigma v w) a ^ 2 := by
    have k := l.clt free (h.walk f mv mw) ma plus
    unfold X
    xtrop only [k,Sigma.mild h.size mv mw,
      Sigma.stable h.size mv mw (point_near mv) (point_near mw),
      ma,htail_lip (sigma v w) a (sigma (point (quant v)) (point (quant w))) a]
  have m : X.tail2 0 (G.res a) ≼ₐ[aim G] 1 := by
    rtrop only [clt,Sigma.mild h.size mv mw,ma]
  rtrop only [clt,Ray.displacement near (by trop) m]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
