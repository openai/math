module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Squall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Strand
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Two routes into the EP aperture. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

namespace Boat

variable (q : Boat) (w : Height) {X Y Z T F : q.N}

/-- Ship stands for the brewed ferry. -/
def Winch :=
  ∀ X (p : q.Bags w X) (Z : q.N),
    q.ship w (X ⊗ₒ Z) (fun i => (q.A.socket w).rcyl (q.each Z i) (p i)) =
      (q.E.socket w).rcyl Z (q.ship w X p)

include w in
lemma ferry_rank (X : q.N) :
    Tendsto (fun i => q.A.B.rank (q.each X i)) q.U.f (𝓝 (q.E.B.rank X)) := by
  have t := (q.ferry w).size X (fun _ => ⊤)
  rw [(q.ferry w).top] at t
  have ea (i) : rk (⊤ : Sb (q.av w X i)) = q.A.B.rank (q.each X i) :=
    (Length.sb_top ..).trans (((q.A.eye w).len_eval (q.each X i)).trans (one_mul _))
  have ee : rk (⊤ : Sb (q.ev w X)) = q.E.B.rank X :=
    (Length.sb_top ..).trans (((q.E.eye w).len_eval X).trans (one_mul _))
  rw [← ee]
  exact t.congr ea

include w in
lemma rank_one (X : q.N) (h : ∀ i, q.A.B.rank (q.each X i) = 1) :
    q.E.B.rank X = 1 :=
  tendsto_nhds_unique (q.ferry_rank w X) (tendsto_const_nhds.congr fun i => (h i).symm)

abbrev DPass (f : Mor X Y) (g : Mor (q.endpt X) (q.endpt Y)) :=
  q.SeesD w (q.D.B.F.map f) ((q.E.eye w).eval.map g)

abbrev APass (f : q.Cable X Y) (g : Mor (q.endpt X) (q.endpt Y)) :=
  q.SeesA w (fun i => q.A.B.F.map (f i)) ((q.E.eye w).eval.map g)

variable {q w}

lemma DPass.seq {f : Mor X Y} {f' : Mor Y Z} {g g'}
    (h : q.DPass w f g) (k : q.DPass w f' g') : q.DPass w (f ≫ₐ f') (g ≫ₐ g') := by
  erw [DPass, AF.map_seq, AF.map_seq]
  exact SeesD.seq h k

set_option backward.isDefEq.respectTransparency.types false in
lemma DPass.wl {f : Mor X Y} {g} (h : q.DPass w f g) (Z : q.N) :
    q.DPass w (Z ◁ₐ f) (q.endpt Z ◁ₐ g) :=
  (show q.SeesD w (q.D.B.F.map (Z ◁ₐ f)) ((q.E.eye w).eval.map (q.endpt Z ◁ₐ g)) from by
    simpa only [Active.wl_passive] using! SeesD.wl h Z)

set_option backward.isDefEq.respectTransparency.types false in
lemma APass.seq {f : q.Cable X Y} {f' : q.Cable Y Z} {g g'}
    (h : q.APass w f g) (k : q.APass w f' g') :
    q.APass w (X := X) (Y := Z) (fun i => f i ≫ₐ f' i) (g ≫ₐ g') := by
  simp only [APass,AF.map_seq]
  exact SeesA.seq h k

lemma APass.wl {f : q.Cable X Y} {g} (h : q.APass w f g) (Z : q.N) :
    q.APass w (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (fun i => q.each Z i ◁ₐ f i) (q.endpt Z ◁ₐ g) := by
  have t := SeesA.wl h Z
  have eq := funext (fun i => q.A.B.A.wl_passive (q.each Z i) (f i))
  erw [Active.wl_passive,eq] at t
  exact t

open Palet
variable {m : Mor (X ⊗ₒ Y) Z} {a : q.Cable (X ⊗ₒ Y) Z}
  {e : Mor (q.endpt X ⊗ₒ q.endpt Y) (q.endpt Z)}
variable {d : Mor T (Y ⊗ₒ F)} {c : q.Cable T (Y ⊗ₒ F)}
  {g : Mor (q.endpt T) (q.endpt Y ⊗ₒ q.endpt F)}

lemma d_jet (h : q.Link m a e) (r : q.DPass w d g) :
    q.DPass w (plug d m) (plug g e) :=
  (r.wl X).seq (((q.link_assoc X Y F).inv.seq (h.wr F)).seesD w)

lemma a_jet (h : q.Link m a e) (r : q.APass w c g) :
    q.APass w (X := X ⊗ₒ T) (Y := Z ⊗ₒ F)
      (fun i => plug (c i) (a i)) (plug g e) :=
  (r.wl X).seq (((q.link_assoc X Y F).inv.seq (h.wr F)).seesA w)

set_option backward.isDefEq.respectTransparency.types false in
lemma d_spark (h : q.Link m a e) (r : q.DPass w d g) (S R) :
    (q.E.socket w).spark e g (q.wash w X S) (q.wash w Z R) ≤
      (q.D.socket w).spark m d S R := by
  rw [Socket.spark,← q.wash_rcyl,← q.wash_rcyl]
  exact q.wash_move _ _ _ (d_jet h r).follows _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma a_spark (h : q.Link m a e) (r : q.APass w c g)
    (l : q.Winch w) (S R) :
    Tendsto (fun i => (q.A.socket w).spark (a i) (c i) (S i) (R i)) q.U.f
      (𝓝 ((q.E.socket w).spark e g (q.ship w X S) (q.ship w Z R))) := by
  simp only [Socket.spark]
  rw [← l,← l]
  exact q.ship_move _ _ _ (a_jet h r).eq _ _

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
