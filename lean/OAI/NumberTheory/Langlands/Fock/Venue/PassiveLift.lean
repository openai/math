module

public import OAI.NumberTheory.Langlands.Fock.Entrance
public import OAI.NumberTheory.Langlands.Fock.Strand
public import OAI.NumberTheory.Langlands.Price.Product.ProductDef
import OAI.NumberTheory.Langlands.Fock.WeftLift
import OAI.NumberTheory.Langlands.Fock.LobbyProof
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.DG.Exact

/-! Priced lifting on pure coefficients. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Venue

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {A : DGCat.{0}} [Stable A] {E : Ac.{0}} [Abel E]
    {P : Price A.triCat} {r : Length E ℝ} {i : AF E A.triCat.ac}
    (h : Venue r P i)

include h

section

variable (F : A.triCat ⥤ A.triCat) (t : TriCat.Exact F)
include t

theorem weight (k : ℂ)
    (g : ∀ x, P.Z (F.obj ((enter i).obj x)) = k * r x) (X) :
    P.Z (F.obj X) = k * P.Z X :=
  congrFun (P.charge_ext_heart middle (U := fun X => P.Z (F.obj X)) (W := fun X => k * P.Z X)
    (fun _ _ _ e => P.add (e.map t))
    (fun _ _ _ e => by dsimp only; rw [P.add e, mul_add]) (fun Y => by
      obtain ⟨x,⟨e⟩⟩ := h.desk.onto Y
      dsimp only
      rw [← P.Z_iso (F.mapIso e), ← P.Z_iso e, h.charge]
      exact g x)) X

theorem upper (b : ℝ) (g : ∀ x, P.Ge b (F.obj ((enter i).obj x))) {a X}
    (q : P.Ge a X) : P.Ge (b+a) (F.obj X) := by
  suffices r : ∀ Z p, P.High p Z → P.High (b+p) (F.obj Z) by
    intro c hc
    simpa using r X (c-b) (q (by linarith))
  intro Z
  refine P.heart_induction (R := fun Z => ∀ p, P.High p Z → P.High (b+p) (F.obj Z))
    middle ?_ ?_ ?_ Z
  · intro Y p hp
    rcases lt_or_ge p 0 with l|l
    · obtain ⟨x,⟨e⟩⟩ := h.desk.onto Y
      exact P.high_iso (g x (by linarith)) (F.mapIso e)
    · exact P.high_zero _ (t.isZero (P.isZero hp
        (P.low_mono (pure_center h.integral Y.2).2 l)))
  · intro _ _ s
    constructor
    · intro w p; obtain ⟨p,rfl⟩ := (add_right_surjective (1:ℝ)) p
      rw [P.high_susp s, ← add_assoc, P.high_susp (s.map t)]
      exact w p
    · intro w p
      rw [← P.high_susp s, ← P.high_susp (s.map t), add_assoc]
      exact w _
  · intro _ _ _ _ k l r p q
    exact P.high_ext (k.ext.map t) (l p (k.high_of_high q).1) (r p (k.high_of_high q).2)

theorem lower (b : ℝ) (g : ∀ x, P.Low b (F.obj ((enter i).obj x))) (Z) :
    ∀ p, P.Low p Z → P.Low (b+p) (F.obj Z) := by
  refine P.heart_induction (R := fun Z => ∀ p, P.Low p Z → P.Low (b+p) (F.obj Z))
    middle ?_ ?_ ?_ Z
  · intro Y p hp
    rcases lt_or_ge p 0 with l|l
    · exact P.low_zero _ (t.isZero (P.isZero ((pure_center h.integral Y.2).1 l) hp))
    · obtain ⟨x,⟨e⟩⟩ := h.desk.onto Y
      exact P.low_iso (P.low_mono (g x) (by linarith)) (F.mapIso e)
  · intro _ _ s
    constructor
    · intro w p; obtain ⟨p,rfl⟩ := (add_right_surjective (1:ℝ)) p
      rw [P.low_susp s, ← add_assoc, P.low_susp (s.map t)]
      exact w p
    · intro w p
      rw [← P.low_susp s, ← P.low_susp (s.map t), add_assoc]
      exact w _
  · intro _ _ _ _ k l r p q
    exact P.low_ext (k.ext.map t) (l p (k.low_of_low q).1) (r p (k.low_of_low q).2)

end

theorem product {m : BiAF E E E} (w : Weft (enter i) m)
    (hr : ∀ x y, r (m x y) = r x * r y) :
    P.Product P P w.prod.tri := by
  let F := w.prod.tri
  have l (X) : TriCat.Exact (F.obj X) := (w.prod.left X).exact
  have t (Y) : TriCat.Exact (F.flip.obj Y) := (w.prod.right Y).exact
  let j (x) : A.triCat := (enter i).obj x
  let e (x y) : j (m x y) ≅ (F.obj (j x)).obj (j y) := (w.chart x y).links.iso
  refine ⟨t,l,?_,?_,?_⟩
  · intro X Y
    rw [mul_comm]
    refine h.weight (F.flip.obj Y) (t Y) _ (fun x => ?_) X
    rw [mul_comm]
    refine h.weight (F.obj (j x)) (l _) _ (fun y => ?_) Y
    have c : P.Z (j (m x y)) = r (m x y) := h.charge _
    exact (P.Z_iso (e x y)).symm.trans (c.trans (by rw [hr, Complex.ofReal_mul]))
  · intro a b X Y x y
    refine h.upper (F.obj X) (l _) a (fun z => ?_) y
    have k := h.upper (F.flip.obj (j z)) (t _) 0
      (fun u _ c => P.high_iso ((h.image _).1 c) (e u z)) x
    rw [zero_add] at k
    exact k
  · intro a b X Y x y
    refine h.lower (F.obj X) (l _) a (fun z => ?_) Y b y
    have k := h.lower (F.flip.obj (j z)) (t _) 0
      (fun u => P.low_iso (h.image _).2 (e u z)) X a x
    rw [zero_add] at k
    exact k

theorem noNeg (x y) : A.NoNeg ((enter i).obj x) ((enter i).obj y) :=
  fun n hn => h.vanishing x y n hn.ne

variable [MoritaLaw] [QLinear E]

theorem detects : Token.Detects (enter i) where
  pure k := (h.portal.control _).tight k
  noNeg := h.noNeg

theorem weft (m) : Nonempty (Weft (enter i) m) :=
  h.portal.weft h.noNeg m

end OAI.NumberTheory.Langlands.Fock.Venue
