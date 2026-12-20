module
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Iris
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Canopy

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Cloth
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J : Type} [Finite ι] [Finite J] (c : L.Cloth ι)

/-- Rank after imposing a single mask on the section. -/
structure Shortening (L : Weaver W G) (S : Sky G a) : Prop where
  mask {ι : Type} [Finite ι] (c : L.Cloth ι) (B : Edges ι Packet) (i : ι) (P : Portion) :
    len (c.sec (B.profile G) ⊓ c.cyl i (c.mask i P.l P.r)) =
      S.v B (c.width - B.fee - atOne i P.size)

omit [W.Core] in
private lemma single (A : W.C.Ob) (X : W.G.Cut) (p : Portion) (t : ℝ) :
    ((W.D A).restrict (· ≤ X)).P
      (fees (fun _ : Unit => p.l) (fun _ => p.r) (fun _ => ⊥)) t =
      W.cap A X (t - p.size) := by
  change ((W.D A).restrict (· ≤ X)).P (Pens.single p.size ⊥) t = _
  unfold Coh.cap Deg.cap
  rw [← Deg.P_empty]
  refine Deg.P_congr (fun _ => .rfl) (fun y _ => ?_)
  simp [Deg.pObj, gap]
  ring

variable [L.Masked]

lemma mask_capacity [L.Ready] (i : ι) (P : Portion)
    {E : Edges ι (Profile G)} (h : E.Lsc) :
    len (c.sec E ⊓ c.cyl i (c.mask i P.l P.r)) =
      W.cap (c.erase i).obj ((c.erase i).fieldCut (E.erase i) (E.out i))
        (c.width i - P.size) := by
  let b := c.erase i
  have k := L.pressure (c.color i) (c.width i)
    b (P := E.out i) (fun j => h _ _) W.neutral_one
    (M := b.sec (E.erase i)) (by rw [mul_one]; exact b.clear_sec _)
    (l := fun _ : Unit => P.l) (r := fun _ => P.r) (by simp [Pairwise])
    (C := fun _ => ⊥) (fun _ => by rw [mul_one]; exact b.neutral.clear_bot)
  rw [trialCut, ← meetsFin_univ, Finset.univ_unique, meetsFin_singleton,
    W.η.ob_one, Ob.full_one, mul_one, mul_one, mul_one, single] at k
  simp [Coh.cyl, Ob.cross] at k
  rw [c.sec_peel_incident (removesSubtype i)]
  exact k

lemma shortening [S.Basic] [W.Scaled] [R.Law] [R.HasTapes] [C08.StarTheory.{0}]
    (h : L.Link R S) : Shortening L S := by
  have := h.ready
  constructor
  intro ι _ c B i P
  rw [sub_right_comm, ← S.raw_profile, S.raw_as_iris (B.profile_lsc G) _ i,
    show verase (c.width - atOne i P.size) i = verase c.width i -
      verase (atOne i P.size) i from rfl, verase_atOne, sub_zero, Pi.sub_apply, atOne_self,
    c.mask_capacity _ _ (B.profile_lsc G)]
  exact (c.erase i).cap_field h ((B.profile_lsc G).erase i) (fun j => B.profile_lsc G i j) _

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Cloth
