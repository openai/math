module

public import OAI.NumberTheory.EllipticRank.Shield.Fine
public import OAI.NumberTheory.EllipticRank.Shield.Suffix
public import OAI.NumberTheory.EllipticRank.Down.Fluency

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

/-- Shield law. A squeezed gated probe pays at most plain cost of
any probe on the other side of the squeeze. -/
def Balance : Prop :=
  ∀ (p : Profile t.span) (a b : Stencil) [z.G.Small a.I] [z.G.Small b.I],
    (∀ k, a.depth k ≤ p.target k) → (∀ k, p.target k ≤ b.depth k) →
    t.fee a ≤ t.cost b

lemma wear_of_balance {z : Plates plain} [Pages z] (hz : Thin z)
    (h : ∀ [HIdx z.L] (t : Deck z), t.Balance) : Wear z := by
  intro _ t g M piv lo hi V W sw
  obtain ⟨p,q⟩ := Profile.squeeze t.index lo hi sw.slope sw.bound
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨a,b,l,r,below,above,w⟩ := t.fine p hz e
  exact (t.sleeve_bound a b (fun k => (below k).trans (above k))
    (h t p a b below above) piv sw
    (fun i => (below _).trans (q i).2) (fun i => (q i).1.trans (above _))).trans
      (add_le_add le_rfl w)

/-- Gated scan matrices (canonical endos to be followed by restriction). -/
abbrev path (a : Stencil) (i : a.I) :=
  z.vertical t.p (z.front (zMask (t.tile a i))) *
    (z.vertical t.p (z.front t.B) * (t.clear * z.atPrime t.p t.back))

@[legal] lemma legal_path (a) : Legal (t.path a) := by unfold path; legal

variable [Pages z]

lemma path_flies (a) (i) : z.Flies t.s t.p .canon .canon (t.path a i) :=
  z.flies_mul (t.flies ..)
    (z.flies_mul (t.flies ..) (z.flies_mul (t.flies_R le_rfl)
      (z.flies_from_sub (t.flies_spin ..) (t.flies_change _))))

lemma fee_fluency (a) [z.G.Small a.I] :
    t.fee a = z.fluency t.s t.p (t.out a) (t.path a) := by
  rw [fee,t.scan_rank]
  have e : t.row a (t.gated t.s) =
      fun i => z.rayCanon t.s t.p (t.out a i) (t.path a i) := by
    funext i
    unfold row gated tilt hw Plates.brY change
    have h := z.flies_from_sub (t.flies_spin t.s t.negative) (t.flies_change _)
    have k := z.flies_mul (t.flies_R le_rfl) h
    rw [z.fly_changeY t.live t.has z.valid_canon z.valid_sep z.valid_sep
        (t.flies_spin ..) (t.flies_change _),
      ← z.fly_mul t.live t.has z.valid_canon z.valid_sep z.valid_canon (t.flies_R le_rfl) h,
      ← z.fly_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon (t.flies ..) k,
      ← z.fly_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon (t.flies ..)
        (z.flies_mul (t.flies ..) k)]
    rfl
  rw [e]
  rfl
