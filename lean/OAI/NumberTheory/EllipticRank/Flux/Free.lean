module
public import OAI.NumberTheory.EllipticRank.Flux.Peak

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p) (t : z.G.R) (a : p.Seat)

/-- Free two-cut objective, using a travel penalty. -/
def free (U V : a.X.Sub) :=
  d.B a U + d.B a V + d.D a V - U.travel V - t*(U.dim+V.dim)

def sorted (U V : a.X.Sub) : a.X.Sector :=
  ⟨U ⊓ V,U ⊔ V,inf_le_left.trans le_sup_left⟩

@[legal] theorem legal_sorted : Legal (@sorted z _ m p) := by unfold sorted; legal

theorem free_pot (x : a.X.Sector) :
    d.free t a x.lo x.hi = d.pot t a x := by
  rw [free,Sub.travel_of_le x.le,pot,left,right]
  ring

theorem sorted_pot (U V) :
    d.free t a U V ≤
      d.pot t a (sorted a U V) + (d.D a V - d.D a (U ⊔ V)) := by
  rw [free,pot,left,right,Sub.travel_sup]
  dsimp [sorted]
  have e := U.dim_inf_add_sup V
  linarith [congrArg (t * ·) e,d.score_B.supermod U V]

variable {a t}

theorem safe_free (ha : a.Rated) (ht : 0 ≤ t) {U V}
    (h : 0 ≤ₐ[feeScale.v] (d.free t a U V).val) :
    a.Safe U ∧ a.Safe V := by
  rw [d.safe_iff,d.safe_iff]
  unfold free at h
  xrtrop only [h, ht, ha.D_upper d V, Sub.travel_nonneg U V]

/-- If a free competitor beats all safe ordered competitors through fee scale
  then sorting it gives a peak: contender is safe and sorting doesn't hurt
  (D effectively monotone there). -/
theorem peak_of_free (ha : a.Rated) (ht : 0 ≤ t) {U V}
    (h : ∀ x : a.X.Sector, a.Safe x.lo → a.Safe x.hi →
      (d.pot t a x).val ≤ₐ[feeScale.v] (d.free t a U V).val) :
    d.Peak t a (sorted a U V) := by
  have g := h ⊥ a.safe_bot a.safe_bot
  rw [pot_bot] at g
  obtain ⟨u,v⟩ := d.safe_free ha ht g
  have k : (d.free t a U V).val ≤ₐ[feeScale.v] (d.pot t a (sorted a U V)).val := by
    xrtrop only [d.sorted_pot t a U V,ha.D_mono d v (u.sup v) le_sup_right]
  intro x
  by_cases b : 0 ≤ d.pot t a x
  · obtain ⟨l,r⟩ := d.safe_of_pot ha ht (x := x) (by xrtrop only [b])
    xrtrop only [k,h x l r]
  xrtrop only [k,g,b]
