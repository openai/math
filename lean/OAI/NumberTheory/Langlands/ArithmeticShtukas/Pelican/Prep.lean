module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tusk
public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

/-! Compile JD testers from two independent meter reels. -/

def calf (e : z.Cell F (small r)) : Sheet z.M.N Idle :=
  ⟨(Bow.inside e).box, e.y.width, (Bow.inside e).year, 0⟩

theorem parcel_calf (e : z.Cell F (small r)) :
    PIT.Parcel z.M (z.st F) (fun _ => Layout.R₁) (calf e) := by
  have hu : (calf e).box.use = e.y.w := Batch.use_word _ _
  refine
    { usage := hu.symm ▸ e.y.usage
      approaches := e.y.has
      allowed := hu.symm ▸ e.y.usage.toAllowed
      term := .of_forall (fun i j => ?_)
      bound := ?_ }
  · change _ ∧ _
    rw [show word (((calf e).box i).term j) = e.y.w i from Batch.word_term _ _ _ _]
    exact ⟨rfl, rfl⟩
  · change ∃ c, ∀ᶠ i in U.f, weight z.M (Batch.word _ _) i ≤ c
    simp only [weight_word]
    exact e.X.2


private theorem widen {p : Sheet z.M.N Idle} {l k : Set ℕ}
    (h : PIT.Parcel z.M (z.st F) (fun _ => l) p)
    (f : F ⊆ G) (r : l ⊆ k) :
    PIT.Parcel z.M (z.st G) (fun _ => k) p :=
  let u := h.usage.enlarge (.of_forall fun _ => le_rfl) f (.of_forall fun _ => r)
  { usage := u
    approaches := h.approaches.enlarge f
    allowed := u.toAllowed
    term := h.term
    bound := h.bound }

namespace Tusk

variable [Finite σ] [Finite τ]

section

variable (c : Aperture z F d) (t : Line ℚ d)

@[instance_reducible] def reelAt (j : I → Col → ℚ) : Sheet z.M.N Idle :=
  ⟨c.reel.packet t, c.label t, j, 0⟩

def plate : Sheet z.M.N Idle :=
  reelAt c t (Classical.epsilon fun j =>
    PIT.Parcel z.M (z.st F) (fun _ => Layout.R₀) (reelAt c t j))

structure Sleek : Prop where
  stamp : c.stamp.Stays U F.slots
  reel (t : Line ℚ d) : PIT.Parcel z.M (z.st F) (fun _ => Layout.R₀) (plate c t)
  passive : c.Passive

theorem Sleek.still {c : Aperture z F d} (h : Sleek c) (t) :
    (c.reel.packet t).Stays U F.slots :=
  (h.reel t).toClear.stays

end

variable (a : Tusk z r F G d d') (u : Address z F G (joint r))
  (e : z.Cell F (small r)) (t : Line ℚ d) (s : Line ℚ d')

structure Ready : Prop where
  x : Sleek a.X
  y : Sleek a.Y
  solo : z.M.SoloSlot U

def sheet : Sheet z.M.N Idle :=
  calf e * plate a.X t * plate a.Y s

variable {a}

theorem Ready.sheet_ok (h : a.Ready) :
    (z.edict (F ∪ G) (joint r)).program.ok (a.sheet e t s) := by
  have left : PIT.Parcel z.M (z.st F) (fun _ => Layout.R₁ ∪ Layout.R₀)
      (calf e * plate a.X t) := by
    refine (widen (parcel_calf e) (by exact fun _ => id) Set.subset_union_left).mul
      (widen (h.x.reel t) (by exact fun _ => id) Set.subset_union_right) ?_
    filter_upwards [(parcel_calf e).usage.roles, (h.x.reel t).usage.roles] with i p q
    exact Finset.disjoint_left.mpr fun _ m n =>
      Set.disjoint_left.mp Layout.disjoint (Layout.sub₁ (p _ m)) (q _ n)
  have right := h.y.reel s
  refine ⟨(widen left Finset.subset_union_left (fun _ => id)).mul
    (widen right Finset.subset_union_right Set.subset_union_right) ?_, trivial⟩
  filter_upwards [left.allowed.fits, right.allowed.fits] with i p q
  exact Tokens.disjoint_fits a.split p q

-- Binder order.
@[instance_reducible]
def Ready.packet (h : a.Ready) (e : z.Cell F (small r)) (t : Line ℚ d) (s : Line ℚ d') :
    (z.edict (F ∪ G) (joint r)).Packet :=
  ⟨a.sheet e t s, h.sheet_ok e t s⟩

omit [Finite σ] [Finite τ] in
theorem inner_stays {W : Layout S} (v : z.Cell F W) :
    (Bow.inside v).box.Stays U F.slots :=
  Batch.stays_word v.y.usage.toAllowed _

theorem Ready.shift_still (h : a.Ready) :
    ((a.XS u).reel.packet t).Stays U F.slots := by
  rcases u with ⟨_ | v, w⟩
  · exact h.x.still t
  · exact (inner_stays (W := joint r) ⟨v.y,_⟩).mul (h.x.still t)

theorem Ready.billS_stays (h : a.Ready) :
    (a.billS u e t).Stays U F.slots :=
  (h.x.stamp.mul (inner_stays e)).mul (h.shift_still u t)

theorem Ready.billT_stays (h : a.Ready) :
    (a.billT u s).Stays U G.slots :=
  (h.y.stamp.mul (inner_stays (W := big r) ⟨u.baseS.y,_⟩)).mul (h.y.still s)


end Tusk

namespace Address

variable (u : Address z F G (joint r)) (e : z.Cell F (small r))

theorem baseT_width :
    (u.baseT e).y.width = e.y.width + u.xword.width := by
  rcases u with ⟨_ | _, _⟩
  · exact (add_zero _).symm
  · rfl

theorem baseT_year :
    ∀ᶠ i in U.f,
      (Bow.inside (u.baseT e)).year i =
        (e.y.w i).width + (u.xword.w i).width := by
  rcases u with ⟨_ | v, w⟩
  · refine .of_forall fun i => ?_
    change _ = _ + Tokens.width ∅
    rw [Tokens.width_empty, add_zero]
    rfl
  · exact (e.y.apart_roles v.y Layout.disjoint₁₂).mono fun _ h => Tokens.width_union h

theorem baseT_moves (u' : Address z F G (joint r)) (d : Disjoint F.slots G.slots)
    (f : z.Arrow _ _ (u.cell d) (u'.cell d)) :
    ∀ᶠ i in U.f,
      (Bow.inside (u.baseT e)).year i ≤ (Bow.inside (u'.baseT e)).year i := by
  filter_upwards [u.ahead d u' f, u.baseT_year e, u'.baseT_year e] with i p q h
  rw [q, h]
  gcongr
  exact p.1

end Address


namespace Tusk

variable [Finite σ] {c : Aperture z F d}

/-- Auxiliary to move a reel eligibility onto the normalized tag used internally. -/
lemma offcut (t : Line ℚ d) (k : Entry I Idle)
    (h : PIT.Parcel z.M (z.st F) (fun _ => Layout.R₀)
      ⟨c.reel.packet t, k⟩)
    (e : k.width = c.label t) :
    PIT.Parcel z.M (z.st F) (fun _ => Layout.R₀) (plate c t) := by
  refine Classical.epsilon_spec (p := fun j =>
    PIT.Parcel z.M (z.st F) (fun _ => Layout.R₀) (reelAt c t j)) ?_
  refine ⟨k.year, ?_⟩
  unfold reelAt
  rw [← e, show Entry.mk k.width k.year 0 = k from
    Entry.ext rfl rfl (Subsingleton.elim ..)]
  exact h

end Tusk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
