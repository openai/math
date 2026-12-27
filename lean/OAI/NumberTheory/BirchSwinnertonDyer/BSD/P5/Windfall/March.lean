module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Till

/-!
# The reading for all lengths

Applying encore to the $B$-family. Given uniform twist (`Lens.obtain_lens`),
nonnegative width, sufficiently long first reading, one spare and
concentration, and width/cutoff polynomial, we obtain a recovery and
continuations at the explicit two-rate bound for any pitch. Coordinates
are the arch-band display on concrete projectives. Price here is on the
actual arrow (for all lengths, uniformly); no need to change back or
make choices of gauges in a derived model.

Specialize to subquadratic width/cutoff ratio, maximum pitch, and
pairing with the sharp prices: a Receipt.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Trial Real

variable {α : Type} {b : Budget α}

lemma Bond.toll {p : Pitch b.loose.u} {ε} {z}
    (h : Bond p ε z) (pos : 0 ≤ ε) (le : ε ≤ 1/2)
    (R : Realization) [R.World] :
    ∃ n : Toll b.loose, n.val = z ∧ Fare R n := by
  have sub : Subquad b.u (fun i => ell (z i)) := (h.subquad pos le).mono b.loose_lin
  have key : Cached b.u z := by
    rw [← b.loose_u]
    refine ⟨(h.subquad pos le).poly,fun i => ⌈b.loose.u i⌉₊,?_,h.binned⟩
    refine (lin_pace _).poly.of_le' fun i => ?_
    rw [Nat.abs_cast, pace, abs_of_nonneg (p.nn i), add_comm]
    exact (Nat.ceil_lt_add_one (p.nn i)).le
  refine ⟨Windfall.toll b z sub,rfl,h.pos,fund_inv_tame R true (fun _ => key),?_,?_⟩
  · exact fun x => x.psm_toll z sub (fun i => (h.pos i).ne') (fun _ => key)
  · exact fun x => x.pse_toll z sub (fun i => (h.pos i).ne') (fun _ => key)

namespace Draft

variable {C : Context} {P : Primary} {B : α → AxBlock ℝ Unit} {c : α → ℝ}
  {u : Draft C P b B () c} {l : Lens b} {s t : Cut (Ctrl b.loose.u ℝ)}

variable (u l s)

/-- Recovery with the family of continuations on actual arch shots.
`bound` is uniform given one bound on the right endpoint and precision. -/
structure March (p : Pitch b.loose.u) (ε : ℝ) extends u.Recovery l.d s where
  fare : Fare C.R n
  bond : Bond p ε n.val
  showings (t : _) (st : s ≤ t) : u.shots l s ⟶ u.shots l t
  plays (t : _) (st : _) : u.Shows l (get ≫ u.post l.d t) (showings t st)
  bound (M : ℝ) (hM : 1 ≤ M) : ∃ J : ℝ, ∀ t st i,
    l.right t i ≤ exp (M * pace (b.loose.u i)) →
      Quote (showings t st i)
        (J * (p.wage i + u.ratio l.d i)) (M * pace (b.loose.u i))

variable {u l s}

namespace Ready

variable (r : u.Ready l.d s)

lemma left_right (l : Lens b) (t) (i) : l.left i ≤ l.right t i :=
  le_add_of_nonneg_right (t.property i)

lemma farther (st : s ≤ t) (i) : (r.scene i).z ≤ l.right t i :=
  add_le_add le_rfl (st i)

variable {p : Pitch b.loose.u} {β ε : ℝ} (a : Batch p ε β (u.ratio l.d) r.scene)

abbrev episodes (t) : u.shots l s ⟶ u.shots l t :=
  fun i => a.extend i (l.right t i)

lemma lands (t) : Lands (r.episodes a t) := fun i => (a.stream i).lands (left_right ..)

lemma plays (st : s ≤ t) : ∃ f, u.Shows l f (r.episodes a t) :=
  projectable (fun i => r.scene_supp ((a.stream i).supp (left_right ..)))
    (a.ordinary (l.right t).controlled (r.farther st))

lemma short (st : s ≤ t) :
    r.episodes a t ≫ u.cutFilm l t s = r.episodes a s :=
  funext fun i => (a.stream i).short (left_right ..) (r.farther st i)

include a in
lemma from_batch (pos : 0 ≤ ε) (le : ε ≤ 1/2) (w : Poly b.loose.u (u.ratio l.d)) :
    Nonempty (u.March l s p ε) := by
  obtain ⟨n,v,fare⟩ := a.bond.toll pos le C.R
  have tr : Track n (r.episodes a s) :=
    reel_track a.m (congrFun v) β a.reel
  obtain ⟨g,rfl,read⟩ := r.pickup w tr (r.plays a le_rfl)
  refine ⟨⟨g,fare,v.symm ▸ a.bond,fun t _ => r.episodes a t,
    fun t st => read t st _ (r.short a st) (r.lands a t) (r.plays a st),fun M hM => ?_⟩⟩
  obtain ⟨J,hJ⟩ := a.rate M hM
  exact ⟨J,fun t st i le => hJ i _ (r.farther st i) le⟩

include r in
/-- Explicit recovery/continuation tradeoff. -/
theorem march (w : Poly b.loose.u (u.ratio l.d)) (p : Pitch b.loose.u)
    (ε) (pos : 0 < ε) (le : ε ≤ 1/2) :
    Nonempty (u.March l s p ε) := by
  obtain ⟨β,-,low,enc⟩ := (enough C P u.low).2
  have ratio (i) : (r.scene i).width / (r.scene i).a = u.ratio l.d i := by
    rw [r.width]
  obtain ⟨batch⟩ := p.batch enc pos ratio w (r.eligible low)
  exact r.from_batch batch pos.le le w

end Ready
namespace March

variable {p : Pitch b.loose.u} {ε : ℝ} (a : u.March l s p ε)

lemma sharp (wage : Subquad b.loose.u p.wage) (w : Subquad b.loose.u (u.ratio l.d))
    (st : s ≤ t) : SubQ b.loose.u (a.showings t st) := by
  have e : ExpLin b.loose.u (fun i => l.right t i) := (l.right t).controlled
  obtain ⟨c,_,hc⟩ := e.bound
  intro M
  let N := max 1 (max M c)
  obtain ⟨J,hJ⟩ := a.bound N (le_max_left ..)
  refine ⟨_, (wage.add w).const_mul J, fun i => ?_⟩
  have le : l.right t i ≤ exp (N * pace (b.loose.u i)) :=
    ((le_abs_self _).trans (hc i)).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right ..)) (pace_pos _).le))
  rw [neg_mul]
  exact ((hJ t st i le).mono le_rfl (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_left ..)) (pace_pos _).le)).price

def receipt (wage : Subquad b.loose.u p.wage) (w : Subquad b.loose.u (u.ratio l.d)) :
    u.Receipt l.d s :=
  ⟨a.toRecovery, a.fare, fun t st => (a.plays t st).paid (a.sharp wage w st)⟩

end March

lemma Ready.receipted {d : OTb b.loose Unit} (r : u.Ready d s)
    (w : Subquad b.loose.u (u.ratio d)) :
    Nonempty (u.Receipt d s) := by
  obtain ⟨l,rfl⟩ := Lens.obtain_lens r.uniform
  obtain ⟨a⟩ := r.march w.poly
    (.full (fun i => zero_le_one.trans (b.loose.one_le_u i))) (1/2) (by norm_num) le_rfl
  exact ⟨a.receipt (Pitch.full_wage _) w⟩

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
