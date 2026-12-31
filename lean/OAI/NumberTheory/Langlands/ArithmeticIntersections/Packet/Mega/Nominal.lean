module

public import OAI.NumberTheory.Langlands.RefineryTurn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement

/-!
# Nominal action on references
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

open scoped Pointwise

theorem Lives.smul {z : Set Wire} {X : Type*} [MulAction Sym X] {x : X}
    (hx : Lives z x) (g : Sym) : Lives (g • z) (g • x) := by
  obtain ⟨a,h,ha,hx⟩ := hx
  exact ⟨_,Set.smul_set_mono h,ha.smul g,hx.smul g⟩

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)

variable {M} {z : Set Wire} {g : Sym} {u u' : M.Auto}

namespace Lifts

variable (v) in
theorem placed (h : M.Lifts g u) {a : Word} (e : a.Placement) (x) :
    M.turn v u (M.placedPt e x) = M.placedPt (g • e) x := by
  rw [turn_placedPt, h.ports]
  rfl

variable [s.Good]

theorem sun (h : M.Lifts g u) (p : M.space.pred Mat.one) (t) :
    M.turn v u (M.sunPt s p t) = M.sunPt s (g • p) t :=
  turn_sunPt _ _ ((Port.arrayPP_cut _ _).symm.trans (h.app p)) t

theorem carries (h : M.Lifts g u) (z) : Carries s z (g • z) u := by
  apply Carries.mk
  · intro p hp t
    rw [h.sun s]
    exact .sun (hp.smul g) t
  · intro a e he x
    rw [h.placed v]
    exact .placed _ (by rw [Word.Placement.range_smul]; exact Set.smul_set_mono he) _

set_option backward.isDefEq.respectTransparency.types false in
theorem agrees (h : M.Lifts g u) {g'} (k : M.Lifts g' u')
    (e : ∀ i ∈ z, g • i = g' • i) (x : M.Cell s z) :
    M.turn v u x.pt = M.turn v u' x.pt := by
  refine Cell.ext_on ((similarity_turn u).comp_one Cell.similarity_pt)
    ((similarity_turn u').comp_one Cell.similarity_pt) (by simp) ?_ ?_ x
  · rintro p ⟨_,ht,_,hp⟩ t
    simp only [Cell.pt_sun, h.sun s, k.sun s, (hp.mono ht).smul_eq e]
  · intro a f hf y
    simp only [Cell.pt_placed, h.placed v, k.placed v, (f.supports.mono hf).smul_eq e]

theorem carries_univ (h : M.Lifts g u) : Carries s Set.univ Set.univ u := by
  simpa using h.carries s Set.univ

end Lifts

variable {s} [s.Good]

instance : SMul Sym (M.Ref s) where
  smul f := ((M.quality.lifts f).choose_spec.carries_univ s).map

theorem Lifts.turn (h : M.Lifts g u) (x : M.Ref s) :
    M.turn v u x.pt = (g • x).pt :=
  h.agrees s (M.quality.lifts g).choose_spec (fun _ _ => rfl) x

instance : MulAction Sym (M.Ref s) where
  one_smul x := Cell.ext (((Lifts.refl M).turn x).symm.trans (turn_refl _))
  mul_smul f g x := by
    obtain ⟨_,hf⟩ := M.quality.lifts f
    obtain ⟨_,hg⟩ := M.quality.lifts g
    apply Cell.ext
    rw [← (hg.trans hf).turn, ← hf.turn, ← hg.turn, turn_trans]

theorem Ref.similarity_smul (g : Sym) : BT.Similarity (fun x : M.Ref s => g • x) 1 :=
  ((M.quality.lifts g).choose_spec.carries_univ s).similarity

@[simp] theorem Ref.smul_zero (g : Sym) : g • (0 : M.Ref s) = 0 :=
  Cell.ext (turn_zero _)

variable {x : M.Ref s}

theorem Reach.supports (h : M.Reach s z x.pt) : Supports z x := by
  intro g hg
  obtain ⟨_,k⟩ := M.quality.lifts g
  exact Cell.ext ((k.turn x).symm.trans
    ((k.agrees s (Lifts.refl M) (by simpa using hg) ⟨_,h⟩).trans (turn_refl _)))

theorem Reach.smul (h : M.Reach s z x.pt) (g : Sym) : M.Reach s (g • z) (g • x).pt := by
  obtain ⟨_,k⟩ := M.quality.lifts g
  rw [← k.turn]
  exact k.carries s z h

omit [s.Good] in
theorem Reach.exists_small {y} (h : M.Reach s z y) :
    ∃ t ⊆ z, Local t ∧ M.Reach s t y := by
  induction h with
  | zero => exact ⟨_,Set.empty_subset _,.empty,.zero⟩
  | sun hp _ =>
    obtain ⟨_,ht,lt,hp⟩ := hp
    exact ⟨_,ht,lt,.sun ⟨_,.rfl,lt,hp⟩ _⟩
  | placed e he _ => exact ⟨_,he,e.local_range,.placed e .rfl _⟩
  | sup _ _ ix iy =>
    obtain ⟨_,ha,la,ra⟩ := ix
    obtain ⟨_,hb,lb,rb⟩ := iy
    exact ⟨_, Set.union_subset ha hb, la.union lb,
      .sup (ra.mono Set.subset_union_left) (rb.mono Set.subset_union_right)⟩
  | inf _ _ ix iy =>
    obtain ⟨_,ha,la,ra⟩ := ix
    obtain ⟨_,hb,lb,rb⟩ := iy
    exact ⟨_, Set.union_subset ha hb, la.union lb,
      .inf (ra.mono Set.subset_union_left) (rb.mono Set.subset_union_right)⟩
  | interp _ _ _ ix iy =>
    obtain ⟨_,ha,la,ra⟩ := ix
    obtain ⟨_,hb,lb,rb⟩ := iy
    exact ⟨_, Set.union_subset ha hb, la.union lb,
      .interp (ra.mono Set.subset_union_left) (rb.mono Set.subset_union_right) _⟩
  | shift _ _ ix =>
    obtain ⟨_,ha,la,ra⟩ := ix
    exact ⟨_,ha,la,.shift ra _⟩
  | closed _ k ix =>
    choose t ht lt rt using ix
    exact ⟨_,Set.iUnion_subset ht,Local.iUnion_countable lt,
      .closed (fun n => (rt n).mono (Set.subset_iUnion t n)) k⟩

theorem Ref.supported (x : M.Ref s) : Supported x := by
  obtain ⟨_,_,lt,r⟩ := x.reached.exists_small
  exact ⟨_,lt,r.supports⟩

theorem reach_of_lives (hz : Zone z) (hx : Lives z x) : M.Reach s z x.pt := by
  obtain ⟨_,_,lt,r⟩ := x.reached.exists_small
  obtain ⟨_,sub,l,p⟩ := hx
  obtain ⟨g,hg,q⟩ := hz.can_move l lt sub
  exact (p g hg) ▸ (r.smul g).mono q

variable (M s)

@[simp] theorem smul_sun (g : Sym) (p) (t) : g • M.sun s p t = M.sun s (g • p) t := by
  obtain ⟨_,h⟩ := M.quality.lifts g
  exact Cell.ext ((h.turn _).symm.trans (h.sun s ..))

theorem supports_sun {p : M.space.pred Mat.one} (h : Supports z p) (t) :
    Supports z (M.sun s p t) :=
  fun g hg => by rw [smul_sun,h g hg]

@[simp] theorem smul_placed {a : Word} (g : Sym) (e : a.Placement) (u) :
    g • M.placed s e u = M.placed s (g • e) u := by
  obtain ⟨_,h⟩ := M.quality.lifts g
  exact Cell.ext ((h.turn _).symm.trans (h.placed v ..))

theorem supports_placed {a : Word} (e : a.Placement) (u) :
    Supports e.range (M.placed s e u) :=
  fun g hg => by rw [smul_placed,e.supports g hg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
