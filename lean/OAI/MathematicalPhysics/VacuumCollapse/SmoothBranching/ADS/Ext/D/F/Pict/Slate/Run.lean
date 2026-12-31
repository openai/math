module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Arithmetic

/-!
# Qualification for running the studio
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {p : Frame} {s : Studio} {σ τ : Type} {q : Slate p s σ τ}
  {d e : MI (s.Tag σ)}

theorem stat_zero (q : Slate p s σ τ) : q.Stat 0 := fun _ _ => rfl

theorem Stat.down (h : q.Stat d) (le : e ≤ d) : q.Stat e :=
  fun i ne => Nat.eq_zero_of_le_zero ((le i).trans_eq (h i ne))

theorem Stat.flip (h : q.Stat d) : q.Stat (s.flip d) := by
  intro i ne
  apply h
  cases i
  · exact ne
  · simp only [Studio.flipTag, Sum.map_inr, ne_eq, reduceCtorEq, not_false_eq_true]

variable [Finite σ]

theorem not_bills_zero (q : Slate p s σ τ) : ¬q.Bills 0 := fun h => h.1 q.stat_zero
theorem Bills.ne (h : q.Bills d) : d ≠ 0 := by rintro rfl; exact q.not_bills_zero h

theorem bills_flip (q : Slate p s σ τ) (a : s.Specs) : q.Bills (s.flip d) ↔ q.Bills d := by
  have : q.Stat (s.flip d) ↔ q.Stat d :=
    ⟨fun h => a.flip_twice d ▸ h.flip, Stat.flip⟩
  simp only [Bills, this, a.count_flip a.flip_marker]

theorem Bills.thin (h : q.Bills d) (hd : d.size ≤ s.cap) : d ∈ s.thin σ :=
  ⟨hd, h.2.trans_le (Nat.zero_le _)⟩

variable {h : Panel s σ τ}

def scene (q : Slate p s σ τ) (h : Panel s σ τ) : s.Scene σ Unit (Lens τ) :=
  ⟨fun b => q.take h b.2⟩

variable [Finite τ]

omit [Finite τ] in
theorem Paid.zero {a b} (hh : q.Paid a b h) : h 0 = 0 :=
  (hh.line (by simp)).null q.not_bills_zero

/-- Low checks to run the studio at the base and on qualified increments. -/
structure Cast (q : Slate p s σ τ) : Prop extends q.Ready where
  works : s.Works
  le : p.F75 ≤ s.room

namespace Cast

variable (a : q.Cast) (i : q.Increment h)
include a

theorem specs : s.Specs := a.works.toSpecs

theorem fee : 0 < s.fee := (by have := a.specs.w_pos; positivity : 0 < 10000*s.w).trans_le
  a.specs.fee_bound

theorem stable (hd : d.size ≤ s.cap) : Hull.Stable (q.tape d) :=
  a.deck.sound.stable hd

section
include i

theorem take_head (k) : (q.take h k).g 0 = venue s k := by
  change q.base 0 k + h 0 k = _
  rw [a.head, i.zero, Pi.zero_apply, add_zero]

theorem take_width [RawTheory] (hd : d.size ≤ s.cap) :
    Width p.F75 (fun k => (q.take h k).g d) :=
  (a.width hd).add (i.line hd).width

theorem take_sync (hd : d.size ≤ s.cap) :
    Sync p (fun k => (q.take h k).g d) :=
  (a.sync hd).add (i.line hd).sync

theorem take_symm (k) : s.Symm (q.take h k).g :=
  fun _ hd x => (a.symm hd).add (i.line hd).symm k x

theorem take_pair (k) : (q.take h k).Pair (q.take h k) where
  sky := rfl
  g _ hd x := ((a.real hd).add (i.real hd)) k x
  f _ _ := map_zero _

theorem take_paid (k) : (q.take h k).Paid q.cost where
  budget := a.budget
  g hd ne := by
    have h₁ := (i.line hd).price k
    rw [one_mul] at h₁
    exact ((a.price hd ne k).mono (by linarith only [a.fee])).add h₁
  f _ := Price.zero

variable [RawTheory]

theorem script : (q.scene h).Script lens q.tape where
  sky _ := rfl
  g hd := Taped.add (a.stable hd) (a.taped hd) (i.line hd).taped
  f _ := (a.stable (by rw [MI.size_basis]; exact a.specs.cap_pos)).zero
  fine := {
    head _ := a.take_head i _
    g_uniform hd _ := (a.take_width i hd).mono a.le
    f_uniform _ _ := UniformZ.zero
    g_bounded {d} hd := by
      by_cases he : d = 0
      · subst d
        refine ⟨-s.w, fun k => ?_⟩
        change Price _ ((q.take h k.2).g 0)
        rw [a.take_head i]
        exact fun _ => (a.specs.venue_background ..).price
      exact ⟨_, fun _ => (a.take_paid i _).g hd he⟩
    f_bounded _ := ⟨0, fun _ => Price.zero⟩
  }

theorem fine (k) : (q.take h k).Fine :=
  (a.script i).fine.at_seat ((), k)

end

variable [RawTheory]

theorem zero_line (hd : d.size ≤ s.cap) (b w) : q.FreshLine b w d 0 where
  price := Price.zero
  symm := Symm.zero
  width := Width.zero
  sync := Sync.zero
  fresh := Fresh.zero
  taped := Taped.zero (a.stable hd)
  null _ := rfl

theorem start : q.Increment 0 where
  line hd := a.zero_line hd ..
  real := fun _ _ => Pair.zero

theorem truncate {b w} (hh : q.Paid b w h) (n) : q.Paid b w (h.truncate n) where
  line hd := by
    rw [Panel.truncate]
    split
    · exact hh.line hd
    exact a.zero_line hd ..
  real := by
    intro d hd
    simp only [Panel.truncate, a.specs.size_flip]
    split
    · exact hh.real hd
    exact Pair.zero

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate
