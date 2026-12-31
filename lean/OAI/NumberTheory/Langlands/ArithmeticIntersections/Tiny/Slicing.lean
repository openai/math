module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Lift
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.LMS.LimitSolar
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.ResizeExists

/-!
# Embedding of limits after restricting to subsystems
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny

set_option autoImplicit false

open LMS Filter

section

variable {ι : Type} {u : Ultrafilter ι}
variable {C : ι → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
variable {D : Ac.{0}} [Tensor D] [Rows D]
variable {R : Row.Limit u C D} {S T : ∀ i, LMS (C i)} {U V : LMS D}

theorem embeds_limit (L : VLimit R S U) (M : VLimit R T V)
    (f : ∀ i, (S i).Embedding (T i)) :
    ∃ g : U.Embedding V, ∀ {a A} (ha : R.Rep a A) (x : ∀ i, S i (a i)) z,
      (M.row ha).Strong (fun i => f i (x i)) z ↔
      ∃ y, (L.row ha).Strong x y ∧ g y = z := by
  let e i := (f i).toSolar
  let s := L.solar M e
  have iso (A) (x y : U A) : dist (s x) (s y) = dist x y := by
    obtain ⟨_, ha⟩ := R.surj A
    obtain ⟨_, hx⟩ := (L.row ha).strong_surj x
    obtain ⟨_, hy⟩ := (L.row ha).strong_surj y
    exact tendsto_nhds_unique
      ((L.strong_solar M e hx).tendsto_dist (L.strong_solar M e hy))
      ((hx.tendsto_dist hy).congr fun i => ((f i).dist_map ..).symm)
  refine ⟨{ s with
      dist_map := fun {_} => iso _
      map_zero := fun _ => dist_eq_zero.mp ((s.dist_zero _).trans (dist_self _)) }, ?_⟩
  intro _ _ ha x z
  constructor
  · intro hz
    change (M.row ha).Strong (fun i => e i (x i)) z at hz
    have hb : BT.Bounded u x := by
      simpa only [BT.Bounded, Solar.dist_zero] using hz.rep.bounded
    obtain ⟨y, hy⟩ := ((L.row ha).rep_iff _).mpr hb
    have h : s y = z := (L.rep_solar M e hy).unique hz.rep
    refine ⟨y, hy.strong_iff.mpr ?_, h⟩
    simpa only [← h, Solar.dist_zero] using hz.rep.strong_iff.mp hz
  · rintro ⟨_, hy, rfl⟩
    exact L.strong_solar M e hy

end

variable {C : Ac.{0}} [Tensor C] [Rows C]

section
variable {S T S' T' : LMS C} {p : S.Section} {q : T.Section}

def subcenter (Y : S.Subsys) (h : ∀ A, Y.has (p A)) : Y.system.Section where
  val A := ⟨p A, h A⟩
  act e := Subtype.ext (p.act e)
  sum k := Subtype.ext (p.sum k)
  mul A B := Subtype.ext (p.mul A B)

theorem embeds_resize (i : Resize p 1 S') (j : Resize q 1 T')
    (f : S.Embedding T) (h : ∀ A, f (p A) = q A) :
    ∃ g : S'.Embedding T', ∀ {A} (x : S A), g (i x) = j (f x) := by
  let g {A} (x : S' A) := j (f (i.inv x))
  have e {A} (x : S A) : g (i x) = j (f x) := by dsimp only [g]; rw [i.inv_apply]
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩, e⟩
  · intro _ x y
    obtain ⟨_, rfl⟩ := i.surjective x
    obtain ⟨_, rfl⟩ := i.surjective y
    rw [e, e, j.dist_eq, i.dist_eq, f.dist_map]
  · intro A
    rw [← i.map_center, e, h, j.map_center]
  · intro _ _ _ x
    obtain ⟨_, rfl⟩ := i.surjective x
    rw [← i.map_act, e, e, f.map_act, j.map_act]
  · intro _ x t
    obtain ⟨_, rfl⟩ := i.surjective x
    rw [← one_mul t, ← i.map_shift, e, e, f.map_shift, j.map_shift]
  · intro _ _ _ x y
    obtain ⟨_, rfl⟩ := i.surjective x
    obtain ⟨_, rfl⟩ := i.surjective y
    rw [← i.map_sum, e, e, e, f.map_sum, j.map_sum]
  · intro _ _ x y
    obtain ⟨_, rfl⟩ := i.surjective x
    obtain ⟨_, rfl⟩ := i.surjective y
    rw [← i.map_mul, e, e, e, f.map_mul, j.map_mul]

end

open Node Raw

public theorem slicing : Slicing := by
  constructor
  intro I D _ _ P L _ i R H sub h
  let c (j : P.Ix i) := subcenter (p := j.ref) (sub j) (h j)
  have := resizeTheory.{0}
  choose S hr using fun j => ResizeTheory.exists_resize (c j) 1 zero_lt_one
  let f j := Classical.choice (hr j)
  choose g hg using fun j => embeds_resize (f j) (H.f j) (sub j).incl (fun _ => rfl)
  have := vLimitTheory.{0}
  choose V hv using fun e : P.Sample i =>
    VLimitTheory.exists_vlimit H.rows (fun r => S (seed e r))
  let m e := Classical.choice (hv e)
  choose inc hi using fun e => embeds_limit (m e) (H.lim e) (fun r => g (seed e r))
  refine ⟨⟨c, (fun _ _ => rfl), S, f, V, m, inc, ?_⟩⟩
  intro e _ _ ha x z
  simpa only [hg] using hi e ha (fun r => f _ (x r)) z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
