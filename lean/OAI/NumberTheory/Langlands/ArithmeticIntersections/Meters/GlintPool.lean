module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintTest

/-!
# Lists of moving sensor rows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Measurements PosModel Stone MeasureTheory Real Filter
open scoped Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {D : ALab finiteKit} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

namespace Glint
variable (rs : List (SensorRow D S V)) (t : ℝ)

abbrev rows (z : Gr) := rs.map (fun r => r.atPoint z)

lemma clear : ∃ B, ∀ z, Clear B (rows rs z) := by
  induction rs with
  | nil => exact ⟨0,fun _ => ⟨le_rfl,by simp [rows]⟩⟩
  | cons r rs ih =>
    obtain ⟨B,j⟩ := bevel r
    obtain ⟨C,h⟩ := ih
    refine ⟨max B C, fun z => ?_⟩
    have k := (h z).mono (le_max_right B C)
    refine ⟨k.nonneg, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e|h
    · rw [e]
      exact ⟨j.lip,j.nonneg,fun u => le_max_of_le_left (j.bound u),j.support⟩
    exact k.bevel x h

def pool (z : Gr) := cut t (rows rs z)
lemma valid (z) : (pool rs t z).Valid := ((clear rs).choose_spec z).valid t

lemma braced : ∀ᶠ s in atTop, ∀ z, Braced (pool rs t z) (reach s) := by
  filter_upwards [((clear rs).choose_spec 0).eventually_braced t] with s hs z
  refine ⟨hs.base,fun x hx => ?_⟩
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact hs.lip (liftRow t (r.atPoint 0)) (List.mem_map.mpr ⟨r.atPoint 0,List.mem_map_of_mem hr,rfl⟩)


open Template VerticalSystem
variable [VerticalSystem] {N : Type} [Nontrivial N]

def stamp (c : LocalScene p N) (a : Apt N) (z : Gr) :=
  c.packet a 0 (pool rs t z)

lemma nil (c : LocalScene p N) (a : Apt N) (z : Gr) :
    stamp (S:=S) (V:=V) (D:=D) [] t c a z = c.D.record (0,0) id := by
  simp [stamp,LocalScene.packet,pool,rows,cut]
  rw [show a.atTime 0 0 = (0,0) by simp [Apt.atTime]]

lemma cons (c : LocalScene p N) (a : Apt N) (r) (z : Gr) :
    stamp (r :: rs) t c a z = stamp rs t c a z ⊔ spark r t c a z := by
  let test (x : Digit.Row p D) := c.test a 0 x.reading ((pool rs t z).depth x)
  let row := liftRow t (r.atPoint z)
  let recd : State c.D.data D := c.D.record (0,0) id ⊔ c.D.record (a.atTime 0 0) id
  have e : test row = c.test a 0 (wire r z) (request r t) := by
    unfold test row pool; rw [Stone.depth]; rfl
  rw [spark,← e]
  change recd ⊔ (⨆ x ∈ row :: (pool rs t z).rows, test x) =
    (recd ⊔ (⨆ x ∈ (pool rs t z).rows, test x)) ⊔ _
  simp only [List.mem_cons,iSup_or,iSup_sup_eq, iSup_iSup_eq_left]
  unfold recd
  ac_rfl


lemma still [TestAPI] (h : V ⊆ S.region) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ (c : LocalScene p N) a,
      stamp rs t c a y = stamp rs t c a z := by
  induction rs with
  | nil => simp only [nil]; exact .of_forall fun _ _ _ => trivial
  | cons r rs ih =>
    filter_upwards [ih,quiet (N:=N) r t h hz] with y hy gy c a
    rw [cons,cons,hy,gy]

lemma stamp_info [ObserveAPI] [Literal.Helpers] (h : V ⊆ S.region)
    {c : LocalScene p N} {R : Reserve c.frame c.reader} (hc : Compatible c R)
    (a : Apt N) :
    R.Informed S V (fun z => (stamp rs t c a z).val) := by
  induction rs with
  | nil => simp only [nil]; exact Reserve.Informed.const hc.law _
  | cons r rs ih =>
    simp only [cons]
    exact ih.mul (info r t h hc a) hc.law

end Glint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
