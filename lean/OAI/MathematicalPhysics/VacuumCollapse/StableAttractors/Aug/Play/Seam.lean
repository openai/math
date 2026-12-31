module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Variation -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Seam matching

Augmented snapshot matching implies matching of the necessary jets
to reconstruct the glued solution. We use a spare margin: when matching
the slots, velocities use high-order metric jets.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
open scoped Accelerate FastAdditive
public section
noncomputable section

open Aug.Jet -- internal

open Set
open Source (Config)

open scoped Source.Config

variable {c : Config} [c.Ready] {p : Play c}

/-- Periodic closure. -/
theorem Sol.matching
    (h : p.Sol p.block) (hs : p.Valid) (hp : p.Settings) (hf : p.feed.Good c)
    (hr : p.Reg p.block (5*c.W) p.path) (he : Cyl.Periodic p.force p.L)
    (hm : Snap.Agree (p.slice 0) (p.snap 0) (p.snap p.L)) :
    tape (4*c.W) p.slots 0 = tape (4*c.W) p.slots p.L ∧
    ∀ x ∈ p.lab {0}, tape (4*c.W) p.g x = tape (4*c.W) p.g (x + X.cons p.L 0) := /-impl-/ by
  have b : Base p p.block (5*c.W : ℕ) :=
    ⟨hs, hf, h.ok, hr, by omega, by budget c []⟩
  have sm := smoothBase hp
  have hi : ∀ t ∈ Icc (-p.L) 0, t + (1 : ℤ)*p.L ∈ p.block := by
    rintro t ⟨h1, h2⟩
    rw [Int.cast_one]
    constructor <;> linarith only [h1, h2]
  have hq : ∀ z : X 4, z 0 = 0 → Quiet p z := fun _ hz =>
    quiet_seam hs hp 0 (by simpa)
  have h' := tr_sol h (sol_base hs hf h) sm hp.periodic he 1 hi
  have hl : -p.L < 0 := neg_neg_of_pos hs.pos
  have hh := side hl (right_mem_Icc.mpr hl.le) (tr_base b he 1 hi) sm h'
    (fun z hz => ⟨(hq z hz).ia, (hq z hz).ic, (hq z hz).cap⟩)
  have m : Match p (tr p ((1 : ℤ)*p.L)) 0 :=
    ⟨side hs.pos (left_mem_Icc.mpr hs.pos.le) b sm h hq, hh, rfl, (tr_feed he 1).symm,
      by rw [tr_snap]; simpa⟩
  simp only [Int.cast_one, one_mul] at m
  exact ⟨(m.slots_jets.tape le_rfl).trans (scalar_shift p.slots _),
    fun _ hz => ((m.g_jets hz).tape (by norm_cast; omega)).trans
      (tape_shift p.g _ _ _)⟩

/-- If a periodic extension has been constructed at low regularity,
it still solves the system. -/
theorem Sol.glued (h : p.Sol p.block) (hs : p.Valid) (hp : p.Settings) (hf : p.feed.Good c)
    {x : Run c ℝ} (hx : p.Same p.block p.path x)
    (hr : p.Reg p.block c.W x) (he : (p.withVars p.feed x).Periodic) :
    (p.withVars p.feed x).Sol univ := /-impl-/
  Jet.glued hs hp hf h ⟨rfl, rfl, hx, hr⟩ he

/-- Linear matching, in the same global coordinates on two adjacent
blocks. In the coupled case we require that the common endpoint is at
a block boundary, so readings near it needn't be considered. -/
theorem Host.matching (hp : p.Host) {free : Bool} {u : Feed ℝ} {a b t : ℝ}
    (hat : a < t) (htb : t < b) (ht : free = false → ∃ i : ℤ, t = i*p.L)
    (hf : COn (5*c.W : ℕ) u.force (p.lab {t})) (hu : Source.Valid u.profile)
    {x y : Run c ℝ}
    (hx : p.LinWith free (Icc a t) u x) (hy : p.LinWith free (Icc t b) u y)
    (hrx : p.Reg (Icc a t) (5*c.W) x) (hry : p.Reg (Icc t b) (5*c.W) y)
    (hm : Snap.Agree (p.slice t) (p.linSnap u x t) (p.linSnap u y t)) :
    tape (4*c.W) x.slots t = tape (4*c.W) y.slots t ∧
    ∀ z ∈ p.lab {t}, tape (4*c.W) x.g z = tape (4*c.W) y.g z := /-impl-/
  Jet.lin_matching hp (Jet.fixed_initial hp) hu
    (Jet.lin_side hp ht hf hat (right_mem_Icc.mpr hat.le) hx hrx)
    (Jet.lin_side hp ht hf htb (left_mem_Icc.mpr htb.le) hy hry) hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
