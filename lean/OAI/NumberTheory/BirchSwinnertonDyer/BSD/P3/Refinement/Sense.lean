module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

/-!
# Integral and refined coefficient sensing

At each window (ordinary axes omit z), from integral matrices with ordinary
support to c-power coefficients and refined support. For families evaluate
at an index first.

These are the composite functors to be used in transactions, defined
independently of scalar frames here. Commuting with support extension here
is definitional; for composition of reductions we use the entrywise
comparison for the homomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open _root_.CategoryTheory CategoryTheory P2 Log

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
    (M : Refinement R z c p) {k m n : ℕ} {I ι : Type}

abbrev redOver (h : m ≤ n) (s : Set (Axis z)) :
    RawOver (M.palettePlus n s) ⥤ RawOver (M.palettePlus m s) :=
  RawOver.baseChange (R.red (pow_dvd_pow _ h)) (fun _ => M.red_mem h)

theorem redOver_refl (m : ℕ) (s : Set (Axis z)) :
    M.redOver (le_refl m) s = 𝟭 _ :=
  RawOver.baseChange_id_of R.red_rfl

theorem redOver_trans (h : m ≤ n) (g : k ≤ m) (s : Set (Axis z)) :
    M.redOver h s ⋙ M.redOver g s = M.redOver (g.trans h) s :=
  RawOver.baseChange_comp_of (R.red_red _ _)

section
variable (B : AxBlock (Axis z) I)

/-- Palette extension from an ordinary to a refined window. -/
abbrev agreeOver (n : ℕ) (B : AxBlock (Axis z) I) :
    RawOver (R.paletteMod (c.val ^ n) B.ord.s) ⥤ RawOver (M.palettePlus n B.s) :=
  RawOver.enlarge (M.le_plus n B.s)

theorem red_agreeOver (h : m ≤ n) :
    R.redOver (pow_dvd_pow c.val h) B.ord.s ⋙ M.agreeOver m B =
    M.agreeOver n B ⋙ M.redOver h B.s := rfl

theorem reduce_mem (n : ℕ) :
    ∀ x ∈ R.palette B.ord.s, R.reduce (c.val ^ n) x ∈ M.palettePlus n B.s :=
  fun _ hx => M.le_plus n B.s (R.reduce_Asupport _ hx)

/-- Integral-to-refined sensing at a window, point version.
Definitionally `R.reduceOver .. ⋙ M.agreeOver n B`. -/
abbrev point (n : ℕ) :
    RawOver (R.palette B.ord.s) ⥤ RawOver (M.palettePlus n B.s) :=
  RawOver.baseChange _ (M.reduce_mem B n)

theorem reduce_agreeOver (n : ℕ) :
    R.reduceOver _ B.ord.s ⋙ M.agreeOver n B = M.point B n := rfl

theorem point_red (h : m ≤ n) :
    M.point B n ⋙ M.redOver h B.s = M.point B m :=
  RawOver.baseChange_comp_of (R.red_reduce _)

theorem jointly_point {X Y : RawOver (R.palette B.ord.s)} {f g : X ⟶ Y}
    (e : ∀ n, (M.point B n).map f = (M.point B n).map g) :
    f = g :=
  RawOver.jointly_bc _ (M.reduce_mem B) (fun _ _ => R.reduce_jointly c) e

end

section

variable (b : Budget ι) (B : ι → AxBlock (Axis z) I)

@[instance_reducible]
def sense (n : ℕ) (i : ι) :
    VP R.plot b (fun j => R.palette (B j).ord.s) ⥤ RawOver (M.palettePlus n (B i).s) :=
  VP.evalOver i ⋙ M.point (B i) n

instance senseAdditive (n : ℕ) (i : ι) : (M.sense b B n i).Additive := by
  unfold sense
  infer_instance

instance sensePush (n : ℕ) (i : ι) : Vec.Push (M.sense b B n i) := by
  unfold sense
  exact Vec.pushComp _ _

instance senseSpanPush (n : ℕ) (i : ι) : Vec.SpanPush (M.sense b B n i) :=
  Vec.spanPush_comp
    (VP.evalOver (L := R.plot) (b := b) (S := fun j => R.palette (B j).ord.s) i)
    (M.point (B i) n)

theorem sense_red (h : m ≤ n) (i : ι) :
    M.sense b B n i ⋙ M.redOver h (B i).s = M.sense b B m i :=
  congrArg
    (VP.evalOver (L := R.plot) (b := b) (S := fun j => R.palette (B j).ord.s) i ⋙ ·)
    (M.point_red (B i) h)

theorem jointly_sense {X Y : VP R.plot b (fun j => R.palette (B j).ord.s)}
    {f g : X ⟶ Y}
    (e : ∀ n i, (M.sense b B n i).map f = (M.sense b B n i).map g) :
    f = g := by
  apply VP.Hom.ext
  intro i
  have hi : (VP.evalOver i).map f = (VP.evalOver i).map g :=
    M.jointly_point (B i) (fun n => e n i)
  exact congrArg (fun h => h.raw) hi

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
