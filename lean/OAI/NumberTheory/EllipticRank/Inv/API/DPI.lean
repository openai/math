module

public import OAI.NumberTheory.EllipticRank.Inv.API.Scene

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {K : Clock} {p : Db α K}

namespace Tape

variable {P Q : Ports} {c d : Ctx α}

/-- Read two functions individually to read as a pair. -/
theorem tap_pair (c : Ctx α) {X Y : Type} (a : ℝ) (f : c.Ω → X) (g : c.Ω → Y) :
    (tap c a f : Tape c P).scene.Stitch
      (tap c a g : Tape c Q).scene
      (tap c a (fun v => (f v,g v)) : Tape c P).scene := by
  have hx := (stitch_zero (tap c a f : Tape c P)).up (Q := Q) le_rfl (zero_le_tap c a g)
  have hy := (tap_stitch (P := P) (Q := Q) a g).up (zero_le_tap c a f) le_rfl
  refine (hx.add hy).down ?_
  rw [tap_scene]
  refine Test.add_le.mpr ⟨(zero_le_tap c a f).trans Test.fst_le,?_⟩
  exact Test.exact_le.mpr fun _ _ h => Prod.ext
    (h.eq ((tap_read c a f).trans Test.fst_le))
    (h.eq ((tap_read c a g).trans Test.snd_le))

/-- Suppose reading `f` on pair of contexts recovers `h` on first, and together
with full first symbol recovers full second symbol.
Stitch this read (depth a) with steps (0,-a): recover `h` at depth a+0,
first symbol at 0+0 and read `f` at a+(-a), so second symbol too at 0. -/
theorem unmix {X Z : Type} (a : ℝ) (ha : 0 ≤ a)
    (f : (c.prod d).Ω → X) (h : c.Ω → Z)
    (recall : ∀ u v, f u = f v → h u.1 = h v.1)
    (inj : ∀ u v, f u = f v → u.1 = v.1 → u.2 = v.2) :
    (tap _ a f : Tape _ P).scene.Stitch
      ((0 : Tape c Q).prod (step d (-a))).scene
      ((tap c a h).prod 0).scene := by
  let l := (tap _ a f : Tape _ P).scene
  let r := ((0 : Tape c Q).prod (step d (-a))).scene
  let fst (u : (c.prod d).Ω) := u.1
  let snd (u : (c.prod d).Ω) := u.2
  have bot : Test.exact 0 fst ≤ r := by
    unfold r
    rw [prod_scene]
    exact (Test.pull_mono (zero_read c id) fst).trans Test.fst_le
  have btm : Test.exact (-a) snd ≤ r := by
    unfold r
    rw [prod_scene]
    exact (Test.pull_mono (step_read d (-a) id) snd).trans Test.snd_le
  have rf : Test.exact (-a) f ≤ r := by
    refine Test.exact_le.mpr fun _ _ g => congrArg f ?_
    exact Prod.ext (g.eq ((Test.exact_mono (neg_nonpos.mpr ha)).trans bot)) (g.eq btm)
  have lf : Test.exact a f ≤ l := tap_read _ _ _
  have lh : Test.exact a (h ∘ fst) ≤ l :=
    Test.exact_le.mpr fun _ _ g => recall _ _ (g.eq lf)
  have rh : Test.exact 0 (h ∘ fst) ≤ r :=
    Test.exact_le.mpr fun _ _ g => congrArg h (g.eq bot)

  have sh := Test.Stitch.tap a 0 lh rh (add_zero a).symm.le
  have sf := Test.Stitch.tap a (-a) lf rf (add_neg_cancel a).symm.le
  have lf0 : Test.exact 0 fst ≤ l :=
    (zero_read _ _).trans (zero_le_tap _ _ _)
  have s0 := Test.Stitch.tap 0 0 lf0 bot (add_zero 0).symm.le
  have s1 : l.Stitch r (Test.exact 0 snd) :=
    (sf.add s0).down (Test.exact_le.mpr fun _ _ g => inj _ _ (g.eq Test.fst_le) (g.eq Test.snd_le))
  rw [prod_scene (tap c a h),tap_scene c,Test.add_pull]
  exact ((s0.down (Test.pull_mono (step_le c 0) fst)).add sh).add
    (s1.down (Test.pull_mono (step_le d 0) snd))

end Tape

namespace Db

/-- Bound price (on joint context) of reading z of first symbol,
by reading f and g on joint context,
plus cold price for negative step on second. Apply `unmix` to (f,g). -/
theorem LocalCore.dpi {c d : Ctx α} (h : p.LocalCore (c.prod d))
    (v) {X Y Z : Type}
    (z : c.Ω → Z) (f : (c.prod d).Ω → X) (g : (c.prod d).Ω → Y)
    (recall : ∀ u v, f u = f v → g u = g v → z u.1 = z v.1)
    (inj : ∀ u v, g u = g v → u.1 = v.1 → u.2 = v.2)
    (a : ℝ) (ha : 0 ≤ a) :
    p.fare v ((Tape.tap c a z).prod (0 : Tape d _)) ≤
    p.fare v (Tape.tap _ a f) + p.fare none (Tape.tap _ a g) +
    p.fare none ((0 : Tape c _).prod (Tape.step d (-a))) := by
  have h1 := h.merge (v := v) (Tape.tap_pair _ a f g)
  have h2 := h.merge (v := v) (Tape.unmix a ha (fun u => (f u,g u)) z
    (fun _ _ e => recall _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
    (fun _ _ e => inj _ _ (Prod.mk.inj e).2))
  exact h2.trans (add_le_add h1 le_rfl)

end Db
end OAI.NumberTheory.EllipticRank.Gems
