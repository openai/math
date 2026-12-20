module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Record

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

structure Shot (X : Type) where
  Dest : Type
  fn : X → Dest

instance {X : Type} : CoeFun (Shot X) (fun f => X → f.Dest) := ⟨Shot.fn⟩

variable {z : Input}
@[internal] def scans (c : Stage z) : Obj.{1} := ★(Shot c.Ω)

/-- A function to read. -/
abbrev Scan (c : Stage z) : Type 1 := scans c

namespace Scan

variable (ω : Oracle.Eye) {c d : Stage z}

/-- Exact read at given depth; starts zero. -/
@[internal] def tap (f : Scan c) (v : Mode z) (a : ℝˢ) : Reel c v :=
  ★(.tap c a f)
@[internal] def one (f : Scan c) := f.tap (cold z) 1

theorem good (f : Scan c) (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    (f.tap v a).Good := by
  refine ⟨h, ?_, max a 0,ha.max z.G.mod_zero, ?_⟩
  · standardize; exact Qualified.exact
  · standardize; apply Ctx.clamp_tap <;> simp

/-- Entropy: price of tap in cold at depth one. -/
def h (f : Scan c) : z.G.R := f.one.fare ω

theorem recOne (f : Scan c) (hc : c.Sound) : Record ω f.one (f.h ω) :=
  (good f hc _ z.G.mod_one).record _

theorem nn (f : Scan c) (hc : c.Sound) : 0 ≤ f.h ω := by
  refine (hc.zero ω _).mono (f.recOne ω hc) ?_
  standardize; exact Tape.zero_le_tap ..

theorem le_rate (f : Scan c) (hc : c.Sound) : f.h ω ≤ c.rate ω := by
  have r := hc.step ω (cold z) z.G.mod_one; simp only [Scale.res_one,one_mul] at r
  refine (f.recOne ω hc).mono r ?_
  standardize
  exact Tape.clamp_upper (Ctx.clamp_tap _ _ _ (by norm_num) le_rfl)

theorem scaled (f : Scan c) (hc : c.Sound) {a} (ha : z.G.Mod a) (l : 0 ≤ a) :
    Record ω (f.tap (cold z) a) (z.G.res a * f.h ω) := by
  refine ⟨good _ hc _ ha,?_⟩
  have k := (good f hc (cold z) ha).record ω
  have e := k.reads.eq ((f.recOne ω hc).reads.mul ha) hc.on (by
    fqstd with l; exact fun w hw => hw.db.fare_tap _ l _)
  rw [← e]; exact k.reads

theorem inj (f : Scan c) (hc : c.Sound) (hf : ★(Function.Injective f)) :
    f.h ω = c.rate ω := by
  have r := hc.step ω (cold z) z.G.mod_one; simp only [Scale.res_one,one_mul] at r
  refine (le_rate ω f hc).antisymm (r.mono (f.recOne ω hc) ?_)
  standardize with hf
  refine (Tape.step_le ..).trans (Test.exact_le.mpr ?_)
  intro x y hxy; exact hf (hxy.eq (Tape.tap_read ..))

/-- Tap no heating penalty in full-injective case. -/
theorem step_like (f : Scan c) (hc : c.Sound) (hf : ★(Function.Injective f)) (v)
    {a} (ha : z.G.Mod a) :
    (f.tap v a).fare ω = z.G.res (max a 0) * c.rate ω := by
  have r := hc.step ω v (ha.max z.G.mod_zero)
  have s := (f.good hc v ha).record ω
  refine (s.mono r ?_).antisymm (r.mono s ?_)
  · standardize; exact Tape.clamp_upper (Ctx.clamp_tap _ _ _ (le_max_right ..) (le_max_left ..))
  · standardize with hf
    rcases le_total a 0 with l|l
    · rw [max_eq_right l]; exact Tape.zero_le_tap ..
    · rw [max_eq_left l]
      refine (Tape.step_le ..).trans (Test.exact_le.mpr ?_)
      intro x y hxy; exact hf (hxy.eq (Tape.tap_read ..))

theorem cool (f : Scan c) (hc : c.Sound) (v)
    {a} (ha : z.G.Mod a) (l : 0 ≤ a) :
    (f.tap v a).fare ω ≤ z.G.res a * f.h ω := by
  rw [← zero_add (z.G.res a * _)]
  refine ((good _ hc v ha).record ω).stitch (hc.zero ω v)
    (f.scaled ω hc ha l) ?_
  fqstd
  exact fun w hw => hw.db.merge (Tape.tap_stitch ..)

/-- On nonnegative depths, says that cold minus hot price is monotone in depth.
Stitch hot with cold at difference depth. -/
theorem gap (f : Scan c) (hc : c.Sound) (v) {a b}
    (ha : z.G.Mod a) (hb : z.G.Mod b) (l : a ≤ b) :
    z.G.res a * f.h ω - (f.tap v a).fare ω ≤
      z.G.res b * f.h ω - (f.tap v b).fare ω := by
  have t := ((good f hc v hb).record ω).stitch ((good f hc v ha).record ω)
    (f.scaled ω hc (hb.sub ha) (sub_nonneg.mpr l)) (by
      fqstd
      intro w hw
      apply hw.db.merge
      rw [Tape.tap_scene c b]
      exact .add
        ((Tape.step_stitch c 0 0 0 (by simp)).up (Tape.zero_le_tap ..) (Tape.zero_le_tap ..))
        (.tap a (b-a) (Tape.tap_read ..) (Tape.tap_read ..) (by linarith)))
  rw [Scale.res_sub hb ha] at t
  linarith
