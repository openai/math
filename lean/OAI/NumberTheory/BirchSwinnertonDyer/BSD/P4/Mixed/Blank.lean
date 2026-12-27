module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Bench
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Develop

/-!
# Low positive seeds with prefix to depth zero
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 Log Filter _root_.CategoryTheory CategoryTheory Category Limits

variable {R : Realization} [R.World] {M : ModelPlan}
  {X : Primary} {β t : ℝ}

private lemma tail (s : Seed.Pack R X β t) (r : Seed.Request β t)
    {d} (e : d = r.cut) (h : 0 ≤ β) :
    (R.cropL r.x _ r.lo r.hi r.lo d ≫ R.cropL r.x _ r.lo d r.lo r.hi) ≫ s.map r =
      s.map r := by
  subst d
  have z : (R.cropL r.x _ r.lo r.hi r.cut r.hi ≫ R.cropL r.x _ r.cut r.hi r.lo r.hi) ≫ s.map r = 0 := by
    rw [assoc]
    exact (congrArg (_ ≫ ·) (s.tail r)).trans comp_zero
  conv_rhs =>
    rw [← id_comp (s.map r),
      ← R.cropL_cut ((r.le_mass h).trans (r.mass_le h)) r.detect,
      Preadditive.add_comp]
    rhs; rw [z]
  rw [add_zero]

private lemma usePack (m : M.Rich) (v : Box 0 β t) (s : Seed.Pack R X β t) :
    Solo R (.plus X) _ (Bench.reel M v) := by
  let r := Bench.reel M v
  let c : r.Center t := v.center ..
  have a := (Bench.lin M).mult.monotone' v.high
  have g : Germ.Spool r.b r.B β t r.c r.h (-r.h + r.l.val) :=
    ⟨Budget.light_basic _, fun i => m.thick _ (Bench.allows ..), Bench.lin M, a,
      fun _ => le_rfl, fun i => (a i).trans (c.far i).ge⟩
  let j := g.req
  have tidy : R.plot.Tidy (.basic Seed.Request.key) (fun x => x.live R) s.map :=
    ⟨s.uniform,s.supp⟩
  have mass (i) : (j i).mass = 0 := Germ.no_backdrop_mass
  exact ⟨⟨fun i => s.map (j i),
    (tidy.reindex j g.budget).enlarge (g.live R),
    fun i => Germ.pack_keep s (j i)
      (((v.near _ _ i).trans (zero_mul _)).trans (mass i).symm).le,
    fun i => tail s (j i) ((v.middle _ _ i).trans (by
      rw [Seed.Request.cut,mass,zero_add]; rfl)) v.pair,
    fun _ => s.idem _,
    fun i p n => (s.range (j i) p n).trans (g.V X i p n)⟩⟩

public lemma low_seeded (R : Realization) [R.World] (X : Primary) (l : X.Low) :
    ∃ β, 2 ≤ β ∧ ∀ M : ModelPlan, M.Rich → Seeded M 0 β (Solo R (.plus X)) := by
  obtain ⟨β,h,q⟩ := Seed.has_zero_low R X l
  exact ⟨β, h, fun _ m => ⟨by linarith, Eventually.of_forall
    (fun t v => usePack m v (q t).some)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
