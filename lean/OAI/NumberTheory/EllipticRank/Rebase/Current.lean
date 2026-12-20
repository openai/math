module
public import OAI.NumberTheory.EllipticRank.Rebase.Print
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughImage
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.EllipticRank.Down.Fluency

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

section
open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Frames.rank_stripe (h : Frames r L U)
    (zero : ∀ {x : X.El ⊤} {x'}, Match r x x' → f x = 0 → f' x' = 0) :
    f'.rank ≤ U.leak f.ker - L.leak f.ker := by
  have i : r.down f.ker ≤ f'.ker := by
    rw [Sub.le_iff]
    intro _ a
    obtain ⟨_,k,m⟩ := mem_down.mp a
    exact Hom.mem_ker.mpr (zero m (Hom.mem_ker.mp k))
  rw [← h.cost]
  unfold Hom.rank
  linarith [Sub.dim_mono i,f'.dim_ker_add_range]

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

/-- Joint rank after rebasing bounded by between-cut difference. -/
theorem current {s p} (hs : z.Live s) (hp : z.Has p) {I : NSA.Obj.{0}} [z.G.Small I]
    {t : I → Slot} {A : I → z.localMat p}
    (lt : Legal t) (la : Legal A) (le : ∀ i, t i ≤ s)
    (f : ∀ i, z.Flies s p .canon .canon (A i)) :
    @Plates.fluency _ b.paper s p I ‹_› t A ≤
      b.spread (Hom.pi (fun i => z.rayCanon s p (t i) (A i))).ker := by
  refine (b.fy hs hp .canon).rank_stripe ?_
  intro x x' m k
  ext i
  rw [Hom.eval_pi, El.eval_zero]
  have d := b.paper.valid_canon
  have e := (b.sends_resY hs hp (le i) d).comp (b.sends_fly hs hp d d (f i))
  apply e.target.eq (e.sends m)
  rw [← Plates.rayCanon, ← Hom.eval_pi (f := fun i => z.rayCanon s p (t i) (A i)) (i := i), k,El.eval_zero]
  exact Match.zero

/-- Two complementary spans still fitting every rank budget. -/
theorem fill :
    ∃ c d : Span z, z.unit = b.amount + c.amount + d.amount ∧
      ∀ {s p} {Y : z.H.Obj} (f : z.Y s p .canon ⟶ₕ Y),
        b.spread f.ker + c.spread f.ker + d.spread f.ker ≤ f.rank := by
  obtain ⟨V,v,all⟩ := Rooted.top (z := z)
  refine ⟨⟨⊥,b.L,bot_le,z.empty_sync,b.syncL⟩,⟨b.U,V,all _,b.syncU,v⟩,?_,?_⟩
  · have t : z.restrict V 1 = ⊤ := by
      apply top_unique
      rw [← Sub.zone_le,z.zone_restrict]
      exact le_inf (all _) le_rfl
    have w : z.mass V = z.unit := by
      rw [Sheets.mass,t,Sub.dim_top,z.dim_V_mass (by trop), Scale.res_one,mul_one]
    simp only [amount,z.mass_bottom,w]
    ring
  intro s p Y f
  have i := Sub.leak_mono_left (show z.knot V s p .canon ≤ ⊤ from le_top) f.ker
  rw [Sub.top_leak] at i
  simp only [spread, Hom.rank]
  linarith [Sub.leak_nonneg (z.knot ⊥ s p .canon) f.ker,f.dim_ker_add_range]

end Span

end OAI.NumberTheory.RankCircuits.Square
