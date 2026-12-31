module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Compose
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAssembly.Scalar
public import OAI.NumberTheory.Langlands.Base.TransportAPI

/-!
# Static assembly (avoids motion constructions)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter ScalarAssembly

/-- Given the paired scalar systems at each finite level of the requests
(with price/aperture as in Works at each positive child), we may assemble
the static data alone. The full construction will not proceed by adding
motion onto this output; this theorem is just to minimize dependencies in
applications needing only a static existence theorem. -/
theorem staticAssembly
    [HaveCanSpec] [Avg.HubAPI] [Agg.API] [HubTransferAPI] [Base.HaveHome]
    {B : Base} [B.Valid] [B.Regular] [Full B.R] (T : PlaceTower)
    (neutrals : ∀ r : ℝ, 0 < r → ∃ X : B.R.Bundle, X.Neutral ∧ X.rank = r)
    (h : ∀ k (n : ℕ), ∃ x : Hub B.R, x.Rooted B.pal (.Iic (T.K k)) 1 (n+1)) :
    ∃ s : Spindle B.R, s.Valid B.pal Set.univ 1 := by
  obtain ⟨home⟩ := B.nonempty_home U small
  choose d hd using fun i => Avg.exists_valid (J := cell i) neutrals
  let a := Agg.mk (R := fun _ => B.R) home.p d
  have reaches := Palettes.reaches home
  have ha : a.CanAssemble (fun _ => B.pal) (fun i => .Iic (T.K i.1.2)) B.pal Set.univ := by
    apply Agg.canAssemble
    · exact ⟨hd,fun _ => inferInstance⟩
    refine {
      reaches with
      src i := ⟨Set.mem_Iic.mpr bot_le, fun _ => (reaches.src i).spec trivial⟩
      fields := ?_
    }
    intro F _
    obtain ⟨n,hn⟩ := T.cofinal F
    filter_upwards [cofinal'.eventually (eventually_ge_atTop n)] with i hi
    exact hn.trans (T.mono hi)
  choose x hx using fun i : I => h i.1.2 i.2
  exact ⟨_,ha.spindle (splice_valid (x := x) zero_lt_one (.of_forall hx))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
