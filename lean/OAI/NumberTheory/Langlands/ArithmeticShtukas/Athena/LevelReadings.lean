module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Athena.Credible
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative.ConductorWeil
public import OAI.NumberTheory.Langlands.PlaceTowerComp
public import OAI.NumberTheory.Langlands.MotionEval.Anchor
public import OAI.NumberTheory.Langlands.FinPlace.Row
import OAI.NumberTheory.Langlands.GlobalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.DArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.Weil
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime

/-!
# Placement readings in a credible world
* Picard comparison at the same data (for Weil-level interpretation)
* Anchor and path choices around scopes
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Athena

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

section Credential
variable [HaveStabilizers]
variable (W : Athena g) [W.B.Valid] [W.T.Valid] [W.Credible]

theorem pic_eq (p : HasPicard W.T.K)
    (h : @PicardLoc W.T.K _ _ _ _ _ p) :
    W.pic = p := by
  let := HavePrimeDistribution.proved
  refine congrArg (@HasPicard.mk W.T.K _ _ _)
    (a₁ := @HasPicard.picard _ _ _ _ W.pic)
    (a₂ := @HasPicard.picard _ _ _ _ p) ?_
  funext E _ _ i
  exact IsPicardMap.unique (Credible.loc (W := W) |>.isPicardMap i) (h.isPicardMap i)

theorem hasWeilMap : @HasWeilMap W.T.K _ _ _ W.pic _ _ := by
  let := haveWeilMap
  rw [W.pic_eq _ (HavePicard.loc W.T)]
  exact HaveWeilMap.has W.T

open Relative in
/-- Interpret each of the individual relative levels using a common Weil map. -/
theorem weilLevels :
    letI := W.pic
    ∃ P : MotionHom W.T.K GlobalWeilCompact, IsWeilMap P ∧
      ∀ (S : Finset Nat.Primes) (U : Conductors g S),
        ∃ e : TimeGroup (W.T.K ⧸ level W.T.K U) ≃ₜ* (GlobalWeil ⧸ weilKernel U),
          ∀ z : TimeGroup W.T.K, e (z.1, z.2) = QuotientGroup.mk (P.hom z) := by
  let := W.pic
  let := globalWeilLaws
  let := W.hasWeilMap
  obtain ⟨P,hP⟩ := HasWeilMap.exists_map (K := W.T.K)
  exact ⟨P,hP,fun _ U ↦ level_weil_equiv hP U⟩

variable (d : Donor W.T.K)

/-- The scope embedding is exactly that of the anchor path. -/
theorem scope_path (h : d.p ∉ g.S₀) (x : g.split) :
    (W.scope d h).τ x = (W.B.path d.p d.eval W.P).emb (g.split.emb x) := by
  let v (E : GField) : AbovePrime E d.p := ⟨W.B.sector d.p d.eval E, W.B.p_sector ..⟩
  obtain ⟨n,hn⟩ := Credible.reaches (W := W)
  revert x
  change ∀ x : g.split, W.P.cast g.split (v _) x = _
  rw [hn]
  exact fun x ↦ (PlaceTower.Path.emb_emb (W.B.path d.p d.eval W.P) n x).symm

theorem donor_frob (E : GField) :
    (W.B.sector d.p d.eval E).IsFrobPow
      (E.proj (TimeGroup.gal W.T.K d.F)) 1 := by
  let := HaveContact.proved
  let := HaveStabCompat.proved
  refine (d.ω.anchor.pitchPoint_mem_DOn_artin E _ (d.ω.anchor_sector E) 1 _).mp
    ⟨d.F, d.ω.stab_anchor ▸ d.mem, Prod.ext ?_ rfl⟩
  apply Multiplicative.toAdd.injective
  change d.F.1.toAdd = (1:ℤ) * logPrime (W.B.sector d.p d.eval E).p
  rw [d.time, W.B.p_sector, Int.cast_one, one_mul]
  rfl

end Credential

variable [HaveStabCompat] (W : Athena g) [W.B.Valid] [W.T.Valid] (d : Donor W.T.K)

/-- Norm at the anchor. Here using global `FundamentalCurve.HaveStabCompat`. -/
theorem path_norm (x : AlgClosure ℚ) :
    ‖(W.B.path d.p d.eval W.P).emb x‖ = d.ω.anchor.abv x := by
  obtain ⟨n,x,rfl⟩ := W.P.cover x
  rw [PlaceTower.Path.norm_emb]
  have e := d.ω.anchor.abv_emb (W.P.K n).base x
  rw [LField.base_emb, d.ω.anchor_sector] at e
  exact e.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Athena
