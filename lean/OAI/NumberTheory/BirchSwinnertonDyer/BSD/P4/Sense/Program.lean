module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SliceSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Construction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.LatticeMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.AssembleSky

/-!
# Construction of the legged sensor

At each fixed leg, apply literal patching with the simultaneous grid.
Glue along leg increase: lattice inclusions induce promotion.
Window structures glue uniquely.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
open LegTwist

variable (x : Wrd I)

/-- Witness of the carrier and window structure of the sensor, admitting
a promotion-compatible comparison at every leg. -/
structure Program where
  X : Sh I (STw p I) (Obj S.P)
  sky : Skylight S.net X
  good : ∃ η : ∀ l, Splice S.scalar
      (Skylight.pull (LegTwist.slice l) S.unet sky) (S.grid x l),
    ∀ {l m} (h : l ≤ m) k hl hm a, ((η m).out k hm a).prepend (promote X h) =
      (η l).out k hl a


attribute [local instance 2000] Preorder.smallCategory

private theorem exists_layers :
    ∃ M : (I → Leg) ⥤ Sh I (SBase p I) (Obj S.P),
      ∃ s : ∀ l, Skylight S.unet (M.obj l),
      ∃ η : ∀ l, Splice S.scalar (s l) (S.grid x l),
      ∀ {l m} (g : l ⟶ m) k hl hm a, ((η m).out k hm a).prepend (M.map g) =
        (η l).out k hl a := by
  choose G s h using fun l => S.scalar.exists_splice (S.built_grid x l)
  let η l := (h l).some
  choose f hf using fun l m (g : l ⟶ m) => (η l).exists_inclusion (η m) (by
    intro i
    let ξ := Leg.xiA p S.n (m i - l i)
    refine ⟨ξ • 1, ?_⟩
    have e : (ξ • (1 : Matrix x.ι x.ι S.per.A)).map S.per.incl =
        S.per.incl ξ • 1 := by
      ext a b
      by_cases he : a = b <;> simp [he]
    rw [e, Matrix.mul_smul, Matrix.mul_one]
    exact (S.xi_smul_grid x i (g.le i)).symm)
  have idn l : f l l (𝟙 _) = 𝟙 _ := by
    obtain ⟨k,hk⟩ := (S.grid x l).clear
    refine (η l).out_cancel_nat k hk fun a => ?_
    rw [hf _ _ _ _ hk hk]
    ext
    simp

  have cmp l m n (g : l ⟶ m) (j : m ⟶ n) :
      f l n (g ≫ j) = f l m g ≫ f m n j := by
    obtain ⟨k,hn⟩ := (S.grid x n).clear
    have hm := S.clears_grid x j.le hn
    have hl := S.clears_grid x g.le hm
    refine (η n).out_cancel_nat k hn fun a => ?_
    rw [hf _ _ _ _ hn hl, ← hf l m g k hm hl, ← hf m n j k hn hm]
    ext
    simp
  let M : (I → Leg) ⥤ _ :=
    { obj := G
      map := f _ _
      map_id := idn
      map_comp := fun _ _ => cmp .. }
  exact ⟨M,s,η,fun g k hl hm => hf _ _ g k hm hl⟩

theorem exists_program : Nonempty (S.Program x) := by
  obtain ⟨M,hM⟩ := S.exists_layers x
  obtain ⟨F,rfl⟩ := layers_surjective M
  obtain ⟨s,η,hη⟩ := hM
  obtain ⟨sky,e⟩ := exists_sky F S.unet s (fun {l m} h => by
    obtain ⟨k,hm⟩ := (S.grid x m).clear
    have hl := S.clears_grid x h hm
    refine (η m).reflects_prepend k hm _ fun a => ?_
    rw [show ((η m).out k hm a).prepend (promote F h) = (η l).out k hl a from
      hη (homOfLE h) k hl hm a]
    exact (η l).respects_out k hl a)
  have := funext e
  subst s
  exact ⟨⟨F,sky,η,fun h => hη (homOfLE h)⟩⟩


/-- Hidden package backing the light API. -/
noncomputable opaque program : S.Program x :=
  Classical.choice (S.exists_program x)

variable (F : Sh I (STw p I) (Obj S.P))
variable (e : (S.program x).X = F)

@[expose] def skyImpl : Skylight S.net F := e ▸ (S.program x).sky

theorem skyImpl_good :
    ∃ η : ∀ l, Splice S.scalar (Skylight.pull (LegTwist.slice l) S.unet
      (S.skyImpl x F e)) (S.grid x l),
      ∀ {l m} (h : l ≤ m) k hl hm a, ((η m).out k hm a).prepend (promote F h)
        = (η l).out k hl a := by
  subst F
  exact (S.program x).good

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
