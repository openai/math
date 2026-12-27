module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Abundance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Compositum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie

/-!
# Points and Sha via products and Shapiro
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter BSDSpec.P8.Simultaneous
open Nat (Primes)
open Function CategoryTheory

variable {p : Primes} {L : Type} [Field L] [NumberField L]

theorem Secure.retract {A E : AV ℚ} (h : Secure E p L)
    (i : A.Hom E) (r : E.Hom A) (he : i ≫ r = 𝟙 _) : Secure A p L := by
  intro _
  obtain ⟨hs, hz⟩ := h
  constructor
  · intro x
    obtain ⟨y, hy⟩ := hs (i.onPts L x)
    refine ⟨r.onPts ℚ y, ?_⟩
    calc
      _ = r.onPts L (E.extend ℚ L y) := (r.onPts_mapPts _ _).symm
      _ = (i ≫ r).onPts L x := by rw [hy]; rfl
      _ = x := by rw [he]; rfl
  · intro x hx
    let f := algebraMap ℚ L
    have hz' := hz ((i.bc f).onSha x) (by erw [← map_nsmul, hx, map_zero])
    have e : i.bc f ≫ r.bc f = 𝟙 _ := congrArg (fun u => GS.NatHom.bc u f) he
    have hh : (i.bc f ≫ r.bc f).onSha x = 0 := by
      rw [GS.onSha_comp, AddMonoidHom.comp_apply, hz', map_zero]
    rwa [e, GS.onSha_id] at hh

theorem Secure.left {A B : AV ℚ} (h : Secure (A.prod B) p L) : Secure A p L :=
  h.retract _ _ (GS.prodLift_fst (H := B.toGS) (𝟙 A.toGS) 0)

theorem Secure.base {Z : AV ℚ} (h : Secure (carrier Z) p L) : Secure Z p L :=
  Secure.left (Secure.left (Secure.left h))

theorem Secure.component {ι : Type} [Finite ι] {A : ι → AV ℚ} (h : Secure (AV.pi A) p L)
    (i : ι) : Secure (A i) p L :=
  h.retract _ _ (GS.piι_π_same (fun j => (A j).toGS) i)

variable {F : Type} [Field F] [NumberField F] {A : AV F}

/-- Points and Sha assertions in internal language. -/
def Rest (A : AV F) (p : Primes) (M : Type) [Field M] [NumberField M] [Algebra F M] : Prop :=
  Bijective (A.extend F M) ∧
    ∀ [Places M], ∀ x : (A.bc (algebraMap F M)).Sha, p.val • x = 0 → x = 0

theorem Secure.transmit (h : Secure (A.res ℚ) p L)
    {M : Type} [Field M] [NumberField M] [Algebra F M] [Algebra L M]
    (hp : RingPushout (algebraMap ℚ F) (algebraMap ℚ L) (algebraMap F M) (algebraMap L M)) :
    Rest A p M := by
  let := Places.canonical L
  obtain ⟨hs, hz⟩ := h
  refine ⟨⟨A.extend_injective _ _, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := (A.bijective_resPt hp).surjective x
    obtain ⟨z, rfl⟩ := hs y
    let i := algebraMap F M
    let j := algebraMap L M
    let a := algebraMap ℚ F
    let b := algebraMap ℚ L
    let e : (algebraMap F F).comp a = a.comp (algebraMap ℚ ℚ) := Subsingleton.elim ..
    refine ⟨A.resPt a e z, ?_⟩
    change A.map i _ _ = A.resPt j hp.comm ((A.toGS.res ℚ).map b _ z)
    rw [GS.map_resPt, GS.resPt_map]
    congr 2
    exact hp.comm
  · intro _ x hx
    let e := (GS.shaCongr (A.resBC hp)).trans ((A.bc (algebraMap F M)).toGS.resSha L)
    apply e.symm.injective
    rw [map_zero]
    exact hz _ (by erw [← map_nsmul, hx, map_zero])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
