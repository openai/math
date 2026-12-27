module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim

/-!
# Coefficient setup for the length calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Common Common.CRep P6 P6.Length _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {E : EC ℚ} {S : Finset Primes}

/-- Data for passing between the zeta-class setting and the Selmer side. -/
structure Punt (hs : E.Eligible p S) (k : ℕ) (t : Basin p) where
  M : CRep (Λ p) (GalS ℚ S)
  D : CRep (Λ p) (GalS ℚ S)
  duet : Duet p M D
  cut : M ⟶ Crew hs k
  hoist : Crew hs k ⟶ M
  right : hoist ≫ cut = 2 • 𝟙 _
  wind : A p →* End D
  projectile : duet.Adjoint (cut ≫ hoist) (coin (R := End D) k wind)
  join : t.Xi →ₗ[Λ p] (localAt D p).H1
  inj : Function.Injective join
  equiv (a x) : join (t.path a x) = (Hom.res (wind a) (visit S p)).H1 (join x)
  finite : Finite (localAt D p).invariants

namespace Punt

variable {hs : E.Eligible p S} {k : ℕ} {t : Basin p}

variable (P : Punt hs k t)

def post : t.Xi →ₗ[Λ p] Here P.D :=
  (sing P.D hs.mem).comp P.join

lemma post_path (a x) : P.post (t.path a x) = Here.map (P.wind a) (P.post x) := by
  rw [post, LinearMap.comp_apply, P.equiv, sing_map]
  rfl

variable (m : Measure t k)

def sel : Submodule (Λ p) P.D.H1 :=
  (m.U.map P.post).comap (hear P.D)

lemma stable (a) : P.sel m ≤ (P.sel m).comap (Hom.H1 (P.wind a)) := by
  rintro y ⟨x,hx,e⟩
  exact ⟨_, m.stable a x hx, by rw [hear_map, post_path, e]⟩

def action : Winds p (P.sel m) where
  toFun a := (Hom.H1 (P.wind a)).restrict (P.stable m a)
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change Hom.H1 (P.wind 1) x = x
    rw [map_one]
    change Hom.H1 (𝟙 P.D) _ = _
    rw [Hom.H1_id]; rfl
  map_mul' a b := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change Hom.H1 (P.wind (a*b)) x = Hom.H1 (P.wind a) (Hom.H1 (P.wind b) x)
    rw [map_mul]
    exact DFunLike.congr_fun (Hom.H1_comp (P.wind b) (P.wind a)) x.val

lemma coe_action (a) (x : P.sel m) :
    (P.action m a x : P.D.H1) = Hom.H1 (P.wind a) x := rfl

/-- Selmer presentation candidate. -/
def records : Book p where
  S := P.sel m
  s := P.action m

open scoped LocalNorm in
/-- The local cup rule on a proposed interpolation character. -/
def Agrees (chip : t.Ch) (z : (Crew hs k).Z1) : Prop :=
  ∀ (K : Common.Port p) (x : (localAt P.D p).Z1) (y : t.Xi), H1.mk x = P.join y →
    ∀ (r : ℕ) (a : GalAbs K → GalAbs K → ZMod (p.val ^ r)),
      (∀ g h, QModZ.ofZMod _ (a g h) = P.duet.pair (x (GalAbs.restrict K.enter g))
        (P.M.absGal.ρ (K.res g) (P.hoist (z (GalS.proj ℚ S (K.res h)))))) →
      Module.finrank ℚ_[p] K • chip y =
        @Br.talk K (inferInstance : NontriviallyNormedField K) K.emb (p.val ^ r) inferInstance a

end Punt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
