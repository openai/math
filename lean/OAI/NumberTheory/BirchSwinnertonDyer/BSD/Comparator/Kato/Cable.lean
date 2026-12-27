module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Branch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal.Limit

/-!
# Cutting down to a branch

Transfers in H¹ from the full tower to branch Galois cohomology,
and in H² to its minimal submodule, with reverse maps up to
twice the idempotent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common P6 Patch Brand Length Function _root_.CategoryTheory CategoryTheory
open BSDSpec.Kato (Shelf)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-- Two-way coefficient maps. -/
structure Cable (T : Split p) (τ : Branch p)
    (M : CRep T.Ω Γ) (N : CRep (Λ p) Γ) where
  down : Wire M N
  up : Wire N M
  semi (r v) : down.add (r • v) = T.cut τ r • down.add v
  left : up.comp down = Wire.scale (T.coin τ)
  right : down.comp up = Wire.scale (2 : Λ p)

namespace Cable
variable {T : Split p} {τ : Branch p}
    {M : CRep T.Ω Γ} {N : CRep (Λ p) Γ}
    {X Y : Type} [AddCommGroup X] [Module T.Ω X] [AddCommGroup Y] [Module (Λ p) Y]
    (D : Cable T τ M N)

def panel (C : Panel p M X) (C' : Panel p N Y) : T.Landing τ X Y where
  f := {
    __ := C.map C' D.down
    map_smul' r x := C.map_smul' C' _ _ _ (D.semi r) x }
  ker x h := by
    rw [← C.map_scale, ← D.left, ← Panel.map_comp C C']
    change C.map C' D.down x = 0 at h
    rw [h, map_zero]
  lift y := ⟨C'.map C D.up y, by rw [← C'.map_scale, ← D.right, ← Panel.map_comp C' C]; rfl⟩

variable {s : Shelf p} {sp : M.Spool} {sq : N.Spool}
    [CompactSpace M] [CompactSpace N]

def coil (C : Coil s sp 2 X) (C' : Coil s sq 2 Y) : T.Landing τ X Y where
  f := {
    __ := C.map C' D.down
    map_smul' r x := C.map_smul C' _ _ _ (D.semi r) x }
  ker x h := by
    rw [← C.map_scale, ← D.left, ← Coil.map_comp C C']
    change C.map C' D.down x = 0 at h
    rw [h, map_zero]
  lift y := ⟨C'.map C D.up y, by rw [← C'.map_scale, ← D.right, ← Coil.map_comp C' C]; rfl⟩

end Cable

variable {E : EC ℚ} {S : Finset Primes}

/-- An arbitrary stable sublattice. -/
def keel (L : Berth (E.cof.act p)) : Lattice p E.cofShape where
  ρ := L.action
  cont := by
    obtain ⟨_,hs⟩ := E.exists_eligible p
    exact (L.ready hs.ready).continuous

abbrev standard (E : EC ℚ) (p : Primes) :=
  Berth.standard (E.cof.act p)

abbrev tate (E : EC ℚ) (p : Primes) := keel (standard E p)

def board (L : Berth (E.cof.act p)) : (keel L).Hom (tate E p) :=
  ⟨L.mat,L.comm⟩

section
variable (T : Split p) (hs : E.Eligible p S) (τ : Branch p) (L : Berth (E.cof.act p))

lemma cut_twist (g i j) :
    T.cut τ ((keel L).twist T.toTower g i j) = (L.float τ).action g i j := by
  change T.cut τ ((T.ψ (cyc ℚ p g)).val * algebraMap ℤ_[p] _ (L.action g i j)) = _
  rw [map_mul, T.cut_ψ, AlgHom.commutes]
  rfl

/-- Coefficient maps cut and fold. -/
def cable : Cable T τ ((keel L).full T.toTower) (Mates hs τ L).absGal where
  down := {
    add := AddMonoidHom.pi fun i => (T.cut τ).toRingHom.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)
    cont := continuous_pi fun i => (T.continuous_cut τ).comp (continuous_apply i)
    comm g x := funext fun i => by
      change T.cut τ (∑ j, (keel L).twist T.toTower g i j * x j) =
        ∑ j, (L.float τ).action g i j * T.cut τ (x j)
      simp only [map_sum, map_mul, cut_twist] }
  up := {
    add := AddMonoidHom.pi fun i => (T.fold τ).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)
    cont := continuous_pi fun i => (T.continuous_fold τ).comp (continuous_apply i)
    comm g x := funext fun i => by
      change T.fold τ (∑ j, (L.float τ).action g i j * x j) =
        ∑ j, (keel L).twist T.toTower g i j * T.fold τ (x j)
      simp only [map_sum, ← cut_twist T, T.fold_mul] }
  semi r x := funext fun i => map_mul (T.cut τ) r (x i)
  left := Wire.ext fun x => funext fun i => T.fold_cut τ (x i)
  right := Wire.ext fun x => funext fun i => T.cut_fold τ (x i)

lemma cable_board (x) :
    (cable T hs τ (standard E p)).down.add ((board L).full T.toTower x) =
      (passage hs τ L).absGal ((cable T hs τ L).down.add x) := by
  funext i
  change T.cut τ (∑ j, algebraMap _ _ (L.mat i j) * x j) =
    ∑ j, algebraMap _ _ (L.mat i j) * T.cut τ (x j)
  simp only [map_sum, map_mul, AlgHom.commutes]

end

/-- Setup for the translation of lengths. -/
structure Harbor (E : EC ℚ) (p : Primes) where
  T : Split p
  s : Shelf p
  r : Cabinet.Reading T.Ω s
  localRead : Cabinet.Reading (Λ p) s

namespace Harbor
variable (h : Harbor E p)

abbrev one (L : Berth (E.cof.act p)) :=
  (keel L).one h.T.toTower h.r

abbrev two (L : Berth (E.cof.act p)) :=
  (keel L).two h.T.toTower h.s

abbrev base := h.one (standard E p)

abbrev comap (L : Berth (E.cof.act p)) :
    (h.one L).H →ₗ[h.T.Ω] h.base.H :=
  (board L).linear h.T.toTower h.r

variable (hs : E.Eligible p S) (τ : Branch p) (L : Berth (E.cof.act p))

def landing : h.T.Landing τ (h.one L).H (Mates hs τ L).H1 :=
  (cable h.T hs τ L).panel ((keel L).panel h.T.toTower h.r) (mates hs τ L)

abbrev shore : h.T.Landing τ h.base.H (Crew hs τ).H1 :=
  h.landing hs τ (standard E p)

lemma land_cls (z) : (h.landing hs τ L).f ((h.one L).classOf z) =
    (mates hs τ L).cls ((cable h.T hs τ L).down.call z) :=
  Panel.map_cls ((keel L).panel h.T.toTower h.r) (mates hs τ L) (cable h.T hs τ L).down z

lemma comap_cls (z) : h.comap L ((h.one L).classOf z) =
    h.base.classOf (callL ((board L).full h.T.toTower) z) :=
  Panel.map_cls ((keel L).panel h.T.toTower h.r) _ _ z

/-- Cut and fold on cocycles. -/
def lower : h.base.Z →+ crewCalls hs τ :=
  (cable h.T hs τ (standard E p)).down.call

def raise : crewCalls hs τ →+ h.base.Z :=
  (cable h.T hs τ (standard E p)).up.call

lemma lower_apply (z g i) : (h.lower hs τ z).val g i = h.T.cut τ (z.val g i) := rfl

lemma raise_apply (z g i) : (h.raise hs τ z).val g i = h.T.fold τ (z.val g i) := rfl

lemma lower_vanish (z g) (hz : z.val g = 0) :
    (h.lower hs τ z).val g = 0 := by
  funext
  rw [lower_apply, hz, Pi.zero_apply, map_zero]
  rfl

lemma shore_cls (z) : (h.shore hs τ).f (h.base.classOf z) =
    (crew hs τ).cls (h.lower hs τ z) :=
  h.land_cls hs τ (standard E p) z

lemma square (x) :
    (h.shore hs τ).f (h.comap L x) =
      (passage hs τ L).H1 ((h.landing hs τ L).f x) := by
  obtain ⟨z,rfl⟩ := (h.one L).onto x
  rw [comap_cls, shore_cls, land_cls, passage_cls]
  exact congrArg _ (Subtype.ext (funext fun _ => cable_board ..))

/-- Transfer in H² uses the comparison with minimal cohomology. -/
lemma depth : Nonempty (h.T.Landing τ (h.two L).H (minimal p (Mates hs τ L))) := by
  let sp := (Mates hs τ L).layerSpool
  obtain ⟨f,hf⟩ := Minimal.etLimit sp hs.mem (unramMates hs τ L) h.s h.localRead
  let C : Coil h.s (sp.res (GalS.proj ℚ S)) 2 (minimal p (Mates hs τ L)) := ⟨f,hf⟩
  exact ⟨(cable h.T hs τ L).coil ((keel L).coil h.T.toTower h.s 2) C⟩

lemma shore_scale (a : ℤ_[p]) (x) :
    (h.shore hs τ).f (algebraMap _ h.T.Ω a • x) =
      algebraMap _ (Λ p) a • (h.shore hs τ).f x := by
  rw [LinearMap.map_smulₛₗ]
  exact congrArg (· • (h.shore hs τ).f x) ((h.T.cut τ).commutes a)

/-- Vanishing after inverting p can be detected on branches. -/
lemma detect (x : h.base.H)
    (hx : ∀ τ, ∃ d : ℤ_[p], d ≠ 0 ∧ algebraMap _ (Λ p) d • (h.shore hs τ).f x = 0) :
    ∃ d : ℤ_[p], d ≠ 0 ∧ algebraMap _ h.T.Ω d • x = 0 := by
  choose d hd he using hx
  have hd' : ∏ τ, d τ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun τ _ => hd τ)
  refine ⟨_,mul_ne_zero two_ne_zero hd',?_⟩
  rw [map_mul, map_ofNat, mul_smul, ← h.T.sum_coin, Finset.sum_smul]
  refine Finset.sum_eq_zero fun τ hτ => (h.shore hs τ).ker _ ?_
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem d hτ
  rw [shore_scale, hr, mul_comm, map_mul, mul_smul, he, smul_zero]

end Harbor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
