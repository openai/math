module

public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Reducing product coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.Ultra

open Filter Function

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Z (ℓ : ℕ) [Fact ℓ.Prime] := ULift.{1} ℤ_[ℓ]
abbrev R (ℓ n : ℕ) := ULift.{1} (ZMod (ℓ^(n+1)))
abbrev P (ℓ : ℕ) := ∀ n, R ℓ n

abbrev u : Ultrafilter ℕ := Ultrafilter.of atTop

lemma large (m : ℕ) : ∀ᶠ n in (u : Filter ℕ), m ≤ n :=
  (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)

structure Family (S : Type*) (T : Type*) [Ring S] [Ring T] where
  start : ℕ
  map (n : ℕ) : start ≤ n → S →+* T

namespace Family

variable {S T : Type*} [Ring S] [Ring T] [Finite T] (F : Family S T)

lemma exists_eq (s : S) :
    ∃ t, ∀ᶠ n in (u : Filter ℕ), ∀ h, F.map n h s = t :=
  Ultrafilter.eventually_exists_iff.mp ((large F.start).mono fun n h => ⟨F.map n h s,fun _ => rfl⟩)

def get (s) := (F.exists_eq s).choose

lemma get_spec (s) : ∀ᶠ n in (u : Filter ℕ), ∀ h, F.map n h s = F.get s :=
  (F.exists_eq s).choose_spec

lemma get_eq (s) (t) (h : ∀ᶠ n in (u : Filter ℕ), ∀ h, F.map n h s = t) : F.get s = t := by
  obtain ⟨n,l,e,e'⟩ := ((large F.start).and ((F.get_spec s).and h)).exists
  exact (e l).symm.trans (e' l)

def lim : S →+* T where
  toFun := F.get
  map_zero' := F.get_eq _ _ (.of_forall fun _ _ => map_zero _)
  map_one' := F.get_eq _ _ (.of_forall fun _ _ => map_one _)
  map_add' x y := F.get_eq _ _ (((F.get_spec x).and (F.get_spec y)).mono
    fun _ e _ => by rw [map_add,e.1,e.2])
  map_mul' x y := F.get_eq _ _ (((F.get_spec x).and (F.get_spec y)).mono
    fun _ e _ => by rw [map_mul,e.1,e.2])

end Family

def cast {m n} (h : m ≤ n) : ZMod (ℓ^n) →+* ZMod (ℓ^m) :=
  ZMod.castHom (pow_dvd_pow ℓ h) _

omit [Fact ℓ.Prime] in
lemma cast_cast {m n k} (h : m ≤ n) (j : n ≤ k) (x : ZMod (ℓ^k)) :
    cast h (cast j x) = cast (h.trans j) x :=
  DFunLike.congr_fun (show (cast (ℓ := ℓ) h).comp (cast j) = _ from Subsingleton.elim ..) x

def family (m) : Family (P ℓ) (ZMod (ℓ^m)) where
  start := m
  map n h := (cast (Nat.le_succ_of_le h)).comp (ULift.ringEquiv.toRingHom.comp (Pi.evalRingHom _ n))

lemma compat (m k : ℕ) (h : m ≤ k) :
    (cast h).comp (family k).lim = (family (ℓ := ℓ) m).lim := by
  ext x
  change cast h ((family k).get x) = (family m).get x
  obtain ⟨n,l,e,e'⟩ := ((large k).and (((family k).get_spec x).and ((family m).get_spec x))).exists
  rw [← e l,← e' (h.trans l)]
  exact cast_cast h (Nat.le_succ_of_le l) _

def ultralimit : P ℓ →+* Z ℓ :=
  ULift.ringEquiv.symm.toRingHom.comp
    (PadicInt.lift (f := fun m => (family m).lim) compat)

lemma spec (m) (x : P ℓ) :
    PadicInt.toZModPow m (ultralimit x).down = (family m).get x :=
  DFunLike.congr_fun (PadicInt.lift_spec (f := fun m => (family m).lim) compat m) x

def modPow (n) : Z ℓ →+* R ℓ n :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((PadicInt.toZModPow _).comp ULift.ringEquiv.toRingHom)

lemma retraction (x : Z ℓ) :
    ultralimit (fun n => modPow n x) = x := by
  apply ULift.ext
  refine PadicInt.ext_of_toZModPow.mp fun m => ?_
  rw [spec]
  exact (family m).get_eq _ _ (.of_forall fun n h =>
    PadicInt.cast_toZModPow _ _ (Nat.le_succ_of_le h) x.down)

def reduce (n) : R ℓ n →+* R ℓ 0 :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((cast (by omega)).comp ULift.ringEquiv.toRingHom)

abbrev P0 (ℓ : ℕ) := ℕ → R ℓ 0

def reduceAll : P ℓ →+* P0 ℓ :=
  RingHom.pi fun n => (reduce n).comp (Pi.evalRingHom _ n)

def projFamily : Family (P0 ℓ) (R ℓ 0) where
  start := 0
  map n _ := Pi.evalRingHom _ n

def lim0 : P0 ℓ →+* R ℓ 0 := projFamily.lim

lemma lim0_const (x : R ℓ 0) : lim0 (fun _ => x) = x :=
  projFamily.get_eq _ _ (.of_forall fun _ _ => rfl)

lemma mod_ultralimit (x : P ℓ) :
    modPow 0 (ultralimit x) = lim0 (reduceAll x) := by
  apply ULift.ext
  change PadicInt.toZModPow 1 (ultralimit x).down = (projFamily.get _).down
  rw [spec]
  exact (family 1).get_eq _ _ ((projFamily.get_spec (reduceAll x)).mono fun n e _ =>
    congrArg ULift.down (e (Nat.zero_le n)))

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.Ultra
