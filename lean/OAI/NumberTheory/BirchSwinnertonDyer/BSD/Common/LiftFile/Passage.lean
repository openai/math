module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.FiniteRead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Special

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped LocalNorm
open BSDSpec.Conductor IsLocalRing
open MarkDivision Function FrameGrid

namespace LiftFile

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {r n : ℕ}
variable (C : LiftFile A.toGS r) (q : Nat.Primes)

abbrev Cloud := AlgebraicClosure ℚ_[q]
abbrev O := LocalInt (Cloud q)
abbrev Mist := LocalRes (Cloud q)
abbrev inflect := algebraMap ℚ_[q] (Cloud q)
abbrev unbend := (ratPlace q).prolong.toRingHom
abbrev pad := algebraMap (LocalInt ℚ_[q]) (O q)
abbrev pad' := algebraMap (LocalRes ℚ_[q]) (Mist q)
abbrev inclO := algebraMap (O q) (Cloud q)
abbrev fall := residue (O q)

abbrev airMap := (inflect q).comp (adic q)
abbrev air := C.M.atSeat C.marks (airMap q)
abbrev land := C.ground q (pad q)
abbrev seaMap := (pad' q).comp (reduce q)
abbrev sea := C.ground q (seaMap q)

abbrev localArrow : C.sky.Arrow (C.air q) :=
  C.M.stepSeat C.marks (unbend q) (Subsingleton.elim _ _)

lemma up_square : (inclO q).comp (pad q) = (inflect q).comp (frac q) :=
  RingHom.ext fun _ => rfl

abbrev up : (C.land q).Arrow (C.air q) :=
  C.promote q _ _ _ (up_square q)

abbrev down : (C.land q).Arrow (C.sea q) :=
  (C.sheet q).L.stepSeat _ (fall q) (RingHom.ext fun _ => rfl)

abbrev wind := (ratPlace q).arithFrob

abbrev airσ := (localFrob ℚ_[q]).toAlgHom.toRingHom

abbrev airF : (C.air q).Arrow (C.air q) :=
  C.M.stepSeat _ (airσ q) (Subsingleton.elim _ _)

abbrev landσ : O q →+* O q :=
  MulSemiringAction.toRingHom _ _ (localFrob ℚ_[q])

lemma land_square : (landσ q).comp (pad q) = pad q :=
  RingHom.ext fun x => Subtype.ext ((localFrob ℚ_[q]).commutes x.val)

abbrev landF : (C.land q).Arrow (C.land q) :=
  (C.sheet q).L.stepSeat _ _ (land_square q)

abbrev seaF : (C.sea q).Arrow (C.sea q) :=
  (C.sheet q).L.frobSeat _ (reduce q) (pad' q)

lemma local_comm (x) :
    (C.localArrow q).points ((C.rot (wind q)).points x) =
      (C.airF q).points ((C.localArrow q).points x) :=
  C.M.step_comm _ (unbend q) _ _ _ _ _ (RingHom.ext fun z =>
    (Place.finite (ratPlace q)).loc_apply (localFrob ℚ_[q]) z) x

lemma up_comm (x) :
    (C.up q).points ((C.landF q).points x) =
      (C.airF q).points ((C.up q).points x) :=
  C.promote_comm q _ _ _ (up_square q) _ (land_square q)
    (airσ q) (localFrob ℚ_[q]).toAlgHom.comp_algebraMap (RingHom.ext fun _ => rfl) _

lemma down_comm (x) :
    (C.down q).points ((C.landF q).points x) =
      (C.seaF q).points ((C.down q).points x) := by
  refine (C.sheet q).L.step_comm _ (fall q) _ _ _ (qfrob (pad' q)) _ (RingHom.ext fun z => ?_) _
  change (localFrob ℚ_[q]) • fall q z = qfrob (pad' q) _
  rw [qfrob_apply]
  exact (isLocalArithFrob_iff_residue ..).mp (localFrob_spec _) _

lemma packed_air (n : ℕ) [NeZero n] : (C.air q).Packed n A.dim :=
  C.M.packed _ n

lemma local_bijective (n : ℕ) [NeZero n] : Bijective ((C.localArrow q).wmap n) := by
  have := (C.packed n).finite_W
  have := (C.packed_air q n).finite_W
  rw [Nat.bijective_iff_injective_and_card,(C.packed n).card_W,(C.packed_air q n).card_W]
  refine ⟨send_injective _ _ _ ((C.localArrow q).points_injective ?_ ?_),rfl⟩
  · exact fun _ _ h => Units.ext ((unbend q).injective (congrArg Units.val h))
  · exact A.map_injective_ff (ff_field (unbend q)) _

variable {C q}

lemma place_good (h : C.Good q) : A.GoodAt (ratPlace q) := by
  have := h.proper
  exact ((A.bc (adic q)).special_link (C.sheet q).G).2.2.1 h.av

lemma adic_bijective (h : C.Good q) : Bijective (C.sheet q).G.points := by
  have := h.proper
  exact ((A.bc (adic q)).special_link (C.sheet q).G).1

lemma up_bijective (h : C.Good q) (n : ℕ) [NeZero n] : Bijective ((C.up q).wmap n) := by
  have := h.proper
  refine (C.up q).wmap_bijective ((C.sheet q).L.seat_base _) ?_ ?_ ?_
  · exact fun _ _ e => Units.ext (Subtype.ext (congrArg Units.val e))
  · exact ((GS.isIso_iff_app _).mp (C.sheet q).iso (inflect q)).comp
      ((C.sheet q).G.scheme.map_bijective_valuation (up_square q))
  · rintro x ⟨b,hb⟩
    have hx : ‖x.val‖ = 1 := by
      apply pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n) |>.mp
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← hb,one_pow]
      exact LocalInt.isUnit_iff.mp b.isUnit
    have hu : IsUnit (⟨x,hx.le⟩ : O q) := LocalInt.isUnit_iff.mpr hx
    exact ⟨hu.unit,Units.ext rfl⟩

lemma packed_sea (h : C.Good q) (hn : (n : Mist q) ≠ 0) : (C.sea q).Packed n A.dim := by
  have := h.proper
  have := h.av
  have e := ((A.bc (adic q)).special_link (C.sheet q).G).2.1.trans (A.dim_bc _)
  rw [← e]
  have : NeZero (n : Mist q) := ⟨hn⟩
  exact ((C.sheet q).L.bc (reduce q)).packed (f := pad' q) _ _

abbrev seaGlass (C : LiftFile A.toGS r) (q : Nat.Primes) := C.glass q (seaMap q)
abbrev airMirror (C : LiftFile A.toGS r) (q : Nat.Primes) := C.mirror (airMap q)

def Above (w : C.sky.GroupW n) (x : (C.land q).GroupW n) : Prop :=
  (C.localArrow q).wmap n w = (C.up q).wmap n x

variable [NeZero n]

lemma above_pair {w z : C.sky.GroupW n} {x y : (C.land q).GroupW n}
    (a : Above w x) (b : Above z y) :
    microRes q (C.logPair w z) =
      ((C.seaGlass q).pair ((C.down q).wmap n x) ((C.down q).wmap n y)).toMul.val := by
  rw [← (C.down q).map_pair (C.glass q (pad q)) (C.seaGlass q)
    (fun _ => ((C.under q).naturality _ _ _).symm)]
  change fall q (microInt q _) = fall q _
  apply congrArg (fall q)
  apply Subtype.ext
  change (unbend q) (micro ℚ (C.logPair w z)) = _
  rw [C.micro_logPair]
  have h₁ := (C.localArrow q).map_pair C.skyMirror (C.airMirror q)
    (fun _ => (C.swap.naturality _ _ _).symm) w z
  have h₂ := (C.up q).map_pair (C.glass q (pad q)) (C.airMirror q)
    (C.promote_reflect q _ _ _ (up_square q)) x y
  unfold Above at a b
  rw [a,b] at h₁
  exact congrArg Units.val (h₁.trans h₂.symm)

namespace Displays

variable (D : C.Displays n P)

include D

lemma down_bijective (h : C.Good q) (ht : ¬ q.val ∣ n) : Bijective ((C.down q).wmap n) := by
  have hp : CharP (Mist q) q.val := charP_localRes _ _
  have hs := packed_sea h ((CharP.cast_eq_zero_iff (Mist q) _ n).not.mpr ht)
  have := hs.finite_W
  have := (C.packed_air q n).finite_W
  have : Finite ((C.land q).GroupW n) := Finite.of_injective _ (up_bijective h n).injective
  rw [Nat.bijective_iff_injective_and_card, hs.card_W,
      Nat.card_congr (Equiv.ofBijective _ (up_bijective h n)), (C.packed_air q n).card_W,
      and_iff_left rfl, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w,a⟩ := (C.local_bijective q n).surjective ((C.up q).wmap n x)
  have : w = 0 := by
    apply D.perfect
    intro z
    obtain ⟨y,b⟩ := (up_bijective h n).surjective ((C.localArrow q).wmap n z)
    have t : C.logPair w z = 0 :=
      microRes_injective q ht (by rw [above_pair a b.symm,hx,microRes_zero]; simp)
    apply Additive.toMul.injective
    rw [← C.micro_logPair,t,micro_zero]
    rfl
  exact (up_bijective h n).injective (by rw [← a,this,map_zero,map_zero])

lemma pass (h : C.Good q) (ht : ¬ q.val ∣ n) (hf : cycMod ℚ n (wind q) = 1) :
    C.Pass q n ↔ D.profile.Wins (wind q) := by
  have := h.av
  have hp : CharP (Mist q) q.val := charP_localRes _ _
  have : NeZero (n : Mist q) := ⟨(CharP.cast_eq_zero_iff _ _ n).not.mpr ht⟩
  calc
    _ ↔ Surjective ((C.seaF q).motion n) :=
      (C.sheet q).L.gen_iff (C.integral q) (reduce q) (pad' q) n
    _ ↔ Surjective ((C.landF q).motion n) :=
      ((C.down q).motion_onto _ _ (C.down_comm q) (D.down_bijective h ht)).symm
    _ ↔ Surjective ((C.airF q).motion n) :=
      (C.up q).motion_onto _ _ (C.up_comm q) (up_bijective h n)
    _ ↔ Surjective ((C.rot (wind q)).motion n) :=
      ((C.localArrow q).motion_onto _ _ (C.local_comm q) (C.local_bijective q n)).symm
    _ ↔ _ := (D.exhibit.wins_iff hf).symm

end Displays
end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
