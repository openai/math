module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ActorWorld
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Calibrated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.GaloisZip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ZipSmall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Deligne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Fleet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs

/-!
# Distinguished actors and small model
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open ExtQ Mesh QP Filter Function
open scoped Common.Analytic

/-! ## Extending scalars on a Zip -/

section Extend

private theorem bridge {A B : Type} [CommRing A] [CommRing B]
    {X Y Z : DG} [Module A X] [Module B Y] [Module B Z] [Y.Linear B] [Z.Linear B]
    {σ : A →+* B} {f : X.Hom Y} {g : X.Hom Z} (hf : f.BC σ) (hg : g.BC σ) :
    ∃ u : Y.Hom Z, u.Linear B ∧ Bijective u ∧ ∀ x, u (f x) = g x := by
  let l := hf.equiv hg
  have e (x) : l (f x) = g x := hf.equiv_apply hg x
  refine ⟨⟨l.toLinearMap.toAddMonoidHom,
    DG.ofDeg_zero.mpr (DG.Graded.of_part ?_), ?_⟩, l.map_smul, l.bijective, e⟩
  · change ∀ i x, Z.part i (l x) = l (Y.part i x)
    intro i
    refine hf.gen ?_ ?_
    · simp [e]
    · intro x y a b; simp [a,b]
  · change ∀ x, Z.d (l x) = l (Y.d x)
    refine hf.gen ?_ ?_
    · simp [e]
    · intro x y a b; simp [a,b]

variable {R : Type} [CommRing R] {s t : R →+* ℂ} {A : Type} [Field A]

/-- Extend semilinear transport to linear complex transport:
use a different coefficient map at each end. -/
private theorem extend_zip (z : Zip s t A (pure ())) (σ τ : A →+* ℂ)
    (h : τ.comp (z.auto ()).toRingHom = σ) :
    ∃ w : Zip s t ℂ (pure ()), w.auto () = RingEquiv.refl ℂ ∧
      ∀ D x, w.move D () ((D.pt s).extB σ x) =
        (D.pt t).extB τ (z.move D () x) := by
  have fs (D : Dia (QP R)) : ((D.pt s).extB σ).BC σ :=
    (Et.ft D s).extB_bc σ (field_flat σ)
  have gt (D : Dia (QP R)) : (((D.pt t).extB τ).comp (z.move D ())).BC σ := by
    rw [← h]
    exact ((Et.ft D t).extB_bc τ (field_flat τ)).comp (IsBC.of_bijective
      (z.auto _).surjective (eventually_pure.mp (z.semi D)).sl (z.bij D))
  choose u lin bij cmp using fun D => bridge (fs D) (gt D)
  change ∀ D x, u D ((D.pt s).extB σ x) = (D.pt t).extB τ (z.move D () x) at cmp
  refine ⟨⟨fun D _ => u D, fun _ => .refl _, lin, bij, ?_, ?_⟩, rfl, cmp⟩
  · intro D E n f
    refine eventually_pure.mpr ((fs E).gen ?_ ?_)
    · intro a x
      rw [((f.pt s).B_linear ℂ ℂ).map_smul, (lin _).map_smul, (lin _).map_smul,
        ((f.pt t).B_linear ℂ ℂ).map_smul, ← Dia.extB_B, cmp, cmp,
        eventually_pure.mp (z.natural f), Dia.extB_B]
    · intro x y a b; simp [a,b]
  · intro D E
    refine eventually_pure.mpr ((fs D).gen (fun a x => (fs E).gen ?_ ?_) ?_)
    · intro b y
      simp only [Dia.cupAlong_smul_left, Dia.cupAlong_smul_right, (lin _).map_smul]
      rw [← Dia.extB_cupAlong, cmp, cmp, cmp, eventually_pure.mp (z.cupping D E),
        Dia.extB_cupAlong]
    · intro v w c d; simp [c, d, -Dia.cupAlong_smul_left]
    · intro v w c d y; simp [c,d]

private theorem mark_extB (s : R →+* ℂ) (σ : A →+* ℂ) :
    ((Dia.of (gm R)).pt s).extB σ ((gmMark s).winding A) =
      (gmMark s).winding ℂ :=
  (gmMark s).bCoeff_winding σ

end Extend

local notation "e" => RingHom.id Qbar

private theorem extend_actor {A : Type} [Field A] [CharZero A]
    (g : GalAbs ℚ) (w : ℂˣ) (z : Zip (arch e) (arch (placeAlg g)) A (pure ()))
    {m} (good : z.Good m)
    (σ τ : A →+* ℂ) (h : τ.comp (z.auto ()).toRingHom = σ) (hw : τ (m ()) = (w : ℂ)⁻¹) :
    ∃ a : OpenActor g w,
      ∀ D x, a.z.move D () ((D.pt (arch e)).inflate ℂ (changeV σ x)) =
        (D.pt (arch (placeAlg g))).extB τ (z.move D () ((D.pt (arch e)).inflate A x)) := by
  obtain ⟨y,ya,c⟩ := extend_zip z σ τ h
  have mark : y.abs (gm Qbar) () ((gmMark _).winding ℂ) =
      (w : ℂ)⁻¹ • (gmMark (arch (placeAlg g))).winding ℂ := by
    conv_lhs => rw [← mark_extB _ σ]
    erw [Zip.abs, c, ← Zip.abs, eventually_pure.mp good.mark,
      Dia.extB_smul, mark_extB, hw]
  exact ⟨⟨y, ya, mark⟩, fun D x => by rw [Dia.inflate_changeV]; exact c D _⟩

/-! ## Galois and de Rham actors -/

private theorem exists_gal (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    ∃ a : OpenActor g (galWave ℓ g), a.IsGal ℓ g := by
  have good := galGood e qbarComplex.toRingHom
    (qbarComplex.toRingHom.comp g.toAlgHom.toRingHom) ℚ_[ℓ.val]
  rw [swapGal_qbar] at good
  have hw : padArch ℓ (((cycl ℚ_[ℓ.val] g)⁻¹).val) = (galWave ℓ g : ℂ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, cycl_padic, cycl_padicInt]; rfl
  obtain ⟨a,c⟩ := extend_actor g _ _ good (padArch ℓ) (padArch ℓ) rfl hw
  refine ⟨a, fun D x => ?_⟩
  induction x using induction_changeV (padArch ℓ) with
  | changeV =>
    erw [c, changeL_changeV, Dia.inflate_changeV, Dia.inflate_taxi, Dia.leg_rfl]
    rfl
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
  | smul _ _ ih => rw [map_smul, (a.linear D).map_smul, ih, map_smul, map_smul]

open Rzn in
private theorem exists_dr (σ : AlgAut) (w : ℂˣ) (hw : (w : ℂ) = σ tpi / tpi) :
    ∃ a : OpenActor 1 w, a.IsDR σ := by
  obtain ⟨p⟩ := (calibrated e).d σ
  obtain ⟨a,c⟩ := extend_actor 1 w p.z p.good σ.ring (.id ℂ)
    (by rw [p.auto]; rfl) (by rw [hw, inv_div]; rfl)
  refine ⟨a, fun D x => ?_⟩
  rw [c, Dia.extB_id]
  exact (eventually_pure.mp (p.cmp D) x).symm

/-! ## Hodge actors

As in `hodgeZip`, also including the weight parity pulse.
-/

private def pulseMap {A : DG} [Module ℂ A] [A.Linear ℂ] {M : A.MH}
    (h : M.Good) (p : Pulse) : A.Hom A where
  toAddMonoidHom := (M.hodge.pulse p).toAddMonoidHom
  map_deg := DG.ofDeg_zero.mpr (DG.Graded.of_part fun i x =>
    Hodge.Filtered.pulse (f := A.partLinear ℂ i) (M.into_part i) h h p x)
  d_map x := Hodge.Filtered.pulse (f := A.dLinear ℂ) M.into_d h h p x

private def pulseZip (s : Qbar →+* ℂ) (p : Pulse) : Zip s s ℂ (pure ()) where
  move D _ := pulseMap (D.MH_good s) p
  auto _ := .refl _
  semi D := map_smul ((D.MHS s).pulse p)
  bij D := (D.MH_good s).pulse_bijective p
  natural {D E} _ f := eventually_pure.mpr fun x =>
    (Hodge.Filtered.pulse (f := ((f.pt s).B_linear ℂ ℂ).map) (f.MH_pull s)
      (E.MH_good s) (D.MH_good s) p x).symm
  cupping D E := eventually_pure.mpr fun x y =>
    (Hodge.Product.pulse (f := (D.ptCup_bilinear E s ℂ).map) (D.MH_product E s)
      (D.MH_good s) (E.MH_good s) ((D.tensor E).MH_good s) p x y).symm

open Hodge in
private theorem pulse_line {V : Type} [AddCommGroup V] [Module ℂ V]
    {H : Hodge V} (h : H.Good) {x : V} (w : x ∈ H.W 2)
    (f : x ∈ H.F 1) (g : x ∈ H.G 1) (p : Pulse) :
    H.pulse p x = (p.wave : ℂ)⁻¹ • x := by
  cases p
  · rw [show (Pulse.F.wave : ℂ)⁻¹ = 6 by simp [Pulse.wave]]
    exact h.dial_line w f g false
  · rw [show (Pulse.G.wave : ℂ)⁻¹ = 6 by simp [Pulse.wave]]
    exact h.dial_line w f g true
  · rw [show (Pulse.parity.wave : ℂ)⁻¹ = parity 2 1 by norm_num [Pulse.wave, parity]]
    have m : Allowed 2 1 2 1 := by unfold Allowed; norm_num
    exact h.on_piece _ ⟨w, f, mem_side m w g⟩

private theorem exists_pulse (p : Pulse) :
    ∃ a : OpenActor 1 p.wave, a.IsPulse p := by
  obtain ⟨w,f,g⟩ := MH_winding_core (arch e)
  refine ⟨⟨pulseZip (arch e) p, rfl,
    pulse_line ((gm Qbar).MH_good _) w f g p⟩, fun D x => ?_⟩
  have j : (D.realize e).H.Filtered (D.MHS (arch e)) ((D.pt (arch e)).inflate ℂ) := by
    rw [D.realize_H_eq]
    exact ⟨fun _ _ t => t, fun _ _ t => t, fun _ _ t => t⟩
  exact (j.pulse (D.realize e).good (D.MH_good _) p x).symm

/-! ## Small model -/

private theorem actor_small (g) (w) : Small.{0} (OpenActor g w) := by
  have := Zip.small (arch e) (arch (placeAlg g)) ℂ
  exact small_of_injective (f := OpenActor.z) (fun _ _ => OpenActor.ext)

public structure ActorModel (d : AlgAut → ℂˣ) where
  code : GalAbs ℚ → ℂˣ → Type
  pulse (p : Pulse) : code 1 p.wave
  gal (ℓ : Nat.Primes) (g : GalAbs ℚ) : code g (galWave ℓ g)
  dr (σ : AlgAut) : code 1 (d σ)
  table : ActorView d code pulse gal dr

open Rzn in
public noncomputable opaque actorModel (d : AlgAut → ℂˣ)
    (hw : ∀ σ, (d σ : ℂ) = σ tpi / tpi) : ActorModel d := by
  have := actor_small
  let s (g w) := equivShrink.{0} (OpenActor g w)
  exact
    { code := fun g w => Shrink (OpenActor g w)
      pulse := fun p => s _ _ (exists_pulse p).choose
      gal := fun ℓ g => s _ _ (exists_gal ℓ g).choose
      dr := fun σ => s _ _ (exists_dr σ _ (hw σ)).choose
      table :=
        { view := (s _ _).symm
          pulse := fun p => by simpa using (exists_pulse p).choose_spec
          gal := fun ℓ g => by simpa using (exists_gal ℓ g).choose_spec
          dr := fun σ => by simpa using (exists_dr σ _ (hw σ)).choose_spec } }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
