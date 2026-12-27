module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Format
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.ComparatorDensity

/-!
# Clopen conjugacy conditions, by linear and affine Frobenius
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set

open scoped Topology
local notation "G" => GalAbs ℚ

@[expose] def sat (s : Set G) : Set G :=
  {f | ∃ g, g * f * g⁻¹ ∈ s}

theorem sat_conj (s : Set G) (h f : G) :
    h*f*h⁻¹ ∈ sat s ↔ f ∈ sat s := by
  constructor
  · rintro ⟨g,hg⟩; exact ⟨g*h, by simpa [mul_assoc] using hg⟩
  · rintro ⟨g,hg⟩; exact ⟨g*h⁻¹, by simpa [mul_assoc] using hg⟩

variable (E : AV ℚ) (p : Nat.Primes)

@[expose] def split : Set G := {f | FixesMu p f}

@[expose] def byParts (σ : G) : Set G :=
  split p ∩ sat {f | E.AgreeParts p.val f σ}

@[expose] def byLinear (σ : G) : Set G :=
  split p ∩ sat {f | E.ρₙ p.val f = E.ρₙ p.val σ}

theorem split_conj (g f : G) :
    g*f*g⁻¹ ∈ split p ↔ f ∈ split p := by
  change cyclo _ _ _ = 1 ↔ cyclo _ _ _ = 1
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

theorem parts_conj (σ g f : G) :
    g*f*g⁻¹ ∈ byParts E p σ ↔ f ∈ byParts E p σ :=
  and_congr (split_conj ..) (sat_conj ..)

theorem linear_conj (σ g f : G) :
    g*f*g⁻¹ ∈ byLinear E p σ ↔ f ∈ byLinear E p σ :=
  and_congr (split_conj ..) (sat_conj ..)

theorem clopen_split : IsClopen (split p) := by
  let h := cycMod_open_ker ℚ p.val
  exact ⟨Subgroup.isClosed_of_isOpen _ h, h⟩

theorem clopen_sat {s : Set G} (hs : IsClopen s) : IsClopen (sat s) := by
  let f : G × G → G := fun x => x.1 * x.2 * x.1⁻¹
  have : sat s = Prod.snd '' (f ⁻¹' s) := by ext; simp [sat, f]
  rw [this]
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  exact ⟨isClosedMap_snd_of_compactSpace _ (hs.1.preimage hf),
    isOpenMap_snd _ (hs.2.preimage hf)⟩

theorem clopen_parts (σ) : IsClopen (byParts E p σ) := by
  apply (clopen_split _).inter
  apply clopen_sat
  have h : IsLocallyConstant (fun f => E.AgreeParts p.val f σ) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun f =>
      (E.eventually_agreeParts p.val f).mono fun _ e =>
        propext ⟨(e.symm.trans ·), (e.trans ·)⟩
  simpa using h.isClopen_fiber True

theorem clopen_linear (σ) : IsClopen (byLinear E p σ) :=
  (clopen_split _).inter <| clopen_sat <| (E.lc_ρₙ p.val).isClopen_fiber _

theorem sat_congr {s : Set G} (hs : ∀ f f', E.AgreeParts p.val f f' → (f ∈ s ↔ f' ∈ s))
    {f f'} (h : E.AgreeParts p.val f f') :
    f ∈ sat s ↔ f' ∈ sat s :=
  exists_congr fun _ => hs _ _ ((h.mul_left _).mul_right _)

theorem parts_congr (σ) {f f'} (h : E.AgreeParts p.val f f')
    (h' : f ∈ split p ↔ f' ∈ split p) :
    f ∈ byParts E p σ ↔ f' ∈ byParts E p σ :=
  and_congr h' (sat_congr E p (fun _ _ e => ⟨(e.symm.trans ·), (e.trans ·)⟩) h)

theorem linear_congr (σ) {f f'} (h : E.ρₙ p.val f = E.ρₙ p.val f')
    (h' : f ∈ split p ↔ f' ∈ split p) :
    f ∈ byLinear E p σ ↔ f' ∈ byLinear E p σ :=
  and_congr h' <| exists_congr fun g => by simp only [_root_.Set.mem_ofPred, map_mul, h]

variable {E p} {q : Nat.Primes}

private theorem fits {s : Set G} (hq : q ∈ eligible E.spec p)
    (hs : ∀ f f', E.AgreeParts p.val f f' → (f ∈ s ↔ f' ∈ s)) :
    (∃ τ, ArithFrob q τ ∧ τ ∈ s) ↔ (ratPlace q).arithFrob ∈ sat s := by
  constructor
  · rintro ⟨τ,hτ,ht⟩
    obtain ⟨g,i,hi,rfl⟩ := (arithFrob_iff ..).mp hτ
    refine ⟨g,(hs _ _ ?_).mp ht⟩
    have e := E.agreeParts_inertia p.val _ ((eligible_iff ..).mp hq).1
      (residue_ne_of_dvd _ hq.2) hi
    simpa using (((e.mul_right (ratPlace q).arithFrob).mul_left g).mul_right g⁻¹)
  · rintro ⟨g,hg⟩
    exact ⟨_, (arithFrob_iff ..).mpr
      ⟨g,1,(ratPlace q).inertia.one_mem,by rw [one_mul]⟩, hg⟩

theorem parts_fits (σ) :
    q ∈ parts E.spec p σ ↔ q ∈ eligible E.spec p ∧
    (ratPlace q).arithFrob ∈ byParts E p σ :=
  and_congr_right fun hq =>
    (fits (s := {f | E.AgreeParts p.val f σ}) hq
      (fun _ _ e => ⟨(e.symm.trans ·), (e.trans ·)⟩)).trans
        (and_iff_right (fixes_of_eligible _ _ _ hq)).symm

theorem linear_fits (σ) :
    q ∈ linear E.spec p σ ↔ q ∈ eligible E.spec p ∧
    (ratPlace q).arithFrob ∈ byLinear E p σ := by
  rw [linear_iff]
  exact and_congr_right fun hq =>
    (fits (s := {f | E.ρₙ p.val f = E.ρₙ p.val σ}) hq
      (fun _ _ e => by simp [e.ρₙ])).trans
        (and_iff_right (fixes_of_eligible _ _ _ hq)).symm

theorem relators_parts {σ f} (h : f ∈ byParts E p σ) :
    E.relators p.val f = E.relators p.val σ := by
  obtain ⟨-,g,h⟩ := h
  rw [← E.relators_conj _ g]
  exact AV.AgreeParts.relators_eq h

theorem relation_parts {σ} (h : q ∈ parts E.spec p σ) :
    Relation E.spec p q = Rel E.spec p σ := by
  obtain ⟨hq,h⟩ := (parts_fits _).mp h
  ext
  rw [relation_iff, rel_iff, ← relators_parts h,
    E.relators_arithFrob p.val q ((eligible_iff ..).mp hq).1 (residue_ne_of_dvd _ hq.2)]

theorem fixed_linear {σ f} (h : f ∈ byLinear E p σ) :
    fixedCount E.spec p f = fixedCount E.spec p σ := by
  obtain ⟨-,g,h⟩ := h
  rw [fixedCount_eq, fixedCount_eq,
    ← show E.ρₙ p.val (g*f*g⁻¹) = E.ρₙ p.val σ from h]
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (E.ρₙ p.val g).toEquiv fun x => by
    simp [AV.invSpace, sub_eq_zero]

theorem fixed_prime {σ} (h : q ∈ linear E.spec p σ) :
    Nat.card (Modn p.val (E.pts ℚ_[q])) = fixedCount E.spec p σ := by
  obtain ⟨hq,h⟩ := (linear_fits _).mp h
  obtain ⟨e,_⟩ := E.exists_local_equiv p.val _ ((eligible_iff ..).mp hq).1
    (residue_ne_of_dvd _ hq.2)
  rw [← fixed_linear h, fixedCount_eq, ← E.card_coin]
  exact Nat.card_congr e.toEquiv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
