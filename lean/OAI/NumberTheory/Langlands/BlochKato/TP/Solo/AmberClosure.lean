module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.AmberLaw.AmberAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vial.Mirror
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vial.Num
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance
import OAI.NumberTheory.Langlands.BlochKato.TP.Quasi

/-!
# Transversality in the Aura case

Completes AmberLaw. Verifies the hypotheses of the scale argument
at every pier, and applies the numerical argument.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Scale DC Studio Function CX

namespace Solo.Vial

/-! ## The gap estimate -/

section

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
  {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
  {A : ∀ i, Submodule (src i).R (V i)} {P : ∀ i, ℝ → Set (V i)}

/-- Still well below level: a level multiple of moderate size
can only be torsion, so all its hyperinteger multiples are
negligible too. -/
private theorem gap_lobe (h : Gauge src (restricted A P)) {p : ℕ} (hp : 1 < p)
    (d : HR) (hd : d ≥ 1) (sep : ∀ b, QP b → b * d < Q.intReal)
    (s : HZ) (c : HR) (hc : c ≥ 1) :
    (T.lobe A P d ⊓ levelImage (T.hz V) (T.submodule A) p).map (T.hz V s) ≤ T.lobe A P c := by
  rintro _ ⟨_, ⟨hd', v, hv, rfl⟩, rfl⟩
  obtain ⟨v, rfl⟩ := T.carry_onto A hv
  rw [← T.carry_hz] at hd'
  rw [← T.carry_hz, ← T.carry_hz, T.carry_lobe h]
  apply (h.ball T).mono le_rfl hc
  apply (h.ball T).tor_le
  obtain ⟨a, ha, e⟩ := h.detect_b T (den_Level hp) hd
    (fun b hb => (sep b hb).trans_le (Q_le_Level hp))
    ⟨(T.carry_lobe h).mp hd', v, rfl⟩
  refine ⟨a, ha, ?_⟩
  change T.hz _ a (T.hz _ s _) = 0
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, e, map_zero]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {A : Aura K} (h : A.Sound R)
  (p : ℕ) [Fact p.Prime] (I : Batch)

include h in
private theorem gap
    (d : HR) (hd : d ≥ 1) (sep : ∀ b, QP b → b * d < Q.intReal)
    (s : HZ) (c : HR) (hc : c ≥ 1) :
    (A.salt I).b d ⊓ (A.salt I).zone p ≤
      ((A.salt I).b c).comap ((A.salt I).act s) := by
  let := h.rig.grid
  have k := h.clear I.alloySize
  have r := h.velvet.rect
  have z := Grid.Gauge.image_rectRule k.system A.ink.full_rectRule (Level p)
  have m := Grid.Gauge.meet_rectRule (r d) z
  have e := k.fold_mono (Grid.Gauge.image_rectRule k.system m s) (r c)
    (fun hx => gap_lobe A.T (h.gauge (A.sheet_of_rectDomain hx))
      (Fact.out (p := p.Prime)).one_lt d hd sep s c hc)
  rw [k.fold_image m, k.fold_meet (r d) z, k.fold_image A.ink.full_rectRule] at e
  exact Sub.map_le_iff_le_comap.mp e

/-! ## Compatibility with integral actions -/

include h

private theorem act_stroke (z : ℕ → ℤ) :
    (A.salt I).act (uf.cls z) = A.ink.strokeRaw I (A.ink.zpen z) := by
  have e := (h.row I).uniform (uf.cls z)
  exact e.symm.trans ((h.row I).ae (z' := fun n _ => z n)
    ((UFrame.Germ.rep_cls (U := uf) z).mono fun _ hz => funext fun _ => hz))

private theorem match_stroke (z : ℕ → ℤ) (v) :
    ((A.shade p).migrate I).f
      ((A.spill p I).f (((A.salt I).act (uf.cls z)).f v)) =
    ((A.shade p).strokePool I ((A.shade p).zpen z)).f
      (((A.shade p).migrate I).f ((A.spill p I).f v)) := by
  rw [act_stroke h, ← Raw.stroke_migrate]
  exact congrArg _ (Raw.spigot_stroke I
    (fun n => LinearMap.ext fun x => map_zsmul (A.reduct p n) (z n) x) v)

private theorem kill : (A.salt I).act M = 0 := by
  have e : A.ink.zpen (fun n => ↑(mg n)) = 0 := by
    funext n
    refine (A.fixed.zcongr (V := dark n) _ 0 ?_).trans (zero_smul ..)
    intro x
    have m (y : ZMod (mg n)) : (mg n : ℤ) • y = (0 : ℤ) • y := by simp
    exact Prod.ext (m x.1) (m x.2)
  rw [M, act_stroke h, e, Raw.strokeRaw, Raw.strokeLane]
  exact (congrArg Lens.map (Point.Transfer.flock_zero A.T _ _)).trans Lens.map_zero_hom

/-! ## Apply the criterion -/

private theorem fit {c t i} (k : Pier (E := A.Z) A.quay.Use c t i) :
    Vial (h.dock p I).Pair
      ((day _ c t i).comp ((h.coef I).comp (across I)))
      ((day _ c t i).comp (A.amberArray p I)) := by
  refine mirror (P := A.reef p I) (Use := A.quay.Use) (φ := A.ink.diag I)
    (h.shadow p I) (h.stir I) ((h.shade_ok p).migrate_goes I)
    (h.boarded I.alloySize) k ?_ (h.row I) (A.amberArray p I)
    (A.amber_trunc p I) ?_ (kill h I) (gap h p I)
  · -- As in Studio.Aura.Attic.Book: migration injective on H
    exact ((h.shade_ok p).migrate_quasi
      (h.raw_use I.alloySize (Aura.ounce_light p)).loom.alit
      (fun n => (h.bright.ready.deck (light p n)).loom.alit)
      k.finite (k.conc _ (h.nation p I).pUse).1 t i).1
  · exact fun z => ⟨_, (A.shade p).zpool I z, A.amber_cast p I z, match_stroke h p I z⟩

end Solo.Vial

namespace Solo

public theorem amberLaw : AmberLaw := by
  intro K _ _ _ _ _ _ _ _ R A h p _ I J L _ _ _ _ η π mink c t i k z x pair eq
  apply (Vial.fit h p I k).cross mink z x
  · intro j
    specialize pair j
    rw [through, Fabric.Op.mh_apply] at pair
    exact pair
  · intro l
    have u := congrFun eq l
    rw [through, Fabric.Op.mh_apply] at u
    exact u

end Solo
end OAI.NumberTheory.Langlands.BlochKato.TP
