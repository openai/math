module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Attic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Response
import OAI.NumberTheory.Langlands.BlochKato.TP.Weft
import OAI.NumberTheory.Langlands.BlochKato.TP.Quasi
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Flip
import OAI.NumberTheory.Langlands.BlochKato.TP.Thump
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lath.Seaboard
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsOp

/-!
# Completing Aura's Bindery

* Transport through Aura's dock.
* Pricing both ends of the dock by shrinking to singleton rectangles.
* The dock's comparison with p-power coefficients: apply docking at a
  singleton batch, restrict to constant paint and split the paired
  projection through fleet cohomology.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K}

namespace Attic

open Analysis.Langlands
open CX Function
open scoped ENNReal _root_.Topology Slices

section

/-! ## Transport -/

variable (h : A.Attic R) (p : ℕ) [Fact p.Prime] (I : Batch)
include h

private theorem deck (U : ℕ → Coef) (n) :
    A.P.Deck A.b ((A.raw U).base n) :=
  h.ready.deck (U n)

theorem reef_use : A.quay.Use (A.reef p I).F :=
  A.T.fleet_use (fun n _ => (A.shade p).base n) h.voyage h.panel_ok
    (Eventually.of_forall fun n _ => h.deck (light p) n)

theorem migrate_quasi {c : Set (HD I K)} (hc : c.Finite)
    (hr : (A.reef p I).F.Reg c) (d) :
    (((h.shade_ok p).migrate_goes I).map c d).Quasi :=
  (h.shade_ok p).migrate_quasi
    (h.shade_use p I).loom.alit
    (fun n => (h.deck (light p) n).loom.alit) hc hr d

theorem rocks : (h.braces.dock p I).Rocks A.quay.Use :=
  (h.braces.shadow p I).rocks (P := A.reef p I) (h.braces.stir I)
    ((h.shade_ok p).migrate_goes I)
    (h.boarded I) (h.reef_use p I) (h.braces.spin_spill p I)
    (fun {_ d i} k =>
      (h.migrate_quasi p I k.finite (k.conc _ (h.reef_use p I)).1 d i).1)

theorem reef_tuned : (A.reef p I).spin.Tuned :=
  A.T.fleetTuned I ((A.shade p).base)
    (Eventually.of_forall fun n _ _ j hf => (h.deck (light p) n).loom.covered j hf)

theorem tuned : (h.alloy.raft I).spin.Tuned ∧ (h.alloy.sky I).spin.Tuned :=
  (h.alloy.stir I).tuned
    (A.ink.spinTuned I h.alloy.ink_ok
      (Eventually.of_forall fun n _ _ j hf => (h.deck dark n).loom.covered j hf))
    (h.boarded I) (fun _ v _ _ j hf => v.loom.covered j hf)

/-! ## Pricing -/

omit h in
private theorem bounded {f : ℕ → ℝ} {v : ℝ} (hf : Tendsto f uf.f (𝓝 v)) :
    Limited (uf.cls f) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |v|
  apply limited_iff.mpr
  refine ⟨n, ?_⟩
  have hm : ∀ᶠ i in uf.f, |f i| ≤ n :=
    (hf.abs.eventually (gt_mem_nhds hn)).mono fun _ hi => le_of_lt hi
  ultra [hm] with i hm
  exact hm

theorem plumb {d : HD I K} {f} (t : A.Tableau d f)
    {v} (hv : Tendsto (sheetMass A.P A.b f) uf.f (𝓝 v)) :
    (A.salt I).Aligned d := by
  let := h.rig.grid
  exact h.plumb_fold t (h.clear I) (bounded hv)

theorem spill_epi {d} (hd : (A.hbar I).High d) :
    ((A.shade p).F I).W d ≤ ((A.ink.F I).W d).map (A.spill p I).f :=
  (h.pierces p).epi_W h.alloy.ink_ok (h.shade_ok p) hd


theorem migrate_bij (d : HD I K) :
    Bijective ((((h.shade_ok p).migrate_goes I).map ∅ d).H 0) :=
  h.migrate_quasi p I Set.finite_empty (fun _ hx => False.elim hx) d 0

private theorem migrate_dot (d : HD I K) :
    Nonempty (((A.shade p).spin I (h.shade_ok p)).dot ∅ d 0 ≃ₗ[A.Z.R] (A.reef p I).dot ∅ d 0) := by
  let g := (h.shade_ok p).migrate_goes I
  have st : (g.carries.op ∅).Stirs ((A.shade p).spin I (h.shade_ok p)) (A.reef p I).spin I.e :=
    g.carries.stirs (fun x => ((A.shade p).migrate_spin I (h.shade_ok p) I.e x).symm) ∅
  exact ⟨(st.dots (add_zero d).le 0).equiv (h.migrate_bij p I d)⟩

private theorem price {X : Hull A.Z I K}
    (k : ∀ d e, Spot A.P A.b I.first d e → d.2 = 0 → ∀ v,
      Tendsto (sheetMass A.P A.b e.rep) uf.f (𝓝 v) →
      Nonempty (((A.shade p).F I).W e ≃ₗ[A.Z.R] X.dot ∅ d 0)) :
    Sticker A.P A.b X := by
  refine Spot.sticker (I := I) (h.reef_use p I).loom.ok (h.shade_ok p) ?_
    (Eventually.of_forall fun _ => le_rfl) k
  have t := weight_tendsto_of_approx (approx_light p)
  rw [ENNReal.ofReal_ofNat] at t
  exact t

theorem reef_sticker : Sticker A.P A.b (A.reef p I) := by
  refine h.price p I ?_
  intro d e s _ _ _
  have q := Raw.spin_pin I (h.shade_ok p) s
  obtain ⟨g⟩ := q.dotEq (h.shade_use p I).loom.pos
  obtain ⟨k⟩ := h.migrate_dot p I d
  exact ⟨g.trans k⟩

theorem x_sticker : Sticker A.P A.b (h.alloy.sky I) := by
  refine h.price 2 I ?_
  intro d e s hd v hv
  have t : A.Tableau e e.rep := ⟨s.same.trans hd, s.lower, draw e⟩
  obtain ⟨k⟩ := (h.braces.shadow 2 I).X_eq (h.plumb I t hv)
    (h.spill_epi 2 I s.lower) (h.lit I s.lower)
  have q := (h.alloy.stir I).pin (h.lit I s.high) (h.lit I s.lower)
    (Raw.spin_pin I h.alloy.ink_ok s)
  obtain ⟨g⟩ := q.dotEq (h.boarded I).X_use.loom.pos
  exact ⟨k.symm.trans g⟩

theorem nation : Nation A.quay (h.braces.dock p I) where
  toRocks := h.rocks p I
  pWin := h.reef_sticker p I
  xWin := h.x_sticker I
  uTuned := (h.tuned I).1
  pTuned := h.reef_tuned p I
  xTuned := (h.tuned I).2

theorem dock_epi {d : HD I K} {f} (t : A.Tableau d f)
    {v} (hv : Tendsto (sheetMass A.P A.b f) uf.f (𝓝 v)) :
    Surjective (((h.braces.dock p I).p.every ∅ d).H 0) := by
  rw [Braces.dock, Dust.Shadow.p_every, DC.Hom.comp_H]
  exact (h.migrate_bij p I d).2.comp ((h.braces.shadow p I).seal_H_epi
    (h.plumb I t hv) (h.spill_epi p I t.high) (h.shade_use p I).loom.pos)

end

/-! ## Fixed coefficient comparison -/

open D1
open Scale.Batch (solo)

section

variable (era : Pixel.EraAPI K) {q : Panel K} (ok : (q.P.bed q.b).OK)
include era ok

private theorem land {B : Type} [Ring B] {F : Fabric B (HD solo K)}
    (v : q.Use F) :
    q.P.Deck q.b (bar.base F) := by
  have w := Lath.weft v.toHWeft
  exact ⟨w, Lath.loom v.loom ok
    (w.passes era ok (Lath.aligned v.loom.toAligned ok).covered),
    Lath.boost v.boost⟩

private theorem pier {J : Set (Paint K)} {d j}
    (r : Forest (shortRoad K) J)
    (c : ∀ {B : Type} [Ring B] {F : Fabric B (Paint K)},
      q.P.Deck q.b F → (F.slot J d).Pure j)
    {Z : Point} :
    Pier (E := Z) (I := solo) q.Use (bar.f '' J) (bar.f d) j where
  finite := r.finite.image _
  conc F v :=
    ⟨v.loom.reg (Lath.forest solo r),
      (DC.Hom.quasi_of_bijective _ ((bar.fits J d).bij F)).pure_iff.mp
        (c (land era ok v))⟩

private theorem hammer {E : Point} (T : Zoom E)
    (P Q : ℕ → Fabric E.R (Paint K)) (s : ∀ n, (P n).Spokes (Q n) Bool)
    {U M X : Hull T.target solo K} (z : Dock U M X)
    (rck : z.Rocks q.Use) (e : M.F = liftPool T Q)
    (epi : ∀ d : Paint K, d.2 = 0 → (∀ i, 0 ≤ (q.P.bed q.b).w d i) →
      Surjective ((z.p.every ∅ (bar.f d)).H 0)) :
    ∃ m : Mallet T (bar.base U.F) P, m.Valid q.P q.b := by
  rcases M with ⟨M, spin⟩
  change M = _ at e
  subst M
  let f : U.F.Op (liftPool T Q) ∅ 0 := z.p
  let club := Club.fromPool f
  refine ⟨club.strike s, Club.aligned _, land era ok rck.uUse, ?_, ?_⟩
  · intro d hd wd
    refine club.strike_surj s ∅ d 0 (Club.fromPool_surj f
      ⟨Set.finite_empty, fun _ hu => False.elim hu⟩ ?_)
    rw [Set.image_empty]
    exact epi d hd wd
  · intro J d j r c
    refine club.strike_inj s J d j (Club.fromPool_inj f
      ⟨r.finite, fun _ => r.nonneg⟩ ?_)
    exact rck.inj (d := bar.f d) (i := j) (pier era ok (d := d) (j := j) r c)

end

variable (h : A.Attic R)
include h

private theorem solo_epi (p : ℕ) [Fact p.Prime]
    (d : Paint K) (hd : d.2 = 0)
    (wd : ∀ i, 0 ≤ (A.P.bed A.b).w d i) :
    Surjective (((h.braces.dock p solo).p.every ∅ (bar.f d)).H 0) := by
  have hi : (A.P.bar A.b).High d :=
    ⟨fun r => by simp [hd], wd⟩
  have dr : Draw (bar.f d) (fun _ _ => d) := HD.draw_const d
  have t : A.Tableau (bar.f d) (fun _ _ => d) :=
    ⟨by
      change (Finsupp.mapRange.addMonoidHom (HS.const solo)) d.2 = 0
      rw [hd, map_zero],
    (dr.high _ _).mpr (Eventually.of_forall fun _ _ => hi), dr⟩
  exact h.dock_epi p solo t (v := ∑ᶠ _ : Unit, Raw.vol A.P A.b d) tendsto_const_nhds

public theorem bindery (era : Pixel.EraAPI K) : A.Bindery where
  toBraces := h.braces
  nation := h.nation
  returns := h.returns _
  mallet := by
    have ok : (A.quay.P.bed A.quay.b).OK := (h.ready.deck (dark 0)).loom.ok
    let F := (h.braces.raft solo).F
    refine ⟨bar.base F, ?_⟩
    intro p hp
    let P n := A.paint (digit p (height p n))
    let Q := (A.shade p).base
    let s (n) : (P n).Spokes (Q n) Bool := A.S.spools.spokes (digit p (height p n)) Bool
    exact hammer era ok A.T P Q s (h.braces.dock p solo)
      (h.rocks p solo) rfl (h.solo_epi p)

end Attic
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
