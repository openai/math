module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stones
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay

/-!
# Tone reflection
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin

open Filter Scale DC
open scoped ENNReal
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : Packets K} {b : ℕ → ℝ}
  {E : Point} {M : Type} [AddCommGroup M] [Module E.R M]
  {X : Paint K → Submodule E.R M} {c : ℝ}
variable (h : P.Basin b X c) (T : Dew E)
local notation "I" => DewBatch
local notation "U" => P.dew b X c T
local notation "ι" => HD.const I
include h

lemma dew_sat (d) :
    (P.hbar I b).sat (U).w (ι d) =
      T.lane (M := fun _ (_ : Unit) => M) (fun _ _ => (P.bar b).sat X d) :=
  (h.dew_ok T).sat_w_eq _ _ (HD.draw_const d)

variable {a r g : Paint K}

lemma tone_back (ha : 0 ≤ a) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (ht : (P.hbar I b).Tone (U).w (ι a) (ι r) (ι g)) :
    (P.bar b).Tone X a r g := by
  intro d wd
  have wd' := Packets.lift_hot («I» := I) wd
  rw [map_sub,map_sub,map_add] at wd'
  have k := ht (ι d) wd'
  rw [← map_add, ← map_sub, ← map_sub, h.dew_sat, h.dew_sat, h.dew_sat,
    ← T.lane_sup] at k
  have mono : Monotone ((P.bar b).sat X) := Bar.sat_mono
  have st := (h.sat (d+g)).1
  exact dew_reflect T st (mono (le_add_of_nonneg_right hg)) (stone_inside_sup st
    (mono (sub_le_self _ ha)) (mono (sub_le_self _ hr)) (h.sat _).1 (h.sat _).1) k

variable [RawPortal]

lemma fueled :
    (P.hbar I b).Fueled (U).w (P.wind I b) :=
  (h.dew_ok T).fueled (h.air T) dew_qBatch

variable [Bar.Portal]

lemma aligned_above : ((U).F I).Aligned (P.hbed I b) :=
  ((h.dew_ok T).cast I).aligned (h.fueled T)

open scoped Slices
include T

lemma alit : (P.paint b X).Alit (P.bed b) := by
  refine (P.dye_paint b X).alit h.source.toSeed (fun i p q hpq => ?_)
  apply h.tone_back T (mark_nonneg.mpr (hpq ▸ inf_le_left))
    (mark_nonneg.mpr (hpq ▸ inf_le_right)) le_rfl
  rw [map_zero]
  have mark' (x : Pole K) : ι (mark i x) = mark i (HP.const I x) := by ultra with n j; rfl
  rw [mark', mark']
  have al := (h.aligned_above T).alit
  have pq : HP.const I p ⊓ HP.const I q = 0 := by
    ultra with n j
    exact hpq
  have crt := al.covered i pq
  exact ((U).dye I).tone (h.dew_ok T).w_source.toSeed al crt.left crt.symm.monic crt.guard

lemma guard (ha : 0 ≤ a) (hm : (P.paint b X).Monic {a} r)
    (hg : 0 ≤ g) (hs : (P.bar b).Seal X a r g) :
    (P.paint b X).Guard {a,r} g := by
  have ok := h.dew_ok T
  have nonneg {x : Paint K} (hx : 0 ≤ x) : 0 ≤ ι x := by ultra with n i; exact hx
  have rep (x : Paint K) : ∀ᶠ n in uf.f, ∀ i, reps (ι x) n i = x :=
    (HD.draw_const x).eventually
  have hr := hm.nonneg
  have seal' : (P.hbar I b).Seal (U).w (ι a) (ι r) (ι g) := by
    obtain ⟨v,hv⟩ := hs
    let f : ℝ →+ HB I := (HB.const I).toAddMonoidHom
    let w := Finsupp.mapRange.addMonoidHom f v
    have hw : Draw w (fun _ _ => v) :=
      (draw_fin_const f (.id _) HB.draw_const v).iff.mpr
        (Eventually.of_forall (fun _ _ => by ext; rfl))
    apply ok.seal w
    filter_upwards [rep a, rep r, rep g, hw.eventually] with n p q s t i
    rw [p i, q i, s i, t i]
    exact hv
  have mon : ((U).F I).Monic {ι a} (ι r) := by
    apply ok.monic (nonneg ha) (nonneg hr)
    filter_upwards [rep a, rep r] with n p q i
    rw [p i, q i]; exact hm
  have gu := (ok.cast I).guard (h.fueled T) (nonneg ha) (nonneg hr) (nonneg hg) seal'
  have tone := ((U).dye I).tone ok.w_source.toSeed (h.aligned_above T).alit
    (nonneg ha) mon gu
  exact (P.dye_paint b X).guard h.source.toSeed ha hr hg (h.tone_back T ha hr hg tone)

lemma polished (frost : Fabric.FrostTheorem) : (P.paint b X).Polished := by
  refine frost (h.alit T) (fun d _ => ?_)
  have k := (P.dye_paint b X).cast h.source
  rw [← k.w h.source.toSeed d]
  let e := (Submodule.equivMapOfInjective _ k.inj ((P.bar b).sat X d)).symm
  exact ⟨stone_equiv_back e (h.sat d).1, (E.length_equiv e).trans_ne (h.sat d).2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin
