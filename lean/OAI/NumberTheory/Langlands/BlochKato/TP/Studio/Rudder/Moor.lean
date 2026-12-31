module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Traverse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Helm
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Discharge

/-!
# Two wheel transfers

A stamp fare at all outside resonant primes and at S. Use the
fixed stamp Spray when only S needs transfer; use variable (wheel) Spray
when both need. This file assumes quantitative contact rules (WindTariff).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Rudder

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {I : Batch}

variable (K I) in
structure WindTariff : Prop where
  sharp {x y : ℕ} {E : HS I K} {e : HT I} {r : ℝ} {h : HB I} :
    x ≠ y → E.Dab e r h → SharpSpray x y E e h
  flood {x y : ℕ} {E F : HS I K} {e f : HT I} {r s : ℝ} {h k a : HB I}
      {π : I.Blocks} {S : Finset (Place ℚ)} :
    x ≠ y → E.Dab e r h → F.Dab f s k → r ≤ 0.25 → s ≤ 0.25 →
    Gap π (e-f) → (∀ v, Place.infinite v ∈ S) →
    100*(e-f).felt*h ≤ a → 100*(e-f).felt*k ≤ a →
    HEligible (seam x y E) (seam x y F)
      (mark x (HP.stamp S a + flywheel S (e-f) a))
  erase {x y : ℕ} {E : HS I K} {e d : HT I} {r : ℝ} {h a b : HB I}
      {π : I.Blocks} (S : Finset (Place ℚ)) :
    x ≠ y → E.Dab e r h → r ≤ 0.25 → Gap π d →
    0 ≤ b → 1000 * (d.felt*h + e.back*b) ≤ a →
    HEligible (seam x y E)
      (mark y (HP.stamp S b + flywheel S d b))
      (mark x (HP.stamp S a + flywheel S d a))

def Moor (π : I.Blocks) (S : Finset (Place ℚ)) (x y : ℕ) (E F : HS I K) (b : HD I K) : Prop :=
  ∃ e f r h, ∃ a : HB I, E.Dab e r h ∧ r ≤ 0.25 ∧ Cue F f ∧ Gap π (e-f) ∧
    Batch.Flat π.ν (rows a) ∧ 0 ≤ a ∧
    ∀ {R : Type} [Ring R] {G : Fabric R (HD I K)}, G.HBasicWeft →
      G.Guard {seam x y E, seam x y F} (b + mark x (flywheel S (e-f) a))

variable {x y : ℕ} {π : I.Blocks} {S : Finset (Place ℚ)} {E F : HS I K}

lemma Moor.mono {b b' : HD I K} (h : Moor π S x y E F b) (hb : b ≤ b') :
    Moor π S x y E F b' := by
  obtain ⟨e,f,r,h,a,he,hr,hf,hd,haf,ha,g⟩ := h
  refine ⟨_,_,_,_,_,he,hr,hf,hd,haf,ha, ?_⟩
  intro R _ G w
  have le : b + mark x (flywheel S (e-f) a) ≤ b' + mark x (flywheel S (e-f) a) :=
    add_le_add hb le_rfl
  exact ⟨(g w).nonneg.trans le, fun t =>
    ((g w).le t).trans (G.den_mono _ (add_le_add le_rfl le))⟩

namespace WindTariff

variable (w : WindTariff K I)
include w

variable {e f : HT I} {r s : ℝ} {h k a b : HB I}

lemma split (hxy : x ≠ y) (hS : ∀ v, Place.infinite v ∈ S)
    (he : E.Dab e r h) (hf : F.Dab f s k)
    (hr : r ≤ 0.25) (hs : s ≤ 0.25)
    (hd : Gap π (e - -f)) (haf : Batch.Flat π.ν (rows a)) (ha : 0 ≤ a)
    (h1 : 100 * (e - -f).felt * h ≤ a)
    (h2 : 100 * (e - -f).felt * (2*f.front*k) ≤ a)
    (h3 : k + f.back*a ≪ₚ b) :
    Moor π S x y E (turn F) (mark y (HP.stamp S b)) := by
  have ft := hf.turn
  refine ⟨_,_,_,_,_,he,hr,ft.cue,hd,haf,ha,?_⟩
  intro R _ G u
  have g := u.guard (.apart hxy he.nonneg ft.nonneg he.short ft.short
    (hd.apart he.cue ft.cue)) (w.flood hxy he ft hr hs hd hS h1 h2)
  have z := u.guard (.seam_mark hxy.symm hf.nonneg (HP.stamp_nonneg _ ha) hf.short)
    ((w.sharp hxy.symm hf).spray S hf.thick ha h3)
  rw [map_add] at g
  exact via_add (mark_nonneg.mpr (flywheel_nonneg S _ ha)) g
    (by rw [seam_turn]; simp) z

lemma liftBoth (hxy : x ≠ y) (hS : ∀ v, Place.infinite v ∈ S)
    (he : E.Dab e r h) (hf : F.Dab f s k)
    (hr : r ≤ 0.25) (hs : s ≤ 0.25)
    (hd : Gap π (f-e)) (haf : Batch.Flat π.ν (rows a)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : 100 * (f-e).felt * k ≤ b)
    (h2 : 100 * (f-e).felt * h ≤ b)
    (h3 : 1000 * ((f-e).felt * (2*e.front*h) + (-e).back*b) ≤ a) :
    Moor π S x y (turn E) (turn F) (mark x (HP.stamp S a)) := by
  have et := he.turn
  refine ⟨_,_,_,_,_,et,hr,hf.turn.cue,by rwa [neg_sub_neg], haf,ha,?_⟩
  intro R _ G u
  have g := u.guard (.apart hxy.symm hf.nonneg he.nonneg hf.short he.short
    (hd.apart hf.cue he.cue)) (w.flood hxy.symm hf he hs hr hd hS h1 h2)
  have z := u.guard (.seam_mark hxy et.nonneg
      (add_nonneg (HP.stamp_nonneg _ hb) (flywheel_nonneg _ _ hb)) et.short)
    (w.erase S hxy et hr hd hb h3)
  rw [neg_sub_neg, ← map_add, Set.pair_comm]
  apply via _ _ z
  · simpa only [seam_turn]
  · simp

open HB (natScale logScale invScale cubeFee)
open scoped Studio.RowGrowth

variable {P : Packets K}

lemma pencil (hxy : x ≠ y) (hS : ∀ v, Place.infinite v ∈ S)
    (he : Pencil π P E) (hf : Pencil π P F) :
    Moor π S x y E (turn F) (mark y (HP.stamp S (cubeFee ^ 2 * natScale ^ 3))) := by
  obtain ⟨e,h,he,hh,hp,he',_,hef,_⟩ := he
  obtain ⟨f,k,hf,hk,hq,hf',_,hff,_⟩ := hf
  have hn := he.dab.thick
  have kn := hf.dab.thick
  have el : logScale ≤ e.felt := by row_growth [hn,hh,hp]
  have fl : logScale ≤ f.felt := by row_growth [kn,hk,hq]
  have hd : Gap π (e - -f) := by
    refine ⟨by row_growth [el,fl], by row_growth [el,fl,he',hf'], ?_⟩
    ultra [hef,hff] with n hef hff i j hij
    rw [hef i j hij, hff i j hij]
  apply w.split (a := f.front*cubeFee^2*natScale)
    hxy hS he.dab hf.dab (by norm_num) (by norm_num) hd
  · ultra [hff] with n hff i j hij
    rw [hff i j hij]
  · row_growth []
  · row_growth [hd.lower,hd.upper,fl,hn,hh]
  · row_growth [hd.lower,hd.upper,kn,hk]
  · exact pico_via_mul fun _ => by row_growth [kn,hk]

lemma noise (π : I.Blocks) (hxy : x ≠ y) (hS : ∀ v, Place.infinite v ∈ S)
    (he : Noise E) (hf : Trial P F) :
    Moor π S x y (turn E) (turn F) (mark x (HP.stamp S (invScale ^ 150))) := by
  obtain ⟨e,he,el,eu,_,hef⟩ := he
  obtain ⟨f,k,hf,fb,fk,fu,_,hff,_⟩ := hf
  have fl : -logScale ≤ f.felt := by
    obtain ⟨_,h⟩ := fb.nat_bound
    row_growth [h]
  have hd : Gap π (f-e) := by
    refine ⟨by row_growth [el,eu,fl,fu], by row_growth [el,eu,fl,fu], ?_⟩
    ultra [hef.of_all π.ν,hff.of_all π.ν] with n hef hff i j hij
    rw [hef i j hij, hff i j hij]
  apply w.liftBoth (b := natScale^32) hxy hS he hf.dab (by norm_num) (by norm_num) hd _
    (by row_growth []) (by row_growth [])
  · obtain ⟨_,h⟩ := (hf.dab.share_left fb fk).nat_bound
    row_growth [hd.lower,hd.upper,hf.dab.thick,h]
  · row_growth [hd.lower,hd.upper]
  · row_growth [hd.lower,hd.upper,el,eu]
  · ultra with n i j hij
    rfl

end WindTariff
end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
