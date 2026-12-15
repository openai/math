module

public import OAI.NumberTheory.Beal.Degree.PowerBody
import OAI.NumberTheory.Beal.Degree.Gain

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Penalty

open Cone Body Real
open Prod (fst snd)

variable {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]

theorem sep {r : Body L (X × Y)} (hr : r.Encodes fst) {c : Body L Y} (hc : c.Sep) :
    (r + c.comap snd).Sep :=
  (hr.add_right _).pair ((hc.encodes_comap snd).add_left _)

/--
Decoupling. If a mixed body `r(x,y)` becomes `b(x)` upon tapping
`y` at some height, the joint price with `c(y)` dominates the
sum of prices of `b` and `c`.
-/
theorem decouple [Costs] [Nonempty X] [Nonempty Y] (A : Env X) (B : Env Y)
    {b : Body L X} (hb : b.Sep) {c : Body L Y} (hc : c.Sep)
    {r : Body L (X × Y)} (hr : r.Encodes fst) (h : ℝ)
    (eq : r + tap L (up h) snd = b.comap fst + tap L (up h) snd) :
    b.cost A + c.cost B ≤ (r + c.comap snd).cost (A.prod B) := by
  obtain ⟨I,hI⟩ := (A.prod B).typed_exists
  obtain ⟨d,hd⟩ := Costs.free_low hc I
  have sep' (u) : (r.shift u + c.comap snd).Sep := sep (hr.map _) hc
  have affine t (ht : t ≤ d-h) :
      (r.shift (up t) + c.comap snd).cost (A.prod B) = b.cost A + A.drift (up t) + c.cost B := by
    have free w hs := hd (show (A.prod B).Typed I snd from hI.post _) w hs {up (h+t)}
      (by simpa [temp_up] using (show ∀ _s ∈ I, h+t ≤ d from fun _ _ => by linarith))
    rw [← Costs.cost_shift _ hb, ← Costs.cost_prod _ _ (hb.shift _) hc,
      ← free _ (sep' _), ← free _ ((hb.shift _).prod hc), taps_singleton,
      up_add, ← shift_tap, comap_shift, add_right_comm, ← add_shift, eq, add_shift,
      add_right_comm]
  let t := min (d-h) 0
  have slide := Costs.cost_slide (A.prod B)
    (((Slide.refl r).shift 0 (up (t+t))).add (.refl (c.comap snd)))
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (sep' _) (sep' _) (sep' _)
  have drift : A.drift (up (t+t)) = A.drift (up t) + A.drift (up t) := by
    simpa only [one_smul, one_mul, up_add] using Costs.drift_mix A 1 1 (up t) (up t)
  rw [smul_zero, zero_add, ← up_mul, show 1/2*(t+t) = t by ring, shift_zero,
    affine t (min_le_left ..), affine (t+t) (add_le_of_nonpos_of_le (min_le_right ..)
      (min_le_left ..)), drift] at slide
  linarith only [slide]

private abbrev Integral (z : X → L.K) := ∀ x, L.av (z x) ≤ 1

variable {pen : ℕ → ℝ}

/-- Translating the penalized series to `y` when raw powers of `y-z` are present. -/
private theorem translate {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    (h0 : pen 0 = 0) (hm : Monotone pen) :
    Leg.power L (y-z) + Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) := by
  let p := fun k : Unit → ℕ => pen (k ())
  have ld : Load (Leg.series L z pen) (fun _ => z) p := by
    intro k
    simpa [p] using (Leg.gen_series hz h0 hm).mem (k ())
  have tr := ld.translate (fun _ _ h => hm (h ())) (Leg.closed_power L (y-z))
    (y := fun _ => y) (fun _ => Leg.mem_power (fun x => L.int.sub_mem (hy x) (hz x)))
  rw [add_comm]
  have le : Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) :=
    (Leg.gen_series hy h0 hm).le fun k => by simpa [p] using tr (fun _ => k)
  exact (add_le_add le le_rfl).trans
    (by rw [add_assoc]; exact add_le_add le_rfl (Leg.closed_power ..).le)

/-- With y latched, powers of z are equivalent to powers of y-z. -/
private theorem latch {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    {E : Leg L X} (hc : E.Closed) (he : y ∈ E.space) :
    Leg.power L (y-z) + E = Leg.power L z + E := by
  have le {w} (hw : Integral w) : Leg.power L (y-w) + E ≤ Leg.power L w + E := by
    have h := (Leg.closed_power L w).add hc
    exact h.add_le (h.power_le (Submodule.sub_mem _ (Leg.le_add_right _ _ he)
      (Leg.le_add_left _ _ (Leg.mem_power hw)))) (Leg.le_add_right ..)
  have hi : Integral (y-z) := fun x => L.int.sub_mem (hy x) (hz x)
  exact le_antisymm (le hz) (by simpa using le hi)

/-- Transfer from model `y` to target `z`. The translate `y-z` must be
realized up to high precision by a permutation of `y` (depending on `z`).
The model penalty-price drop covers the target price drop, up to an error wire. -/
theorem transfer [Costs] [Nonempty X] [Nonempty Y]
    (A : Env X) (S : Sector) {c : Body L X} (hc : c.Sep)
    {z : X → L.K} (hz : ∀ x, L.av (z x) ≤ 1) (ht : A.Typed S z)
    {y : Y → L.K} (hy : ∀ x, L.av (y x) ≤ 1)
    (h0 : pen 0 = 0) (hm : Monotone pen)
    {b : ℝ} (hb : 0 < b) (σ : L.K → Equiv.Perm Y)
    (hp : ∀ x v, L.av (y v - z x - y (σ (z x) v)) ≤ exp (-b))
    (d : Plane) (h : ℝ) :
    (c + (Leg.series L z 0).atSite (up h)).cost A +
      (tap L d id + (Leg.series L y pen).atSite (up h)).cost (.atom S Y) ≤
    (c + (Leg.series L z pen).atSite (up h) + tap L d z).cost A +
      (tap L d id + (Leg.power L y).atSite (up h)).cost (.atom S Y) +
      boseCost (dist d (up h)) b := by
  rw [Leg.series_zero_pen hz]
  let mix := y ∘ snd - z ∘ fst
  let r := c.comap fst + (Leg.power L mix).atSite (up h)
  have hr : r.Encodes fst := (hc.encodes_comap fst).add_right _
  have iz : Integral (z ∘ (fst : X × Y → _)) := fun _ => hz _
  have iy : Integral (y ∘ (snd : X × Y → _)) := fun _ => hy _
  refine (decouple _ _ (hc.add_right _) ((sep_tap _).add_right _) hr h ?_).trans ?_
  · unfold r mix
    rw [comap_add, Leg.comap_atSite, Leg.comap_power hz,
      add_assoc, add_assoc, ← Leg.tap_atSite, ← Leg.atSite_add, ← Leg.atSite_add,
      latch iz iy (Leg.closed_tap _) ⟨iy,fun _ _ => congrArg y⟩]
  let e := Equiv.prodCongrRight (fun x => σ (z x))
  let A' := A.prod (.atom S Y)
  have iso : A'.IsIso A' e := by
    rintro I ⟨x,v⟩ ⟨x',v'⟩
    simp only [A', Env.prod_rel, Env.atom_rel, e, Equiv.prodCongrRight_apply]
    exact and_congr_right fun h => imp_congr_right fun hl => by rw [ht.mono hl h, EmbeddingLike.apply_eq_iff_eq]
  rw [← Costs.cost_prod _ _ ((hc.add_right _).add_right _) ((sep_tap _).add_right _),
    ← Costs.cost_iso iso (((hc.add_right _).add_right _).prod ((sep_tap _).add_right _))]
  refine FrameLE.cost ?_ _ (sep hr ((sep_tap _).add_right _))
    ((((hc.add_right _).add_right _).prod ((sep_tap _).add_right _)).comap e.injective)
  rw [comap_add, comap_add, comap_comap, comap_comap, show fst ∘ e = fst from rfl]
  simp only [r, comap_add, comap_tap, Function.id_comp, Leg.comap_atSite,
    Leg.comap_power hy, Leg.comap_series hy h0 hm, Leg.comap_series hz h0 hm]
  rw [add_assoc, add_assoc, add_assoc]
  refine FrameLE.add_left ?_ _
  let key u := (z (fst u), snd (e u))
  let y' := y ∘ (snd ∘ e)
  let err := mix - y'
  have recovers u v (h : key u = key v) : snd u = snd v := by
    obtain ⟨hx,hv⟩ := Prod.mk.inj h
    change σ _ _ = σ _ _ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_small : ∀ u, L.av (err u) ≤ exp (-b) := fun _ => hp _ _
  have err_key u v (h : key u = key v) : err u = err v := by
    simp only [err,mix,y',Pi.sub_apply,Function.comp_apply,recovers u v h,
      (Prod.mk.inj h).1,(Prod.mk.inj h).2]
  have wire := wire_power err_key hb err_small d (up h)
  rw [add_left_comm, ← add_assoc (tap L d (z ∘ fst)), ← tap_pair,
    add_left_comm ((Leg.series L (z ∘ fst) pen).atSite _)]
  refine (wire.add_right _).sandwich ?_ le_rfl
  rw [add_assoc]
  refine add_le_add (tap_mono _ _ recovers) ?_
  rw [add_left_comm ((Leg.power L err).atSite _)]
  simp only [← Leg.atSite_add]
  apply Leg.atSite_mono
  refine (translate iz iy h0 hm).trans (add_le_add le_rfl ?_)
  rw [show y ∘ snd - z ∘ fst = err + y' from (sub_add_cancel ..).symm]
  exact Leg.power_add_le (fun u => (err_small u).trans (by simpa using hb.le)) (fun _ => hy _)

end OAI.NumberTheory.Beal.Degree.Penalty
