module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Fare
public import OAI.NumberTheory.HeckeWeil.T.VolAPI
public import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# Ordinary volume: basic laws

Translations of volume rules to comparison boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable (f : Fare) {A B E F : Type}

/-- Point mass law. -/
def law : Law Site (Tariff.cold ℚ) := .dirac f.price

lemma w_def [Finite A] [Finite E] (x : QBox A E) : f.w x = f.law.vol 1 (x.plant f.z) :=
  rfl

variable [Law.VolRules] [Finite A] [Finite E] [Finite B] [Finite F]

lemma w_iso {x : QBox A E} {y : QBox B F} {e g} (h : x.Iso y e g) : f.w x = f.w y := by
  rw [w_def, w_def, ← Law.vol_rows _ _ (y.plant f.z) e]
  obtain ⟨i,hs,hc⟩ := h
  refine Law.vol_iso _ _ (e := i.prodCongr g) ⟨?_, fun _ => hs _, fun _ _ => hc ..⟩
  rintro p ⟨c,a⟩ ⟨d,b⟩
  change _ ↔ (p = 0 → i c = i d) ∧ (p = f.z → g a = g b)
  simp [QBox.plant_rel]

lemma w_perm (x : QBox A E) (e : A ≃ B) : f.w (x.perm e) = f.w x :=
  (f.w_iso (x.iso_perm e)).symm

lemma w_relabel (x : QBox A E) (e : E ≃ F) : f.w (x.relabel e) = f.w x :=
  (f.w_iso (x.iso_relabel e)).symm

variable {x : QBox A E}

lemma w_shift [Nonempty A] (hx : x.Full) (s : ℝ) :
    f.w (x.shift s) = f.w x + s :=
  Law.vol_shift f.law 1 (hx.plant f.z) s

lemma w_prod [Nonempty A] [Nonempty B] {y : QBox B F} (hx : x.Full) (hy : y.Full) :
    f.w (x.prod y) = f.w x + f.w y := by
  rw [w_def, w_def, w_def, ← Law.vol_prod _ _ (hx.plant _) (hy.plant _)]
  refine Law.vol_iso _ _ (e := Equiv.prodProdProdComm ..) ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  rintro p ⟨⟨c,d⟩,⟨i,j⟩⟩ ⟨⟨c',d'⟩,⟨i',j'⟩⟩
  rw [QBox.plant_rel]
  change _ ↔ ((p = 0 → c = c') ∧ (p = f.z → i = i')) ∧
    ((p = 0 → d = d') ∧ (p = f.z → j = j'))
  simp [QBox.prod, imp_and, and_left_comm, and_comm, and_assoc]

lemma w_power [Nonempty A] (hx : x.Full) (J : Type) [Fintype J] [Nonempty J] :
    f.w (x.power J) = Fintype.card J * f.w x := by
  refine QBox.on_letters (fun I _ _ => f.w (x.power I) = Fintype.card I * f.w x) ?_ ?_ ?_ J
  · rw [f.w_iso (x.iso_power_one Unit)]
    simp
  · intro I _ _ ih
    rw [f.w_iso (x.iso_power_sum ..), w_prod _ (hx.power _) (hx.power _),
      f.w_iso (x.iso_power_one Unit), ih, Fintype.card_sum]
    simp [add_mul]
  · intro K L _ _ _ _ e ih
    rw [f.w_iso ((QBox.Iso.refl x).power e.symm), ih, Fintype.card_congr e]

lemma w_convex (hx : x.Full) :
    ConvexOn ℝ Set.univ (fun s => f.w (x.rescore s)) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  exact Law.vol_convex f.law 1 (hx.plant f.z)
    (((x.rescore s).plant f.z).hs) (((x.rescore t).plant f.z).hs)
    (((x.rescore (a • s + b • t)).plant f.z).hs) ha hb hab rfl

/-- Paying on one branch and the other: by convexity cannot do better
than paying half on both. -/
lemma w_strike [Nonempty A] (hx : x.Full) (y : QBox A E) (s : ℝ) :
    2 * f.w (x.concat y) - s ≤
      f.w (x.concat (y.shift (-s))) + f.w (y.concat (x.shift (-s))) := by
  let z := x.concat y
  let u := x.concat (y.shift (-s))
  let v := (x.shift (-s)).concat y
  have he : (2:ℝ)⁻¹ • (show z.C → ℝ from u.s) + (2:ℝ)⁻¹ • (show z.C → ℝ from v.s) = (z.shift (-s/2)).s := by
    funext c
    rcases c with c|c <;>
      simp [u,v,z,QBox.concat,QBox.shift] <;> ring
  have h := (f.w_convex (hx.concat y)).2 (Set.mem_univ u.s) (Set.mem_univ v.s)
    (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  rw [he] at h
  change f.w (z.shift (-s/2)) ≤ 2⁻¹ * f.w u + 2⁻¹ * f.w v at h
  rw [f.w_shift (hx.concat y)] at h
  rw [f.w_iso (y.iso_concat_flip _)]
  change 2 * f.w (x.concat y) - s ≤ f.w u + f.w v
  linarith

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
