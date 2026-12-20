module
public import OAI.NumberTheory.EllipticRank.Low.Wash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

variable (U : Film b.cold a) (f : b.reel.sig.Arr a c)

def total := b.Q.ht U.montage.zone

theorem total_nonneg : 0 ≤ b.total U := b.Q.ht_nonneg _

theorem total_sum : b.total U = Scale.sum (fun j => b.Q.ht (U.frame j)) := by
  rw [total,Film.montage_zone,b.Q.ht_pi U.frame]

theorem bay_floor (a : b.W) : b.Q.ht (bay a).den = 0 := by
  apply le_antisymm _ (b.Q.ht_nonneg _)
  apply (b.Q.ht_image_le ..).trans
  have : b.G.Small (Cable.J a) := (Cable.small (r := b.reel) (self := a)).mono b.le
  rw [b.Q.ht_pi (fun _ : Cable.J a => b.tape.den),Scale.sum_const,b.floor,mul_zero]

@[simp] theorem total_bot (a : b.W) : b.total (⊥ : Film b.cold a) = 0 := by
  rw [total_sum]
  change Scale.sum (fun _ => b.Q.ht (bay a).den) = 0
  rw [Scale.sum_const,b.bay_floor,mul_zero]

theorem total_lag : b.total (b.s.lag U) ≤ b.total U := by
  rw [total_sum,total_sum]
  obtain ⟨k,e⟩ := b.s.lag_sum
    (f := fun j => b.Q.ht (U.frame j)) (g := fun j => b.Q.ht ((b.s.lag U).frame j))
    (by legal) (by legal)
    (fun j => by rw [b.s.frame_lag]; split; exact b.bay_floor a; rfl)
  rw [← e]
  exact le_add_of_nonneg_right (b.Q.ht_nonneg _)

theorem total_prod (V : Film b.cold c) : b.total (U.prod V) = b.total U + b.total V := by
  rw [total_sum,total_sum,total_sum,← Scale.sum_add]
  · congr 1
    funext j
    rw [Film.frame_prod]
    exact b.Q.ht_prod ..
  all_goals legal

def voucher :=
  Scale.sumOn b.labels (fun p =>
    b.D * (U.image f).montage.dim - ((b.dye p U).image f).montage.dim)

theorem total_grade :
    b.total (U.ker f) + b.total (U.image f) ≤ b.total U ∧
    b.total (U.ker f) + b.total (U.image f) + b.voucher U f ≤ (1+b.Q.δ)*b.total U := by
  let Z : Film b.cold c := ⊥
  have im : (U.image f).montage.zone =
      U.montage.zone.image (b.cold.boost f) ⊔ Z.montage.zone := by
    rw [Film.montage_image,← b.cold.packs_hom,Descends.zone_image]
    simp [Z]
  have k : (U.ker f).montage.zone =
      U.montage.zone.whereIn (b.cold.boost f) Z.montage.zone := by
    rw [Film.ker, Film.montage_inf,Film.montage_pre,Sub.zone_inf,
      ← b.cold.packs_hom,Descends.zone_preimage]
    ext
    simp [Z]
    exact fun hx _ => U.montage.hi hx
  have zero : b.Q.ht Z.montage.zone = 0 := b.total_bot c
  have plain := b.Q.ht_whereIn_plain U.montage.zone (b.cold.boost f) Z.montage.zone
  have rebate := b.Q.ht_whereIn U.montage.zone (b.cold.boost f) Z.montage.zone
  rw [zero,add_zero,← k,← im] at plain rebate
  refine ⟨plain,?_⟩
  simp only [← b.cold_wash, ← b.hot_wash] at rebate
  simp only [Z,dye_bot,Film.montage_bot,Sub.leak_bot] at rebate
  exact rebate

end Booth
