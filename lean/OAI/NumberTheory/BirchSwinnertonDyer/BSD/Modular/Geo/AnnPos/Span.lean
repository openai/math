module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.BlockLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Soft.AnnSoft

/-!
# Finite span over a parameter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common IsLocalRing

variable {q : Nat.Primes}

namespace AnnPos

variable (t : Thickness q)

def height (x : AnnPos t) :=
  max ‖algebraMap _ (Disk q) (coords t x).1‖ ‖algebraMap _ (Disk q) (coords t x).2‖

lemma height_pair (a b) :
    height t (pair t a b) =
      max ‖algebraMap _ (Disk q) a‖ ‖algebraMap _ (Disk q) b‖ := by
  rw [height,coords_pair]

lemma height_scale (a : ballCp q) (x) :
    height t (algebraMap _ _ a * x) = ‖a‖ * height t x := by
  obtain ⟨b,c,rfl⟩ := exists_pair x
  rw [const,disk_pair,height_pair,height_pair,map_mul,map_mul,
    DiskPos.toDisk_algebraMap,norm_mul,norm_mul,norm_algebraMap',
    mul_max_of_nonneg _ _ (norm_nonneg a)]
  rfl

lemma height_lt {x} (l : side t false x = 0) (r : side t true x = 0) :
    height t x < 1 := by
  obtain ⟨a,b,rfl⟩ := exists_pair x
  simp [pair, side_disk] at r
  simp [pair, side_disk,r] at l
  rw [height_pair]
  exact max_lt (DiskPos.side_zero.mp r) (DiskPos.side_zero.mp l)

open Soft

variable {t} {I : Island q}

def block (h : t.val ∈ I.T) : Block (Soft.ann t) I where
  T := piece t I
  complete := piece_complete h
  const := const_piece h
  const_le _ := (ann_const ..).le
  height := height t
  scale := height_scale t
  divide {x} hx := by
    have aux (a) (ha : a ∈ I.D) : ∃ d ∈ I.T, ‖d‖ = ‖algebraMap _ (Disk q) a‖ :=
      let ⟨d,hd,e,_⟩ := (DiskPos.block I).divide ha
      ⟨d,hd,e⟩
    obtain ⟨a,b,rfl⟩ := exists_pair x
    rw [mem_piece h,coords_pair] at hx
    rw [height_pair]
    obtain ⟨d,hd,e⟩ := max_rec' (fun z => ∃ d ∈ I.T, ‖d‖ = z) (aux a hx.1) (aux b hx.2)
    obtain ⟨u,eu⟩ := (DiskPos.scale_dvd d a).mpr (by rw [e]; exact le_max_left ..)
    obtain ⟨v,ev⟩ := (DiskPos.scale_dvd d b).mpr (by rw [e]; exact le_max_right ..)
    exact ⟨d,hd,e,pair t u v,by rw [const,disk_pair,eu,ev]⟩

lemma normalize (x : AnnPos t) (hx : x ≠ 0) :
    ∃ (d : ballCp q) (y : AnnPos t), x = algebraMap _ _ d * y ∧ ∃ b, side t b y ≠ 0 := by
  obtain ⟨I,h,g⟩ := ((Island.eventually_mem t.val).and (eventually_piece x)).exists
  obtain ⟨d,_,e,y,rfl⟩ := (block h).divide g
  refine ⟨d,y,rfl,?_⟩
  change ‖d‖ = height t _ at e
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr fun hd => hx (by rw [hd,map_zero,zero_mul])
  rw [height_scale] at e
  by_contra! hn
  exact (mul_lt_of_lt_one_right hp (height_lt t (hn _) (hn _))).ne e.symm

open scoped PowerSeries

private lemma approx (h : t.val ∈ I.T)
    (b : Bool) (f : AnnPos t) (hf : side t b f ≠ 0)
    (u : (kq q)⟦X⟧) :
    ∃ c : Fin (side t b f).order.toNat → ballCp q,
      (∀ i, c i ∈ I.T) ∧ ∃ z ∈ piece t I,
        u = side t b ((∑ i, algebraMap _ _ (c i) * algebraMap (DiskPos q) _ DiskPos.X ^ i.val)
          + f * z) := by
  obtain ⟨a,v,e⟩ := PS.divide hf u
  choose c hc cr using fun i => I.lift (a i)
  obtain ⟨w,hw,wr⟩ := I.D_lift v
  refine ⟨c,hc,_,disk_piece h hw,?_⟩
  simpa only [map_add,map_sum,map_mul,map_pow,side_const,side_disk,DiskPos.side_X,cr,wr]

abbrev Part (f : AnnPos t) (b) := Fin (side t b f).order.toNat

def mon (n : ℕ) : AnnPos t := algebraMap (DiskPos q) _ DiskPos.X ^ n

def symbol (f : AnnPos t) : Part f false ⊕ Part f true → AnnPos t :=
  Sum.elim (fun i => mon i.val * X t) (fun i => mon i.val)

private lemma covers (h : t.val ∈ I.T) (f : AnnPos t)
    (hf : ∀ b, side t b f ≠ 0) (g : f ∈ piece t I) :
    (block h).Covers f (symbol f) where
  base := g
  mem := by
    have hm (n) : mon n ∈ piece t I := (piece t I).pow_mem (disk_piece h I.D_X) n
    rintro (i|i)
    · exact mul_mem (hm _) (X_piece h)
    · exact hm _
  approx y := by
    obtain ⟨d,hd,w,hw,ew⟩ := approx h true f (hf _) (side t true y)
    let r := y - ((∑ i, algebraMap _ _ (d i) * mon i.val) + f*w)
    have rt : side t true r = 0 := by
      rw [map_sub,sub_eq_zero]; exact ew
    have rf : PowerSeries.constantCoeff (side t false r) = 0 := by
      rw [center_side,← center_side t true,rt,map_zero]
    obtain ⟨u,eu⟩ := PowerSeries.X_dvd_iff.mpr rf
    obtain ⟨c,hc,z,hz,ez⟩ := approx h false f (hf _) u
    refine ⟨Sum.elim c d,by rintro (i|i); exact hc _; exact hd _,
      z * X t + w, add_mem (mul_mem hz (X_piece h)) hw,?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,symbol,← mul_assoc,← Finset.sum_mul]
    have alg (a b : AnnPos t) :
        y - (a * X t + b + f * (z * X t + w)) =
        y - (b + f*w) - X t * (a + f*z) := by ring
    rw [alg]
    change height t (r - _) < 1
    apply height_lt
    · rw [map_sub,eu,map_mul,side_X,ez]; exact sub_self _
    · rw [map_sub,rt,map_mul,side_X]; simp

lemma span (f : maximalIdeal (AnnPos t)) (hf : ∀ b, side t b f.val ≠ 0) (y : AnnPos t) :
    ∃ a : _ → DiskPos q, y = ∑ i, DiskPos.eval f (a i) * symbol f.val i := by
  obtain ⟨I,h,g,e⟩ := ((Island.eventually_mem t.val).and
    ((eventually_piece f.val).and (eventually_piece y))).exists
  have := (Soft.ann t).hasEval
  exact (covers h f.val hf g).span f y e

end AnnPos
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
