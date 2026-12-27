module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion

/-! # Comparison and reading arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Rope Shore P3.Paired Limits

namespace Basin
variable (B : Basin) (Y : Primary) {S : Set Nat.Primes}

/-- Coordinate on pier. -/
abbrev pierι (k) {n} (i : Center n) : (B.rope Y).cell k n i ⟶ B.pier Y k n :=
  (Calm.ι (B.spur D₀ Y k) i).carry

abbrev pierπ (k) {n} (i : Center n) : B.pier Y k n ⟶ (B.rope Y).cell k n i :=
  (Calm.π (B.spur D₀ Y k) i).carry

lemma pierι_in (k) {n} (i : Center n) : (B.pierι Y k i).In S :=
  (Calm.fits_ι _ _).strict_in

lemma pierπ_in (k) {n} (i : Center n) : (B.pierπ Y k i).In S :=
  (Calm.fits_π _ _).strict_in


@[reassoc] theorem pier_self (k) {n} (i : Center n) :
    B.pierι Y k i ≫ B.pierπ Y k i = 𝟙 _ := by
  rw [pierι,pierπ,← Calm.comp_carry,Calm.ι_π_self,Calm.id_carry]; rfl

@[reassoc] theorem pier_ne (k) {n} {i j : Center n} (ne : i ≠ j) :
    B.pierι Y k i ≫ B.pierπ Y k j = 0 := by
  rw [pierι,pierπ,← Calm.comp_carry,Calm.ι_π_ne _ ne,Calm.zero_carry]

theorem pier_total (k n) :
    ∑ i : Center n, B.pierπ Y k i ≫ B.pierι Y k i = 𝟙 _ := by
  simp_rw [pierι,pierπ,← Calm.comp_carry,← Calm.sum_carry,Calm.total,Calm.id_carry]


section
variable {k : ℕ} {n m : ℤ}

/-- Read into lanes. -/
def inbound (g : Grid P₀ k n 0 m) : B.pier Y k n ⟶ B.lane Y m :=
  ∑ i, ∑ j, B.pierπ Y k i ≫ (B.rope Y).run g i j ≫ (B.lines Y).give m j

/-- Spotlight at a tier. -/
def outbound (g : Grid P₀ 0 m k n) : B.lane Y m ⟶ B.pier Y k n :=
  ∑ i, ∑ j, (B.lines Y).take m i ≫ (B.rope Y).run g i j ≫ B.pierι Y k j

@[reassoc]
lemma pierι_inbound (g : Grid P₀ k n 0 m) (i) :
    B.pierι Y k i ≫ B.inbound Y g =
      ∑ j, (B.rope Y).run g i j ≫ (B.lines Y).give m j := by
  simp_rw [inbound,Preadditive.comp_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp_rw [pier_self_assoc]
  intro j _ h; simp [pier_ne_assoc _ _ _ h.symm]

@[reassoc]
lemma outbound_pierπ (g : Grid P₀ 0 m k n) (j) :
    B.outbound Y g ≫ B.pierπ Y k j =
      ∑ i, (B.lines Y).take m i ≫ (B.rope Y).run g i j := by
  simp_rw [outbound,Preadditive.sum_comp,Category.assoc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [pier_self,Category.comp_id]
  intro k _ h; simp [pier_ne _ _ _ h]

variable {Y} (x : Guarded S) (y : Entry S Y)

lemma run_under {l} (g : Grid P₀ k n l m) (i j) :
    ((B.rrope x y).run g i j).under = (B.rope Y).run g i j :=
  (B.rrope x y).map_run (Restrict.forget _ _) g i j

include x y

lemma run_in {l} (g : Grid P₀ k n l m) (i j) :
    ((B.rope Y).run g i j).In S := by
  rw [← B.run_under x y]
  exact Restrict.Hom.mem _

lemma inbound_in (g : Grid P₀ k n 0 m) : (B.inbound Y g).In S :=
  .sum (fun _ _ => .sum fun _ _ =>
    (B.pierπ_in Y k _).comp ((B.run_in x y g _ _).comp (B.give_in D₀ Y _)))

lemma outbound_in (g : Grid P₀ 0 m k n) : (B.outbound Y g).In S :=
  .sum (fun _ _ => .sum fun _ _ =>
    (B.take_in D₀ Y _).comp ((B.run_in x y g _ _).comp (B.pierι_in Y k _)))

lemma pierι_inbound_r (g : Grid P₀ k n 0 m) (i) :
    (B.pierι_in Y k i).restrict ≫ (B.inbound_in x y g).restrict =
      ∑ j, (B.rrope x y).run g i j ≫ (B.rlines x y).give m j := by
  apply Restrict.ext
  simp only [Restrict.sum_under,Restrict.comp_under,run_under]
  exact B.pierι_inbound Y g i

lemma outbound_pierπ_r (g : Grid P₀ 0 m k n) (j) :
    (B.outbound_in x y g).restrict ≫ (B.pierπ_in Y k j).restrict =
      ∑ i, (B.rlines x y).take m i ≫ (B.rrope x y).run g i j := by
  apply Restrict.ext
  simp only [Restrict.sum_under,Restrict.comp_under,run_under]
  exact B.outbound_pierπ Y g j
end

abbrev readOld (n) := B.inbound Y ((program P₀).readOld n)
abbrev readNew (n) := B.inbound Y ((program P₀).readNew n)
abbrev spotOld (k n) := B.outbound Y ((program P₀).spotOld k n)
abbrev spotNew (k n) := B.outbound Y ((program P₀).spotNew k n)

variable {Y} (x : Guarded S) (y : Entry S Y)

include x y

lemma readOld_in (n) : (B.readOld Y n).In S := B.inbound_in x y _
lemma readNew_in (n) : (B.readNew Y n).In S := B.inbound_in x y _
lemma spotOld_in (k n) : (B.spotOld Y k n).In S := B.outbound_in x y _
lemma spotNew_in (k n) : (B.spotNew Y k n).In S := B.outbound_in x y _

section
variable {C : Type*} [Category* C] [Preadditive C]
variable (J : Restrict B.R S ⥤ C) [J.Additive]
variable (T : Sums ((B.enter x y).map J).R)

lemma read_expand (n i) :
    (program P₀).read ((B.rlines x y).map J) T n i =
      J.map (B.pierι_in Y 1 i).restrict ≫
        (T n).lift (J.map (B.readOld_in x y n).restrict)
          (J.map (B.readNew_in x y n).restrict) := by
  simp only [BinSum.comp_lift, ← J.map_comp, readOld, readNew, pierι_inbound_r B x y,
    J.map_sum, Script.read]
  simp_rw [J.map_comp, Sys.map_run]
  rfl

lemma spot_expand (k n i) :
    (program P₀).spot ((B.rlines x y).map J) T k n i =
      (T n).desc (J.map (B.spotOld_in x y k n).restrict)
        (J.map (B.spotNew_in x y k n).restrict) ≫
        J.map (B.pierπ_in Y k i).restrict := by
  simp only [BinSum.desc_comp, ← J.map_comp, spotOld, spotNew, outbound_pierπ_r B x y,
    J.map_sum, Script.spot]
  simp_rw [J.map_comp, Sys.map_run]
  rfl

theorem expand : ((B.rrope x y).map J).Laws :=
  (B.rrope_laws x y).map J

theorem expand_realizes :
    (program P₀).Realizes ((B.enter x y).map J) ((B.rlines x y).map J) :=
  (B.enter_realizes x y).map J

end

end Basin

namespace Rope
variable {C : Type*} {D : Type*} [Category* C] [Category* D] {P : Config}
variable {J K : C ⥤ D}

@[instance_reducible] def Sys.mapped (X : Sys P C) (τ : J ⟶ K) :
    X.map J ⟶ X.map K where
  app a := τ.app (X.obj a)
  naturality e := by rw [← map_step, ← map_step]; exact τ.naturality _

lemma Lines.mapped {X : Sys P C} {R : ℤ → C} (L : Lines X R) (τ : J ⟶ K) :
    (L.map J).Inter (L.map K) (X.mapped τ) (fun n => τ.app (R n)) where
  give _ _ := τ.naturality _
  take _ _ := τ.naturality _

end Rope

namespace Basin

open SharedCat

variable (B : Basin) {S : Set Nat.Primes} {Y : Primary}
variable (x : Guarded S) (y : Entry S Y)
variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
variable (J : Restrict B.R S ⥤ C) [J.Additive]
variable (F : Expansion (B.expand x y J)) (he : F.Epic)
variable (T : Sums ((B.enter x y).map J).R)

include he

lemma predicts :
    (program P₀).Prediction F ((B.enter x y).map J) ((B.rlines x y).map J) T :=
  (program_correct F he).prediction (B.expand_realizes x y J) T

/-- Quasiisomorphism from the formal cube. -/
abbrev project : F.complex ⟶ ((B.enter x y).map J).complex' T :=
  (B.predicts x y J F he T).projection

example : QuasiIso (B.project x y J F he T) := inferInstance

lemma project_one :
    (B.project x y J F he T).f 1 =
      F.select 1 ≫ F.probe 0 1 first ≫
        J.map (B.give_in D₀ Y first).restrict ≫ (T 1).inr :=
  (B.predicts x y J F he T).projection_f_one (program_correct F he).sound


variable {J} {K : Restrict B.R S ⥤ C} [K.Additive]
variable (G : Expansion (B.expand x y K)) (ge : G.Epic)
variable (T' : Sums ((B.enter x y).map K).R)

@[reassoc] lemma project_natural (τ : J ⟶ K) :
    B.project x y J F he T ≫
      Pair.complexMap' T T' ((Pair.mapNatTrans ℤ τ).app _) =
      (cube ℕ).cochainMap (F.morph G ((B.rrope x y).mapped τ).slice) ≫
      B.project x y K G ge T' :=
  (B.predicts x y J F he T).naturality (B.predicts x y K G ge T') _
    ((B.rlines x y).mapped τ)

end Basin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
