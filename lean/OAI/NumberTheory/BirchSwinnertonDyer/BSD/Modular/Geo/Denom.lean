module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSoft

/-!
# Lifted residue basis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField
open scoped PowerSeries

variable {q : Nat.Primes}

namespace Island

variable (I : Island q)

/-- Image of a block. -/
def table : Subring (ProbeField q) := I.D.map tide.toRingHom

lemma table_level {x} (hx : x ∈ I.table) : ∃ a ∈ I.T, ‖a‖ = ‖x‖ := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨i,_,_,_,hc⟩ := DiskPos.normalize x
  exact ⟨_,I.mem_D.mp hx i,hc.trans
    ((norm_boundary _).trans (DiskFrac.norm_posDisk _)).symm⟩

lemma table_E {x} (hx : x ∈ I.table) : x ∈ E q :=
  let ⟨_,_,e⟩ := hx; e ▸ tide_mem _

/-- Localization at norm-one elements. -/
def Holds (x : ProbeField q) : Prop := ∃ d ∈ I.table, ‖d‖ = 1 ∧ d*x ∈ I.table

variable {I} {x y : ProbeField q}

namespace Holds

lemma of (hx : x ∈ I.table) : I.Holds x :=
  ⟨1,one_mem _,norm_one,by simpa⟩

lemma level (hx : I.Holds x) : ∃ a ∈ I.T, ‖a‖ = ‖x‖ := by
  obtain ⟨d,-,h,hy⟩ := hx
  simpa only [norm_mul,h,one_mul] using I.table_level hy

lemma mem (hx : I.Holds x) : x ∈ E q :=
  let ⟨_,hd,h,hy⟩ := hx
  mul_div_cancel_left₀ x (norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)) ▸
    div_mem (I.table_E hy) (I.table_E hd)

lemma add (hx : I.Holds x) (hy : I.Holds y) : I.Holds (x+y) := by
  obtain ⟨d,hd,h,hx⟩ := hx
  obtain ⟨e,he,g,hy⟩ := hy
  refine ⟨d*e,mul_mem hd he,by rw [norm_mul,h,g,one_mul],?_⟩
  rw [mul_add,mul_right_comm d e x,mul_assoc d e y]
  exact add_mem (mul_mem hx he) (mul_mem hd hy)

lemma mul (hx : I.Holds x) (hy : I.Holds y) : I.Holds (x*y) :=
  let ⟨d,hd,h,hx⟩ := hx
  let ⟨e,he,g,hy⟩ := hy
  ⟨d*e,mul_mem hd he,by rw [norm_mul,h,g,one_mul],by rw [mul_mul_mul_comm]; exact mul_mem hx hy⟩

lemma neg (hx : I.Holds x) : I.Holds (-x) :=
  let ⟨_,hd,h,hx⟩ := hx
  ⟨_,hd,h,by rw [mul_neg]; exact neg_mem hx⟩

lemma sub (hx : I.Holds x) (hy : I.Holds y) : I.Holds (x-y) := sub_eq_add_neg x y ▸ hx.add hy.neg

lemma inv (hx : I.Holds x) (n : ‖x‖ = 1) : I.Holds x⁻¹ :=
  let ⟨_,hd,h,hx⟩ := hx
  ⟨_,hx,by rw [norm_mul,h,n,one_mul],by
    rw [mul_inv_cancel_right₀ (norm_ne_zero_iff.mp (n.trans_ne one_ne_zero))]
    exact hd⟩

lemma div (hx : I.Holds x) (hy : I.Holds y) (n : ‖y‖ = 1) : I.Holds (x/y) :=
  div_eq_mul_inv x y ▸ hx.mul (hy.inv n)

lemma zero : I.Holds 0 := of (zero_mem _)

lemma sum {ι : Type} {s : Finset ι} {f : ι → ProbeField q}
    (h : ∀ i ∈ s, I.Holds (f i)) :
    I.Holds (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma disk {x : DiskPos q} (hx : x ∈ I.D) : I.Holds (tide x) :=
  of ⟨_,hx,rfl⟩

lemma slot : I.Holds (z q) := tide_X ▸ disk I.D_X

lemma scalar {a : ballCp q} (ha : a ∈ I.T) : I.Holds (algebraMap _ _ a.val) :=
  show I.Holds (algebraMap _ _ a) from (tide.commutes a) ▸ disk (I.D_constant ha)

lemma exists_of {x : ProbeField q} (hx : x ∈ E q) (le : ‖x‖ ≤ 1) :
    ∃ I : Island q, I.Holds x := by
  obtain ⟨x,rfl⟩ := hx
  change ‖boundary x‖ ≤ 1 at le
  rw [norm_boundary] at le
  obtain ⟨a,b,rfl,n⟩ := DiskFrac.divide_pos le
  obtain ⟨I,ha,hb⟩ := ((Island.eventually_D a).and (Island.eventually_D b)).exists
  refine ⟨I,?_⟩
  rw [map_div₀]
  exact (disk ha).div (disk hb) ((norm_boundary _).trans n)

end Holds

lemma lift_surf (x : Surf q) :
    ∃ y, Red y (wash x) ∧ ∀ I : Island q, I.Holds y := by
  have aux (f : (kq q)⟦X⟧) : ∃ y, Red y (wash (toLaurent _ f)) ∧
      ∀ I : Island q, I.Holds y := by
    obtain ⟨g,rfl⟩ := PowerSeries.map_surjective _ (unred_surjective q) f
    rw [← DiskPos.side_unram]
    exact ⟨_,red_tide _,fun I => .disk (I.D_unram _)⟩
  by_cases h : x = 0
  · exact ⟨0,by rw [h,map_zero]; exact .zero,fun _ => .zero⟩
  rcases LS.dichotomy x with ⟨f,rfl⟩ | ⟨f,e,-⟩
  · exact aux _
  obtain ⟨y,hy,hi⟩ := aux f
  rw [e,map_inv₀] at hy
  have ne := inv_ne_zero ((map_ne_zero wash).mpr h)
  exact ⟨y⁻¹,inv_inv (wash x) ▸ hy.inv ne,fun I => (hi I).inv (hy.norm ne)⟩

lemma lift_shore (I : Island q) {x : Surf q} (hx : x ∈ Shore q) :
    ∃ y ∈ F q, I.Holds y ∧ Red y (wash x) := by
  have const (a : kq q) :
      ∃ y ∈ F q, I.Holds y ∧ Red y (wash (algebraMap _ _ a)) := by
    obtain ⟨b,rfl⟩ := unred_surjective q a
    rw [wash.commutes]
    exact ⟨_,cpF _,.scalar (I.unram b),(red_int _).map_alg _⟩
  refine line.induct LS.trans_slot hx const ?_ ?_ ?_
  · intro a
    obtain ⟨_,m,h,r⟩ := const a
    rw [map_sub,wash_slot]
    exact ⟨_,sub_mem (zF q) m,.sub .slot h,(red_self (fresh_z q).norm.le).sub r⟩
  · rintro _ _ ⟨_,m,h,r⟩ ⟨_,n,g,s⟩
    rw [map_mul]
    exact ⟨_,mul_mem m n,h.mul g,r.mul s⟩
  · rintro t ⟨y,m,h,r⟩
    by_cases ne : t = 0
    · rw [ne,inv_zero,map_zero]
      exact ⟨0,zero_mem _,.zero,.zero⟩
    rw [map_inv₀]
    have hz := (map_ne_zero wash).mpr ne
    exact ⟨_,inv_mem m,h.inv (r.norm hz),r.inv hz⟩

end Island

namespace ProbeField

structure Roller (q : Nat.Primes) where
  J : Type
  r : Module.Basis J (Shore q) (Surf q)
  lift : J → ProbeField q
  good j : Red (lift j) (wash (r j))
  holds (I : Island q) (j) : I.Holds (lift j)

instance : Nonempty (Roller q) := by
  let r := Module.Basis.ofVectorSpace (Shore q) (Surf q)
  choose l hl hm using fun j => Island.lift_surf (r j)
  exact ⟨⟨_,r,l,hl,fun _ j => hm j _⟩⟩

namespace Roller

variable (T : Roller q)

lemma mem (j) : T.lift j ∈ E q :=
  let ⟨I⟩ := (inferInstance : Nonempty (Island q)); (T.holds I j).mem

abbrev band : Submodule (F q) (ProbeField q) :=
  Submodule.span (F q) (Set.range T.lift)

lemma smooth (I : Island q) (x : Surf q) :
    ∃ y ∈ T.band, I.Holds y ∧ Red y (wash x) := by
  let c := T.r.repr x
  have e : ∑ j ∈ c.support, (c j).val * T.r j = x :=
    T.r.linearCombination_repr x
  choose a am ah ar using fun j => I.lift_shore (c j).property
  refine ⟨∑ j ∈ c.support, a j * T.lift j,
    T.band.sum_mem (fun j _ => T.band.smul_mem (⟨_,am j⟩ : F q)
      (Submodule.subset_span (Set.mem_range_self j))),
    .sum (fun j _ => (ah j).mul (T.holds _ _)),?_⟩
  rw [← e,map_sum]
  exact .sum (fun j _ => by rw [map_mul]; exact (ar j).mul (T.good j))

variable {I : Island q} {x : ProbeField q}

lemma step (hx : I.Holds x) (hx0 : 0 < ‖x‖) :
    ∃ y ∈ T.band, I.Holds y ∧ ‖x-y‖ < ‖x‖ := by
  obtain ⟨a,am,ae⟩ := hx.level
  let d := algebraMap _ (ProbeField q) a.val
  have dm : d ∈ F q := cpF _
  have de : ‖d‖ = ‖x‖ := (norm_algebraMap' _ _).trans ae
  have dp := hx0.trans_eq de.symm
  have le : ‖x/d‖ ≤ 1 := by rw [norm_div,de,div_self hx0.ne']
  obtain ⟨r,er⟩ := wash_exists (div_mem (EB hx.mem) (FB dm))
  obtain ⟨y,ym,yh,yr⟩ := T.smooth I r
  refine ⟨d*y, T.band.smul_mem (⟨_,dm⟩ : F q) ym,.mul (.scalar am) yh,?_⟩
  rw [← de,← div_lt_one dp,← norm_div,sub_div,mul_div_cancel_left₀ _ (norm_pos_iff.mp dp)]
  exact ((red_self le).close yr).mpr er.symm

lemma approx_holds (hx : I.Holds x) {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ T.band, ‖x-y‖ < ε := by
  by_contra! bad
  let S : Set ℝ := {r | ∃ y ∈ T.band, I.Holds y ∧ ‖x-y‖ = r}
  have fin : S.Finite := (I.relTB.finite_levels he).subset (by
    rintro _ ⟨y,ym,yh,rfl⟩
    obtain ⟨a,ha,e⟩ := (hx.sub yh).level
    exact ⟨⟨_,⟨_,ha,rfl⟩,e⟩,bad y ym⟩)
  obtain ⟨_,⟨y,ym,yh,rfl⟩,mi⟩ := Set.exists_min_image _ id fin ⟨_,0,zero_mem _,.zero,rfl⟩
  obtain ⟨z,zm,zh,h⟩ := T.step (hx.sub yh) (he.trans_le (bad y ym))
  rw [sub_sub] at h
  exact h.not_ge (mi _ ⟨_,add_mem ym zm,yh.add zh,rfl⟩)

lemma approx_E (hx : x ∈ E q) {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ T.band, ‖x-y‖ < ε := by
  obtain ⟨a,ha⟩ := NormedField.exists_lt_norm (Cp q) ‖x‖
  let d : F q := ⟨_,cpF a⟩
  have hd : ‖x‖ < ‖d.val‖ := ha.trans_eq (norm_algebraMap' _ _).symm
  have dp : 0 < ‖d.val‖ := (norm_nonneg x).trans_lt hd
  obtain ⟨I,hi⟩ := Island.Holds.exists_of (div_mem hx (FE d.property))
    (by rw [norm_div]; exact (div_lt_one dp).mpr hd |>.le)
  obtain ⟨y,ym,ey⟩ := T.approx_holds hi (div_pos he dp)
  refine ⟨d.val * y,T.band.smul_mem d ym,?_⟩
  rw [← div_lt_div_iff_of_pos_right dp,← norm_div,sub_div,mul_div_cancel_left₀ _ (norm_pos_iff.mp dp)]
  exact ey

lemma approx (hx : x ∈ B q) {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ T.band, ‖x-y‖ < ε :=
  let ⟨_,ym,ey⟩ := closure_approx (E q) hx he
  let ⟨_,zm,ez⟩ := T.approx_E ym he
  ⟨_,zm,NA.trans_lt ey ez⟩

open Filter in
lemma expand (hx : x ∈ T.band) :
    ∀ᶠ s : Finset T.J in atTop, ∃ a : T.J → F q, (∑ j ∈ s, T.lift j * (a j).val) = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    refine (eventually_ge_atTop ({j} : Finset _)).mono fun s hs =>
      ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.singleton_subset_iff.mp hs)]
    · simp
    · intro i _ ne; simp [ne]
  | zero => exact .of_forall fun _ => ⟨fun _ => 0,by simp⟩
  | add _ _ _ _ h g =>
    apply (h.and g).mono
    rintro s ⟨⟨a,ea⟩,⟨b,eb⟩⟩
    exact ⟨fun i => a i+b i,by simp only [Subfield.coe_add,mul_add,Finset.sum_add_distrib,ea,eb]⟩
  | smul c x _ h =>
    apply h.mono
    rintro s ⟨a,ea⟩
    refine ⟨fun i => a i*c,?_⟩
    change _ = c.val*x
    rw [mul_comm _ x]
    simp only [Subfield.coe_mul,← mul_assoc,← Finset.sum_mul,ea]

end Roller
end ProbeField
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
