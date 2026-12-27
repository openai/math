module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.Topology.Instances.ZMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# Cyclic Weil presentations and trace
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory
local notation "Ω" => AlgebraicClosure ℚ

/-- `Wheel E n` keeps the cyclic coordinates on a Weil restriction (`X`).
`j` indexes embeddings starting at some chosen index zero.
A Galois element permutes indices by `+χ` (surjectivity not required).
`s` increases index by one. -/
structure Wheel (E : AV ℚ) (n : ℕ) [NeZero n] where
  χ : GalAbs ℚ →ₜ* Multiplicative (ZMod n)
  X : AV ℚ
  proj : ZMod n → X.HomOver E.toGS Ω
  incl : ZMod n → E.HomOver X.toGS Ω
  incl_proj (i j) : incl i ≫ proj j = if i = j then 𝟙 _ else 0
  total : ∑ j, proj j ≫ incl j = 𝟙 _
  proj_gal (j) (σ : GalAbs ℚ) : (proj j).gal σ = proj (j + (χ σ).toAdd)
  s : End X.toGS
  s_proj (j) : s.baseChange Ω ≫ proj j = proj (j - 1)
  aug : X.Hom E
  aug_baseChange : aug.baseChange Ω = ∑ j, proj j
  diag : E.Hom X
  diag_proj (j) : diag.baseChange Ω ≫ proj j = 𝟙 _

namespace Wheel

open GS.NatHom

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

abbrev χm (σ : GalAbs ℚ) : ZMod n := (W.χ σ).toAdd

@[simp] lemma χm_one : W.χm 1 = 0 := by simp [χm]
@[simp] lemma χm_mul (σ τ : GalAbs ℚ) : W.χm (σ * τ) = W.χm σ + W.χm τ := by simp [χm]

attribute [reassoc] incl_proj s_proj diag_proj

lemma proj_ext {Y : GS (AlgebraicClosure ℚ)}
    {u v : Y ⟶ W.X.toGS.bc (algebraMap ℚ Ω)}
    (h : ∀ j, u ≫ W.proj j = v ≫ W.proj j) : u = v := by
  rw [← Category.comp_id u, ← Category.comp_id v, ← W.total]
  simp_rw [Preadditive.comp_sum, ← Category.assoc, h]

lemma incl_ext {Y : GS (AlgebraicClosure ℚ)}
    {u v : W.X.toGS.bc (algebraMap ℚ Ω) ⟶ Y}
    (h : ∀ j, W.incl j ≫ u = W.incl j ≫ v) : u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← W.total]
  simp_rw [Preadditive.sum_comp, Category.assoc, h]

lemma incl_gal (i : ZMod n) (σ : GalAbs ℚ) :
    (W.incl i).gal σ = W.incl (i + W.χm σ) := by
  refine W.proj_ext fun j => ?_
  obtain ⟨j, rfl⟩ : ∃ k, j = k + W.χm σ := ⟨_, (sub_add_cancel j _).symm⟩
  rw [incl_proj, ← W.proj_gal, ← comp_gal, incl_proj]
  simp only [add_left_inj]
  split <;> simp

@[reassoc]
lemma incl_aug (i : ZMod n) : W.incl i ≫ W.aug.baseChange Ω = 𝟙 _ := by
  simp [aug_baseChange, Preadditive.comp_sum, incl_proj]

lemma diag_baseChange : W.diag.baseChange Ω = ∑ i, W.incl i :=
  W.proj_ext fun j => by simp [Preadditive.sum_comp, diag_proj, incl_proj]

@[reassoc]
lemma pow_proj (a : ℕ) (j : ZMod n) : (W.s ^ a).baseChange Ω ≫ W.proj j = W.proj (j - a) := by
  induction a generalizing j with
  | zero => simp [End.one_def]
  | succ a ih =>
    rw [pow_succ, End.mul_def, comp_baseChange, Category.assoc, ih, s_proj, Nat.cast_succ, sub_add_eq_sub_sub]

@[reassoc]
lemma incl_pow (a : ℕ) (i : ZMod n) : W.incl i ≫ (W.s ^ a).baseChange Ω = W.incl (i + a) :=
  W.proj_ext fun j => by simp only [Category.assoc, pow_proj, incl_proj, eq_sub_iff_add_eq]

@[reassoc]
lemma incl_s (i : ZMod n) : W.incl i ≫ W.s.baseChange Ω = W.incl (i + 1) := by
  simpa using W.incl_pow 1 i

lemma s_pow : W.s ^ n = 1 := GS.baseChange_injective (L := Ω) (W.proj_ext fun j => by
  rw [pow_proj]
  simp [End.one_def])

/-- Identity Wheel, not a restriction from a degree-one field. -/
@[instance_reducible]
def one (E : AV ℚ) : Wheel E 1 where
  χ := 1
  X := E
  proj _ := 𝟙 _
  incl _ := 𝟙 _
  incl_proj i j := by simp [Subsingleton.elim i j]
  total := by simp
  proj_gal _ _ := id_gal _
  s := 1
  s_proj _ := rfl
  aug := 𝟙 _
  aug_baseChange := by simp
  diag := 𝟙 _
  diag_proj _ := rfl

/-- A relative layer; `tr` from the upper level to the lower; `Δ` from lower to upper. -/
structure Step (W : Wheel E n) (V : Wheel E m) where
  dvd : m ∣ n
  lower (σ : GalAbs ℚ) : ZMod.castHom dvd (ZMod m) (W.χm σ) = V.χm σ
  tr : W.X.Hom V.X
  incl_tr (i : ZMod n) : W.incl i ≫ tr.baseChange Ω = V.incl (ZMod.castHom dvd (ZMod m) i)
  Δ : V.X.Hom W.X
  Δ_proj (j : ZMod n) : Δ.baseChange Ω ≫ W.proj j = V.proj (ZMod.castHom dvd (ZMod m) j)

/-- Absolute layer (`tr` to `E`). -/
@[instance_reducible]
def absolute : Step W (one E) where
  dvd := one_dvd _
  lower _ := Subsingleton.elim ..
  tr := W.aug
  Δ := W.diag
  incl_tr := W.incl_aug
  Δ_proj := W.diag_proj

namespace Step

variable {W} {V : Wheel E m} (L : Step W V)

abbrev red : ZMod n →+* ZMod m := ZMod.castHom L.dvd _

attribute [reassoc] incl_tr Δ_proj

instance : Subsingleton (Step W V) := by
  constructor
  intro S T
  have ht : S.tr = T.tr := GS.baseChange_injective (L := Ω) (W.incl_ext fun i => by rw [incl_tr, incl_tr])
  have hd : S.Δ = T.Δ := GS.baseChange_injective (L := Ω) (W.proj_ext fun j => by rw [Δ_proj, Δ_proj])
  cases S
  cases T
  cases ht
  cases hd
  rfl

@[instance_reducible]
def trans {k : ℕ} [NeZero k] {U : Wheel E k} (M : Step V U) : Step W U where
  dvd := M.dvd.trans L.dvd
  lower σ := by rw [← ZMod.castHom_comp M.dvd L.dvd, RingHom.comp_apply, L.lower, M.lower]
  tr := L.tr ≫ M.tr
  Δ := M.Δ ≫ L.Δ
  incl_tr _ := by rw [comp_baseChange, incl_tr_assoc, incl_tr, ← RingHom.comp_apply, ZMod.castHom_comp]
  Δ_proj _ := by
    rw [comp_baseChange, Category.assoc, Δ_proj, Δ_proj, ← RingHom.comp_apply, ZMod.castHom_comp]

@[reassoc]
lemma tr_aug : L.tr ≫ V.aug = W.aug :=
  congrArg tr (Subsingleton.elim (L.trans V.absolute) W.absolute)

@[reassoc]
lemma diag_Δ : V.diag ≫ L.Δ = W.diag :=
  congrArg Δ (Subsingleton.elim (L.trans V.absolute) W.absolute)

lemma exists_step (dvd : m ∣ n)
    (h : ∀ σ, ZMod.castHom dvd (ZMod m) (W.χm σ) = V.χm σ) :
    Nonempty (Step W V) := by
  let r := ZMod.castHom dvd (ZMod m)
  let t := ∑ i, W.proj i ≫ V.incl (r i)
  have ht (i) : W.incl i ≫ t = V.incl (r i) := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [incl_proj_assoc, _root_.ite_eq_left rfl, Category.id_comp]
    · intro j _ h; rw [incl_proj_assoc, _root_.ite_eq_right (Ne.symm h), Limits.zero_comp]
    · simp
  have tg (σ : GalAbs ℚ) : t.gal σ = t := by
    refine W.incl_ext fun i => ?_
    obtain ⟨k, rfl⟩ : ∃ k, i = k + W.χm σ := ⟨_, (sub_add_cancel i _).symm⟩
    rw [ht, ← incl_gal, ← comp_gal, ht, incl_gal, map_add, h]
  let d := ∑ j, V.proj (r j) ≫ W.incl j
  have hd (j) : d ≫ W.proj j = V.proj (r j) := by
    simp [d, Preadditive.sum_comp, incl_proj, apply_ite]
  have dg (σ : GalAbs ℚ) : d.gal σ = d := by
    refine W.proj_ext fun j => ?_
    obtain ⟨k, rfl⟩ : ∃ k, j = k + W.χm σ := ⟨_, (sub_add_cancel j _).symm⟩
    rw [hd, ← proj_gal, ← comp_gal, hd, proj_gal, map_add, h]
  obtain ⟨t', ht'⟩ := GS.hom_descent t tg
  obtain ⟨d', hd'⟩ := GS.hom_descent d dg
  exact ⟨⟨dvd, h, t', fun i => by rw [ht', ht], d', fun j => by rw [hd', hd]⟩⟩

def ofLower (dvd : m ∣ n) (h : ∀ σ, ZMod.castHom dvd (ZMod m) (W.χm σ) = V.χm σ) :
    Step W V :=
  (exists_step dvd h).some

@[reassoc]
lemma pow_tr (a : ℕ) : (W.s ^ a) ≫ L.tr = L.tr ≫ (V.s ^ a) :=
  GS.baseChange_injective (L := Ω) (W.incl_ext fun i => by
    dsimp only
    rw [comp_baseChange, comp_baseChange, incl_pow_assoc, incl_tr_assoc, incl_tr, incl_pow, map_add, map_natCast])

@[reassoc]
lemma pow_Δ (a : ℕ) : (V.s ^ a) ≫ L.Δ = L.Δ ≫ (W.s ^ a) :=
  GS.baseChange_injective (L := Ω) (W.proj_ext fun j => by
    dsimp only
    rw [comp_baseChange, comp_baseChange, Category.assoc, Category.assoc, Δ_proj, pow_proj, pow_proj, Δ_proj,
      map_sub, map_natCast])

@[reassoc]
lemma s_tr : W.s ≫ L.tr = L.tr ≫ V.s := by simpa using L.pow_tr 1

@[reassoc]
lemma s_Δ : V.s ≫ L.Δ = L.Δ ≫ W.s := by simpa using L.pow_Δ 1

lemma red_surjective : Function.Surjective L.red := ZMod.castHom_surjective L.dvd

def fiber (j : ZMod m) : Finset (ZMod n) := {i | L.red i = j}

@[simp] lemma mem_fiber (i : ZMod n) (j : ZMod m) : i ∈ L.fiber j ↔ L.red i = j := by simp [fiber]

@[reassoc]
lemma tr_proj (j : ZMod m) : L.tr.baseChange Ω ≫ V.proj j = ∑ i ∈ L.fiber j, W.proj i :=
  W.incl_ext fun i => by simp [incl_tr_assoc, Preadditive.comp_sum, incl_proj, red]

@[reassoc]
lemma incl_Δ (j : ZMod m) : V.incl j ≫ L.Δ.baseChange Ω = ∑ i ∈ L.fiber j, W.incl i :=
  W.proj_ext fun i => by simp [Δ_proj, Preadditive.sum_comp, incl_proj, red, eq_comm]

include L
private lemma km_lt (k : ℕ) : m * k < n ↔ k < n / m := by
  have := L.dvd
  nth_rw 1 [← Nat.mul_div_cancel' this]
  exact Nat.mul_lt_mul_left (NeZero.pos m)

lemma fiber_red (i : ZMod n) :
    L.fiber (L.red i) = (Finset.range (n / m)).image (fun k => i + ((m * k : ℕ) : ZMod n)) := by
  ext j
  rw [mem_fiber, Finset.mem_image]
  constructor
  · intro h
    have h' : ((j - i).val : ZMod m) = 0 := by
      rw [← map_natCast L.red, ZMod.natCast_zmod_val, map_sub, h, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h'
    refine ⟨k, Finset.mem_range.mpr ((L.km_lt _).mp ?_), ?_⟩
    · rw [← hk]
      exact ZMod.val_lt _
    · rw [← hk, ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro ⟨k, _, rfl⟩
    rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private lemma fiber_injOn (i : ZMod n) :
    Set.InjOn (fun k => i + ((m * k : ℕ) : ZMod n)) (Finset.range (n / m)) := by
  intro k hk j hj h
  have := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt ((L.km_lt _).mpr (Finset.mem_range.mp hk)),
    ZMod.val_natCast_of_lt ((L.km_lt _).mpr (Finset.mem_range.mp hj))] at this
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) this

lemma card_fiber (j : ZMod m) : (L.fiber j).card = n / m := by
  obtain ⟨i, rfl⟩ := L.red_surjective j
  rw [fiber_red, Finset.card_image_of_injOn (L.fiber_injOn i), Finset.card_range]

lemma Δ_tr : L.Δ ≫ L.tr = (n / m) • 𝟙 _ := GS.baseChange_injective (L := Ω) (V.incl_ext fun j => by
  dsimp only
  rw [comp_baseChange, nsmul_baseChange, id_baseChange, incl_Δ_assoc, Preadditive.sum_comp,
    Preadditive.comp_nsmul, Category.comp_id]
  convert Finset.sum_const (s := L.fiber j) (V.incl j) using 1
  · exact Finset.sum_congr rfl fun i hi => (L.incl_tr i).trans (congrArg _ ((L.mem_fiber i _).mp hi))
  · rw [card_fiber])

lemma tr_Δ : L.tr ≫ L.Δ =
    ∑ k ∈ Finset.range (n / m), (W.s ^ m) ^ k :=
  GS.baseChange_injective (L := Ω) (W.incl_ext fun i => by
    dsimp only
    have hs : (∑ k ∈ Finset.range (n / m), (W.s ^ m) ^ k).baseChange Ω =
        ∑ k ∈ Finset.range (n / m), ((W.s ^ m) ^ k).baseChange Ω :=
      map_sum (GS.baseChangeAddHom _ _ _) _ _
    rw [comp_baseChange, incl_tr_assoc, incl_Δ, hs, Preadditive.comp_sum]
    rw [show ZMod.castHom L.dvd (ZMod m) = L.red from rfl, fiber_red, Finset.sum_image (L.fiber_injOn i)]
    exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul, incl_pow])

end Step

lemma diag_aug : W.diag ≫ W.aug = n • 𝟙 _ := by
  have h := W.absolute.Δ_tr
  rw [Nat.div_one] at h
  exact h

lemma aug_diag : W.aug ≫ W.diag = ∑ k ∈ Finset.range n, W.s ^ k := by
  have h := W.absolute.tr_Δ
  rw [Nat.div_one, pow_one] at h
  exact h

@[reassoc] lemma s_aug : W.s ≫ W.aug = W.aug := W.absolute.s_tr
@[reassoc] lemma diag_s : W.diag ≫ W.s = W.diag := W.absolute.s_Δ.symm

end Wheel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
