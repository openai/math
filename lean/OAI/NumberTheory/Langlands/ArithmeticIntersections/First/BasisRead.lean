module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.AltRead

/-!
# Digit map on tapes, changing bases
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BasisRead

open OrdFrame NumberField Module

variable {K : Type} [Field K] {J : Type} [Fintype J] (b : Basis J ℤ (𝓞 K)) {l : ℕ+}

lemma centered (x : OKMod K l) :
    ∃! y, OKMod.mk K l y = x ∧ ∀ j, b.repr y j * 2 ∈ Set.Ioc (-((l : ℕ) : ℤ)) (l : ℕ) := by
  obtain ⟨z,rfl⟩ := OKMod.surjective_mk _ _ x
  let u := b.equivFun
  let c j := (u z j : ZMod l)
  refine ⟨u.symm (fun j => (c j).valMinAbs),⟨?_,?_⟩,?_⟩
  · have h (j) : ((l:ℕ):ℤ) ∣ (c j).valMinAbs - u z j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_eq_zero]
    choose r hr using h
    refine OKMod.mk_eq_mk.mpr ⟨u.symm r,u.injective ?_⟩
    rw [map_sub,u.apply_symm_apply,← nsmul_eq_mul,map_nsmul,u.apply_symm_apply]
    exact funext fun j => by rw [Pi.smul_apply,nsmul_eq_mul]; exact hr j
  · intro j
    rw [← b.equivFun_apply]
    change u (u.symm _) j * 2 ∈ _
    rw [u.apply_symm_apply]
    exact ZMod.valMinAbs_mem_Ioc _
  · rintro y ⟨hy,hb⟩
    obtain ⟨r,hr⟩ := OKMod.mk_eq_mk.mp hy
    symm
    apply u.injective
    rw [u.apply_symm_apply]
    funext j
    rw [ZMod.valMinAbs_spec]
    have he : u y j - u z j = ((l:ℕ):ℤ) * u r j := by
      rw [← Pi.sub_apply, ← map_sub, hr, ← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    constructor
    · unfold c
      symm
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨_,he⟩
    · rw [← b.equivFun_apply] at hb
      exact hb j

def rep (x : OKMod K l) := (centered b x).exists.choose

lemma mk_rep (x : OKMod K l) : OKMod.mk K l (rep b x) = x :=
  (centered b x).exists.choose_spec.1

lemma bound (x : OKMod K l) (j) :
    b.repr (rep b x) j * 2 ∈ Set.Ioc (-((l : ℕ) : ℤ)) (l : ℕ) :=
  (centered b x).exists.choose_spec.2 j

variable [NumberField K] {o : OrdFrame} (m : Axes o) (W U : Width o)

def digits (n : ℕ) (x : vec K m W n) : vec K m U n :=
  fun i => OKMod.mk _ _ (rep b (x i))

def digitsMap : (vecLab K m W).lab.Map (vecLab K m U).lab :=
  ⟨o.U.map (digits b m W U),⟨fun _ => ⟨digits b m W U _,trivial⟩,fun _ => rfl⟩⟩

theorem alternative {K' : Type} [Field K'] {l : Axes o} (f : Op K m K' l) :
    o.labScale.Small (fun n x => operate W U f n x -
      printSheet U n (f n (fun i => rep b (x i)))) :=
  small_of_centered b m W U f (fun _ x i => rep b (x i))
    (fun _ _ => funext (fun _ => mk_rep b _)) (fun _ _ _ => bound b _)

theorem small_seq :
    o.labScale.Small (fun n x => read K m W U n x - digits b m W U n x) :=
  alternative b m W U (fun _ => .id _)

theorem small :
    ALab.Small o.labScale.nulls (vecLab K m W).lab (vecLab K m U).lab
      (fun x => (readMap K m W U x : vecLab K m U) - digitsMap b m W U x) :=
  LabScale.small_reps _ _ (fun _ => rfl) (small_seq b m W U)

lemma cardrange :
    ∃ C, ∀ n, Nat.card (Set.range fun x : OKMod K n => rep b x - x.rep) ≤ C := by
  let d := OKMod.coord K
  let B i := (∑ j, |d (b j) i|) + 1
  let S := d ⁻¹' {f | ∀ i, f i ∈ Set.Icc (-B i) (B i)}
  have hs : S.Finite := (Set.Finite.pi' (fun _ => Set.finite_Icc _ _)).preimage d.injective.injOn
  refine ⟨Nat.card S, fun n => (Nat.card_mono
      (hs.image (fun y => ((n : ℕ) : 𝓞 K) * y)) ?_).trans (Nat.card_image_le hs)⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y,hy⟩ := OKMod.mk_eq_mk.mp ((mk_rep b x).trans x.mk_rep.symm)
  refine ⟨y, fun i => abs_le.mp ?_, hy.symm⟩
  have hn : (0:ℤ) < (n : ℕ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, ← nsmul_eq_mul, ← Pi.smul_apply,
      ← map_nsmul, nsmul_eq_mul, ← hy, map_sub, Pi.sub_apply]
  unfold B
  rw [mul_add,mul_one]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · nth_rw 1 [← b.sum_repr (rep b x)]
    rw [map_sum,Finset.sum_apply,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_smul,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,abs_mul]
    obtain ⟨_,_⟩ := bound b x j
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; omega) (abs_nonneg _)
  · obtain ⟨_,_⟩ := x.rep_bound i
    change |OKMod.coord K x.rep i| ≤ _
    rw [abs_le]; omega

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BasisRead
