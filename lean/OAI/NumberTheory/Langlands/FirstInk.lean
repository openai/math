module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
import OAI.NumberTheory.Langlands.Digit.DABasic
import OAI.ArithmeticGeometry.Langlands.QuotientLength

/-!
# Ink calculus: lengths, shifts, precision and inclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]

lemma boxOut_pi {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module (AinfC p) (M i)] (X Y : ∀ i, Submodule (AinfC p) (M i)) :
    boxOut p (Submodule.pi Set.univ X) (Submodule.pi Set.univ Y) =
      ∑ i, boxOut p (X i) (Y i) := by
  let S := Submodule.pi Set.univ X
  let N i := (Y i).comap (X i).subtype
  let r (i : ι) : S →ₗ[AinfC p] (X i) :=
    (LinearMap.proj i).restrict (fun _ hx ↦ hx i trivial)
  let f := LinearMap.pi (fun i ↦ (N i).mkQ.comp (r i))
  have hf : Function.Surjective f := by
    intro y
    choose x hx using (fun i ↦ (N i).mkQ_surjective (y i))
    exact ⟨⟨fun i ↦ x i, fun i _ ↦ (x i).2⟩,funext hx⟩
  have hk : f.ker = (Submodule.pi Set.univ Y).comap S.subtype := by
    ext x
    rw [LinearMap.mem_ker,funext_iff]
    simp only [f,LinearMap.pi_apply,LinearMap.comp_apply,Pi.zero_apply,
      ← LinearMap.mem_ker,Submodule.ker_mkQ]

    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
  rw [← boxOut_top_subtype,← hk,← boxLen_range,boxLen_range_surjective _ hf,boxLen_pi]
  exact Finset.sum_congr rfl fun _ _ ↦ (boxOut_eq_boxLen ..).symm

namespace ArithmeticIntersections.First

open Digit OrdFrame

section

variable {K : Type} [Field K] (ι : Type) [Fintype ι] (l : ℕ+)

local notation "A" => AinfC p
local notation "T" => AinfOrder p K
local notation "D" => (ι → OKMod K l)

lemma plate_out (I J : Ideal T) :
    boxOut p (plate p K ι I) (plate p K ι J) =
      Fintype.card ι * boxOut p (I.restrictScalars A) (J.restrictScalars A) := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    boxOut_pi (fun _ : ι ↦ I.restrictScalars A) (fun _ ↦ J.restrictScalars A)

variable (p K) in
/-- Standard write map on all coordinates. -/
def write : (ι → T) →ₗ[A] Loc p (DA p D) :=
  (inc p _).comp (page p K ι l)

open LinearMap

lemma ink_sup (I J : Ideal T) :
    ink p K ι l (I ⊔ J) = ink p K ι l I ⊔ ink p K ι l J := by
  have hp : plate p K ι (I ⊔ J) = plate p K ι I ⊔ plate p K ι J := by
    ext x
    simp only [mem_plate,Submodule.mem_sup]
    constructor
    · intro h
      choose a ha b hb e using h
      exact ⟨a,ha,b,hb,funext e⟩
    · rintro ⟨a,ha,b,hb,rfl⟩ i
      exact ⟨_,ha i,_,hb i,rfl⟩
  simp only [ink,hp,Submodule.map_sup]

lemma write_mem (x : ι → T) {I : Ideal T} (hx : ∀ i, x i ∈ I) :
    write p K ι l x ∈ ink p K ι l I :=
  ⟨x,(mem_plate ..).mpr hx,rfl⟩

lemma ink_qshift {q : ℚ} (hq : 0 ≤ q) (I : Ideal T) :
    qshift q (ink p K ι l I) =
      ink p K ι l (Submodule.map ((mulRight T) (boxScale p T q)) I) := by
  let m := (mulRight T) (boxScale p T q)
  have mx (x : ι → T) (i) : (boxBracket p q • x) i = m (x i) := by
    rw [Pi.smul_apply,Algebra.smul_def,mul_comm]
    rfl
  have eq (x) : qmul p _ q (write p K ι l x) = write p K ι l (boxBracket p q • x) := by
    rw [qmul_of_nonneg hq,map_smul]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    change qmul p _ q (write p K ι l x) ∈ _
    rw [eq]
    exact write_mem _ _ _ fun i ↦ ⟨_, (mem_plate ..).mp hx i,(mx x i).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    choose y hy e using (mem_plate ..).mp hx
    have : boxBracket p q • y = x := funext fun i ↦ (mx y i).trans (e i)
    exact ⟨_,write_mem ι l y hy,(eq y).trans (congrArg _ this)⟩

lemma ink_between {q : ℚ} {I : Ideal T} (hq : 0 ≤ q) (h : boxScale p T q ∈ I)
    {b : ℝ} (hb : (q:ℝ) * logP p ≤ b) :
    Between 0 b (ink p K ι l I) := by
  refine ⟨le_trans (shift_anti hb) ?_, by rw [shift_zero]; exact ink_le_std ..⟩
  rw [shift_q, ← ink_top p K ι l, ink_qshift _ _ hq]
  apply ink_mono
  rintro _ ⟨x,_,rfl⟩
  exact I.mul_mem_left _ h

/-! Precision calculus. -/

variable [NumberField K] [PPower p (ι → OKMod K l)]
variable {ι l}

lemma ker_write {I : Ideal T} (hi : ((l:ℕ):T) ∈ I) :
    (write p K ι l).ker ≤ plate p K ι I := by
  rintro x hx
  have eq : page p K ι l x = 0 := DA.inc_injective p D
    ((show inc p _ (page p K ι l x) = 0 from hx).trans (map_zero _).symm)
  exact (mem_plate ..).mpr fun i ↦ I.mem_of_dvd ((page_eq_zero ..).mp eq i) hi

lemma write_mem_iff {I : Ideal T} (hi : ((l:ℕ):T) ∈ I) (x : ι → T) :
    write p K ι l x ∈ ink p K ι l I ↔ ∀ i, x i ∈ I := by
  rw [← mem_plate,← Submodule.mem_comap]
  exact SetLike.ext_iff.mp (Submodule.comap_map_eq_self (ker_write hi)) x

variable (ι l)

lemma ink_inf {I : Ideal T} (hi : ((l:ℕ):T) ∈ I) (J : Ideal T) :
    ink p K ι l (I ⊓ J) = ink p K ι l I ⊓ ink p K ι l J := by
  refine le_antisymm (le_inf (ink_mono _ _ _ _ inf_le_left)
    (ink_mono _ _ _ _ inf_le_right)) ?_
  rintro _ ⟨hx,x,hx',rfl⟩
  exact write_mem _ _ x fun i ↦ ⟨(write_mem_iff hi x).mp hx i,
    (mem_plate ..).mp hx' i⟩

lemma ink_out (I : Ideal T) {J : Ideal T} (hj : ((l:ℕ):T) ∈ J) :
    boxOut p (ink p K ι l I) (ink p K ι l J) =
      Fintype.card ι * boxOut p (I.restrictScalars A) (J.restrictScalars A) :=
  (boxOut_map_eq (write p K ι l) _ (ker_write hj)).trans (plate_out ..)

lemma ink_gap (I : Ideal T) {J : Ideal T} (hj : ((l:ℕ):T) ∈ J) :
    boxGap p (ink p K ι l I) (ink p K ι l J) =
      Fintype.card ι * boxGap p (I.restrictScalars A) (J.restrictScalars A) := by
  rw [boxGap,ink_out _ _ _ hj,ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

lemma ink_gap_std {I : Ideal T} (hi : ((l:ℕ):T) ∈ I) :
    boxGap p (std p _) (ink p K ι l I) = Fintype.card ι * boxReal p (T ⧸ I) := by
  rw [← ink_top p K ι l,ink_gap _ _ _ hi]
  have h : boxLen p (T ⧸ I) = _ := boxLen_quotient (I.restrictScalars A)
  rw [boxReal,h]
  rfl

end

/-! Reading in ordinary geometry. -/

open _root_.MeasureTheory Filter

variable {o : OrdFrame} {F : GField}

lemma physical_gap_congr {D : Type} [AddCommGroup D] {U V U' V' : DShell p D}
    (h : ∀ u ∈ slit p, boxGap p (U u) (V u) = boxGap p (U' u) (V' u)) :
    (physical p D).gap U V = (physical p D).gap U' V' :=
  setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ congrArg _ (h u hu)

lemma physical_gap_zero {D : Type} [AddCommGroup D] {U V : DShell p D}
    (h : ∀ u ∈ slit p, U u ≤ V u) :
    (physical p D).gap U V = 0 := by
  change gapOn .. = _
  unfold gapOn
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) (fun u hu ↦ ?_)).trans
    (integral_zero _ _)
  rw [boxGap,boxOut_zero (h _ hu), ENNReal.toReal_zero, mul_zero]

lemma ord_gap_congr {D : ℕ → Type} [∀ n, AddCommGroup (D n)] {U V U' V' : OShell p D}
    (h : ∀ᶠ n in o.U.f, ∀ u ∈ slit p,
      boxGap p (U n u) (V n u) = boxGap p (U' n u) (V' n u)) :
    (o.digitScale.geom p D).gap U V = (o.digitScale.geom p D).gap U' V' := by
  unfold Scale.geom
  dsimp only
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [h] with n hn
  rw [physical_gap_congr hn]

lemma ord_gap_zero {D : ℕ → Type} [∀ n, AddCommGroup (D n)] {U V : OShell p D}
    (h : ∀ᶠ n in o.U.f, ∀ u ∈ slit p, U n u ≤ V n u) :
    (o.digitScale.geom p D).gap U V = 0 := by
  unfold Scale.geom
  dsimp only
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  rw [physical_gap_zero hn, zero_div]

lemma readInk_gap_zero {I J : ℕ → ℝ → Ideal (AinfOrder p F)}
    (m : Axes o) (W : Width o)
    (h : ∀ᶠ n in o.U.f, ∀ u ∈ slit p, I n u ≤ J n u) :
    (o.digitScale.geom p _).gap (readInk m W I) (readInk m W J) = 0 :=
  ord_gap_zero (h.mono fun _ hn u hu ↦ ink_mono _ _ _ _ (hn u hu))

end ArithmeticIntersections.First
end OAI.NumberTheory.Langlands
