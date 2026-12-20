module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Walls
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rational
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Has
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Kernel
open CategoryTheory AG AG.Space AG.Kernel

variable {F : Type} [Field F] {E : Curve} [E.Smooth F]
variable {P : E.Proj F} {a b : ℕ}

section Unary

variable [IsAlgClosed F] [CubeLaw] [Unary] [JetDivision]

/-- Remove the common point from two vanishing conditions to get BPF. -/
theorem factor_pair
    {u v : (E.X F).Fn} (hu : u ∈ (a • E.theta F).sects)
    (hv : v ∈ (b • E.theta F).sects)
    (hne : u ≠ 0)
    (hs : ∀ Q : E.X F (.self F), u Q = 0 → v Q = 0 → Q = P) :
    ∃ q ≤ a, ∃ f ∈ (a • E.theta F - q • E.thetaAt P).sects,
      ∃ g ∈ (b • E.theta F - q • E.thetaAt P).sects,
      u = E.zAt P ^ q * f ∧ v = E.zAt P ^ q * g ∧ Bpf f g := by
  classical
  let S := (Finset.range (a+1)).filter fun q => E.Van P q u ∧ E.Van P q v
  have hS (q) : q ∈ S ↔ E.Van P q u ∧ E.Van P q v := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    by_contra! hb
    exact hne ((Line.HasDiv.nsmul_theta a).eq_zero_of_van (by omega) hu h.1)
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image id ⟨0, by simp only [hS,van_zero_order,and_self]⟩
  obtain ⟨f,hf,ef⟩ := ((hS q).mp hq).1.divide hu
  obtain ⟨g,hg,eg⟩ := ((hS q).mp hq).2.divide hv
  have hqa : q ≤ a := Finset.mem_range.mp (Finset.mem_filter.mp hq).1 |> Nat.le_of_lt_succ
  refine ⟨q,hqa,f,hf,g,hg,ef,eg,(bpf_iff_point hf hg).mpr ?_⟩
  intro Q h1 h2
  have he : Q = P := hs Q
    (by rw [ef, Fn.mul_apply, h1, mul_zero])
    (by rw [eg, Fn.mul_apply, h2, mul_zero])
  subst Q
  refine q.lt_succ_self.not_ge (hmax (q+1) ((hS _).mpr ⟨?_,?_⟩))
  · rw [ef]
    exact van_zAt_pow.mul ((van_one_iff_eval P hf).mpr h1)
  · rw [eg]
    exact van_zAt_pow.mul ((van_one_iff_eval P hg).mpr h2)

end Unary

variable {ι : Type} {c : ι → Color} {I : OptI F} {s : Finset ι} {e : Color}
variable {i : ι}

private theorem mask_axis (his : i ∈ s) (L : Line ((c i).curve E |>.X F)) :
    (L.pull (E.axis F c i)).pull (E.axes F c (Subtype.val : s → ι) ≫ E.pad F c Subtype.val)
      = L.pull (E.axis F c i) := by
  have h := E.pad_axis F c Subtype.val_injective (⟨i,his⟩ : s)
  dsimp only at h
  rw [← Line.pull_comp, Category.assoc, h]
  rfl

theorem axis_theta_supported (I : OptI F) (his : i ∈ s) (hi : c i = e) (a : ℕ) :
    Supported I s
      ((a • (e.curve E).theta F).pull (E.axisAt F e c i))
      (a • (QMat.unitRow i).sq) := by
  subst e
  rw [axisAt_self]
  refine ⟨?_,mask_axis his _⟩
  rw [Line.pull_nsmul,QMat.sq_unitRow]
  exact (HasWidth.axis i).nsmul a

theorem axis_thetaAt_supported (I : OptI F) (his : i ∈ s) (hi : c i = e)
    (P : (e.curve E).Proj F) (a : ℕ) :
    Supported I s
      ((a • (e.curve E).thetaAt P).pull (E.axisAt F e c i))
      (a • (QMat.unitRow i).sq) := by
  subst e
  rw [axisAt_self]
  refine ⟨?_,mask_axis his _⟩
  rw [Line.pull_nsmul, thetaAt, ← Line.pull_comp, ← E.row_unitRow I c i]
  exact (HasWidth.theta_affine (.unitRow i) _).nsmul a

/-! ## Paired cuts -/

variable {J : Type} [Fintype J] {N : Line (E.powX F c)} {T : HMat ι}
variable [RR] [DivLES]

/-- Paired axes rectangle. Assume total decrement by all degrees lands
in PD; and that the target section dies at rectangle depth given by
the first degree in each pair (first member assumed nonzero).
Then write it as a sum over all members. -/
theorem paired_rectangle [IsAlgClosed F] [CubeLaw] [Unary] [JetDivision]
    (hN : Supported I s N T)
    {z : J → ι} {a b : J → ℕ}
    (hz : Function.Injective z) (hzs : ∀ j, z j ∈ s) (he : ∀ j, c (z j) = e)
    (hp : (T - ∑ j, (a j + b j) • (QMat.unitRow (z j)).sq).PosDefOn s)
    {u v : J → ((e.curve E).X F).Fn}
    {P : J → (e.curve E).Proj F}
    (hu : ∀ j, u j ∈ (a j • (e.curve E).theta F).sects)
    (hv : ∀ j, v j ∈ (b j • (e.curve E).theta F).sects)
    (hne : ∀ j, u j ≠ 0)
    (hs : ∀ j (Q : (e.curve E).X F (.self F)), u j Q = 0 → v j Q = 0 → Q = P j)
    {x} (hx : x ∈ N.sects)
    (hzx : ∀ ⦃R⦄ (y : E.powX F c R),
      (∀ j, (e.curve E).zAt (P j) (E.axisAt F e c (z j) y) ^ a j = 0) → x y = 0) :
    ∃ f g : J → (E.powX F c).Fn,
      (∀ j, f j ∈ (N - (a j • (e.curve E).theta F).pull (E.axisAt F e c (z j))).sects) ∧
      (∀ j, g j ∈ (N - (b j • (e.curve E).theta F).pull (E.axisAt F e c (z j))).sects) ∧
      x = ∑ j, ((E.axisAt F e c (z j)).comap (u j) * f j +
        (E.axisAt F e c (z j)).comap (v j) * g j) := by
  choose q hq r hr t ht eu ev hbpf using
    fun j => factor_pair (hu j) (hv j) (hne j) (hs j)
  let z' (j) := E.axisAt F e c (z j)
  let Pm (j) := (QMat.unitRow (z j)).sq
  let L (j) := (q j • (e.curve E).thetaAt (P j)).pull (z' j)
  let M (j) (n : ℕ) := (n • (e.curve E).theta F).pull (z' j)
  let w (j) := (z' j).comap ((e.curve E).zAt (P j) ^ q j)
  have hL (j) : Supported I s (L j) (q j • Pm j) :=
    axis_thetaAt_supported I (hzs j) (he j) (P j) _
  have hM (j n) : Supported I s (M j n) (n • Pm j) :=
    axis_theta_supported I (hzs j) (he j) n
  have hw (j) : w j ∈ (L j).sects := Line.comap_mem _ _ (Line.pow_mem (zAt_mem ..) _)
  have hc : Cuts w Finset.univ := cuts_axis hz.injOn fun j _ =>
    ⟨e,P j,q j,he j,by dsimp only [w,z']; rw [map_pow]⟩
  have hpm (j) : 0 ≤ Pm j := QMat.sq_nonneg _
  have hp' : (T - ∑ j, q j • Pm j).PosDefOn s :=
    hp.of_le (sub_le_sub_left (Finset.sum_le_sum fun j _ =>
      nsmul_le_nsmul_left (hpm j) ((hq j).trans (Nat.le_add_right ..))) T)
  obtain ⟨d,hd,ex⟩ := hN.cuts (fun j _ => hL j) hp' (fun j _ => nsmul_nonneg (hpm j) _)
    hc (fun j _ => hw j) hx (fun _ y hy => hzx y fun j =>
      pow_eq_zero_of_le (hq j) (hy j (Finset.mem_univ _)))
  have decomp (j) : ∃ f ∈ (N - M j (a j)).sects, ∃ g ∈ (N - M j (b j)).sects,
      w j * d j = (z' j).comap (u j) * f + (z' j).comap (v j) * g := by
    have hle : (a j + b j) • Pm j ≤ ∑ i, (a i + b i) • Pm i :=
      Finset.single_le_sum (f := fun i => (a i + b i) • Pm i)
        (fun i _ => nsmul_nonneg (hpm i) _) (Finset.mem_univ _)
    have hpos : ((T - q j • Pm j) - (a j • Pm j - q j • Pm j) -
        (b j • Pm j - q j • Pm j)).PosDefOn s := by
      rw [sub_sub_sub_cancel_right, sub_sub_eq_add_sub, add_sub_right_comm,
        sub_sub, ← add_smul]
      exact hp.of_le ((sub_le_sub_left hle T).trans
        (le_add_of_nonneg_right (nsmul_nonneg (hpm j) _)))
    obtain ⟨f,hf,g,hg,ed⟩ := (hN.sub (hL j)).bpf
      ((hM j _).sub (hL j)) ((hM j _).sub (hL j)) hpos
      (Line.comap_mem _ (z' j) (hr j)) (Line.comap_mem _ (z' j) (ht j))
      ((hbpf j).comap (z' j)) (hd j (Finset.mem_univ _))
    rw [sub_sub_sub_cancel_right] at hf hg
    exact ⟨f,hf,g,hg,by rw [ed, eu, ev, map_mul, map_mul, mul_add, mul_assoc, mul_assoc]⟩
  choose f hf g hg e using decomp
  exact ⟨f,g,hf,hg,ex.trans (Finset.sum_congr rfl fun j _ => e j)⟩

end OAI.NumberTheory.BSD.RADCOM.Curve.Kernel
