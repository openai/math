module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Sheet Arr PhaseRF

private theorem mask_gap {C : Sheet} {A B : C.Ob} {f g c : C.Arr} {S T : C.Cut}
    (ℓ : C.LocLen) (hc : c :ₒ A ⟶ B) (hf : f :ₒ A ⟶ A) (hg : g :ₒ B ⟶ B)
    (l : ℓ.Local B.full)
    (hs : S ≤ f.ker) (ht : g.ker ≤ T) :
    ℓ.gap (c.map S) T ≤ ℓ.arr (g ⊚ c - c ⊚ f) := by
  have cs := l.of_le (show c.map S ≤ B.full by wt)
  apply (ℓ.gap_anti_right cs ht).trans
  rwₒ [← comap_bot, ← ℓ.gap_map g cs, ℓ.gap_bot, ← map_comp]
  apply ℓ.mono (l.of_le (by wt))
  have m : f.map S = ⊥ := le_bot_iff.mp (map_le_iff_inf_le_comap.mpr (inf_le_of_left_le hs))
  conv_lhs => rw [← add_to_sub (show (g ⊚ c).Par (c ⊚ f) by wt)]
  apply (map_add_le ..).trans
  rw [map_comp, m, map_bot, sup_bot_eq]
  exact map_le_im ..

variable [EvalTheory] [KernelTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
  {P Q f : Profile G} {B : Box}

public theorem cross_vanish (h : F.Seeded R) (n w : ℝ)
    {U : Set G} (hU : MeasurableSet U) (hb : Q ≤ B.sector U)
    (thick : ∀ y, 0 < f y → ∀ z ∈ B.strip, z.g ∈ U →
      f y + B.h ≤ P (z * (Z.tau n)⁻¹ / y))
    (p : S) (ω : (W.place p.val).Ev) :
    let d := B.nuLo * pWeight p.val * f (R.θ n ⟨p, ω⟩)
    0 < d → ω.len.gap
      (((W.place p.val).redArr d (F.fam.eval B w)).map
        ((W.place p.val).spec d (F.fam.T w) (F.ker w P)))
      (F.locSlotKer p.val d B w Q) ≤ 0 := by
  intro d hd
  let t := logPrime p.val
  let a := R.α ⟨p, ω⟩
  let y := R.θ n ⟨p, ω⟩
  have hy : 0 < f y := (pos_of_mul_pos_right hd
    (mul_nonneg B.nuLo_pos.le (pWeight_pos _).le))
  let A : Box := ⟨B.band.translate (-t), f y + B.h, add_nonneg hy.le B.h_nonneg⟩

  have shift : B.translate ((-1 : ℤ) * logPrime p.val) ≤ A := by
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    exact ⟨le_rfl, le_add_of_nonneg_left hy.le⟩
  have cross : Box.Cross p.val d A B := by
    refine ⟨-1, shift, fun _ => ?_⟩
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Band.nuLo_translate]
    rw [min_eq_right (mul_le_of_le_one_right B.nuLo_pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (logPrime_pos _).le))),
      Real.exp_neg, exp_logPrime]
    change B.nuLo * (t / _) * f y ≤ t * _ * (f y + B.h - B.h)
    rw [add_sub_cancel_right, div_eq_mul_inv]
    exact le_of_eq (by ring)

  let M : Set (Z G) := Z.g ⁻¹' U
  have hm := Z.measurable_g hU
  let N := (· * a) ⁻¹' M
  have hn : MeasurableSet N := hm.preimage (by fun_prop)

  have ha : A.profile.piece N ≤ P := by
    intro z
    rw [Profile.piece_apply _ hn]
    by_cases hz : z ∈ N
    swap
    · exact (Set.indicator_of_notMem hz _).trans_le (P.nonneg z)
    rw [Set.indicator_of_mem hz]
    by_cases hz' : z ∈ A.strip
    swap
    · exact (A.profile_of_notMem hz').trans_le (P.nonneg z)
    rw [A.profile_of_mem hz']
    have hzB := (B.mem_strip_translate a⁻¹).mp hz'
    rw [inv_inv] at hzB
    have e : y = a * (Z.tau n)⁻¹ :=
      Z.ext (sub_eq_add_neg _ _) (by simp; rfl)
    have r := thick y hy _ hzB hz
    rw [mul_assoc, ← e, mul_div_cancel_right] at r
    exact r

  have l := h.k.loc p.property hd.le
  have left := (l.eval A w P).trans (l.anti A w ha)
  rw [l.piece _ _ _ hn, l.box, comap_bot] at left
  have right := l.anti B w (show Q ≤ B.profile.piece M from hb)
  rw [l.piece _ _ _ hm, l.box, comap_bot] at right

  have c := h.rf.isCross p.property hd.le cross
  have m := h.transport.loc_cross p.property hd.le ω cross shift w hm
  rw [zpow_neg_one, inv_inv] at m
  rw [← c.eval w, map_comp]
  exact (mask_gap ω.len (c.on w) (F.loc_on ..) (F.loc_on ..)
    (ω.local_full ((W.place p.val).local_red hd.le _)) left right).trans_eq m

end OAI.NumberTheory.BSD.RADCOM.ST
