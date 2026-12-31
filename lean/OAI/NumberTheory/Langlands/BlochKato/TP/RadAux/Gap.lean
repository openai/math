module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Orth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.SensorPair
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# A gap yields a true idempotent, hence quiet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux

variable {R : Type} [CommRing R] {P : Spectrum R}

private theorem nil (e : P.Trunc) {a : ℝ} (ha : 0 < a) (h : P.Above a e.val) :
    IsNilpotent e := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  have hp : 0 < n := Nat.cast_pos.mp ((one_div_pos.mpr ha).trans hn)
  have u := (above_pow h hp).mono ((div_lt_iff₀ ha).mp hn).le
  exact ⟨n, Spectrum.Trunc.ext ((e.val_pow n).trans u.eq)⟩

private theorem true_bit {e : P.Trunc} (he : IsIdempotentElem e)
    {I : Band} (hu : I.hi ≤ 1) (hw : 2 * I.lo ≤ I.hi) (h : P.slice I e.val = 0) :
    IsIdempotentElem e.val := by
  let c := P.cut I.hi e.val
  have cl : c = P.cut I.lo e.val := sub_eq_zero.mp h
  have hl : P.Below I.lo c := cl.symm ▸ P.below_cut _ _
  have hm : P.cut 1 (e.val*e.val) = e.val :=
    (e.val_mul e).symm.trans (congrArg Spectrum.Trunc.val he)
  have hc : IsIdempotentElem c :=
    (((hl.mul hl).mono ((two_mul _).symm.le.trans hw)).eq.symm.trans
      (P.cut_mul_cut_cut _ _ _)).trans ((P.cut_cut_left hu _).symm.trans (congrArg _ hm))
  have v : (P.truncate c).val = c := P.cut_cut_right hu _
  have ee : e = P.truncate c := by
    apply eq_of_isNilpotent_sub_of_isIdempotentElem he (hc.map P.truncate)
    apply nil _ I.hi_pos
    rw [Spectrum.Above,Spectrum.Trunc.val_sub,v,map_sub,P.cut_idem,sub_self]
  exact ((congrArg Spectrum.Trunc.val ee).trans v).symm ▸ hc

variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]
variable (hr : B.Radial E)
include hr

private theorem quiet {x : B.Trunc} (hx : IsIdempotentElem x.val) (ht : B.Tame x) :
    x ∈ B.quiet := by
  obtain ⟨a,ha⟩ := ht
  have low (ε : ℝ) (hε : 0 < ε) : B.cut ε x.val ∈ B.box (ε • a⁺) := by
    rw [← B.slice_upto ε hε]
    have f : B.slice (.upto ε hε) x.val ∈ B.wire (.upto ε hε) (ε • a⁺) :=
      B.layer.test ha fun _ _ h =>
        (smul_le_smul_of_nonneg_left (le_posPart _) h.1).trans
          (smul_le_smul_of_nonneg_right h.2 (posPart_nonneg a))
    exact f.2
  have m : x.val ∈ B.box a⁺ := by simpa only [x.below.eq,one_smul] using low 1 one_pos
  have n := (B.box a⁺).sub_mem (B.box_mono (posPart_nonneg _) B.one_mem) m
  have u : B.Below 1 (1-x.val) := by rw [Spectrum.Below,map_sub,x.below.eq,B.cut_one one_pos]
  have f : x.val*(1-x.val) = 0 := by rw [mul_sub,mul_one,hx.eq,sub_self]
  have b (ε : ℝ) (hε : 0 < ε) : B.Below ε x.val := by
    have g := orth m u f hr ε
    have k := orth n x.below ((mul_comm ..).trans f) hr ε
    rw [mul_sub, mul_one, sub_eq_zero] at g
    rw [map_sub, B.cut_one hε, sub_mul, one_mul, sub_eq_zero] at k
    exact g.trans k.symm
  have w : x.val ∈ B.wire .unit 0 := by
    refine hr.closed (I := .unit) (posPart_nonneg a) (fun ε hε => ⟨x.val_mem, ?_⟩)
    rw [zero_add, ← (b ε hε).eq]
    exact low ε hε
  exact ⟨w.2,b⟩

theorem gap {e : B.Trunc} (he : IsIdempotentElem e) (ht : B.Tame e)
    {I : Band} (hi : I.Pos) (hu : I.hi ≤ 1) (hw : 2 * I.lo ≤ I.hi) :
    e ∈ B.quiet ↔ B.slice I e.val = 0 :=
  ⟨fun h => B.slice_zero_of_below (h.2 _ hi),
   fun h => quiet hr (true_bit he hu hw h) ht⟩

theorem quiet_pair : B.SensorPair E ⊥ B.quiet where
  compact := (B.stone E).tidy_bot.compact
  le := ⟨0,bot_le⟩
  closed := B.quiet_compact E
  quiet_le := le_rfl
  test {e} he := by
    rw [AddSubgroup.mem_bot]
    refine ⟨fun h => ⟨⟨0,?_⟩,B.slice_zero_of_below (h.2 _ one_half_pos)⟩,
      fun ⟨t,f⟩ => (gap hr he t (I := .high) one_half_pos le_rfl (by norm_num [Band.high])).mpr f⟩
    change e.val ∈ B.family _ (fun r => r • 0)
    simp_rw [smul_zero,B.family_const]
    exact ⟨e.val_mem,h.1⟩

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
