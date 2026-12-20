module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rig
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Bounds
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Blade
import OAI.NumberTheory.BSD.RADCOM.C04.First.RadBasic

/-!
# Integral slicer uniform in pages
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

open OAI.NumberTheory.RankCircuits
open scoped Matrix

private def tuft {ι : Type} [Fintype ι] (s : Slot ι) (i : ι) (M : Motif E k) (u : ℝ) :
    Submodule KB (s.idx → KB) :=
  s.row (fun _ => E.adapt _ M.P) {y | M.test u (y i)}

private lemma slicer {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Slot ι) (i : ι) (hi : 0 < s.span i)
    (R : Rig a) (P : Label E k)
    {z} {L : s.Op i KB} (h : PrefixSplit (E.adapt _ P) (s.count i R.d) z L)
    (u : ℝ) :
    let J := tuft s i (R.joint P) u
    let A := s.blade i L
    let B := z • (1 : Matrix s.idx s.idx KB) - A
    J.map A.vecMulLinear ≤ tuft s i (R.sail P) u ∧
    J.map B.vecMulLinear ≤ tuft s i (R.hull P) u := by
  intro J A B
  let ops : s.Ops KB := fun _ => E.adapt _ P
  have hok : ∀ j, IsUnit (ops j) := fun _ => E.adapt_unit ..
  let tj := {x : s.idx | (R.joint P).test u (s.ages x i)}
  let ts := {x : s.idx | R.hit u (s.ages x i)}
  let th := {x : s.idx | u ≤ R.B.h}
  let Q := s.prod ops
  have hq : IsUnit Q := s.prod_isUnit hok

  change (rs Q tj).map _ ≤ rs Q ts ∧ (rs Q tj).map _ ≤ rs Q th
  rw [rs_map, rs_map]
  by_cases hu : u ≤ R.B.h
  · have hiA : rs A univ ≤ rs Q ts := by
      refine (rs_le_rs hq).mpr ?_
      intro x _ y hy
      have hs : s.count i R.d ≤ (y.2 i).val :=
        not_lt.mp fun lt => hy (R.hit_inside hu ((s.pos_le_iff i hi _ _).mpr lt))
      unfold A Q
      rw [s.inv_prod hok, Slot.blade, ← s.prod_mul]
      by_contra hne
      apply (Slot.prod_entry_ne hne).2 i
      rw [Function.update_self]
      exact h.right (hok i) hs _
    constructor
    · refine le_trans (rs_le.mpr ?_) hiA
      intro x _
      change Q x ᵥ* A ∈ _
      rw [Matrix.vecMul_eq_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_rs _ (mem_univ i))
    · rw [show th = univ by ext; simp [th,hu], rs_top hq]
      exact le_top
  have hit : tj ⊆ ts := fun _ (hx : _ ∨ _) => hx.resolve_right hu
  have he (x : s.idx) (hx : x ∈ tj) : (Q * A) x = z • Q x := by
    have hj := (s.pos_le_iff i hi _ _).mp (R.hit_outside (le_of_not_ge hu) (hit hx))
    exact funext fun y => s.prod_blade_entry i ops L x y z (h.left_row hj _)
  constructor
  · exact rs_le.mpr fun x hx => by
      rw [he x hx]
      exact Submodule.smul_mem _ _ (mem_rs _ (hit hx))
  · refine rs_le.mpr fun x hx => ?_
    unfold B
    rw [mul_sub, mul_smul_comm, mul_one]
    change z • Q x - _ ∈ _
    rw [he x hx, sub_self]
    exact zero_mem _


private def Ready (P : Label E k) (t u : ℝ) : Prop :=
  ∀ {n b : ℕ}, b ≤ t * (n : ℝ) → ∀ z : ℕ,
    ∃ L : Matrix (Fin n) (Fin n) KB,
      PrefixSplit (E.adapt _ P) b z L ∧
      (∀ x y, L x y ∈ E.packetField k) ∧
      (∀ x y, IsIntegral ℤ (L x y)) ∧
      ∀ (σ : Arch KB) x y, ‖σ (L x y)‖ ≤ z + Real.exp (u*n)

private lemma ready_exists [RowSplitThm] (R : Rig a) (P : Label E k) :
    ∃ t u, R.d < t*a ∧ 0 ≤ u ∧ Ready P t u := by
  have ha := R.pos.trans R.lt
  obtain ⟨t,hlo,hhi⟩ := exists_between ((div_lt_one ha).mpr R.lt)
  obtain ⟨u,hu,h⟩ := RowSplitThm.splits E P.2 hhi
  refine ⟨t,u,(div_lt_iff₀ ha).mp hlo,hu,?_⟩
  intro n b hb z
  obtain ⟨L,hs,hf,hi,hv⟩ := h hb (z := (z : KB)) (natCast_mem ..) (isIntegral_natCast _)
  refine ⟨L,hs,hf,hi,fun σ x y => ?_⟩
  have hr := hv (Emb.av (r := none) σ) x y
  change ‖σ (L x y)‖ ≤ ‖σ z‖ + _ at hr
  rwa [map_natCast, Complex.norm_natCast] at hr


variable {T : First} {ι : Type} [Fintype ι] [DecidableEq ι] {p : Page T E ι} {i : ι}

private lemma blade_sequence (R : Rig a) (P : Label E k)
    {t u s : ℝ} (ht : R.d < t*a) (he : Ready P t u) (hs : 0 ≤ s) (hu : u*a = s)
    (hp : p.Valid) (ha : p.span i = a) (sub : E.packetField k ≤ T.K)
    (q : Nat.Primes) :
    ∃ A : IMat p.dim p.dim, A.Small T.K s ∧
      ∀ᶠ m in limFilter, ∃ L : (p.slot m).Op i KB,
        A m = (p.slot m).blade i L ∧
        PrefixSplit (E.adapt _ P) ((p.slot m).count i R.d) ((radix q s).val m) L := by
  let z := (radix q s).val
  -- slot spacing
  have hdeg := hp.tendsto i
  rw [ha] at hdeg
  let cond (m) := ((p.slot m).count i R.d : ℝ) ≤ t * p.deg m i
  have hc : ∀ᶠ m in limFilter, cond m := by
    have h := hp.toValid.tendsto_count (i := i) (d := R.d) ⟨R.pos.le, by rw [ha]; exact R.lt.le⟩
    filter_upwards [h.eventually_lt (hdeg.const_mul t) ht] with m hm
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (n_pos_real m)] at hm
    exact hm.le
  choose! L hL using fun m (hm : cond m) => he hm (z m)

  have hx : Growth (fun m => Real.exp (u * p.deg m i)) s := by
    intro ε hε
    filter_upwards [(hdeg.const_mul u).eventually
      (ge_mem_nhds (hu.trans_lt (lt_add_of_pos_right s hε)))] with m hm
    rw [← mul_div_assoc, div_le_iff₀' (n_pos_real m)] at hm
    exact Real.exp_le_exp.mpr hm
  have hz := (radix q s).growth
  rw [width_radix q hs] at hz
  refine ⟨fun m => (p.slot m).blade i (L m), ⟨⟨?_,?_⟩,?_⟩,
    hc.mono fun m hm => ⟨L m,rfl,(hL m hm).1⟩⟩
  · filter_upwards [hc] with m hm x y
    rw [Slot.blade_apply]; split
    · exact sub ((hL m hm).2.1 _ _)
    · exact T.K.field.zero_mem
  · filter_upwards [hc] with m hm x y
    rw [Slot.blade_apply]; split
    · exact (hL m hm).2.2.1 _ _
    · exact isIntegral_zero
  · intro ε hε
    filter_upwards [hc, (hz.add hx) ε hε] with m hm hx' σ x y
    rw [Slot.blade_apply]; split
    · exact ((hL m hm).2.2.2 _ _ _).trans hx'
    · simp [Real.exp_nonneg]

variable [JetRowThm]

private lemma map_motif [T.Valid] (hp : p.Valid)
    (sub : E.packetField k ≤ T.K)
    (M N : Motif E k) (hb : N.B = M.B)
    {A : IMat p.dim p.dim} {s} (hs : 0 ≤ s) (hA : A.Small T.K s)
    (hw : M.B.mass ≤ w)
    (h : ∀ᶠ m in limFilter, ∀ v, (tuft (p.slot m) i M v).map (A m).vecMulLinear ≤
      tuft (p.slot m) i N v) :
    (T.mat A (w+s) w).map (M.cut p i c (w+s)) ≤ N.cut p i c w := by
  simp only [Motif.cut, Page.event, Pull.map_iSup, hb]
  refine iSup_mono fun g => iSup_mono fun _ => ?_
  have hM := hp.portrait (fun _ => rational sub M.P) (M.desc i) M.B.h
  rw [T.map_paint (hA.mono (by linarith)) hw (by linarith) g hM]
  exact T.paint_mono le_rfl hw g (hM.image hA)
    (hp.portrait (fun _ => rational sub N.P) (N.desc i) _)
    fun v _ => h.mono fun _ hm => hm v

omit [JetRowThm] in
private lemma unify {M : WeightPlan} (d : Dim M) (m) [DecidableEq (d.idx m)] :
    IMat.one d m = 1 := by
  unfold IMat.one; congr!

lemma fork [GeometryAPI] [RowSplitThm] (R : Rig a) (P : Label E k) :
    ∃ s ≥ 0, ∀ {w : ℝ} (G : Stage C D a c w) (_ : R.outer.mass ≤ w) (q),
      ∀ᶠ n in G.U, (G.T n).Fork q s
        (G.cut w (R.sail P) n) (G.cut w (bare R.B) n) (G.cut (w+s) (R.joint P) n) := by
  obtain ⟨t,u,ht,hu,hr⟩ := ready_exists R P
  let s := u*a
  have hs : 0 ≤ s := mul_nonneg hu (R.pos.trans R.lt).le
  refine ⟨s,hs,?_⟩
  intro w G hw q
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [← G.hull_eq R P h hw]
  obtain ⟨A,hA,hL⟩ := blade_sequence R P ht hr hs rfl h.page h.span h.sub q
  refine ⟨A,hA, map_motif h.page h.sub (R.joint P) (R.sail P) rfl hs hA hw ?_,
    map_motif h.page h.sub (R.joint P) (R.hull P) rfl hs ?_ hw ?_⟩
  · filter_upwards [hL] with m ⟨_,eq,hm⟩ v
    rw [eq]
    exact (slicer ((G.p n).slot m) G.i (h.page.pos G.i) R P hm v).1
  · rw [sub_eq_add_neg]
    exact (IMat.small_radix _ hs).add hA.neg
  · filter_upwards [hL] with m ⟨_,eq,hm⟩ v
    have unit : IMat.one (G.p n).dim m = (1 : Matrix ((G.p n).slot m).idx _ KB) := by
      exact unify _ _
    rw [Pi.sub_apply, eq, IMat.radixMat, IMat.scalar, unit]
    exact (slicer ((G.p n).slot m) G.i (h.page.pos G.i) R P hm v).2

end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
