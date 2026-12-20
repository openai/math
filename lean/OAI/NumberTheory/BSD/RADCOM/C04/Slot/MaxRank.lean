module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.First.EngineThm
public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Pay

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table.MaxRank

open Arr Coh OAI.NumberTheory.HeckeWeil.AR Filter C04.Engine

open Classical in
private def places (P : GoodSet) : Places Nat.Primes Unit where
  P := logPrime
  price p := if p ∈ P then pWeight p else 0
  step _ := id

private theorem windows (P : GoodSet) (pnt : LogDensity pWeight 1) :
    Windows (places P) := by
  intro a b L U r h hr
  have lt : r < (U - L)*1 := by simpa using hr
  filter_upwards [(pnt.tendsto_Icc h.le).eventually (le_mem_nhds lt),
    eventually_logWindow (s := Set.Icc L U) bddBelow_Icc P.eventually_mem] with X sum good
  refine ⟨logWindow X (Set.Icc L U), ?_, ?_⟩
  · intro p hp
    obtain ⟨l,u⟩ := (mem_logWindow bddAbove_Icc).mp hp
    refine ⟨Subsingleton.elim .., ?_⟩
    change logPrime p ∈ _
    exact ⟨by linarith, by linarith⟩
  · refine sum.trans ?_
    exact (Finset.sum_congr rfl fun p hp ↦ by simp [places, good p hp]).le

variable {W : Coh}

private abbrev Space (F : W.C.RF) (w : ℝ) :=
  OrderDual (Set.Iic (W.η.ob (F.T w)).full)

private def val {F : W.C.RF} {w : ℝ} (x : Space F w) : W.G.Cut :=
  (OrderDual.ofDual x).val

private def size (F : W.C.RF) (w : ℝ) (x : Space F w) : ℝ :=
  W.r (F.T w) - len (val x)

private theorem gain {F : W.C.RF} {w} (x y : Space F w) :
    size F w (x ⊔ y) - size F w y = gap (val y) (val x) := by
  rw [size, size, gap_eq, inf_comm,
    show val (x ⊔ y) = val x ⊓ val y from rfl]
  ring

variable [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
  {w : ℝ} {ι : Type} [Fintype ι]

private def pkt (h : F.WeakRF P) (w) (A : Box) (_ : Unit) : Space F w :=
  OrderDual.toDual ⟨F.evalKer A w, (h.reg_evalKer A w).le⟩

private theorem span_val (B : ι → Box) (b : ι → Unit) :
    val (Finset.univ.sup fun i ↦ pkt h w (B i) (b i)) = (W.η.arr (F.joint B w)).ker := by
  let y := Finset.univ.sup fun i ↦ pkt h w (B i) (b i)
  have iff := h.valid.ker_arr_joint_iff W.η B w
  obtain ⟨hy,sub⟩ := (iff _).mp le_rfl
  apply le_antisymm
  · exact (iff _).mpr ⟨(OrderDual.ofDual y).property, fun i ↦
      show pkt h w (B i) (b i) ≤ y from Finset.le_sup (f := fun j ↦ pkt h w (B j) (b j))
        (Finset.mem_univ i)⟩
  · exact show y ≤ OrderDual.toDual ⟨_,hy⟩ from Finset.sup_le fun i _ ↦ sub i

private theorem span_size (B : ι → Box) (b : ι → Unit) :
    size F w (Finset.univ.sup fun i ↦ pkt h w (B i) (b i)) =
      len (W.η.arr (F.joint B w)) := by
  rw [size, span_val, sub_eq_iff_eq_add, len_add_ker,
    (W.η.arr_on (F.joint_on ..)).src]
  rfl

private theorem pays (hw : 0 < w) (B : ι → Box) (b : ι → Unit) :
    Pays (places P) w (size F w) (pkt h w) B b := by
  let Y := Finset.univ.sup fun i ↦ pkt h w (B i) (b i)
  have hy : W.Reg (F.T w) (val Y) := by
    unfold Y
    rw [span_val]
    exact (h.bundle_T w).reg_ker (F.joint_on ..).src
  obtain ⟨h₀,pos,C,thin⟩ := h.thin_cut hw
  refine ⟨h₀,pos,C,-W.deg (F.T w) (val Y), ?_⟩
  intro A a hA s H matchings
  have gain_eq : size F w (pkt h w A a ⊔ Y) - size F w Y =
      len ((W.η.arr (F.eval A w)).map (val Y)) := by
    rwₒ [gain, len_map]
    rfl
  dsimp only
  rw [gain_eq, Finset.mul_sum]
  apply le_trans (?_ : _ ≤ W.cutLoss (F.eval A w) (val Y) ⊥)
    ((h.eval_cutLoss_le hy A).trans (add_le_add le_rfl (thin A hA _
      (hy.map (h.bundle_S A w) (h.valid.eval A w)))))
  have cop : Pairwise fun p q : Nat.Primes ↦ (W.place p).Coprime (W.place q) :=
    fun _ _ ne ↦ W.coprime (by simpa)
  have on := h.valid.eval A w
  have bot := (h.bundle_S A w).reg_bot
  refine le_trans (Finset.sum_le_sum fun p hp ↦ ?_)
    (sum_totalCutDefect_le (fun p : Nat.Primes ↦ W.place p) cop on hy bot s)
  by_cases good : p ∈ P
  · obtain ⟨i,⟨cross,lt,_⟩,hei⟩ := matchings p hp
    have incl : val Y ≤ F.evalKer (B i) w :=
      show pkt h w (B i) (b i) ≤ Y from Finset.le_sup (f := fun j ↦ pkt h w (B j) (b j))
        (Finset.mem_univ i)
    apply le_trans _ (h.pay_cross hy incl good (Box.windowDepth_nonneg lt.le p)
      (Box.cross_window lt.le ((Box.mem_window ..).mpr cross)))
    rw [hei, show (places P).price p = pWeight p by simp [places,good], Box.windowDepth]
    exact le_of_eq (by ring)
  · rw [show (places P).price p = 0 by simp [places,good], mul_zero, mul_zero]
    exact (W.place p).totalCutDefect_nonneg on hy bot

private theorem sup_unit {κ : Type} {L : Type*} [Fintype κ] [SemilatticeSup L] [OrderBot L]
    (g : κ → Unit → L) :
    (Finset.univ.sup fun q : κ × Unit ↦ g q.1 q.2) = (Finset.univ.sup fun i ↦ g i ()) :=
  le_antisymm
    (Finset.sup_le fun q _ ↦ Finset.le_sup (f := fun i ↦ g i ()) (Finset.mem_univ q.1))
    (Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun q : κ × Unit ↦ g q.1 q.2)
      (Finset.mem_univ (i,())))

private theorem period (hw : 0 < w) {p : Nat.Primes} (hp : p ∈ P) :
    Period F.ρ w (size F w) (pkt h w) (logPrime p) := by
  intro x κ _ f part
  let B i := (f i).box (w / logPrime p)
  have hp' := logPrime_pos p
  have pr : Box.Period p (w / logPrime p) B :=
    ⟨⟨x,part⟩, fun _ ↦ max_eq_left (by positivity)⟩
  have iso := h.iso_period hp pr
  rw [div_mul_cancel₀ _ hp'.ne'] at iso
  rw [sup_unit (fun i ↦ pkt h w (B i)), span_size h B (fun _ ↦ ()), mono_iff_len.mp iso.mono,
    (W.η.arr_on (F.joint_on ..)).src, ← Coh.r, h.rank_T, max_eq_left hw.le]
  simp

private theorem paid (hw : 0 < w) :
    Paid (places P) F.ρ w (size F w) (pkt h w) where
  rho_nonneg := F.ρ_nonneg
  width_pos := hw
  bot := sub_self _
  mono _ _ e := sub_le_sub_left (len_mono e) _
  diminishing x y z e := by
    rw [gain, gain, gap_eq_sup, gap_eq_sup]
    exact sub_le_sub (len_mono (sup_le_sup e le_rfl)) le_rfl
  bound x := by
    rw [size, h.rank_T, max_eq_left hw.le]
    simpa using sub_le_self (F.ρ * w) (val x).len_nonneg
  packet_le A a := by
    let f := W.η.arr (F.eval A w)
    have on := W.η.arr_on (h.valid.eval A w)
    change W.r (F.T w) - len f.ker ≤ _
    rw [Coh.r, ← on.src, ← f.len_add_ker, add_sub_cancel_right, ← h.rank_S A w, Coh.r, ← on.tgt]
    exact f.len_le_tgt
  periods r :=
    let ⟨p,hp,gt⟩ := (P.eventually_mem.and
      (tendsto_logPrime.eventually (eventually_ge_atTop r))).exists
    ⟨_,gt,period h hw hp⟩
  pays := pays h hw

variable [EngineThm.{1,0}] (pnt : LogDensity pWeight 1)
include h pnt

private theorem joint_len {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band) :
    len (W.η.arr (F.joint B w)) = F.ρ * min (max w 0) (∑ i, (B i).mass) := by
  rcases le_or_gt w 0 with hw|hw
  · have hi := (W.η.arr (F.joint B w)).len_le_src
    rw [(W.η.arr_on (F.joint_on ..)).src, ← Coh.r, h.rank_T, max_eq_right hw, mul_zero] at hi
    rw [max_eq_right hw, min_eq_left (Finset.sum_nonneg fun _ _ ↦ Box.mass_nonneg _), mul_zero]
    exact le_antisymm hi (Cut.len_nonneg _)
  rw [← span_size h B (fun _ ↦ ()), max_eq_left hw.le]
  simpa using EngineThm.full (windows P pnt) (paid h hw) B (fun _ ↦ ())
    (fun _ _ ne _ ↦ disj ne)

private theorem joint_epi {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (hw : ∑ i, (B i).mass ≤ w) :
    (W.η.arr (F.joint B w)).Epi := by
  rw [epi_iff_len, joint_len h pnt disj, min_eq_right (hw.trans (le_max_left ..)),
    (W.η.arr_on (F.joint_on ..)).tgt, ← Coh.r, h.rank_slots]

private theorem joint_mono {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (hw : w ≤ ∑ i, (B i).mass) :
    (W.η.arr (F.joint B w)).Mono := by
  rw [mono_iff_len, joint_len h pnt disj,
    min_eq_left (max_le hw (Finset.sum_nonneg fun _ _ ↦ Box.mass_nonneg _)),
    (W.η.arr_on (F.joint_on ..)).src, ← Coh.r, h.rank_T]

public theorem maxEval : F.MaxEval where
  joint_epi := joint_epi h pnt
  joint_mono := joint_mono h pnt
  eval_epi {B w} hw := h.valid.epi_arr_eval W.η
    (joint_epi h pnt (B := fun _ : Unit ↦ B) (by simp [Pairwise]) (by simpa)) ()
  eval_mono {B w} hw := by
    have m := joint_mono h pnt (w := w) (B := fun _ : Unit ↦ B)
      (by simp [Pairwise]) (by simpa)
    rw [Arr.Mono, ← le_bot_iff, ← m.ker, h.valid.ker_arr_joint_iff]
    exact ⟨(h.reg_evalKer B w).le, fun _ ↦ le_rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table.MaxRank
