module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Flow
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF.RetrofitProof
open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {q : PacketRF W P E} {y : Finset ℕ} {c K : ℝ} {F : HMat ℕ → W.C.RF}
  {A A' : HMat ℕ}

private theorem standard [Pricing] (h : q.Full y c K) : q.Retrofit y K q.rf where
  rf _ := W.isRF _
  eta _ _ _ := rfl
  res _ _ _ _ := rfl
  shorten ha hi ht hn B w :=
    W.integral (q.bundle_S ..) (q.bundle_S ..) ((W.vertex P (.slot B w)).arr_on
      (h.wall.laws.on ha.wallPD.valid ((PacketRow.axis hi).step _ ht hn))) rfl
  dyad {A I n} ha hi hn B S := by
    let g : GridTest E := ⟨A, B, I, QMat.unitRow, n, S⟩
    have hg : g.Valid y :=
      ⟨ha.wallPD.valid, ha.pd, fun _ hx => .axis (hi hx),
        .inr ⟨ha.diag, id, hi, Set.injOn_id _, fun _ _ => rfl⟩, hn⟩
    have eq (i) (h : i ∈ I) : g.a y i = A.diagonal i :=
      ha.pd.span_unitRow (fun _ hij => ha.diag hij) (hi h)
    have eq1 : q.dyad A B B.mass I n S = q.gridCut y g := by
      apply PacketGrid.ker_congr
      intro i h _
      rw [eq i h]
    have eq2 : PacketGrid.bound B K A.diagonal I n =
        PacketGrid.bound B K (g.a y) I n := by
      unfold PacketGrid.bound
      congr 2
      exact Finset.sum_congr rfl fun i h => by rw [eq i h]
    rw [eq1, eq2]
    exact ⟨h.reg_gridCut hg, h.gridBound hg⟩

private theorem fanMap (h : q.Full y c K) (ha : A.DP y) (B b : Box) (w : ℝ) :
    FanFamMap (q.gS A B w) (q.gS A b w) (W.η.arr ((q.rf A).res B b w))
      y A.diagonal (fun i => q.axes A i B w) (fun i => q.axes A i b w) := by
  have g := h.axes ha.wallPD.valid ha.pd ha.diag
  exact ⟨W.η.arr_on ((W.isRF _).valid.res ..), g.fam .., g.fam ..,
    fun hi => (g.packet hi).map_res B b w⟩

private theorem stable (h : q.Full y c K) (ha : A.DP y) (B b : Box) (w : ℝ) :
    FamStable ⊥ (q.gS A B w).full y A.diagonal (fun i => q.axes A i B w)
      (W.η.arr ((q.rf A).res B b w)).ker :=
  (fanMap h ha B b w).ker_stable

private theorem ambient (h : q.Retrofit y K F) (ha : A.DP y) (B : Box) :
    W.d ((F A).S B B.mass) ≤ W.r ((F A).S B B.mass) * (K * B.nuLo * (B.h / B.ell)) := by
  -- Dyadic grid on zero axes: the unique cell's kernel is bottom.
  have H := (h.dyad ha (Finset.empty_subset _) Nat.one_pos B {fun _ => 0}).le
  rw [dyad, PacketGrid.ker_singleton'] at H
  rw [← ((h.rf ha).bundle_S B B.mass).qdeg_bot]
  simpa [PacketGrid.bound, PacketGrid.cell, cellKer] using H

private theorem pre (h : q.Retrofit y K F) (hK : 0 ≤ K)
    (ha : A.DP y) (B : Box) {u} (hu : u ∈ Set.Icc 0 B.h) :
    W.Fee ((F A).S B B.mass)
      (W.η.arr ((q.rf A).res B (B.band.box u) B.mass)).ker
      (W.r ((F A).S B B.mass) * ((K + 2) * B.nuLo * (B.h / B.ell))) := by
  let b := B.band.box u
  have hb : b.h ≤ B.h := max_le hu.2 B.h_nonneg
  have sub : b ≤ B := ⟨le_rfl, hb⟩
  have rf := h.rf ha
  have int := W.integral (rf.bundle_S ..) (rf.bundle_S ..) (rf.valid.res B b B.mass) rfl
  have epi := rf.epi_eta_res sub B.mass
  -- The cost is bounded by the degree of the corresponding small slot.
  rw [← h.res ha]
  have reg := int.right.reg_bot
  have le := int.qdeg_comap reg
  rw [bot_sup_eq, epi.im, int.on.tgt, W.qdeg_full, add_zero, int.right.qdeg_bot] at le
  refine ⟨int.reg_comap reg, le.trans ?_⟩
  let R := W.r ((F A).S B B.mass)
  have Hr : 0 ≤ R := W.r_nonneg _
  have rank : W.r ((F A).S b b.mass) ≤ R := by
    rw [rf.rank_S, ← rf.rank_S b B.mass, Coh.r, ← int.on.tgt]
    unfold R
    rw [Coh.r, ← int.on.src]
    exact epi.rk_le
  have flow := rf.flowsIn b
  have slope : ((F A).slot b).speed ≤ 2 * B.nuLo * R :=
    (flow.speed_mem b.mass).2.trans
      (mul_le_mul B.nuHi_lt_two_mul_nuLo.le rank (W.r_nonneg _) (by positivity))
  have time : B.mass - b.mass ≤ B.h / B.ell :=
    (sub_le_self _ b.mass_nonneg).trans (B.mass_le_h.trans
      (le_div_self B.h_nonneg B.ell_pos (B.ell_le.trans (by norm_num))))
  -- Start at b.mass (ambient bound), then increase to B.mass at bounded speed.
  calc
    _ = W.d ((F A).S b b.mass) + ((F A).slot b).speed * (B.mass - b.mass) :=
      sub_eq_iff_eq_add'.mp (flow.hasRate b.mass B.mass)
    _ ≤ R * (K * B.nuLo * (B.h / B.ell)) + (2 * B.nuLo * R) * (B.h / B.ell) := by
      refine add_le_add ((ambient h ha b).trans ?_)
        (mul_le_mul slope time (sub_nonneg.mpr (Box.mass_le_mass sub)) (by positivity))
      exact mul_le_mul rank (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hb B.ell_pos.le) (by positivity)) (by positivity) Hr
    _ = _ := by dsimp only [R]; ring

private theorem yRect_eq (h : q.Full y c K) (ha : A.DP y)
    (B : Box) (w : ℝ) (b : Box) {I} (hI : I ⊆ y) (g d) :
    q.yRect A B w b I g d =
      (W.η.arr ((q.rf A).res B b w)).comap
        (packetRect ⊥ (fun i => q.axes A i b w) I g d) :=
  ((fanMap h ha B b w).comap_packetRect_base
    (fanMap h ha B b w).target.stable_lo hI g d).symm

private theorem res_nat {f : (W.R P).Arr} (on : f :ₒ q.X A ⟶ q.X A') (B b : Box) (w : ℝ) :
    W.η.arr ((q.rf A').res B b w) ⊚ (W.gv P (.slot B w)).arr f =
      (W.gv P (.slot b w)).arr f ⊚ W.η.arr ((q.rf A).res B b w) :=
  (((W.rack P).isHom_raw_of_on on).map W.η
    ((W.rack P).valid _) ((W.rack P).valid _)).res B b w |>.symm

/-- Desired raise-arrow conclusion. -/
private def Raised (q : PacketRF W P E) (y : Finset ℕ) (F : HMat ℕ → W.C.RF)
    (B : Box) (w : ℝ) (A A' : HMat ℕ) : Prop :=
  ∃ f, W.Integral ((F A).S B w) ((F A').S B w) f ∧
    ∀ b ≤ B, ∀ I ⊆ y, ∀ g d,
      f.comap (q.yRect A' B w b I g d) = q.yRect A B w b I g d

private theorem Raised.trans {A'' B w} (h : Raised q y F B w A A')
    (k : Raised q y F B w A' A'') : Raised q y F B w A A'' := by
  obtain ⟨f, int, hf⟩ := h
  obtain ⟨g, int', hg⟩ := k
  refine ⟨_, int'.comp int, fun b hb I hs g d => ?_⟩
  rw [Arr.comap_comp (int.on.tgt.trans int'.on.src.symm), hg b hb I hs, hf b hb I hs]

private theorem raisedRefl (h : q.Full y c K) (r : q.Retrofit y K F)
    (ha : A.DP y) (B : Box) (w : ℝ) : Raised q y F B w A A := by
  refine ⟨_, W.integral_id ((r.rf ha).bundle_S B w), fun b _ I hs g d => ?_⟩
  rw [r.eta ha, yRect_eq h ha B w b hs, Ob.comap_id]
  rw [← (fanMap h ha B b w).typed.src]
  exact inf_eq_left.mpr (Arr.comap_le_full ..)

private theorem raisedAxis [Shortening] (h : q.Full y c K) (r : q.Retrofit y K F)
    (ha : A.DP y) {i} (hi : i ∈ y) {t : ℚ} (ht : 0 ≤ t) (B : Box) (w : ℝ) :
    Raised q y F B w A (A + t • HMat.diagId {i}) := by
  let p : Wall ℤ := ⟨QMat.unitRow i, 0, t⟩
  have wt : p.wt = t • HMat.diagId {i} := by
    simp [p, Wall.wt, QMat.sq_unitRow, Rat.cast_smul_eq_qsmul]
  let A' := A + p.wt
  rw [← wt]
  have ha' : A'.DP y := by simpa only [A', wt] using ha.step hi ht
  have rt : RatReal (t : ℝ) := ⟨t, rfl⟩
  have nt : 0 ≤ (t : ℝ) := by positivity
  have sp : (WallDom.rat y).Step p := (PacketRow.axis hi).step _ rt nt
  have on := h.wall.laws.on ha.wallPD.valid sp
  have vert (D) := (W.gv P (.slot D w)).arr_on on
  refine ⟨_, r.shorten ha hi rt nt B w, fun b _ I hs g d => ?_⟩
  change ((W.gv P (.slot B w)).arr (q.d p A)).comap (q.yRect A' ..) = _
  -- Bringing to the subbox.
  rw [yRect_eq h ha B w b hs, yRect_eq h ha' B w b hs,
    ← Arr.comap_comp ((vert _).tgt.trans (fanMap h ha' B b w).typed.src.symm),
    res_nat on B b, Arr.comap_comp ((fanMap h ha B b w).typed.tgt.trans (vert _).src.symm)]
  apply congrArg
  let f := (W.gv P (.slot b w)).arr (q.d p A)
  have fam := (fanMap h ha B b w).target
  have fam' := (fanMap h ha' B b w).target
  -- Exact packet preimage on the changed axis.
  have short (g d) : f.comap (q.axes A' i b w g d) = q.axes A i b w g d :=
    h.shorten ha.wallPD.valid (.axis hi) rt nt ..
  have mono : f.comap ⊥ = ⊥ := by
    exact bot_unique ((f.comap_mono bot_le).trans
      ((short 0 (A.diagonal i)).trans ((fam.fan hi).full 0)).le)
  -- All other axes have unchanged spans, so the packet family rule applies.
  refine fam'.comap_packetRect_shorten (X := q.gS A b w) i ?_ fam'.stable_lo mono hs ?_
  · intro j hj ne
    refine ⟨vert b, ?_, fam'.fan hj, fun _ _ => h.map_wall ha.wallPD.valid sp (.axis hj) ..⟩
    simpa [A', p, Wall.wt, QMat.sq_unitRow, HMat.diagonal_diagId, ne] using fam.fan hj
  · intro _
    rw [bot_sup_eq, bot_sup_eq]
    exact short _ _

open HMat in
private theorem raised [Shortening] (h : q.Full y c K) (r : q.Retrofit y K F)
    (ha : A.DP y) (ha' : A'.DP y) (hle : A ≤ A') (B : Box) (w : ℝ) :
    Raised q y F B w A A' := by
  -- Decomposing the diagonal increment (cf. Pencil.Diag.Induction).
  have hw := ha'.width.sub ha.width
  choose t ht using hw.allowed.rat_diagonal
  have nn (i) : 0 ≤ t i := by
    rw [← Rat.cast_nonneg (K := ℝ), ht]
    exact diagonal_nonneg (sub_nonneg.mpr hle) _
  let D (i) := t i • diagId {i}
  have eq : A' - A = ∑ i ∈ y, D i := by
    refine ((ha'.diag.sub ha.diag).eq_sum hw.on).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← ht, Rat.cast_smul_eq_qsmul]
  suffices ∀ I ⊆ y, ∀ x : HMat ℕ, x.DP y → A' - x = ∑ i ∈ I, D i →
      Raised q y F B w x A' by
    exact this y (Finset.Subset.refl _) A ha eq
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ x hx e
    rw [Finset.sum_empty, sub_eq_zero] at e
    rw [e]; exact raisedRefl h r hx B w
  | @insert i I ne ih =>
    intro su x hx e
    obtain ⟨hi, su⟩ := Finset.insert_subset_iff.mp su
    refine (raisedAxis h r hx hi (nn i) B w).trans (ih su _ (hx.step hi (nn i)) ?_)
    change A' - (x + D i) = _
    rw [← sub_sub, e, Finset.sum_insert ne, add_sub_cancel_left]

theorem provide [Pricing] [Shortening] : RetrofitTheory where
  standard := standard
  ambient h := ambient h
  pre h k := pre h k
  raise h _ r := raised h r
  box_stable h := stable h

end OAI.NumberTheory.BSD.RADCOM.PacketRF.RetrofitProof
