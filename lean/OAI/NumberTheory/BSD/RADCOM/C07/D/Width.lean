module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Actions
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Erase
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Width-independence by critical wall splits

For a fixed epoch, box, tape width and phase mask, generic projector length
divided by RF multiplier is independent of positive diagonal width. Indeed,
both lengths are additive in every coordinate: a split of one axis width
into two positive rational parts presents the object as a direct sum via
critical wall steps with distinct labels. Thus both lengths scale linearly
in the coordinate.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig
open Sheet Arr

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A A' : HMat ℕ} {B B' : Box} {u v : ℝ}
open HMat OAI.NumberTheory.HeckeWeil.AR

/-! ## Ratios of coordinatewise additive functions -/

section

variable {s : Finset ℕ} {i : ℕ} {D : HMat ℕ} {x : ℚ}

private lemma linear (f : ℚ → ℝ)
    (h : ∀ ⦃x y⦄, 0 < x → 0 < y → f (x+y) = f x + f y) (hx : 0 < x) :
    f x = x * f 1 := by
  have nat (n : ℕ) (hn : 0 < n) (z : ℚ) (hz : 0 < z) : f (n*z) = n * f z := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases n.eq_zero_or_pos with hn | hn
      · simp [hn]
      · push_cast
        rw [add_mul, one_mul, h (by positivity) hz, ih hn, add_mul, one_mul]

  have hp := Rat.num_pos.mpr hx
  have e : (x.den : ℚ) * x = x.num.toNat := by
    rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  have e' : (x.den : ℝ) * (x : ℝ) = (x.num.toNat : ℕ) := by
    exact_mod_cast congrArg (fun y : ℚ => (y : ℝ)) e
  apply mul_left_cancel₀ (show (x.den : ℝ) ≠ 0 by exact_mod_cast x.den_pos.ne')
  rw [← nat _ x.den_pos _ hx, e, ← mul_assoc, e',
    ← nat x.num.toNat (by omega) 1 one_pos, mul_one]

private def line (D : HMat ℕ) (i : ℕ) (x : ℚ) := D + x • diagId {i}

private lemma dp_line (hi : i ∈ s) (hd : D.DP (s.erase i)) (hx : 0 < x) :
    (line D i x).DP s := by
  simpa only [Finset.union_comm _ ({i} : Finset ℕ), Finset.singleton_union,
    Finset.insert_erase hi] using! hd.add_union ((DP.diagId {i}).rat_smul hx)

private lemma diag_line (hd : D.DP (s.erase i)) (x : ℚ) :
    (line D i x).diagonal i = x := by
  simp [line, diagonal_add, diagonal_rat_smul, diagonal_diagId,
    hd.on.diagonal_eq_zero (Finset.notMem_erase i s)]

private def Additive (s : Finset ℕ) (f : HMat ℕ → ℝ) : Prop :=
  ∀ ⦃i⦄, i ∈ s → ∀ ⦃D : HMat ℕ⦄, D.DP (s.erase i) →
    ∀ ⦃x y⦄, 0 < x → 0 < y → f (line D i (x+y)) = f (line D i x) + f (line D i y)

private lemma ratio {f g : HMat ℕ → ℝ} (hf : Additive s f) (hg : Additive s g)
    (ha : A.DP s) :
    f A / g A = f (diagId s) / g (diagId s) := by
  suffices ∀ t ⊆ s, (∀ i ∈ s, i ∉ t → A.diagonal i = 1) →
      f A / g A = f (diagId s) / g (diagId s) from
    this s (by simp) (fun _ hi hn => (hn hi).elim)
  intro t
  induction t using Finset.induction_on generalizing A with
  | empty =>
    intro _ h
    have : A = diagId s :=
      ha.ext (DP.diagId _) (fun i hi => by rw [diagonal_diagId, ite_eq_left hi, h i hi (by simp)])
    rw [this]
  | @insert i t _ ih =>
    intro ht h
    obtain ⟨hi,ht⟩ := Finset.insert_subset_iff.mp ht
    let D := A - A.diagonal i • diagId {i}
    have hd : D.DP (s.erase i) := ha.erase hi
    obtain ⟨x,ex⟩ := ha.rat i
    have hx : 0 < x := Rat.cast_pos (K := ℝ) |>.mp (ex.symm ▸ ha.pos hi)
    have e : line D i x = A := by
      rw [line, ← Rat.cast_smul_eq_qsmul ℝ, ex]; exact sub_add_cancel ..
    calc
      _ = f (line D i 1) / g (line D i 1) := by
        rw [← e, linear (fun z => f (line D i z)) (hf hi hd) hx,
          linear (fun z => g (line D i z)) (hg hi hd) hx,
          mul_div_mul_left _ _ (by positivity)]
      _ = _ := by
        apply ih (dp_line hi hd one_pos) ht
        intro k hk hn
        by_cases hki : k = i
        · rw [hki, diag_line hd, Rat.cast_one]
        rw [← h k hk (by simpa [hki] using hn), ← e]
        simp [line, diagonal_add, diagonal_rat_smul, diagonal_diagId, hki]

end

/-! ## Critical splits -/

public lemma axis_step {s : Finset ℕ} {i} (hi : i ∈ s)
    {x} (hx : RatReal x) (hx' : 0 ≤ x) (k : ℤ) :
    (WallDom.rat s).Step (Wall.mk (QMat.unitRow i) k x) :=
  ⟨WallDom.ray_unitRow _ hi, (WallDom.axes_closed ..).rat hx, hx'⟩

public lemma axis_dp {s : Finset ℕ} (ha : A.DP s) {i} (hi : i ∈ s)
    {x} (hx : RatReal x) (hx' : 0 ≤ x) (k : ℤ) :
    (A + (Wall.mk (QMat.unitRow i) k x).wt).DP s := by
  obtain ⟨q,rfl⟩ := hx
  unfold Wall.wt
  simp only [QMat.sq_unitRow, Rat.cast_smul_eq_qsmul]
  exact ha.step hi (Rat.cast_nonneg.mp hx')

variable [WallDetTheory]

/-- The critical split of a width A into widths S,U. -/
private structure Split (j : ℕ) (A S U : HMat ℕ) (p q : Wall ℤ) : Prop where
  a : A.DP (r.y j)
  s : S.DP (r.y j)
  u : U.DP (r.y j)
  sp : S+p.wt = A
  uq : U+q.wt = A
  hp : (WallDom.rat (r.y j)).Step p
  hq : (WallDom.rat (r.y j)).Step q
  alt : p.Alt q
  eq : p.t + q.t = A.span (r.y j) p.v


omit [WallDetTheory] in
private lemma split {i} (hi : i ∈ r.y j) {D : HMat ℕ} (hd : D.DP ((r.y j).erase i))
    {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    ∃ p q, r.Split j (line D i (x+y)) (line D i x) (line D i y) p q := by
  have da := dp_line hi hd (add_pos hx hy)
  refine ⟨⟨QMat.unitRow i,0,y⟩, ⟨QMat.unitRow i,1,x⟩, da,
    dp_line hi hd hx, dp_line hi hd hy, ?_, ?_,
    axis_step hi ⟨y,rfl⟩ (by positivity) _, axis_step hi ⟨x,rfl⟩ (by positivity) _,
    ⟨rfl,zero_ne_one⟩, ?_⟩
  · simp [line, _root_.add_smul, Wall.wt, QMat.sq_unitRow, Rat.cast_smul_eq_qsmul, add_assoc]
  · rw [add_comm x y]
    simp [line, _root_.add_smul, Wall.wt, QMat.sq_unitRow, Rat.cast_smul_eq_qsmul, add_assoc]
  · change (y : ℝ) + x = HMat.span _ _ (QMat.unitRow i)
    rw [da.pd.span_unitRow (fun _ hij => da.diag hij) hi, diag_line hd, Rat.cast_add,
      add_comm]

namespace Split
variable {r} {S U : HMat ℕ} {p q : Wall ℤ}
variable (h : r.Split j A S U p q)
include h


private lemma iso : (((r.q j).d p S).copair ((r.q j).d q U)).Iso := by
  have e := (r.packet_full j).wall.split h.a.wallPD.valid h.a.pd h.hp h.hq h.alt h.eq
  rwa [WallRep.into, WallRep.into, ← (eq_sub_iff_add_eq.mpr h.sp),
    ← (eq_sub_iff_add_eq.mpr h.uq)] at e

private lemma rho : (r.rf j A).ρ = (r.rf j S).ρ + (r.rf j U).ρ := by
  have a := r.wall_on h.s h.hp
  have b := r.wall_on h.u h.hq
  rw [h.sp] at a
  rw [h.uq] at b
  have e := h.iso.rk_eq
  rw [(a.copair b).src, (a.copair b).tgt, Ob.rk_plus] at e
  unfold rf PacketRF.rf
  rw [W.rho_rf, W.rho_rf, W.rho_rf]
  exact e.symm

private lemma length [Decoder] (hb : r.Built) (B v) {M} (hm : MeasurableSet M) :
    len (r.proj j A B v M) = len (r.proj j S B v M) + len (r.proj j U B v M) := by
  have a := r.wall_on h.s h.hp
  have b := r.wall_on h.u h.hq
  rw [h.sp] at a
  rw [h.uq] at b
  have iso : ((r.gwall j S B v p).copair (r.gwall j U B v q)).Iso := by
    unfold gwall
    rwₒ [← Map.arr_copairT]
    exact Map.iso_arrT _ h.iso
  have sq := hb.proj_wall h.s h.hp (h.sp.symm ▸ h.a) B v hm
  have tq := hb.proj_wall h.u h.hq (h.uq.symm ▸ h.a) B v hm
  have st := r.gwall_on h.s h.hp B v
  have tt := r.gwall_on h.u h.hq B v
  rw [h.sp] at st sq
  rw [h.uq] at tt tq
  have := r.proj_on j A B v M
  have := r.proj_on j S B v M
  have := r.proj_on j U B v M
  rwₒ [← iso.epi.len_comp, comp_copair, sq, tq, ← copair_plus, iso.mono.len_comp, len_plus]

end Split

variable {r}

public lemma Built.width_eq [Decoder] (hb : r.Built) (ha : A.DP (r.y j))
    (B u) {M} (hm : MeasurableSet M) :
    len (r.proj j A B u M) / (r.rf j A).ρ =
      len (r.proj j (diagId (r.y j)) B u M) / (r.rf j (diagId (r.y j))).ρ := by
  refine ratio (f := fun H => len (r.proj j H B u M)) (g := fun H => (r.rf j H).ρ) ?_ ?_ ha
  · intro i hi D hd x y hx hy
    obtain ⟨_,_,h⟩ := r.split hi hd hx hy
    exact h.length hb B u hm
  · intro i hi D hd x y hx hy
    obtain ⟨_,_,h⟩ := r.split hi hd hx hy
    exact h.rho

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
