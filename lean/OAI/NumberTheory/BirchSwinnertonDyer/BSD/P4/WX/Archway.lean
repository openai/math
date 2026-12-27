module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Courier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Skiff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stair

/-!
# Cutoff motion on packet slots

Above the slab the operation is actually invertible (over ℚ).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat QSlot P2 Rect

variable {C : Context} {W : WX C}


variable {u v z : W.α → Wrd W.I} {ps : List (Cut W.T)}

theorem evalG0_eq (g : Glass C.R) (h : W.Orderly ps)
    {f k : ∀ i, WOp (u i) (v i)}
    (hf : W.station.Works .glob 0 f)
    (hk : W.station.Works .glob 0 k)
    (e : ∀ i l t, (f i).mat l t = (k i).mat l t) :
    W.evalG0 g ps f = W.evalG0 g ps k :=
  congrArg Sat.nat (
    (bareG_qslot g hf.has (h hf.src) (h hf.tgt)).symm.trans (
      (congrArg (·.qslot ps) (bareG_eq g hf hk e)).trans
        (bareG_qslot g hk.has (h hk.src) (h hk.tgt))))

theorem evalG0_comp (g : Glass C.R)
    {f : ∀ i, WOp (u i) (v i)} {j : ∀ i, WOp (v i) (z i)}
    (hf : W.station.Has ps 0 f)
    (hj : W.station.Has ps 0 j) :
    W.evalG0 g ps f ≫ W.evalG0 g ps j = W.evalG0 g ps (fun i => (f i).comp (j i)) := by
  rw [evalG0, evalG0, evalG0, ← Sat.nat_ofNat (_ ≫ _)]

  rw [Sat.ofNat_comp,Sat.ofNat_nat,Sat.ofNat_nat,
    evalG_comp g hf hj,evalG_relax g (hf.comp hj)]

theorem evalG0_work (g : Glass C.R) (h : W.Orderly ps)
    {f : ∀ i, WOp (u i) (v i)} {j : ∀ i, WOp (v i) (z i)}
    {k : ∀ i, WOp (u i) (z i)}
    (hf : W.station.Works .glob 0 f)
    (hj : W.station.Works .glob 0 j)
    (hk : W.station.Works .glob 0 k)
    (e : ∀ i l t, (j i).mat l t * (f i).mat l t = (k i).mat l t) :
    W.evalG0 g ps f ≫ W.evalG0 g ps j = W.evalG0 g ps k := by
  rw [evalG0_comp g (hf.has.qslot (h hf.src) (h hf.tgt)) (hj.has.qslot (h hj.src) (h hj.tgt))]
  exact evalG0_eq g h (hf.comp0 hj) hk (fun i l t => (WOp.mat_comp ..).trans (e i l t))


variable (Y : Primary) (x : W.I) {c d e : ℝ}

theorem flex_comp (g : Glass C.R) (b : W.b.Light) (h : W.Orderly ps)
    (a : c ≤ d) (a' : d ≤ e) :
    W.flex g ps Y x c d ≫ W.flex g ps Y x d e = W.flex g ps Y x c e :=
  evalG0_work g h (W.flex_works Y b a) (W.flex_works Y b a')
    (W.flex_works Y b (a.trans a')) (by
      intro i l t
      erw [flexOp,WOp.mat_cutoff]
      exact Matrix.one_mul _)



@[reassoc] theorem flexAt_comp (g : Glass C.R) (b : W.b.Light) (h : W.Orderly ps)
    (a : c ≤ d) (a' : d ≤ e) (s) :
    W.flexAt g ps Y x c d s ≫ W.flexAt g ps Y x d e s = W.flexAt g ps Y x c e s := by
  unfold flexAt
  rw [← NatTrans.comp_app,← Γmap_comp,flex_comp Y x g b h a a']

variable {x} {i : W.α} {p : Packet} {D : Rect.Backdrop C}

namespace Anchor

variable {τ : ℕ} (h : W.Anchor i D τ p ps x)
include h

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

theorem iso_flex (g : p.slab.hi ≤ c) (a : c ≤ d) (s) :
    IsIso (W.flexAt (.rat _) ps Y x c d s) := by
  let stair (c d : ℝ) (e : c ≤ d) : W.Stair :=
    ⟨x,fun _ => c,fun _ => d,h.light, .const .., .const ..,fun _ => e⟩
  let B := stair _ _ a
  have once (v : W.α → Wrd W.I) (hv : W.Valid v) :
      UnitCut (W.stage (.rat _) ps v) B.cut := by
    have z : UnitCut (QSlot (W.XG (.rat _) v) [legBand τ h.light x p.slab]) B.cut := by
      apply W.sep_rat h.light hv x (legPiece τ h.light p.slab) B.band
      intro j t
      change (τ • Leg.band p.slab.bottom p.slab.hi) t = 0 ∨ Leg.band c d t = 0
      by_cases k : c ≤ t
      · left
        rw [Leg.nsmul_apply,Leg.band_apply, ite_eq_left (p.slab.bottom_hi.trans (g.trans k)), ite_eq_left (g.trans k),
          sub_self, smul_zero]
      · right
        rw [Leg.band_apply, ite_eq_right k, ite_eq_right (mt (a.trans) k), sub_self]

    exact z.res (h.orderly.restrG h.restr_leg hv _)
  have sep (n : ℕ) (v : W.α → Wrd W.I) (hv : W.Valid v) :
      UnitCut (W.stage (.rat _) ps v) (n • B.cut) := by
    induction n with
    | zero => rw [zero_nsmul]; exact .zero _
    | succ _ ih => rw [succ_nsmul]; exact ih.add (once v hv)
  exact ((B.bid_height Y).recovers_eval _ (h.orderly (B.valid_lo Y))
    (h.orderly (B.valid_hi Y))).isoΓ s
      ((sep Y.height _ (B.valid_lo Y)).reg)
      ((sep Y.height _ (B.valid_hi Y)).inc_iso _)


end Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
