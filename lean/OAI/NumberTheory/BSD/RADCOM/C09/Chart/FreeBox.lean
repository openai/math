module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeFull
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import Mathlib.Tactic.LinearCombination

/-!
# Boxes of free intervals

Staircase rule: if x₁ ≤ ... ≤ xₙ and y₁ ≥ ... ≥ yₙ, the degree of
the join of rectangles xᵢ × yᵢ equals sum of rectangle degrees minus
sum of neighbor-intersection degrees. Use this to read degrees on
products of intervals.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR

lemma sandwich {L : Type*} [Lattice L] [IsModularLattice L] [OrderBot L]
    {d : Deg L ℝ} (h : d.Law)
    {x y z i} (hx : d.Reg x) (hy : d.Reg y) (hz : d.Reg z)
    (meet : x ⊓ y = i) (lower : i ≤ z) (upper : z ≤ x)
    (eqn : d.deg i + d.deg (x ⊔ y) = d.deg x + d.deg y) :
    d.deg (z ⊔ y) = d.deg z + d.deg y - d.deg i := by
  subst i
  apply le_antisymm
  · have m : x ⊓ (z ⊔ y) = z := by
      rw [sup_comm, ← inf_sup_assoc_of_le _ upper,sup_eq_right.mpr lower]
    have e := h.supermod hx (h.sup hz hy)
    rw [m, ← sup_assoc,sup_eq_left.mpr upper] at e
    linear_combination e + eqn
  · have e := h.supermod hz hy
    have m : z ⊓ y = x ⊓ y :=
      le_antisymm (inf_le_inf_right _ upper) (le_inf lower inf_le_right)
    rw [m] at e
    linear_combination e

variable {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Biexact]
    {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}
    {P : S.Box T R} (hc : c.Law) (hd : d.Law) (he : e.Law)
    (h : c.Boxed d e P) {A : S.Free} {B : T.Free}

include he h in
lemma OK.mul (a : OK c A) (b : OK d B) : OK e (P.freeBox A B) :=
  h.sliceOK he a b

section
variable {A₀ : S.F} {B₀ : T.F} {x x₀ y y₁ z : G.Cut}
local notation "δ" => e.deg (P.box A₀ B₀)
include hc hd he h

lemma step (rx₀ : c.Reg A₀ x₀) (ry₁ : d.Reg B₀ y₁)
    (rx : c.Reg A₀ x) (ry : d.Reg B₀ y)
    (rz : e.Reg (P.box A₀ B₀) z)
    (lx : x₀ ≤ x) (ly : y ≤ y₁)
    (lo : x₀ * y ≤ z) (hi : z ≤ x₀ * y₁) :
    δ (z ⊔ x * y) = δ z + δ (x * y) - δ (x₀ * y) :=
  sandwich (he.law (he.ok rz)) (h.reg_mul rx₀ ry₁) (h.reg_mul rx ry) rz
    (by rw [Cut.mul_inf_mul_cut (hc.le rx₀) (hc.le rx) (hd.le ry₁) (hd.le ry),
         inf_eq_left.mpr lx,inf_eq_right.mpr ly]) lo hi
    (h.strips rx₀ rx lx ry ry₁ ly)

lemma increment {x₁ y₀}
    (rx₀ : c.Reg A₀ x₀) (ry₁ : d.Reg B₀ y₁)
    (rx : c.Reg A₀ x) (ry : d.Reg B₀ y)
    (rx₁ : c.Reg A₀ x₁) (ry₀ : d.Reg B₀ y₀)
    (rz : e.Reg (P.box A₀ B₀) z)
    (lx : x₀ ≤ x) (ly : y ≤ y₁)
    (lo : x₀ * y ≤ z) (hi : z ≤ x₀ * y₁)
    (ux : x ≤ x₁) (uy : y₀ ≤ y) :
    δ (z ⊔ x * y ⊔ x₁ * y₀) - δ (z ⊔ x₁ * y₀) =
      (c.deg A₀ x - c.deg A₀ x₀) * (len y - len y₀) +
      (len x - len x₀) * (d.deg B₀ y - d.deg B₀ y₀) := by
  rw [step hc hd he h rx ry₁ rx₁ ry₀ (he.sup rz (h.reg_mul rx ry)) ux (uy.trans ly)
        ((mul_le_mul' le_rfl uy).trans le_sup_right)
        (sup_le (hi.trans (mul_le_mul' lx le_rfl)) (mul_le_mul' le_rfl ly)),
    step hc hd he h rx₀ ry₁ rx₁ ry₀ rz (lx.trans ux) (uy.trans ly)
      ((mul_le_mul' le_rfl uy).trans lo) hi,
    step hc hd he h rx₀ ry₁ rx ry rz lx ly lo hi,
    h.deg_mul rx ry,h.deg_mul rx₀ ry,h.deg_mul rx ry₀,h.deg_mul rx₀ ry₀]
  ring

end

include hc hd he h

theorem freeOK : P.FreeOK c.Reg d.Reg e.Reg :=
  fun a b => ((ok hc a).mul he h (ok hd b)).frame

lemma reg_mul {X Y} (x : c.free.Reg A X) (y : d.free.Reg B Y) :
    e.free.Reg (P.freeBox A B) (X * Y) := by
  have a := ok hc x.1
  have b := ok hd y.1
  have p := a.mul he h b
  refine ⟨p.frame,Cut.mul_le_full x.2.1 y.2.1,?_⟩
  simp only [Shell.Box.freeBox]
  rw [a.valid.pull_mul b.valid x.2.1 y.2.1]
  exact he.sup (h.reg_mul x.2.2 y.2.2) p.lo

local notation "δ" => e.free.deg (P.freeBox A B)

lemma gain {X X' Y Y'} (x' : c.free.Reg A X') (x : c.free.Reg A X) (lx : X' ≤ X)
    (y' : d.free.Reg B Y') (y : d.free.Reg B Y) (ly : Y' ≤ Y) :
    δ (X' * Y ⊔ X * Y') - δ (X' * Y) =
      (c.free.deg A X - c.free.deg A X') * len Y' +
      (len X - len X') * d.free.deg B Y' := by
  have a := ok hc x.1
  have b := ok hd y.1
  have hz := he.sup (h.reg_mul x'.2.2 y.2.2) (h.reg_mul a.lo b.hi)
  have g := increment hc hd he h x'.2.2 b.hi x.2.2 y'.2.2 a.hi b.lo hz
    (A.slice.pull_mono lx) (B.slice.pull_le_hi _)
    ((mul_le_mul' le_rfl (B.slice.pull_mono ly)).trans le_sup_left)
    (sup_le (mul_le_mul' le_rfl (B.slice.pull_le_hi _))
      (mul_le_mul' (A.slice.lo_le_pull _) le_rfl))
    (A.slice.pull_le_hi _) (B.slice.lo_le_pull _)
  have ac (p q r s : G.Cut) :
      p ⊔ (r ⊔ s) ⊔ (q ⊔ (r ⊔ s)) = p ⊔ r ⊔ q ⊔ s := by
    rw [sup_sup_sup_comm,sup_idem]
    ac_rfl
  simp only [free_deg,Shell.Box.freeBox]
  rw [sub_sub_sub_cancel_right,(a.valid.mul b.valid).pull_sup,
    a.valid.pull_mul b.valid x'.2.1 y.2.1,
    a.valid.pull_mul b.valid x.2.1 y'.2.1,
    a.valid.lo_mul b.valid,ac,←sup_assoc _ (A.slice.lo * _),g,
    a.valid.len_pull x'.2.1,a.valid.len_pull x.2.1,b.valid.len_pull y'.2.1,
    add_sub_cancel_right,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]

lemma deg_mul {X Y} (x : c.free.Reg A X) (y : d.free.Reg B Y) :
    δ (X * Y) = c.free.deg A X * len Y + len X * d.free.deg B Y := by
  simpa [(law he).deg_bot (freeOK hc hd he h x.1 y.1), (law hc).deg_bot x.1] using
    gain hc hd he h ((law hc).bot x.1) x bot_le y y le_rfl

lemma strips {X X' Y Y'} (x' : c.free.Reg A X') (x : c.free.Reg A X) (lx : X' ≤ X)
    (y' : d.free.Reg B Y') (y : d.free.Reg B Y) (ly : Y' ≤ Y) :
    δ (X' * Y') + δ (X' * Y ⊔ X * Y') = δ (X' * Y) + δ (X * Y') := by
  have g := gain hc hd he h x' x lx y' y' le_rfl
  rw [sup_eq_right.mpr (mul_le_mul' lx le_rfl)] at g
  have m := gain hc hd he h x' x lx y' y ly
  rw [add_comm]
  exact (sub_eq_sub_iff_add_eq_add.mp (m.trans g.symm)).trans (add_comm ..)

end OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof

namespace OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof
open Sheet Sheet.Arr Sheet.Ob

namespace Over3
variable {G : Sheet} [G.Tensor] {s t u : G.Slice}

lemma plusMul (a : s.Valid) (b : t.Valid) (c : u.Valid) :
    Over3 ((s ⊞ t) * u) (s * u ⊞ t * u)
      (s.host.plusMul t.host u.host) (s.obj.plusMul t.obj u.obj) :=
  ⟨by wt, by wt, by wt, s.mid.plusMul t.mid u.mid, by wt, by wt,
    plusMul_nat_on a.i b.i c.i, plusMul_nat_on a.p b.p c.p⟩

lemma mulPlus (a : s.Valid) (b : t.Valid) (c : u.Valid) :
    Over3 (s * (t ⊞ u)) (s * t ⊞ s * u)
      (s.host.mulPlus t.host u.host) (s.obj.mulPlus t.obj u.obj) :=
  ⟨by wt, by wt, by wt, s.mid.mulPlus t.mid u.mid, by wt, by wt,
    mulPlus_nat_on b.i c.i a.i, mulPlus_nat_on b.p c.p a.p⟩

lemma braid (a : s.Valid) (b : t.Valid) :
    Over3 (s * t) (t * s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  ⟨by wt, by wt, by wt, s.mid.swap t.mid, by wt, by wt,
    swap_nat_on a.i b.i, swap_nat_on a.p b.p⟩

end Over3

variable {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Biexact]
    {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}
    (hc : c.Law) (hd : d.Law) (he : e.Law)

include hc hd he in
theorem boxed {P : S.Box T R} (h : c.Boxed d e P) (k) :
    c.free.Boxed d.free e.free (P.free k) where
  reg_mul := reg_mul hc hd he h
  deg_mul := deg_mul hc hd he h
  strips := strips hc hd he h
  plusMul ha ha' hb := by
    have a := ok hc ha
    have a' := ok hc ha'
    have b := ok hd hb
    refine descend ((a.plus hc a').mul he h b)
      ((a.mul he h b).plus he (a'.mul he h b))
      (.plusMul a.valid a'.valid b.valid) ?_
    rw [a.host,a'.host,b.host]
    exact h.plusMul (a.base hc) (a'.base hc) (b.base hd)
  mulPlus ha hb hb' := by
    have a := ok hc ha
    have b := ok hd hb
    have b' := ok hd hb'
    refine descend (a.mul he h (b.plus hd b'))
      ((a.mul he h b).plus he (a.mul he h b'))
      (.mulPlus a.valid b.valid b'.valid) ?_
    rw [a.host,b.host,b'.host]
    exact h.mulPlus (a.base hc) (b.base hd) (b'.base hd)

include hc in
theorem monoidal {P : S.Box S S} {I} (m : c.Monoidal P I) (k) :
    c.free.Monoidal (P.free k) (S.embed I) where
  toBoxed := boxed hc hc hc m.toBoxed k
  ok := (embed hc m.ok).frame
  eta := m.eta
  left {A} ha := by
    have a := ok hc ha
    refine isom hc ((embed hc m.ok).mul hc m.toBoxed a) a ?_ (m.left (a.base hc))
    simp only [Shell.Box.free, Shell.Box.freeBox,Shell.embed,m.eta,Slice.whole_one,one_mul]
    rw [←a.host]
    exact .ident a.valid
  right {A} ha := by
    have a := ok hc ha
    refine isom hc (a.mul hc m.toBoxed (embed hc m.ok)) a ?_ (m.right (a.base hc))
    simp only [Shell.Box.free, Shell.Box.freeBox,Shell.embed,m.eta,Slice.whole_one,mul_one]
    rw [←a.host]
    exact .ident a.valid
  swap ha hb := by
    have a := ok hc ha
    have b := ok hc hb
    refine isom hc (a.mul hc m.toBoxed b) (b.mul hc m.toBoxed a)
        (.braid a.valid b.valid) ?_
    rw [a.host,b.host]
    exact m.swap (a.base hc) (b.base hc)
  assoc ha hb hz := by
    have a := ok hc ha
    have b := ok hc hb
    have z := ok hc hz
    have l := (a.mul hc m.toBoxed b).mul hc m.toBoxed z
    refine isom hc l (a.mul hc m.toBoxed (b.mul hc m.toBoxed z)) ?_
        (m.assoc (a.base hc) (b.base hc) (z.base hc))
    simp only [Shell.Box.free, Shell.Box.freeBox, ← mul_assoc]
    rw [←a.host, ← b.host, ← z.host]
    exact .ident l.valid

end OAI.NumberTheory.BSD.RADCOM.Chart.FreeProof

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open FreeProof

public theorem freeTheory : FreeTheory where
  ok_iff hc _ := ⟨ok hc,OK.frame⟩
  law := law
  full hc := full hc
  sliced := sliced
  embed_ok hc := ⟨fun a => (embed hc a).frame,fun a => (ok hc a).base hc⟩
  embed_same := embed_same
  closed hc g := closed hc g
  freeOK := freeOK
  boxed hc hd he h := boxed hc hd he h
  monoidal hc m := monoidal hc m

end OAI.NumberTheory.BSD.RADCOM.Chart
