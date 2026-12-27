module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Recon.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Telescope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Reconstruction protocol and a universal reading

The protocol asks for PM prefix answers on every budget change,
all spending (precision N, positive or bilateral). There is a
fixed rate L ≥ 1, and each answer is an arrow for paid depths d → k:
input d at least output k plus L·rate·(N+1), and k itself high enough.

With the two-depth transition law (and reindexing), this information
suffices to build the arrow. See Reconstruction.

Here: universal probe; comparison with any paid query.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6
open Motion
namespace Recon

variable {e : Epoch} {s : Finset ℝ} {b : Bgt I} {X Y : PCat (e.base s b)}
variable {L : ℝ} {c : Bgt J} {r : J → I} {h : b.Change c r}
  {p : Spend c} {d k : Rise c.u}

abbrev along (e : Epoch) (s : Finset ℝ) (h : b.Change c r) :=
  PCat.reindex (h.can e s)

/-- Joint precision and depth payment (rate of the original budget). -/
structure Paid (L : ℝ) (h : b.Change c r) (p : Spend c) (d k : Rise c.u) : Prop where
  high (j : J) : L * b.rate (r j) ≤ k j
  wide (j : J) : k j + L * b.rate (r j) * (p.N j + 1) ≤ d j

lemma Paid.pull {c' : Bgt K} {r' : K → J} (H : Paid L h p d k) (g : c.Change c' r') :
    Paid L (h.trans g) (p.pull g) (d.pull _ g.param) (k.pull _ g.param) :=
  ⟨fun _ => H.high _, fun _ => H.wide _⟩

/-- The answering protocol. -/
structure Oracle (X Y : PCat (e.base s b)) (L : ℝ) where
  answer {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d k : Rise c.u} (H : Paid L h p d k) :
    (p.atZone e s).obj ((along e s h).obj X) d ⟶
      (p.atZone e s).obj ((along e s h).obj Y) k
  step {J K : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d k : Rise c.u} (H : Paid L h p d k)
      {c' : Bgt K} {p' : Spend c'} {r' : K → J} (g : p.Change p' r') {d' k' : Rise c'.u}
      (H' : Paid L (h.trans g.budget) p' d' k')
      (hd : d.pull r' g.budget.param ≤ d') (hk : k.pull r' g.budget.param ≤ k') :
    answer H' ≫ (p'.atZone e s).π _ k' (k.pull r' g.budget.param) =
      (p'.atZone e s).π _ d' (d.pull r' g.budget.param) ≫ (g.prec e s).functor.map (answer H)

abbrev Oracle.card (O : Oracle X Y L) (H : Paid L h p d k) :=
  Card.ofArrow (O.answer H)

lemma Oracle.pullAnswer (O : Oracle X Y L) (H : Paid L h p d k)
    {c' : Bgt K} {p' : Spend c'} {r' : K → J} (g : p.Change p' r')
    (H' : Paid L (h.trans g.budget) p' (d.pull r' g.budget.param) (k.pull r' g.budget.param)) :
    (g.prec e s).functor.map (O.answer H) = O.answer H' := by
  have t := O.step H g H' le_rfl le_rfl
  rw [Precision.π_self,Precision.π_self,Category.comp_id,Category.id_comp] at t
  exact t.symm


namespace Un
variable (X Y)

abbrev Z := PCoord Y.l X.l
abbrev U := Z X Y × ℕ
abbrev v : Z X Y → ℝ := PCoord.param b.u
abbrev u := extra (v X Y)
abbrev idx (x : U X Y) := x.1.i

lemma baseParam : Lin (u X Y) (fun x => b.u (idx X Y x)) := by
  unfold u v extra PCoord.param idx
  growth_bound

abbrev budget := b.pullTo _ _ (baseParam X Y)

lemma change : b.Change (budget X Y) (idx X Y) :=
  b.change_pullTo ..

abbrev q : Spend (budget X Y) where
  N x := x.2
  nonneg _ := Nat.cast_nonneg _
  bound := by
    change ExpLin (extra (v X Y)) _
    unfold extra
    growth_bound
  bi := false

variable (L)

abbrev fee (x : U X Y) := L * b.rate (idx X Y x)

lemma feeBound : ExpLin (u X Y) (fee X Y L) :=
  (ExpLin.const ..).mul (budget X Y).rate_bound

abbrev K₀ : Rise (u X Y) :=
  let yd : Rise (u X Y) := ⟨fun x => x.1.dy, by
    unfold u extra v PCoord.param
    growth_bound⟩
  yd ⊔ Rise.ceil _ (feeBound X Y L)

abbrev D : Rise (u X Y) :=
  Rise.ceil (fun x => K₀ X Y L x + fee X Y L x * (x.2 + 1)) <|
    (K₀ X Y L).bound.add ((feeBound X Y L).mul ((q X Y).bound.add (ExpLin.const ..)))

lemma paid : Paid L (change X Y) (q X Y) (D X Y L) (K₀ X Y L) :=
  ⟨fun _ => (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)), fun _ => Nat.le_ceil _⟩

abbrev row (x : U X Y) : (Y.l x.1.i).cut (K₀ X Y L x) :=
  ⟨x.1.row, le_max_left ..⟩

variable {L X Y}

lemma feeNonneg (hL : 1 ≤ L) (x : U X Y) : 0 ≤ fee X Y L x :=
  mul_nonneg (by positivity) (b.rate_pos _).le

abbrev R (O : Oracle X Y L) := O.card (paid X Y L)

abbrev F (O : Oracle X Y L) (x : U X Y) : Series e.R.W.arch e.R.W.arch :=
  (R O).read x (row X Y L x) x.1.col

/-! ## Reading any answer through the universal one

An entry family: valued rows and columns at bounded depth. -/

structure Pair (X Y : PCat (e.base s b)) {J : Type} {c : Bgt J} {r : J → I}
    (h : b.Change c r) (k : Rise c.u) where
  a (j : J) : (Y.l (r j)).cut (k j)
  m (j : J) : X.l (r j)
  bound : ExpLin c.u (fun j => ((X.l (r j)).d (m j) : ℝ))

namespace Pair
variable (z : Pair X Y h k)

abbrev coord (j : J) : Z X Y := ⟨r j, (z.a j).val, z.m j⟩

abbrev lift (p : Spend c) (j : J) : U X Y := (z.coord j, ⌊p.N j⌋₊)

lemma pass (p : Spend c) : (q X Y).Change p (z.lift p) := by
  have he : ExpLin c.u (fun j => ((z.coord j).dy : ℝ)) :=
    k.bound.of_le' (fun j => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (z.a j).property)
  have hn : ExpLin c.u (fun j => (⌊p.N j⌋₊ : ℝ)) :=
    p.bound.of_le' (fun j => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.floor_le (p.nonneg j))
  have hu : Lin c.u (fun j => u X Y (z.lift p j)) :=
    ((h.param.abs.add z.bound.ell).add he.ell).abs.add hn.ell

  refine ⟨⟨hu,h.rate,h.roof⟩,⟨hu,h.roof,⟨1/2,by norm_num,fun j => ?_⟩, fun t => by cases t⟩⟩
  change 1/2 * (p.N j + 1) ≤ ⌊p.N j⌋₊ + 1
  linarith [Nat.lt_floor_add_one (p.N j), Nat.cast_nonneg (α := ℝ) ⌊p.N j⌋₊]

lemma approx (O : Oracle X Y L) (hL : 1 ≤ L) (H : Paid L h p d k)
    (S : Card (p.atZone e s) ((along e s h).obj X) ((along e s h).obj Y) d k)
    (hs : S.arrow = O.answer H) :
    Close (p.atZone e s).base (fun j => S.read j (z.a j) (z.m j))
      (fun j => F O (z.lift p j)) := by
  have g := z.pass p
  have hk : (K₀ X Y L).pull _ g.budget.param ≤ k := fun j =>
    max_le (z.a j).property (Nat.ceil_le.mpr (H.high j))
  have hd : (D X Y L).pull _ g.budget.param ≤ d := fun j =>
    Nat.ceil_le.mpr ((add_le_add (Nat.cast_le.mpr (hk j))
      (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le (p.nonneg j)) _)
        (feeNonneg hL (z.lift p j)))).trans (H.wide j))
  refine Card.compare ((R O).pull (g.prec e s)) S hd hk ?_
    (fun j => row X Y L (z.lift p j)) z.m
  erw [hs, Card.pull_arrow]
  unfold R Oracle.card
  rw [Card.ofArrow_arrow]
  exact O.step _ g H hd hk

lemma closer {G H : U X Y → Series e.R.W.arch e.R.W.arch}
    (hg : Close ((q X Y).atZone e s).base G H) (p : Spend c) :
    Close (p.atZone e s).base (fun j => G (z.lift p j)) (fun j => H (z.lift p j)) := by
  obtain ⟨a,ha,B,hB,hw⟩ := hg
  obtain ⟨t,ht,ht'⟩ := h.roof
  refine ⟨a,ha,B*t,mul_pos hB ht,
    (((hw.reindex (z.lift p)).mono (z.pass p).budget.param.poly).relax ?_ ?_).of_le_add
      (Poly.const _ a) ?_⟩
  · intro j
    change _ ≤ -B * 0
    rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      ((p.atZone e s).base.neg_nonneg j)
  · intro j
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht' j) hB.le
  · intro j
    change -a * ⌊p.N j⌋₊ ≤ -a * p.N j + a
    linarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (p.N j)) ha]

end Pair

/-! ## Adjacent differences -/

abbrev adv (x : U X Y) : U X Y := (x.1,x.2+1)

lemma advPass : (q X Y).Change (q X Y) adv := by
  refine .of_le ⟨?_,⟨1,zero_lt_one,fun _ => (one_mul _).ge⟩,⟨1,zero_lt_one,fun _ => (one_mul _).ge⟩⟩
    id (fun x => Nat.cast_le.mpr (Nat.le_succ x.2))
  change Lin (u X Y) (fun x => u X Y (adv x))
  unfold u extra adv
  push_cast
  growth_bound

lemma adjacent (O : Oracle X Y L) (hL : 1 ≤ L) :
    Close ((q X Y).atZone e s).base (F O ∘ adv) (F O) := by
  have g := advPass (X := X) (Y := Y)
  have H : Paid L (change X Y) (q X Y) ((D X Y L).pull _ g.budget.param) (K₀ X Y L) := by
    refine ⟨(paid X Y L).high,fun x => le_trans ?_ ((paid X Y L).wide (adv x))⟩
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add_left
      (Nat.cast_le.mpr (Nat.le_succ x.2)) _) (feeNonneg hL x))
  let z : Pair X Y (change X Y) (K₀ X Y L) := ⟨row X Y L, fun x => x.1.col, by
    change ExpLin (u X Y) (fun x => (x.1.dx : ℝ))
    unfold u extra v PCoord.param
    growth_bound⟩
  have eq : z.lift (q X Y) = id := by
    funext x
    exact Prod.ext rfl (Nat.floor_natCast _)

  have hs : ((R O).pull (g.prec e s)).arrow = O.answer H := by
    rw [Card.pull_arrow]
    unfold R Oracle.card
    rw [Card.ofArrow_arrow]
    exact O.pullAnswer _ g H
  have hc := z.approx O hL H _ hs
  rw [eq] at hc
  exact hc


lemma recovers (O : Oracle X Y L) (hL : 1 ≤ L)
    {G : PMatrix (End (Formal.of e.R.W.arch)) Y.l X.l}
    (hs : G.Supported (e.base s b))
    (hc : Close ((q X Y).atZone e s).base (fun x => G.entry x.1) (F O))
    {f : X ⟶ Y} (hf : Del 0 f) (hm : f.mat = Y.e.const * G * X.e.const)
    (H : Paid L h p d k) :
    (p.atZone e s).cut d k ((along e s h).map f) (fun _ => hf.map _) = O.answer H := by
  let S := O.card H
  have ha : S.arrow = O.answer H := Card.ofArrow_arrow _
  rw [← ha]
  refine S.complete (F := G.reindex r) _ (fun j => hs (r j))
    (congrArg (fun m => m.reindex r) hm) ?_
  let E := Entries ((along e s h).obj X) ((along e s h).obj Y) d k
  have g := c.change_pull (fun x : E => x.1)
  let z : Pair X Y (h.trans g) (k.pull _ g.param) :=
    ⟨fun x => x.2.1, fun x => x.2.2.val,
      (d.pull _ g.param).bound.of_le' fun x => by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr x.2.2.property⟩
  have ha' : (S.pull ((p.change_pull g).prec e s)).arrow = O.answer (H.pull g) := by
    rw [Card.pull_arrow, ha]
    exact O.pullAnswer H (p.change_pull g) _
  exact (z.closer hc (p.pull g)).trans (z.approx O hL (H.pull g) (S.pull ((p.change_pull g).prec e s)) ha').symm

end Un
end Recon
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
