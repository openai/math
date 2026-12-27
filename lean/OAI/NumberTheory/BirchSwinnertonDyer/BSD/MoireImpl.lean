module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate.Grate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Bootstrap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Flash
import Mathlib.Analysis.Real.OfDigits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Logbook
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Transport

/-!
# Pricing a clock with the giant-range step estimates
-/

@[expose] public noncomputable section

/-! ## Bounded coefficients at the price of subsums -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Flurry

open _root_.CategoryTheory CategoryTheory BSD.Bound P3.Vol Finset

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℂ C] [CostLinear ℂ C]
variable {I : Type*} {u : I → ℝ} {X Y : I → C} {J : I → Type*} [∀ i, Fintype (J i)]
variable {f : ∀ i, J i → (X i ⟶ Y i)}

lemma halving {f : ∀ x : I × ℕ, X x.1 ⟶ Y x.1}
    (p : Cheap (index u) f) {g}
    (lim : ∀ i, HasSum (fun n => ((2:ℂ) ^ (n+1))⁻¹ • f (i,n)) (g i)) :
    Cheap u g := by
  refine decay (d:=fun i n => f (i,n)) p (Real.log_pos (show 1 < 2 by norm_num)) 0 (fun i n => ?_) lim
  rw [norm_inv,norm_pow,Complex.norm_ofNat,zero_sub,Real.exp_neg,mul_comm,
    Real.exp_nat_mul,Real.exp_log (by positivity)]
  gcongr
  · norm_num
  · omega

private lemma third {M : Type*} [AddCommMonoid M] [Module ℂ M] [TopologicalSpace M]
    [ContinuousSMul ℂ M] {a : ℝ} (ha : a ∈ Set.Ico 0 1) (m : M) :
    HasSum (fun n => ((2:ℂ) ^ (n+1))⁻¹ • (if a.digits 2 n = 1 then m else 0))
      ((a : ℂ) • m) := by
  refine ((Complex.hasSum_ofReal.mpr (Real.hasSum_ofDigitsTerm_digits
    _ (show 1 < 2 by decide) ha)).smul_const m).congr_fun (fun n => ?_)
  unfold Real.ofDigitsTerm
  generalize a.digits 2 n = d
  fin_cases d <;> simp

private lemma thirdSum {M : Type*} [AddCommMonoid M] [Module ℂ M] [TopologicalSpace M]
    [ContinuousSMul ℂ M] [ContinuousAdd M] {J : Type*} [Fintype J] {a : J → ℝ}
    (ha : ∀ j, a j ∈ Set.Ico 0 1) (m : J → M) :
    HasSum (fun n => ((2:ℂ) ^ (n+1))⁻¹ • ∑ j with (a j).digits 2 n = 1, m j)
      (∑ j, (a j : ℂ) • m j) := by
  simp only [sum_filter,smul_sum]
  exact hasSum_sum (fun j _ => third (ha j) (m j))

private lemma half
    (p : ∀ s : ∀ i, ℕ → Finset (J i),
      Cheap (index u) (fun x => ∑ j ∈ s x.1 x.2, f x.1 j))
    {a : ∀ i, J i → ℝ} (ha : ∀ i j, a i j ∈ Set.Ico 0 1) :
    Cheap u (fun i => ∑ j, (a i j : ℂ) • f i j) := by
  refine halving (p (fun i n => univ.filter (fun j => (a i j).digits 2 n = 1)))
    (fun i => ?_)
  exact thirdSum (ha i) (f i)

private lemma both
    (p : ∀ s : ∀ i, ℕ → Finset (J i),
      Cheap (index u) (fun x => ∑ j ∈ s x.1 x.2, f x.1 j))
    {a : ∀ i, J i → ℝ} (ha : ∀ i j, |a i j| ≤ 64) :
    Cheap u (fun i => ∑ j, (a i j : ℂ) • f i j) := by
  have k i j : (a i j + 64) / 256 ∈ Set.Ico 0 1 := by
    have := abs_le.mp (ha i j)
    constructor <;> linarith
  refine (((half p k).sub (half p (fun _ _ =>
    show (1:ℝ)/4 ∈ Set.Ico 0 1 by constructor <;> norm_num))).smul (a:=fun _ => (256:ℂ))
      (.const _ _)).congr (fun i => ?_)
  rw [← sum_sub_distrib,smul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← sub_smul,smul_smul]
  push_cast
  ring_nf

lemma shade
    (p : ∀ s : ∀ i, ℕ → Finset (J i),
      Cheap (index u) (fun x => ∑ j ∈ s x.1 x.2, f x.1 j))
    {a : ∀ i, J i → ℂ} (ha : ∀ i j, ‖a i j‖ ≤ 64) :
    Cheap u (fun i => ∑ j, a i j • f i j) := by
  have b := both p (fun i j => (Complex.abs_re_le_norm _).trans (ha i j))
  have c := both p (fun i j => (Complex.abs_im_le_norm _).trans (ha i j))
  refine (b.add (c.smul (a:=fun _ => Complex.I) (.const _ _))).congr (fun i => ?_)
  rw [smul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [smul_smul,mul_comm,← add_smul,Complex.re_add_im]

end BSD.P5.Flurry

/-! ## Stepped sums on a spoke -/

namespace BSD.P4.Ribbon

open P5 _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth RankCat

open Rack Transfer OpenPort Pose

namespace Etch

variable (c : Etch)

def part (s : Finset c.ι) : Etch where
  ι := s
  cell j := c.cell j
  interval j := c.interval j

lemma part_le (s) : (c.part s).size ≤ c.size :=
  Nat.cast_le.mpr (Fintype.card_subtype_le _)

abbrev strip (x y) (j : c.ι) := {t : ℝ → ℝ | t x - t y ∈ c.cell j}

lemma part_sum {X : Type*} [Category* X] [Preadditive X] {A : X} {I : Finset ℝ}
    (P : SectorProj I A) {x y} (mx : x ∈ I) (my : y ∈ I)
    (d : Pairwise (Function.onFun Disjoint c.cell)) (s) :
    P.cut ((c.part s).area x y) = ∑ j ∈ s, P.cut (c.strip x y j) := by
  rw [show (c.part s).area x y = ⋃ j ∈ s, c.strip x y j by ext; simp [area,part,strip]]
  refine P.biUnion (fun j _ => (RectSector.interval mx my (c.interval j)).isSector) ?_
  exact fun a _ b _ ne => Set.disjoint_left.mpr fun _ ha hb =>
    Set.disjoint_left.mp (d ne) ha hb

end Etch
variable {C : Context} {I : Type} {u : I → ℝ} {X : I → Ribbon}
variable {p : I → Nat.Primes} {k l x : I → ℝ}

abbrev Valid.iris {X : Ribbon} (h : X.Valid C) {p : Nat.Primes} (hp : X.ShortAt p)
    (k l x : ℝ) (s : Set ℝ) :=
  (stellar C.R.W).map ((h.bandPrism hp k l).cut {t | t x - t X.star.root ∈ s})

variable {c : I → Etch}

/-- Spoke steps with bounded complex coefficients. -/
lemma Skinny.cheap_iris (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (mx : ∀ i, x i ∈ (X i).star.face)
    (d : ∀ i, Pairwise (Function.onFun Disjoint (c i).cell))
    (hc : ExpLin u (fun i => ell (c i).size))
    {a : ∀ i, (c i).ι → ℂ} (ha : ∀ i j, ‖a i j‖ ≤ 64) :
    Cheap u (fun i => ∑ j, a i j •
      (hx.valid i).iris (hp i) (k i) (l i) (x i) ((c i).cell j)) := by
  refine Flurry.shade (fun s => ?_) ha
  have b := Flurry.lin u
  let e (y : I × ℕ) := (c y.1).part (s y.1 y.2)
  have he : ExpLin (Flurry.index u) (fun y => ell (e y).size) :=
    ((hc.comp Prod.fst).mono b).of_le' fun y => by
      rw [abs_of_nonneg (by positivity)]
      rw [← Real.exp_le_exp,exp_ell,exp_ell,
        abs_of_nonneg (e y).nonneg,abs_of_nonneg ((c y.1).nonneg)]
      exact add_le_add le_rfl ((c _).part_le _)

  refine (((hx.comp Prod.fst).mono b).cheap_etch (fun _ => hp _)
    ((hz.comp _).mono b) (fun _ => mx _) he).stellar.congr (fun y => ?_)
  unfold e
  rw [Etch.part_sum _ _ (mx _) (X _).star.root_mem (d _),Functor.map_sum]

namespace Ink

variable {l r : ℝ} {z : ℂ} {n : ℕ} (F : Frame l r z n)

def ticks : Etch where
  ι := F.keys
  cell j := F.cell j
  interval j := F.interval j

lemma disjoint : Pairwise (Function.onFun Disjoint (ticks F).cell) :=
  fun _ _ n => F.pairwise (fun e => n (Subtype.ext e))

def weight (j : (ticks F).ι) := (2:ℂ)^(n+1)*F.coeff j.1

lemma bound (j) : ‖weight F j‖ ≤ 64 := by
  rw [weight,norm_mul,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (F.price j.1 j.2) (by positivity)).trans ?_
  rw [pow_succ]
  field_simp
  norm_num

lemma take {Y : Type*} [Category* Y] [Preadditive Y] [Linear ℂ Y] {A : Y}
    (f : Set ℝ → (A ⟶ A)) :
    ((2:ℂ)^(n+1))⁻¹ • ∑ j, weight F j • f ((ticks F).cell j) = F.take f := by
  simp only [ticks,weight,Frame.take,Finset.smul_sum,smul_smul,
    inv_mul_cancel_left₀ (show (2:ℂ)^(n+1) ≠ 0 from pow_ne_zero _ (by norm_num))]
  exact Finset.sum_attach F.keys (fun j => F.coeff j • f (F.cell j))

lemma size :
    ell (ticks F).size ≤ pace (16*(slopeHeight z+n+ell (r-l))) := by
  rw [← Real.exp_le_exp,exp_ell,abs_of_nonneg (ticks F).nonneg]
  have e := F.card
  rw [Etch.size]
  simp only [ticks,Fintype.card_coe]
  rw [P5.pace, Real.exp_add]
  nlinarith [Real.one_le_exp (abs_nonneg (16*(slopeHeight z+n+ell (r-l)))),
    Real.add_one_le_exp 1,Real.exp_le_exp.mpr (le_abs_self (16*(slopeHeight z+n+ell (r-l))))]

end Ink

open Ink

lemma Skinny.cheap_frames (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (mx : ∀ i, x i ∈ (X i).star.face)
    {a b : I → ℝ} (width : ExpLin u (fun i => b i - a i))
    {z : I → ℂ} (height : ExpLin u (fun i => slopeHeight (z i)))
    (F : ∀ i n, Frame (a i) (b i) (z i) n) {g}
    (lim : ∀ i, HasSum (fun n =>
      (F i n).take ((hx.valid i).iris (hp i) (k i) (l i) (x i))) (g i)) :
    Cheap u g := by
  have e := Flurry.lin u
  have c : ExpLin (Flurry.index u) (fun y => ell (ticks (F y.1 y.2)).size) :=
    ((ExpLin.const _ 1).add ((ExpLin.const _ 16).mul ((((height.comp Prod.fst).mono e).add
      (Flurry.nat _)).add ((width.ell.expLin.comp _).mono e))).abs).of_le' fun y => by
        rw [abs_of_nonneg (by positivity)]
        exact size (F y.1 y.2)

  exact Flurry.halving (((hx.comp Prod.fst).mono e).cheap_iris (fun _ => hp _)
    ((hz.comp _).mono e) (fun _ => mx _) (fun _ => Ink.disjoint _) c (fun _ => bound _))
    (fun i => (lim i).congr_fun (fun n => take _ _))

end BSD.P4.Ribbon

/-! ## The giant-place clock -/

namespace BSD.P5.Transfer.Grate

open P4 OpenPort _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log
open Pose

variable {B : Basin} {Y : Primary}

section

variable {D : Atoll B} {a : D.Test} (t : Latch D a Y)

lemma track (k l) (s : a.Socket) :
    Reads (t.buzz s) (clip D.d k l k l (t.buzz s)) := by
  obtain ⟨g,h⟩ := t.p_reads k l
  obtain ⟨w,b⟩ := t.q_reads k l
  have short : D.c.ShortAt D.d.giant a := short _ _
  have e := h.comp ((D.c.logbook_exp Y short s k l).comp b)
  rw [show clip D.d k l k l (t.buzz s) = _ from e.band]
  exact e

variable (k m : ℤ) (z : ℂ)

local notation "G" => grotto (bare D a) (huge D.d)
local notation "H" => glimmer z
local notation "X" => wetL (pool D a Y) (huge D.d)
local notation "S" => Functor.obj (stellar B.R.W) (slab D.d (bare D a) k m)

abbrev L := (glimmer z).map ((G).write k m ≫ t.p)
abbrev R := (glimmer z).map (t.q ≫ (G).read k m)

def silver : ((H).obj X ⟶ (H).obj X) →ₗ[ℂ] (S ⟶ S) where
  toFun f := (L t k m z ≫ f ≫ R t k m z).mat () ()
  map_add' := by intro _ _; rw [Preadditive.add_comp,Preadditive.comp_add]; rfl
  map_smul' := by intro _ _; rw [Linear.smul_comp,Linear.comp_smul]; rfl

lemma silver_map (f : X ⟶ X) :
    silver t k m z ((H).map f) = cash z (clip D.d k m k m (t.p ≫ f ≫ t.q)) := by
  change (L t k m z ≫ (H).map f ≫ R t k m z).mat () () = _
  unfold cash
  unfold L R clip
  rw [← (H).map_comp _ _,← (H).map_comp _ _]
  simp only [Category.assoc]

variable (s : a.Socket)

local notation "μ" => silver t k m z

abbrev beamCut (U : Set ℝ) : (H).obj X ⟶ (H).obj X :=
  (PropCat.complexify _).map ((D.c.pondL Y (huge D.d)).cut a
    {τ | τ s.j - τ a.center ∈ U})

abbrev cellCut :=
  (stone D a).bare.valid.iris (short _ _) k m s.j

lemma glossy {U : Set ℝ} (hu : U.OrdConnected) :
    μ (beamCut (Y:=Y) z s U) = cellCut k m s U := by
  let A : Set (ℝ → ℝ) := {τ | τ s.j - τ a.center ∈ U}
  have hs : IsSector a.face A :=
    (RectSector.interval s.mem a.val.root_mem hu).isSector
  have e : beamCut (Y:=Y) z s U = (H).map ((D.c.pmL Y (huge D.d)).cut a A) :=
    (glimmer_static z _).symm
  rw [e,silver_map,show clip _ _ _ _ _ _ = _ from (t.window k m A hs).band,cash_frost]
  rfl

lemma glass {l r : ℝ} {d : ℕ} (F : Frame l r z d) :
    μ (F.take (beamCut z s)) = F.take (cellCut k m s) := by
  simp only [Frame.take,map_sum,map_smul]
  exact Finset.sum_congr rfl (fun j _ => congrArg (_ • ·) (glossy t k m z s (F.interval j)))

lemma sparkle (leaf : a.Leaf s.j) {l r : ℝ} (h : l ≤ r)
    (ht : ∀ τ ∈ a.times, τ s.j - τ a.center ∈ Set.Icc l r) :
    ∃ F : ∀ d, Frame l r z d,
      HasSum (fun d => (F d).take (cellCut k m s))
        ((Real.exp (-typeShift l r z) : ℂ) • cash z (clip D.d k m k m (t.buzz s))) := by
  obtain ⟨F,f⟩ := D.c.sheet s leaf h ht Y (huge D.d) z
  let e := (D.c.clockL Y (huge D.d) s).exp
  let b := Real.exp (-typeShift l r z)
  have g : HasSum (fun d => μ ((F d).take (beamCut z s))) (μ ((b:ℂ) • (H).map e)) := by
    rw [Complex.coe_smul]
    exact Mat.hasSum_iff.mp (f (L t k m z) (R t k m z)) () ()
  rw [map_smul,silver_map] at g
  exact ⟨F,g.congr_fun (fun d => (glass t k m z s (F d)).symm)⟩

end

variable {I : Type} {D : I → Atoll B} {a : ∀ i, (D i).Test}
local notation "ports" => fun i ↦ Atoll.d (D i)
local notation "u" => reach (ports)

theorem spin_impl (ha : Slice.Test.Fit u a)
    (t : ∀ i, Latch (D i) (a i) Y)
    (s : ∀ i, (a i).Socket) (leaf : ∀ i, (a i).Leaf (s i).j)
    {l r : I → ℝ} (hle : ∀ i, l i ≤ r i)
    (cover : ∀ i, ∀ τ ∈ (a i).times, τ (s i).j - τ (a i).center ∈ Set.Icc (l i) (r i))
    (width : ExpLin u (fun i => r i - l i))
    {z : I → ℂ} (hz : ExpLin u (fun i => slopeHeight (z i)))
    (c : Strip (ports)) :
    Money z (fun i => Real.exp (-typeShift (l i) (r i) (z i))) c c
      (fun i => (t i).buzz (s i)) := by
  have hx : Ribbon.Skinny B.toContext u (fun i => (stone (D i) (a i)).bare.X) :=
    ha.nominal_skinny B.toContext fun i => ((D i).c.bay (a i)).property
  have p : Ribbon.Zone.Small u (fun i => Rack.port (D i).d.giant (c.lo i) (c.hi i)) :=
    ⟨Port.giant_cost (d:=ports) (.refl u),c.lo.bound,c.hi.bound⟩
  choose F lim using fun i =>
    sparkle (t i) (c.lo i) (c.hi i) (z i) (s i) (leaf i) (hle i) (cover i)
  refine ⟨_,fun i => track (t i) (c.lo i) (c.hi i) (s i),.of_cheap ?_⟩
  exact hx.cheap_frames (fun _ => short _ _) p (fun i => (s i).mem) width hz F lim

end BSD.P5.Transfer.Grate

end OAI.NumberTheory.BirchSwinnertonDyer
