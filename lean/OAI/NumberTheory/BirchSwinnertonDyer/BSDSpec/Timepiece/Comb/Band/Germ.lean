module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Spin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete

/-!
# Ultra-localization on a phase
-/

@[expose] public noncomputable section

/-! ## Bisecting a phase band -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

namespace Band

open Set

variable {p : Nat.Primes}

private structure Piece (S : Spin len p X) (x : End X) (c : ℝ) where
  a : ℝ
  b : ℝ
  pos : 0 < a
  le : a ≤ b
  s : Set (Phase p)
  meas : MeasurableSet s
  sub : s ⊆ phase p '' Icc a b
  good : c * rk (S.proj s).coeHom < rk (x * S.proj s).coeHom

lemma compact_image (p : Nat.Primes) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCompact (phase p '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn
    (fun _ hx ↦ (continuousAt_phase p (ha.trans_le hx.1)).continuousWithinAt)

variable {S : Spin len p X} {x : End X} {c : ℝ}

private lemma Piece.step (P : Piece S x c) :
    ∃ Q : Piece S x c, P.a ≤ Q.a ∧ Q.b ≤ P.b ∧ Q.b-Q.a = (P.b-P.a)/2 := by
  let m := (P.a + P.b)/2
  have am : P.a ≤ m := by dsimp [m]; linarith [P.le]
  have mb : m ≤ P.b := by dsimp [m]; linarith [P.le]
  let l := P.s ∩ phase p '' Icc P.a m
  have hl := P.meas.inter (compact_image p P.pos m).measurableSet
  let r := P.s \ l
  have hr : MeasurableSet r := P.meas.diff hl
  have u : l ∪ r = P.s := union_sdiff_cancel (show l ⊆ P.s from inter_subset_left)
  have d : Disjoint l r := disjoint_sdiff_right
  by_cases gl : c * rk (S.proj l).coeHom < rk (x * S.proj l).coeHom
  · exact ⟨⟨P.a,m,P.pos,am,l,hl,inter_subset_right,gl⟩,le_rfl,mb,
      show m-P.a = _ from by dsimp [m]; ring⟩
  have sub : r ⊆ phase p '' Icc m P.b := by
    rintro q ⟨hq,h⟩
    obtain ⟨v,⟨ha,hb⟩,rfl⟩ := P.sub hq
    exact ⟨v,⟨le_of_not_ge (fun vm ↦ h ⟨hq,v,⟨ha,vm⟩,rfl⟩),hb⟩,rfl⟩
  refine ⟨⟨m,P.b,P.pos.trans_le am,mb,r,hr,sub,?_⟩,am,le_rfl,
      show P.b-m = _ from by dsimp [m]; ring⟩
  let E := S.toEvents
  have eq : rk (S.proj P.s).coeHom = rk (S.proj l).coeHom + rk (S.proj r).coeHom := by
    change size (E.obj P.s) = size (E.obj l) + size (E.obj r)
    rw [← u, E.obj_union hl hr, ← size_inf_add_size_sup, (E.disjoint_obj d).eq_bot, size_bot,
      zero_add]
  have e : S.proj P.s = S.proj l + S.proj r := u ▸ E.union_of_disjoint hl hr d
  have h := P.good
  rw [eq, e, mul_add, mul_add, End.coeHom_add] at h
  linarith [h.trans_le (rk_add_le _ _)]

lemma bisect (S : Spin len p X) (x : End X) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hx : x * S.proj (phase p '' Icc r R) ≠ 0) :
    ∃ u ∈ Icc r R, ∃ c > 0, ∃ s : ℕ → Set (Phase p),
      (∀ n, MeasurableSet (s n)) ∧
      (∀ n, c * rk (S.proj (s n)).coeHom < rk (x * S.proj (s n)).coeHom) ∧
      (∀ t ∈ 𝓝 (phase p u), ∀ᶠ n in atTop, s n ⊆ t) := by
  let K := phase p '' Icc r R
  have hpos : 0 < rk (x * S.proj K).coeHom :=
    (rk_nonneg _).lt_of_ne (fun h => hx ((rk_eq_zero _).mp h.symm))
  have hden : 0 < rk (S.proj K).coeHom := hpos.trans_le (rk_comp_le_left ..)
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos hpos hden)
  let first : Piece S x c :=
    ⟨r,R,hr,hR,K,(compact_image p hr R).measurableSet,le_rfl,(lt_div_iff₀ hden).mp hc'⟩
  choose step asc desc width using Piece.step (S := S) (x := x) (c := c)
  let P : ℕ → Piece S x c := Nat.rec first (fun _ ↦ step)
  have ha : Monotone (fun n ↦ (P n).a) := monotone_nat_of_le_succ (fun n => asc (P n))
  have hb : Antitone (fun n ↦ (P n).b) := antitone_nat_of_succ_le (fun n => desc (P n))
  have hab (n) : (P n).a ≤ R := (P n).le.trans (hb (Nat.zero_le n))
  have bd : BddAbove (range (fun n ↦ (P n).a)) := ⟨R,forall_mem_range.mpr hab⟩
  let u := ⨆ n, (P n).a
  have ua : r ≤ u := le_ciSup bd 0
  have ub : u ≤ R := ciSup_le hab
  have ta : Tendsto (fun n ↦ (P n).a) atTop (𝓝 u) := tendsto_atTop_ciSup ha bd
  have w (n : ℕ) : (P n).b - (P n).a = (R-r) * (1/2)^n := by
    induction n with
    | zero => rw [pow_zero, mul_one]; rfl
    | succ n ih =>
      change (step (P n)).b - _ = _
      rw [width, ih, pow_succ]; ring
  have tb : Tendsto (fun n ↦ (P n).b) atTop (𝓝 u) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul (R-r)).add ta
    simpa only [← w, sub_add_cancel, mul_zero, zero_add] using h
  refine ⟨u, ⟨ua,ub⟩, c, hc, _, fun n ↦ (P n).meas, fun n ↦ (P n).good, fun t ht ↦ ?_⟩
  obtain ⟨a,b,⟨ha',hb'⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (continuousAt_phase p (hr.trans_le ua) ht)
  filter_upwards [ta.eventually (lt_mem_nhds ha'), tb.eventually (gt_mem_nhds hb')] with n hn hm
  exact (P n).sub.trans (image_subset_iff.mpr ((Icc_subset_Ioo hn hm).trans h))

end Band

end BSDSpec.Timepiece.Comb

/-! ## On a band: ultra-localization on a phase, retaining nonvanishing -/

namespace BSDSpec.Timepiece.Comb

namespace Band

universe u v
open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology Set
attribute [-simp] End.one_def End.mul_def

/-- Multiplicative change of ambient ring on good entries. -/
structure Change (A B : Type*) [Ring A] [Ring B] where
  good : Subring A
  map : A →+ B
  one : map 1 = 1
  mul {x y} : x ∈ good → y ∈ good → map (x*y) = map x * map y

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C} {p : Nat.Primes}

def good (S : Spin len p X) : Subring (End X) where
  carrier := {x | ∀ t, Commute x (S.proj t)}
  add_mem' hx hy t := (hx t).add_left (hy t)
  zero_mem' _ := Commute.zero_left _
  one_mem' _ := Commute.one_left _
  neg_mem' hx t := (hx t).neg_left
  mul_mem' hx hy t := (hx t).mul_left (hy t)

/-- Along shrinking bands via direct summands. -/
structure Germ (S : Spin len p X) (q : Phase p) (B : Type*) [Ring B] where
  map : End X →+ B
  one : map 1 = 1
  mul {x y} : x ∈ good S → map (x*y) = map x * map y
  proj {t} : MeasurableSet t → t ∈ 𝓝 q → map (S.proj t) = 1

def Germ.change {S : Spin len p X} {q : Phase p} {B : Type*} [Ring B] (g : Germ S q B) :
    Change (End X) B := ⟨good S,g.map,g.one,fun hx _ ↦ g.mul hx⟩

lemma exists_germ (S : Spin len p X) {x : End X} (hx : x ∈ good S)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hne : x * S.proj (phase p '' Icc r R) ≠ 0) :
    ∃ u ∈ Icc r R,
      ∃ (D : Type u) (_ : Category.{max u v} D) (_ : Abelian D)
        (_ : Length D) (_ : Length.Complete D) (Y : D)
        (g : Germ S (phase p u) (End Y)), g.map x ≠ 0 := by
  obtain ⟨a,ha,c,hc,s,hs,hgood,hconv⟩ := bisect S x hr hR hne
  let E := S.toEvents
  let Z (n : ℕ) := E.obj (s n)
  have pos (n) : 0 < size (Z n) := by
    have h : c * size (Z n) < size (Z n) :=
      (hgood n).trans_le (rk_comp_le_left ..)
    exact lt_of_le_of_ne (size_nonneg _) (fun e ↦ by rw [← e, mul_zero] at h; exact lt_irrefl _ h)
  let w (n : ℕ) := (size (Z n))⁻¹
  let v : Ultrafilter ℕ := Ultrafilter.of atTop
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let U := Ultra.scaled (fun _ ↦ C) v w
  have : CountablyIncomplete U.u := CountablyIncomplete.of_le_atTop hv
  let Y : U.UL := ⟨fun n ↦ Z n, Ultra.scaled_bounded (a := 1)
    (.of_forall fun n ↦ (inv_mul_cancel₀ (pos n).ne').le)⟩
  let i (n : ℕ) := (Z n).arrow
  let j (n : ℕ) := (Z n).factorThru (E (s n)).coeHom (Subobject.image_le_iff.mp le_rfl)
  have ji (n) : j n ≫ i n = (E (s n)).coeHom := Subobject.factorThru_arrow ..
  have ij (n) : i n ≫ j n = 𝟙 _ := by
    rw [← cancel_mono (Z n).arrow, Category.assoc, ji, Category.id_comp]
    exact E.arrow_comp _
  let f (y : End X) (n : ℕ) := i n ≫ y.coeHom ≫ j n
  let F : End X →+ End Y := {
    toFun := fun y => End.coeEnd (U.arrow Y Y (f y))
    map_zero' := by apply End.coeHom_injective; simp [f]
    map_add' := fun y z => by
      apply End.coeHom_injective
      simp only [End.coeHom_coeEnd, End.coeHom_add, ← U.arrow_add]
      exact U.arrow_congr _ _ (.of_forall fun n => by
        simp [f, Preadditive.add_comp, Preadditive.comp_add])
  }
  have sq (n) {y} (hy : y ∈ good S) :
      j n ≫ f y n = y.coeHom ≫ j n := by
    have e : (E (s n)).coeHom ≫ y.coeHom = y.coeHom ≫ (E (s n)).coeHom := hy _
    dsimp [f]
    rw [← Category.assoc, ji, ← Category.assoc, e, Category.assoc,
      ← ji, Category.assoc, ij, Category.comp_id]
  let g : Germ S (phase p a) (End Y) := {
    map := F
    one := by
      change U.arrow Y Y (f 1) = 𝟙 _
      rw [← U.arrow_id]
      exact U.arrow_congr _ _ (.of_forall fun n ↦ by simp [f,ij];rfl)
    mul := fun {y z} hy => by
      change U.arrow Y Y (f _) = U.arrow Y Y (f z) ≫ U.arrow Y Y (f y)
      rw [U.arrow_comp_arrow]
      refine U.arrow_congr _ _ (.of_forall fun n => ?_)
      change i n ≫ (y*z).coeHom ≫ j n = (i n ≫ z.coeHom ≫ j n) ≫ f y n
      rw [End.coeHom_mul, Category.assoc, Category.assoc, Category.assoc, sq n hy]
    proj := fun {t} ht ha => by
      change U.arrow Y Y (f _) = 𝟙 _
      rw [← U.arrow_id]
      refine U.arrow_congr _ _ ((hconv t ha).filter_mono hv |>.mono fun n hn ↦ ?_)
      have e : i n ≫ (S.proj t).coeHom = i n :=
        E.le_obj_iff _ |>.mp (E.obj_mono hn ht)
      exact (Category.assoc ..).symm.trans (by rw [e,ij])
  }
  refine ⟨a, ha, _, _, _, _, (inferInstance : Length.Complete U.UL), Y, g, ?_⟩
  have h : c ≤ rk (g.map x).coeHom := by
    apply ge_of_tendsto (Ultra.scaled_tendsto_rk
      (.of_forall fun n ↦ inv_nonneg.mpr (pos n).le) Y Y (f x))
    refine .of_forall fun n ↦ ?_
    change c ≤ (size (Z n))⁻¹ * rk (f x n)
    rw [le_inv_mul_iff₀ (pos n), mul_comm]
    refine (hgood n).le.trans ?_
    have e : (j n ≫ f x n) ≫ i n = (x * S.proj (s n)).coeHom := by
      rw [sq n hx, Category.assoc, ji]
      exact (hx _).eq.symm
    rw [← e]
    exact (rk_comp_le_left ..).trans (rk_comp_le_right ..)
  intro hz
  rw [hz, End.coeHom_zero, rk_zero] at h
  exact hc.not_ge h

variable {S : Spin len p X} {q : Phase p} {B : Type*} [Ring B]

lemma Germ.unit (g : Germ S q B) {x : End X} (hx : x ∈ good S) (u : IsUnit x) :
    IsUnit (g.map x) := by
  obtain ⟨e,rfl⟩ := u
  have hy : (↑e⁻¹ : End X) ∈ good S := fun t ↦ (hx t).units_inv_left
  exact ⟨⟨_, g.map ↑e⁻¹, by rw [← g.mul hx, Units.mul_inv,g.one],
    by rw [← g.mul hy, Units.inv_mul,g.one]⟩,rfl⟩

lemma Germ.approves (g : Germ S q B) {z : End X} {U : Bool → Set (Phase p)}
    (hr : S.Reads z U) {b : Bool} (ho : IsOpen (U b)) (hq : q ∈ U b) :
    IsUnit (g.map z - (1 - (b.toNat:B))) := by
  let e := S.proj (U b)
  have he : e ∈ good S := fun t => S.toEvents.commute _ _
  let D := good S
  have hd := D.sub_mem (show z ∈ D from hr.1) (D.sub_mem D.one_mem (natCast_mem D b.toNat))
  have hu := g.unit (D.add_mem (D.mul_mem hd he) (D.sub_mem D.one_mem he)) (hr.2 b).2
  have ge : g.map e = 1 := g.proj ho.measurableSet (ho.mem_nhds hq)
  rw [map_add, g.mul hd, map_sub, map_sub, map_sub, ge, mul_one, g.one, sub_self, add_zero,
    ← nsmul_one, map_nsmul, g.one, nsmul_one] at hu
  exact hu

end Band

end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
