module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Bin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.Credit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock

/-!
# Fresh-degree fencing for the catalyst tail and cargo
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

namespace Pad

open Oscillator Catalyst MvPolynomial

variable {p : ℕ} [Fact p.Prime] {J : Type} [Finite J] (A : Pad J)

@[expose] def Across (P : Poly p Var) (f : ℕ → Prop) : Prop :=
  ∀ d ∈ P.support, f (A.deg d)

abbrev Below (P : Poly p Var) (n : ℕ) := A.Across P (· ≤ n)
abbrev High (P : Poly p Var) (n : ℕ) := A.Across P (n ≤ ·)

variable {A} {P Q : Poly p Var} {f g : ℕ → Prop}

theorem across_zero : A.Across (p := p) 0 f := by simp [Across]

theorem across_one (h : f 0) : A.Across (p := p) 1 f := by simpa [Across] using h

theorem Across.weaken (h : A.Across P f) (e : ∀ i, f i → g i) : A.Across P g :=
  fun d hd ↦ e _ (h d hd)

theorem Across.add (h : A.Across P f) (h' : A.Across Q f) : A.Across (P+Q) f := by
  intro d hd
  exact (Finset.mem_union.mp (support_add hd)).elim (h d) (h' d)

theorem Across.neg (h : A.Across P f) : A.Across (-P) f := by simpa [Across] using h

theorem Across.times (h : A.Across P f) (h' : A.Across Q g)
    {r : ℕ → Prop} (e : ∀ i j, f i → g j → r (i+j)) : A.Across (P*Q) r := by
  intro d hd
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [deg_add]
  exact e _ _ (h u hu) (h' v hv)

theorem across_name (h : f 1) (j) : A.Across (p := p) (X (A.name j)) f := by
  simpa only [Across, support_X, Finset.mem_singleton, forall_eq, deg_single,
    ite_eq_left (A.name_mem j)]

private def lowColor (A : Pad J) : Colors (Poly p Var) :=
  ⟨A.Below, fun _ ↦ across_zero, across_one le_rfl, Across.add, Across.neg,
    fun h g ↦ Across.times h g (fun _ _ ↦ add_le_add)⟩

private def highColor (A : Pad J) : Colors (Poly p Var) :=
  ⟨A.High, fun _ ↦ across_zero, across_one le_rfl, Across.add, Across.neg,
    fun h g ↦ Across.times h g (fun _ _ ↦ add_le_add)⟩

theorem Below.block (h : A.Below P 1) (h' : A.Below Q 1)
    {N} (k) (j : Fin N) : A.Below (block k j P Q) k :=
  A.lowColor.block _ _ h h'

private def fence (A : Pad J) (n : ℕ) : Ideal (Poly p Var) where
  carrier := {x | A.High x n}
  add_mem' := Across.add
  zero_mem' := across_zero
  smul_mem' x _ hy :=
    (show A.High x 0 from fun _ _ ↦ Nat.zero_le _).times hy
      (fun _ _ _ hj ↦ hj.trans (Nat.le_add_left ..))

theorem High.tail (R : Radix) (k : ℕ) {U V : Poly p Var}
    (hu : A.High U 1) (hv : A.High V 1) :
    A.High (R.tail k P Q U V) (R.r*k+1) := by
  let q := Ideal.Quotient.mk (A.fence (p := p) (R.r*k+1))
  have nil {x} (hx : A.High x 1) : (q x)^(R.r*k+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (A.highColor.pow hx _)
  have h : q (R.tail k P Q U V) = 0 := by
    rw [R.map_tail]
    refine R.tail_nil k _ _ (nil hu) (nil hv) ?_
    rw [← map_add, ← map_neg]
    exact nil ((hu.add hv).neg)
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

end Pad

namespace Catalyst

open Oscillator Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L : Type} (c : LocalScene p N)
    (R : Radix) (h : ℚ≥0) (D V : Pieces → Signal p L)

@[expose] def bricks (j : R.J) : Waves c.s p L :=
  fun l i ↦ block (c.frame.len h i) j (sum2 V false l) (sum2 V true l)

abbrev Small := Option (Bool × R.Digit)

@[expose] def crumbs : Small R → Waves c.s p L
  | none => fun l i ↦ R.head (c.frame.len h i)
      (sum2 D false l) (sum2 D true l) (sum2 V false l) (sum2 V true l)
  | some (a,i) => fun l k ↦ R.chip (c.frame.len h k) i (sum2 D a l) (sum2 V a l)

@[expose] def mop : Waves c.s p L :=
  fun l i ↦ R.tail (c.frame.len h i)
    (sum2 D false l) (sum2 D true l) (sum2 V false l) (sum2 V true l)

variable (x : Book N)

@[expose] def haul (g : ℝ) : Set (Offer c.s p N L) :=
  Set.range (fun j ↦ ⟨x, g, bricks c R h V j⟩)

@[expose] def parts (f u : ℝ) : Set (Offer c.s p N L) :=
  Set.range (fun i ↦ ⟨x, f, crumbs c R h D V i⟩) ∪ {⟨x, u, mop c R h D V⟩}

variable {c D} {x} {A : Pad Pieces} {z : ℝ}
variable {K : Kit c.s p N L} {t s d W : ℝ}

private theorem sum_name {f} (hf : f 1) (a : Bool) (l : L) :
    A.Across (p := p) (sum2 A.coords a l) f :=
  (Pad.across_name hf _).add (Pad.across_name hf _)

theorem parts_forth (hz : 0 ≤ z) (f) {u v : ℝ} (hu : v-u ≤ z*(R.r*h)) :
    A.Transfer c z (parts c R h D A.coords x f u) (parts c R h D A.coords x f v) := by
  apply Pad.Transfer.union (Pad.transfer_self hz _)
  rintro _ (rfl : _ = _)
  refine ⟨u,rfl, ?_⟩
  filter_upwards [c.frame.cast_len h] with i hi l j hj
  have hw : A.High (mop c R h D A.coords l i) (R.r*c.frame.len h i+1) :=
    Pad.High.tail R _ (sum_name le_rfl _ _) (sum_name le_rfl _ _)
  have hj' : (R.r : ℝ) * (c.frame.len h i : ℝ) ≤ A.deg j := by
    exact_mod_cast (Nat.le_succ _).trans (hw j hj)
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc (R.r : ℝ), ← hi]
  exact mul_le_mul_of_nonneg_left hj' hz

variable [Finite L]

private theorem fresh_sum (hk : K.Good) (st : Station c K t s d W D A)
    (a : Bool) (l : L) : A.Below (sum2 (A.coords + D) a l) 1 := by
  have aux (j) : A.Below (D j l) 1 := by
    intro i hi
    rw [st.fresh.deg_zero ((st.vehicle.live j).dom hk.toValid l) hi]; decide
  exact Pad.Across.add (Pad.Across.add (Pad.across_name (f := (· ≤ 1)) le_rfl _) (aux _))
    (Pad.Across.add (Pad.across_name (f := (· ≤ 1)) le_rfl _) (aux _))

theorem Station.haul_back (hk : K.Good) (st : Station c K t s d W D A)
    (hz : 0 ≤ z) {g g'} (hg : g + z*h ≤ g') :
    A.Transfer c (-z) (haul c R h (A.coords + D) x g') (haul c R h (A.coords + D) x g) := by
  rintro _ ⟨j,rfl⟩
  refine ⟨g', ⟨j,rfl⟩, ?_⟩
  filter_upwards [c.frame.cast_len h] with i hi l a ha
  have e : (A.deg a : ℝ) ≤ c.frame.len h i := by
    exact_mod_cast ((fresh_sum hk st false l).block (fresh_sum hk st true l)
      (c.frame.len h i) j a ha)
  calc
    _ ≤ -z*h*(c.frame.k i) :=
      mul_le_mul_of_nonneg_right (show g-g' ≤ -z*h from by linarith) (by positivity)
    _ ≤ _ := by rw [mul_assoc, ← hi]; exact mul_le_mul_of_nonpos_left e (neg_nonpos.mpr hz)

end Catalyst

/-!
# Cheap access to bounded degree with slack
Integral polynomials are the only pieces of the catalyst identity charged as requests; this file assembles their price bounds.
-/

namespace Catalyst

open Oscillator Filter MvPolynomial
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L : Type} (c : LocalScene p N)
    (R : Radix) (h : ℚ≥0) (D V : Pieces → Signal p L)

private theorem bricks_cert (j : R.J) :
    ∃ F, Fits c h F ∧ bricks c R h V j = ink F (sum2 V) := by
  refine ⟨fun i ↦ block (c.frame.len h i) j (X false) (X true), ?_, ?_⟩
  · exact .of_forall fun i C a ↦ ⟨_, c.frame.len_le .., C.block _ j (a _) (a _)⟩
  · funext l i; simp [bricks, ink, map_block]

private abbrev both : Bool × Bool → Signal p L :=
  fun (b,a) => if b then sum2 V a else sum2 D a

private theorem mop_cert :
    ∃ F, Fits c (R.length*h) F ∧ mop c R h D V = ink F (both D V) := by
  refine ⟨fun i ↦ R.tail (c.frame.len h i)
    (X (false,false)) (X (false,true)) (X (true,false)) (X (true,true)), ?_, ?_⟩
  · refine .of_forall fun i C a ↦ ⟨_, ?_, R.tail_has _ C (a _) (a _) (a _) (a _)⟩
    rw [Nat.cast_mul, mul_assoc]
    gcongr
    exact c.frame.len_le ..
  · funext l i; simp [mop, ink, R.map_tail, both]

private theorem crumbs_cert (j : Small R) :
    ∃ F, Fits c (R.r*h) F ∧ crumbs c R h D V j = ink F (both D V) := by
  have le i : ((R.r*c.frame.len h i : ℕ) : ℝ) ≤ R.r*h*c.frame.k i := by
    rw [Nat.cast_mul, mul_assoc]
    gcongr
    exact c.frame.len_le ..
  rcases j with _ | ⟨b,j⟩
  · refine ⟨fun i ↦ R.head (c.frame.len h i)
      (X (false,false)) (X (false,true)) (X (true,false)) (X (true,true)), ?_, ?_⟩
    · exact .of_forall fun i C a ↦ ⟨_, le _, R.head_has _ C (a _) (a _) (a _) (a _)⟩
    · funext; simp [crumbs, ink, R.map_head, both]
  · refine ⟨fun i ↦ R.chip (c.frame.len h i) j (X (false,b)) (X (true,b)), ?_, ?_⟩
    · exact .of_forall fun i C a ↦ ⟨_, (Nat.cast_le.mpr (min_le_right ..)).trans (le _),
        R.chip_has _ C j (a _) (a _)⟩
    · funext; simp [crumbs, ink, R.map_chip, both]

variable {D V} {x : Book N}


theorem drifts (g : ℝ) : Pad.Drifts c (fun V ↦ haul c (L := L) R h V x g) where
  legal V hv := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨F,hf,e⟩ := bricks_cert c R h V j
    dsimp only; rw [e]
    exact hf.proper (fun _ ↦ (hv _).add (hv _))
  slide V o Z := by
    rw [haul, ← Set.range_comp, haul]
    congr 1; funext j
    simp only [Function.comp, Pad.slide]
    congr 1
    funext l i
    simp [bricks, map_block, Pad.shove]

@[expose] def cargo (x : Book N) (g : ℝ) : Pad.Cargo c Pieces where
  stock V := haul c R h V x g
  drifts := drifts c R h g
  pull _ _ := (Set.range_comp ..).symm

variable {c} {K : Kit c.s p N L} {t s d W : ℝ}

theorem legal_parts (ld : ∀ a, K.Live t (sum2 D a)) (lv : ∀ a, K.Live t (sum2 V a))
    (f u : ℝ) : K.Legal (parts c R h D V x f u) := by
  have lb : ∀ i, K.Live t (both D V i)
    | (false,a) => ld a
    | (true,a) => lv a
  rintro _ (⟨j,rfl⟩ | rfl)
  · obtain ⟨F,hf,e⟩ := crumbs_cert c R h D V j
    dsimp only; rw [e]; exact hf.proper lb
  · obtain ⟨F,hf,e⟩ := mop_cert c R h D V
    dsimp only; rw [e]; exact hf.proper lb

variable [Finite L] {P : Probe c.D.data L} {z : Plane} {δ δ' : ℝ}

private theorem range_charge {I : Type} [Fintype I] (hk : K.Good)
    {F : I → Offer c.s p N L} {cst : ℝ}
    (h : ∀ i, Charge c P K {F i} cst) :
    Charge c P K (Set.range F) (Fintype.card I * cst) := by
  simpa using Charge.iUnion hk h

variable [GateAPI] [Nontrivial N] [IncrementAPI] (a : Apt N)

theorem charge_haul (sale : Sale z W s h δ) (hk : K.Good)
    (wv : ∀ a, Wide c P K t s d W (sum2 V a))
    (hd : d ≤ 0) {g : ℝ} (hg : g ≤ h*d-δ) :
    Charge c P K (haul c R h V (dest a t z) g)
      (R.blocks * (rate z W * h / δ)) := by
  have : R.blocks = Fintype.card R.J := (Fintype.card_fin _).symm
  rw [this]
  apply range_charge hk
  intro i
  obtain ⟨F,hF,e⟩ := bricks_cert c R h V i
  rw [e]
  exact hF.charge sale hk hd wv a hg

theorem charge_parts (short : Sale z W s (R.r*h) δ) (long : Sale z W s (R.length*h) δ')
    (hk : K.Good) (wd : ∀ a, Wide c P K t s d W (sum2 D a))
    (wv : ∀ a, Wide c P K t s d W (sum2 V a))
    (hd : d ≤ 0) {f u : ℝ} (hf : f ≤ (R.r*h)*d-δ) (hu : u ≤ (R.length*h)*d-δ') :
    Charge c P K (parts c R h D V (dest a t z) f u)
      ((4*R.m+1) * (rate z W * (R.r*h) / δ) + rate z W * (R.length*h) / δ') := by
  have e : (4*R.m+1 : ℝ) = Fintype.card (Small R) := by
    simp [Small, Radix.Digit]; ring
  have w : ∀ i, Wide c P K t s d W (both D V i)
    | (false,b) => wd b
    | (true,b) => wv b
  rw [e]
  apply Charge.union
  · apply range_charge hk
    intro i
    obtain ⟨F,hF,e⟩ := crumbs_cert c R h D V i
    rw [e]; exact hF.charge short hk hd w a hf
  · obtain ⟨F,hF,e⟩ := mop_cert c R h D V
    rw [e]; exact hF.charge long hk hd w a hu

end Catalyst
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
