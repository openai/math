module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Outputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge.BridgeMasks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI

/-! # Producing stamps from mask players

Expand the edge action `mold` over pairs of eligible rows (`Chip`).
This makes gauge transformations and sharp collision tests transparent.
Then refactor it as products, preparing for cost control.
`Bench.mold_factor` gives the product formula for the stamp, and
`Bench.mold_slide` gives the difference when the labels change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Columns Interp Common P2 Filter
open scoped Topology

namespace Bench

variable (R : Realization) (S : Span) (t : Trial)
variable {ι : Shape} {F : Height ι}

abbrev stage (w : Bool) := (S.wing w).blades.bridge t.N t.w t.pos
abbrev Seat (w i : Bool) := (stage S t w).E i
abbrev Chip := Σ ij : Bool × Bool, Seat S t false ij.1 × Seat S t true ij.2

abbrev fee : Pole := S.s.fee t.N t.w

def player (w : Bool) : (stage S t w).Player R t.x := ⟨0⟩

variable [R.World]

abbrev Metal := Op (R.sWire t.x)

def row (w i) (k : S.Row t.N w i) : Metal R t := (player R S t w).a i k

def sel (w i : Bool) : Metal R t := (player R S t w).c i

lemma row_admits (w i k) : (row R S t w i k).Admits (fee S t) :=
  (player R S t w).a_admits ..

lemma sel_admits (w i) : (sel R S t w i).Admits (fee S t) :=
  (player R S t w).c_admits ..

lemma select (w) :
    ∑ i, ∑ k : Seat S t w i, row R S t w i k.val * sel R S t w i = 1 :=
  (player R S t w).sum_a_c

variable {S t}

def letter : Chip S t → Metal R t
  | ⟨(i,j), k, l⟩ =>
      row R S t false i k.val * row R S t true j l.val *
        sel R S t true j * sel R S t false i

lemma sum_chip {A : Type*} [AddCommMonoid A] (f : Chip S t → A) :
    ∑ c, f c = ∑ i, ∑ j, ∑ k : Seat S t false i, ∑ l : Seat S t true j, f ⟨(i,j), k, l⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

lemma sum_letter (S t) : ∑ c : Chip S t, letter R c = 1 := by
  rw [sum_chip, ← select R S t false]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    enter [2,j,2,l]
    simp only [letter]
    rw [mul_assoc (row R S t false i k.val)]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, select, mul_one]

/-- Label of the whole chip. -/
def label (L : Strip S F t.N) : Chip S t → F.Frame
  | ⟨(i,j), k, l⟩ => (L false i k.val)⁻¹ * L true j l.val

/-- Stamping. -/
def mold (S t) (L : Strip S F t.N) : Matrix ι ι (Metal R t) :=
  Matrix.of fun a b => ∑ c : Chip S t, (label L c).mat a b • letter R c

lemma unitri (L : Strip S F t.N) : F.Unitri (mold R S t L) := by
  intro a b h
  simp_rw [mold, Matrix.of_apply, Height.Frame.unitri _ a b h]
  rw [← Finset.smul_sum, sum_letter]
  split <;> simp

def ink (M : Manual S F t) (m : ℕ+) (h : (m : ℕ) ∣ t.N) :=
  mold R S t (M.lower m h)

abbrev Scores (S : Span) (F : Height ι) (t : Trial) :=
  Local arch (Strip S F t.N)

def tune (f : Scores S F t) : Matrix ι ι (Notes R t) :=
  Matrix.of fun a b => f.map (fun L => mold R S t L a b)

lemma tune_unitri (f : Scores S F t) : F.Unitri (tune R f) := by
  intro a b h
  refine LocallyConstant.ext fun y => (unitri R (f y) a b h).trans ?_
  split <;> rfl

def atPlace (s : Roll S F t) : Local arch (Seal S F t) :=
  s.comap ⟨sector, sector.continuous⟩

def final (s : Roll S F t) : Scores S F t := (atPlace s).map Seal.top

def print (s : Roll S F t) := tune R (final s)

/-! ## Gauge change modulo m -/

private lemma chip_gauge {A : Type*} [Ring A] {m : ℕ}
    {X Y : Matrix ι ι ℤ} {H H' : Matrix ι ι (ZMod m)}
    (h : H * X.castInt (ZMod m) = Y.castInt (ZMod m) * H')
    (z : A) (i j) :
    ∑ k, dye A m (H i k) * drip m (X k j • z) =
    ∑ k, drip m (Y i k • z) * dye A m (H' k j) := by
  have e := congrArg (fun M => dye A m (M i j) * drip m z) h
  simp only [Matrix.mul_apply, Matrix.castInt_apply, map_sum, map_mul, map_intCast,
    Finset.sum_mul] at e
  simp_rw [map_zsmul, zsmul_eq_mul, ← mul_assoc]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => (dye_commute ..).right_comm _

lemma files (s : Roll S F t) (y : PlaceOver arch)
    (M : Manual S F t) (m h H H') (hi : (s (sector y)).Inks M m h H H') :
    H.map (dye _ m) * Matrix.of (fun i j => drip m (print R s i j y)) =
      (ink R M m h).map (drip m) * H'.map (dye _ m) := by
  change _ * (mold R S t (s (sector y)).top).map (drip m) = _
  ext i j
  simp_rw [Matrix.mul_apply, Matrix.map_apply, ink, mold, Matrix.of_apply, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a, b⟩, k, l⟩ _
  exact chip_gauge (hi a b k.val l.val k.prop l.prop) _ i j

/-! ## Payment at arch -/

abbrev four (p : Pole) := p+p+p+p
abbrev five (p : Pole) := p+p+p+p+p

lemma four_le {p : Pole} (h : 0 ≤ p) : four p ≤ five p :=
  le_add_of_nonneg_right h

lemma five_α (t : Trial) (C) : t.α (5*C) = five (t.α C) := by
  rw [show 5*C = C+C+C+C+C by ring]
  unfold five
  simp_rw [Trial.α_add]

lemma five_β (t : Trial) (C B m) :
    t.β (5*C) ((5:ℝ) • B) m = five (t.β C B m) := by
  rw [show 5*C = C+C+C+C+C by ring, show (5:ℝ) = 1+1+1+1+1 by norm_num]
  unfold five
  simp_rw [add_smul, one_smul, Trial.β_add]

lemma letter_admits (c : Chip S t) : (letter R c).Admits (four (fee S t)) := by
  rcases c with ⟨⟨i,j⟩,k,l⟩
  exact (((row_admits ..).mul (row_admits ..)).mul (sel_admits ..)).mul (sel_admits ..)

lemma mold_admits (L : Strip S F t.N) (a b) :
    (mold R S t L a b).Admits (four (fee S t)) :=
  .sum (fun c _ => (letter_admits R c).zsmul _)

variable {C : ℝ} {B : Pole}

lemma four_arch (hc : Charged S.s C B) (y : PlaceOver arch) :
    four (fee S t) y.lab ≤ t.α (5*C) y.lab := by
  rw [five_α]
  have h := hc.arch t y
  exact (add_le_add (add_le_add (add_le_add h h) h) h).trans
    (four_le (t.α_nonneg (zero_le_one.trans hc.one)) _)

lemma tune_paid (f : Scores S F t) (hc : Charged S.s C B) (a b) :
    Paid (t.α (5*C)) (tune R f a b) :=
  fun y => ((mold_admits R (f y) a b).atFee _).mono (four_arch hc y)

/-! ## Echo

Follow the letter-silence argument for bridges (`Columns.Letters`),
but here with a selector on each wing.
-/

lemma silent_letter (L : Strip S F t.N) (U : Zone arch)
    (hl : ∀ y ∈ U, S.Double t (sector y) L)
    (c) (ne : label L c ≠ 1) :
    Silent t.h (four (fee S t)) (scalar _ (flag U) * fixed arch (letter R c)) := by
  rcases c with ⟨⟨i,j⟩,k,l⟩
  rw [letter, map_mul, map_mul, ← mul_assoc, ← mul_assoc]
  refine Silent.mul (Silent.mul ?_ (Paid.fixed _ (sel_admits ..))) (Paid.fixed _ (sel_admits ..))
  refine ⟨(Paid.fixed _ ((row_admits ..).mul (row_admits ..))).weight _, ?_⟩
  intro _ P Q hm hd
  have h1 := (stage S t false).admA i
  have h2 := (stage S t true).admA j
  let p := player R S t false
  refine (R.mask_collision t.x p.slot p.fit h1 h2 hm ?_).2
  intro y _
  rw [scalar_mul]
  by_cases hy : y ∈ U
  · rw [flag_in hy, one_smul]
    refine ⟨{k.val}, {l.val}, rfl, ?_⟩
    rintro _ rfl
    obtain ⟨b, _, e, h⟩ := hl y hy i j k.val k.prop
    rw [Homeomorph.symm_apply_apply] at h
    refine ⟨b, ?_, h.mono (hd y)⟩
    rintro (rfl : b = l.val)
    apply ne
    exact inv_mul_eq_one.mpr e
  · exact ⟨∅, ∅, by rw [flag_out hy, zero_smul, R.mask_empty _ _ p.fit h1.valid, zero_mul],
      fun _ h => h.elim⟩

lemma silent_mold (L : Strip S F t.N) (U : Zone arch)
    (hl : ∀ y ∈ U, S.Double t (sector y) L) (a b) :
    Silent t.h (four (fee S t))
      (scalar _ (flag U) * fixed arch ((mold R S t L - 1) a b)) := by
  have e : (mold R S t L - 1) a b =
      ∑ c, (((label L c).mat - 1) a b) • letter R c := by
    simp_rw [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [← Finset.smul_sum, sum_letter, Matrix.one_apply, Matrix.one_apply]
    split
    · rw [one_smul]; rfl
    · rw [zero_smul]; rfl
  rw [e, map_sum, Finset.mul_sum]
  refine Silent.sum fun c _ => ?_
  by_cases hc : label L c = 1
  · rw [hc, Height.Frame.mat_one, sub_self, Matrix.zero_apply, zero_smul, map_zero, mul_zero]
    exact .zero
  · rw [map_zsmul, mul_smul_comm]
    have h := silent_letter R L U hl c hc
    let n : ℤ := ((label L c).mat - 1) a b
    simpa only [map_intCast, ← zsmul_eq_mul] using h.weight n

lemma echo (s : Roll S F t) (hc : Charged S.s C B) (y : PlaceOver arch)
    (hl : (s (sector y)).Local (sector y)) (a b) :
    Hush y (t.α (5*C)) ((print R s - 1) a b) := by
  let L := (s (sector y)).top
  let d (z : PlaceOver arch) :=
    (final s z, fun x : Seal S F t => x.Local (sector z))
  have dl : IsLocallyConstant d :=
    (final s).isLocallyConstant.prodMk ((Seal.local_lc S F t).comp_continuous sector.continuous)
  let U : Zone arch := ⟨d ⁻¹' {d y}, ⟨isOpen_compl_iff.mp (dl {d y}ᶜ), dl _⟩⟩
  have h : ∀ z ∈ U, S.Double t (sector z) L := by
    intro z hz
    change (d z).2 (s (sector y))
    rw [show d z = d y from hz]
    exact hl
  have e : scalar _ (flag U) * (print R s - 1) a b =
      scalar _ (flag U) * fixed arch ((mold R S t L - 1) a b) := by
    refine LocallyConstant.ext fun z => ?_
    rw [scalar_mul, scalar_mul]
    by_cases hz : z ∈ U
    · rw [Matrix.sub_apply, Matrix.sub_apply, map_sub,
        LocallyConstant.sub_apply, LocallyConstant.sub_apply]
      refine congrArg (_ • ·) (congrArg₂ (· - ·) ?_ ?_)
      · change mold R S t (d z).1 a b = mold R S t (d y).1 a b
        rw [show d z = d y from hz]
      · rw [Matrix.one_apply, Matrix.one_apply]
        split
        · rw [map_one]
        · rw [map_zero]
    · rw [flag_out hz, zero_smul, zero_smul]
  refine ⟨U,rfl,?_⟩
  rw [e]
  have sil := silent_mold R L U h a b
  exact ⟨fun z => (sil.paid z).mono (four_arch hc z),
    fun hW {_ _} hm => sil.eq_zero hW (canMove_local hm (four_arch hc))⟩

end Bench

namespace Bench

variable {ι : Shape} {F : Height ι}
variable (R : Realization) [R.World] (S : Span) (t : Trial)

/-! ## Refactoring

Two useful product formulas.

* `mold_factor`: combine four mask sums. Opening up the matrix product
  costs one auxiliary matrix index; in return the masks are grouped by table.
  In particular we can pay at coarser division levels.
* `mold_slide`: a *difference* is the same kind of product, inserting a
  fifth factor in the middle: a *difference between tables*. This is
  the coupled part next file. Importantly, the inserted masks run through
  their **whole** tables, without eligibility tests. This identity results
  from ordinary frame multiplication (`slide`) and mask orthogonality on
  adjacent same-table pairs (`between` via `mirror`).
-/

def full (w i : Bool) : (S.Row t.N w i → ℤ) →+ Metal R t where
  toFun f := ∑ k, f k • row R S t w i k
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

def part (w i : Bool) (f : S.Row t.N w i → ℤ) : Metal R t :=
  ∑ k : Seat S t w i, f k.val • row R S t w i k.val

open Classical in
def trim {m : ℕ+} (w i) (f : S.Row m w i → ℤ) : S.Row m w i → ℤ :=
  fun k => if S.ok k then f k else 0

lemma part_eq (w i f) : part R S t w i f = full R S t w i (trim S w i f) := by
  classical
  unfold part
  refine Fintype.sum_of_injective (fun k : Seat S t w i => k.val)
    Subtype.val_injective _ (fun k => trim S w i f k • row R S t w i k) ?_ ?_
  · intro k hk
    have : ¬ S.ok k := fun h => hk ⟨⟨k,h⟩, rfl⟩
    simp [trim,this]
  · intro k
    rw [trim, _root_.ite_eq_left (show S.ok k.val from k.prop)]

lemma full_row (w i f k) :
    full R S t w i f * row R S t w i k = f k • row R S t w i k := by
  let p := player R S t w
  change (∑ j : (stage S t w).I i, f j • p.a i j) * p.a i k = f k • p.a i k
  simp only [Finset.sum_mul, smul_mul_assoc, p.a_mul_a, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]

lemma row_full (w i f k) :
    row R S t w i k * full R S t w i f = f k • row R S t w i k :=
  (player R S t w).a_mul_weight i k f

lemma factor (i j f g) :
    part R S t false i f * part R S t true j g *
      sel R S t true j * sel R S t false i =
    ∑ k : Seat S t false i, ∑ l : Seat S t true j,
      (f k.val * g l.val) • letter R (⟨(i,j), k, l⟩ : Chip S t) := by
  simp only [part]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, smul_mul_assoc]; rfl

lemma mirror (i j f g k l) :
    row R S t false i k * (full R S t false i f - full R S t true j g) *
      row R S t true j l =
    (f k - g l) • (row R S t false i k * row R S t true j l) := by
  rw [mul_sub, sub_mul, row_full, mul_assoc _ (full R S t true j g), full_row,
    smul_mul_assoc, mul_smul_comm, sub_smul]

lemma between (i j f g a b) :
    part R S t false i f * (full R S t false i a - full R S t true j b) *
      part R S t true j g * sel R S t true j * sel R S t false i =
    ∑ k : Seat S t false i, ∑ l : Seat S t true j,
      (f k.val * (a k.val - b l.val) * g l.val) •
        letter R (⟨(i,j), k, l⟩ : Chip S t) := by
  simp only [part]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mirror, smul_smul, smul_smul,
    smul_mul_assoc, smul_mul_assoc]
  rw [mul_right_comm]; rfl

def entry {m : ℕ+} (L : Strip S F m) (w i) (a b : ι) : S.Row m w i → ℤ :=
  fun k => (L w i k).mat a b

lemma mold_factor (L : Strip S F t.N) (a b) :
    mold R S t L a b =
      ∑ i, ∑ j, ∑ u,
        part R S t false i (entry S L⁻¹ false i a u) *
          part R S t true j (entry S L true j u b) *
          sel R S t true j * sel R S t false i := by
  rw [mold, Matrix.of_apply, sum_chip]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  symm
  simp_rw [factor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, label, Height.Frame.mat_mul, Matrix.mul_apply]
  rfl

private lemma slide (x y x' y' : F.Frame) :
    (x⁻¹*y).mat - (x'⁻¹*y').mat =
      x'⁻¹.mat * ((x'*x⁻¹).mat - (y'*y⁻¹).mat) * y.mat := by
  rw [mul_sub, sub_mul]
  simp_rw [← Height.Frame.mat_mul]
  rw [inv_mul_cancel_left, mul_assoc, inv_mul_cancel_right]

private lemma commute {A U V K L : Type*} [AddCommMonoid A]
    [Fintype U] [Fintype V] [Fintype K] [Fintype L] (f : U → V → K → L → A) :
    ∑ u, ∑ v, ∑ k, ∑ l, f u v k l =
      ∑ k, ∑ l, ∑ u, ∑ v, f u v k l := by
  simp_rw [← Fintype.sum_prod_type' (α₁:=K), ← Fintype.sum_prod_type' (α₁:=U)]
  rw [Finset.sum_comm]

lemma mold_slide (L L' : Strip S F t.N) (a b) :
    mold R S t L a b - mold R S t L' a b =
      ∑ i, ∑ j, ∑ v, ∑ u,
        part R S t false i (entry S L'⁻¹ false i a u) *
          (full R S t false i (entry S (L'*L⁻¹) false i u v) -
            full R S t true j (entry S (L'*L⁻¹) true j u v)) *
          part R S t true j (entry S L true j v b) *
          sel R S t true j * sel R S t false i := by
  simp_rw [mold, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib, sum_chip]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp_rw [between]
  rw [commute]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← sub_smul, label, label, ← Matrix.sub_apply, slide]
  simp_rw [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul, Finset.sum_smul]
  rfl

/-! ## Coarse payment -/

abbrev bits (w i) (p : S.Row t.N w i → Bool) :=
  R.mask t.x (player R S t w).slot (S.table t w i) {k | p k}

lemma bit_full (w i p) :
    full R S t w i (fun k => (p k).toNat) = bits R S t w i p :=
  (player R S t w).bit_a i p

variable {m : ℕ+}

lemma mask_down (h : (m : ℕ) ∣ t.N) (w : Bool) (e : Entry)
    (s : Set (((S.wing w).blades.table e).Index m)) :
    (R.mask t.x (player R S t w).slot
      (((S.wing w).blades.table e).table S.s.S t.N t.w)
      (DivTable.Index.down h ⁻¹' s)).Admits (S.s.fee m t.w) :=
  R.mask_admits_of_pays _ _ (player R S t w).fit
    ⟨((S.wing w).blades.admissible _ _ t.pos e).valid,
      ((S.wing w).blades.bridge m t.w t.pos).fee_nonneg,
      (S.wing w).blades.affordable_down _ _ t.pos e h s⟩

lemma sel_down (h : (m : ℕ) ∣ t.N) (w i) :
    (sel R S t w i).Admits (S.s.fee m t.w) :=
  mask_down R S t h w .middle {k | (S.wing w).blades.select k.base = i}

lemma full_down (h : (m : ℕ) ∣ t.N) (w i) (f : S.Row m w i → ℤ) :
    (full R S t w i (fun k => f (DivTable.Index.down h k))).Admits (S.s.fee m t.w) := by
  classical
  let p (a : S.Row m w i) (k : S.Row t.N w i) := decide (DivTable.Index.down h k = a)
  let z a : S.Row t.N w i → ℤ := fun k => (p a k).toNat
  have e : (fun k => f (DivTable.Index.down h k)) = ∑ a, f a • z a := by
    ext k
    rw [Finset.sum_apply, Fintype.sum_eq_single (DivTable.Index.down h k)]
    · simp [z,p]
    · intro b hb
      simp [z,p,Ne.symm hb]
  rw [e, map_sum]
  refine .sum fun a _ => ?_
  rw [map_zsmul]
  apply SharedCat.Motion.Admits.zsmul
  dsimp only [z]
  rw [bit_full]
  have eq : {k | p a k} = DivTable.Index.down h ⁻¹' {a} := by ext; simp [p]
  unfold bits; rw [eq]
  exact mask_down R S t h w (.first i) _

lemma part_down (h : (m : ℕ) ∣ t.N) (w i) (f : S.Row m w i → ℤ) :
    (part R S t w i (fun k => f (DivTable.Index.down h k))).Admits (S.s.fee m t.w) := by
  rw [part_eq]
  exact full_down R S t h w i (trim S w i f)

lemma ink_paid {C : ℝ} {B : Pole} (M : Manual S F t) (hc : Charged S.s C B)
    (m h a b) : (ink R M m h a b).Admits (t.β (5*C) ((5:ℝ) • B) m) := by
  have le : four (S.s.fee m t.w) ≤ four (t.β C B m) := by
    have := hc.global t m
    exact add_le_add (add_le_add (add_le_add this this) this) this
  rw [five_β, ink, mold_factor]
  refine SharedCat.Motion.Admits.mono ?_
    (le.trans (four_le (t.β_nonneg (zero_le_one.trans hc.one) hc.nonneg m)))
  refine .sum fun i _ => .sum fun j _ => .sum fun u _ => ?_
  exact (((part_down R S t h false i (entry S (M.ref m h)⁻¹ false i a u)).mul
    (part_down R S t h true j (entry S (M.ref m h) true j u b))).mul
    (sel_down R S t h true j)).mul (sel_down R S t h false i)

/-! ## Tone factorization

Local (arch) versions. `clip` for a matrix entry masked on eligible
rows; `rim` for a selector; `contrast` for the new middle factor.
-/

abbrev Bands (w i : Bool) := Local arch (S.Row t.N w i → ℤ)

def mix (w i) (f : Bands S t w i) : Notes R t :=
  f.map (full R S t w i)

def track (w i) (L : Scores S F t) (a b : ι) : Bands S t w i :=
  L.map (fun x => entry S x w i a b)

def clip (w i : Bool) (L : Scores S F t) (a b : ι) : Notes R t :=
  mix R S t w i ((track S t w i L a b).map (trim S w i))

def rim (w i : Bool) : Notes R t := fixed arch (sel R S t w i)

def contrast (i j : Bool) (L : Scores S F t) (a b : ι) : Notes R t :=
  mix R S t false i (track S t false i L a b) -
  mix R S t true j (track S t true j L a b)

lemma clip_apply (w i) (L : Scores S F t) (a b y) :
    clip R S t w i L a b y = part R S t w i (entry S (L y) w i a b) :=
  (part_eq ..).symm

variable {S t} {C : ℝ} {B : Pole}

lemma mix_paid (hc : Charged S.s C B) (w i f) :
    Paid (t.α C) (mix R S t w i f) := by
  intro y
  have h : (full R S t w i (f y)).Admits (fee S t) :=
    .sum fun k _ => (row_admits ..).zsmul _
  exact (h.atFee _).mono (hc.arch _ _)

lemma rim_paid (hc : Charged S.s C B) (w i) :
    Paid (t.α C) (rim R S t w i) :=
  fun y => ((sel_admits ..).atFee _).mono (hc.arch t y)

lemma clip_paid (hc : Charged S.s C B) (w i) (L : Scores S F t) (a b) :
    Paid (t.α C) (clip R S t w i L a b) :=
  mix_paid R hc _ _ _

lemma sum_eval {I : Type*} [Fintype I] (f : I → Notes R t) (y) :
    (∑ i, f i) y = ∑ i, f i y :=
  map_sum (LocallyConstant.evalRingHom y) f _

lemma tune_factor (L : Scores S F t) (a b) :
    tune R L a b =
      ∑ i, ∑ j, ∑ u, clip R S t false i L⁻¹ a u * clip R S t true j L u b *
        rim R S t true j * rim R S t false i := by
  refine LocallyConstant.ext fun y => ?_
  simp_rw [sum_eval, LocallyConstant.mul_apply, clip_apply]
  exact mold_factor R S t (L y) a b

lemma tune_slide (L L' : Scores S F t) (a b) :
    tune R L a b - tune R L' a b =
      ∑ i, ∑ j, ∑ v, ∑ u,
        clip R S t false i L'⁻¹ a u * contrast R S t i j (L'*L⁻¹) u v *
        clip R S t true j L v b * rim R S t true j * rim R S t false i := by
  refine LocallyConstant.ext fun y => ?_
  simp_rw [sum_eval, LocallyConstant.mul_apply, clip_apply]
  exact mold_slide R S t (L y) (L' y) a b

end Bench
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp
