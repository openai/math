module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Core

/-!
# Counting changes of lifts by the line sieve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

open _root_.Matrix Matrix

variable {ℓ : ℕ}

abbrev Link (ℓ : ℕ) := Option (ZMod ℓ)

def dir : Link ℓ → Tile ℓ
  | none => ![0,1]
  | some i => ![1,-i]

variable [Fact ℓ.Prime]

lemma dir_ne (j : Link ℓ) : dir j ≠ 0 := by
  cases j
  · intro e; simpa [dir] using congrFun e 1
  · intro e; simpa [dir] using congrFun e 0

private lemma apart {x : Tile ℓ} (hne : x ≠ 0) (h : x 0 = 0) : x 1 ≠ 0 := by
  intro h'
  apply hne
  ext i
  fin_cases i <;> assumption

lemma box_through {x y : Tile ℓ} (hne : x ≠ 0) (h : box x y = 0) :
    ∃ u : ZMod ℓ, y = u • x := by
  rw [box, sub_eq_zero] at h
  by_cases z : x 0 = 0
  · have nz := apart hne z
    have z' : y 0 = 0 :=
      (mul_eq_zero.mp (h.symm.trans (by rw [z, zero_mul]))).resolve_left nz
    refine ⟨y 1 / x 1, ?_⟩
    ext i; fin_cases i <;> simp [z,z',nz]
  refine ⟨y 0 / x 0, ?_⟩
  ext i; fin_cases i <;> simp [z]
  field_simp; linear_combination h

lemma box_survives {x y : Tile ℓ} (hx : x ≠ 0) (hy : y ≠ 0) (h : box x y = 0) (z : Tile ℓ) :
    box y z = 0 ↔ box x z = 0 := by
  obtain ⟨u,rfl⟩ := box_through hx h
  rw [box_smul_left, mul_eq_zero]
  have hu : u ≠ 0 := by rintro rfl; simp at hy
  exact or_iff_right hu

lemma box_pair (x y : Tile ℓ) (M : Label ℓ) :
    box (display M x) (display M y) = 0 ↔ box x y = 0 := by
  rw [display_def, display_def, box_vecMul, mul_eq_zero]
  exact or_iff_left (GeneralLinearGroup.det M).ne_zero

lemma dir_box (i j : Link ℓ) : box (dir i) (dir j) = 0 ↔ i = j := by
  cases i <;> cases j <;> simp [dir,box]
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]

lemma dir_unique {x : Tile ℓ} (hne : x ≠ 0) : ∃! j : Link ℓ, box (dir j) x = 0 := by
  obtain ⟨j,hj⟩ : ∃ j : Link ℓ, box (dir j) x = 0 := by
    by_cases z : x 0 = 0
    · exact ⟨none, by simp [dir,box,z]⟩
    exact ⟨some (-(x 1 / x 0)), by simp [dir,box,z]⟩
  refine ⟨j,hj,fun k hk ↦ (dir_box _ _).mp ((box_survives (dir_ne _) hne hk _).mp ?_)⟩
  rw [box_swap, hj, neg_zero]

def Ready (j : Link ℓ) (M : Label ℓ) : Prop :=
  display M (dir j) 0 = 0

lemma box_none (x : Tile ℓ) : box (dir none) x = 0 ↔ x 0 = 0 := by simp [dir,box]

lemma ready_unique (M : Label ℓ) : ∃! j, Ready j M := by
  have h (j) : Ready j M ↔ box (dir j) (display M⁻¹ (dir none)) = 0 := by
    rw [← box_pair _ _ M, display_inv', box_swap, neg_eq_zero, box_none]
    rfl
  simp_rw [h]
  exact dir_unique (by simpa using dir_ne (none : Link ℓ))

lemma Ready.eq (j : Link ℓ) (M : Label ℓ) (h : Ready j M) (x : Tile ℓ) :
    box (dir j) x = 0 ↔ display M x 0 = 0 := by
  rw [← box_pair _ _ M, ← box_none]
  exact box_survives (dir_ne _) (by simpa using dir_ne j) ((box_none _).mpr h) _

lemma Ready.mul {j : Link ℓ} {M : Label ℓ} (h : Ready j M) (N : Label ℓ) :
    Ready j (M * N) ↔ N.val 1 0 = 0 := by
  rw [Ready, display_mul, display_def N]
  have hn : display M (dir j) 1 ≠ 0 := apart (by simpa using dir_ne j) h
  unfold Ready at h
  simp [vecMul, dotProduct, Fin.sum_univ_two, h, hn]

abbrev Rung (ℓ : ℕ) := Option (Option (Link ℓ))

def admits : Rung ℓ → Tile ℓ → Prop
  | none, _ => True
  | some none, x => x = 0
  | some (some j), x => box (dir j) x = 0

instance (v : Rung ℓ) (x : Tile ℓ) : Decidable (admits v x) := Classical.propDecidable _

def mult : Rung ℓ → ℤ
  | none => 1
  | some none => ℓ
  | some (some _) => -1

def codim : Rung ℓ → ℕ
  | none => 0
  | some none => 2
  | some (some _) => 1

private def m (x y : Tile ℓ) (v : Rung ℓ) : ℤ :=
  if admits v x ∧ admits v y then mult v else 0

private lemma mass_nz {x : Tile ℓ} (hx : x ≠ 0) (y : Tile ℓ) :
    ∑ v, m x y v = if box x y = 0 then 0 else 1 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  obtain ⟨j,hj,hk⟩ := dir_unique hx
  rw [Finset.sum_eq_single j]
  · simp [m, admits, mult, hx, hj, ← box_survives (dir_ne _) hx hj y]
    split <;> norm_num
  · intro k _ h
    exact _root_.ite_eq_right (fun e ↦ h (hk _ e.1))
  · simp

private lemma mass (x y : Tile ℓ) :
    ∑ v, m x y v = if box x y = 0 then 0 else 1 := by
  by_cases hx : x ≠ 0
  · exact mass_nz hx y
  by_cases hy : y ≠ 0
  · rw [box_swap]
    simp only [neg_eq_zero]
    rw [← mass_nz hy]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [m,m]; simp [and_comm]
  push Not at hx hy
  subst x y
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [m, admits, mult, Link,ZMod.card]

/-! ### Kernels of changes of marking -/

variable {D L : ℕ} [NeZero L] {d : D ∣ L} {e : ℓ ∣ L}

private lemma annihilate (h : L = D * ℓ)
    {x y : ZMod L} (hx : ZMod.castHom e (ZMod ℓ) x = 0)
    (hy : ZMod.castHom d (ZMod D) y = 0) :
    x * y = 0 := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,CharP.cast_eq_zero_iff _ ℓ] at hx
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,CharP.cast_eq_zero_iff _ D] at hy
  rw [mul_comm, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y,
    ← Nat.cast_mul, CharP.cast_eq_zero_iff _ L]
  subst L; exact mul_dvd_mul hy hx

private lemma both_units (h : L = D * ℓ)
    {x : ZMod L} (hx : IsUnit (ZMod.castHom e (ZMod ℓ) x))
    (hy : IsUnit (ZMod.castHom d (ZMod D) x)) : IsUnit x := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.isUnit_iff_coprime] at hx hy
  rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
  subst L; exact hy.mul_right hx

private abbrev cut (d : D ∣ L) : Mat (ZMod L) →+* Mat (ZMod D) :=
  (ZMod.castHom d (ZMod D)).mapMatrix

private lemma linear (h : L = D * ℓ) {A B : Mat (ZMod L)} (ha : cut e A = 1) (hb : cut d B = 1) :
    A * B = A + (B - 1) := by
  have az : cut e (A-1) = 0 := by rw [map_sub,map_one,ha,sub_self]
  have bz : cut d (B-1) = 0 := by rw [map_sub,map_one,hb,sub_self]
  have z : (A-1)*(B-1) = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ annihilate (e:=e) (d:=d) h
      (congrArg (fun M ↦ M i k) az) (congrArg (fun M ↦ M k j) bz)
  rw [sub_mul,one_mul,mul_sub,mul_one] at z
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp z)

private lemma reach (h : L = D * ℓ) {A T : Mat (ZMod L)} (ha : cut e A = 1)
    (ht : cut d T = cut d A) (hu : (cut e T).det ≠ 0) :
    ∃ g : (redLabel d).ker, A * g.val.val = T := by
  let B := T - A + 1
  have hb : cut d B = 1 := by simp only [B,map_add,map_sub,map_one,ht,sub_self,zero_add]
  have hb' : A * B = T := by
    rw [linear h ha hb]
    dsimp [B]
    abel
  have ub : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine both_units (e := e) (d := d) h ?_ ?_
    · rw [← hb',map_mul,ha,one_mul] at hu
      rw [RingHom.map_det]
      exact hu.isUnit
    · rw [RingHom.map_det]
      change IsUnit (cut d B).det
      rw [hb,det_one]
      exact isUnit_one
  exact ⟨⟨ub.unit, Units.ext hb⟩,hb'⟩

variable {P Q : Tile L}

private def pile (P Q : Tile L) : Mat (ZMod L) := Matrix.of ![P,Q]

omit [NeZero L] in
private lemma pile_cut {X Y : Tile L} {K : ℕ} {k : K ∣ L} (h : redTile k X = redTile k P)
    (g : redTile k Y = redTile k Q) :
    cut k (pile X Y) = cut k (pile P Q) := by
  ext i j; fin_cases i
  · exact congrFun h j
  · exact congrFun g j

def lifts (d : D ∣ L) (X : Tile D) : Finset (Tile L) :=
  {x | redTile d x = X}

lemma mem_lifts (d : D ∣ L) (X) (x) : x ∈ lifts d X ↔ redTile d x = X := by simp [lifts]

variable {A : Type*} [AddCommGroup A]

private lemma sieve (h : L = D * ℓ) (d : D ∣ L)
    (hp : redTile e P = ![1,0]) (hq : redTile e Q = ![0,1])
    (f : Tile L → Tile L → A) :
    ∑ g : (redLabel d).ker, f (display g.val P) (display g.val Q) =
      ∑ x ∈ lifts d (redTile d P), ∑ y ∈ lifts d (redTile d Q),
        if box (redTile e x) (redTile e y) = 0 then 0 else f x y := by
  have ha : cut e (pile P Q) = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · exact congrFun hp 0
    · exact congrFun hp 1
    · exact congrFun hq 0
    · exact congrFun hq 1
  rw [← Finset.sum_product']
  have eq x y : (if box (redTile e x) (redTile e y) = 0 then 0 else f x y) =
      (if box (redTile e x) (redTile e y) ≠ 0 then f x y else 0) := (ite_not _ _ _).symm
  simp_rw [eq]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun g _ ↦ (display g.val P, display g.val Q)) ?_ ?_ ?_ (by intros; rfl)
  · intro g _
    simp [mem_lifts, redTile_display, show redLabel d g.val = 1 from g.prop, box_pair, hp,hq]
    simp [box]
  · intro g _ g' _ he
    have b (r : (redLabel d).ker) : cut d r.val.val = 1 :=
      congrArg Units.val (show redLabel d r.val = 1 from r.prop)
    have t : pile P Q * g.val.val = pile P Q * g'.val.val := by
      ext i j; fin_cases i
      · exact congrFun (congrArg Prod.fst he) j
      · exact congrFun (congrArg Prod.snd he) j
    rw [linear h ha (b _),linear h ha (b _)] at t
    exact Subtype.ext (Units.ext (sub_left_inj.mp (add_left_cancel t)))
  · rintro ⟨x,y⟩ hm
    simp only [Finset.mem_filter,Finset.mem_product,mem_lifts] at hm
    have hn : (cut e (pile x y)).det ≠ 0 := by
      rw [← box_row]
      exact hm.2
    obtain ⟨g,t⟩ := reach h ha (pile_cut hm.1.1 hm.1.2) hn
    exact ⟨g,Finset.mem_univ _,Prod.ext
      (congrArg (fun B ↦ B 0) t) (congrArg (fun B ↦ B 1) t)⟩

lemma incidence_all (h : L = D * ℓ) (d : D ∣ L) (hd : ℓ ∣ D)
    (hp : redTile e P = ![1,0]) (hq : redTile e Q = ![0,1])
    (f : Tile L → Tile L → A) :
    ∑ g : (redLabel d).ker, f (display g.val P) (display g.val Q) =
      ∑ x ∈ lifts d (redTile d P), ∑ y ∈ lifts d (redTile d Q), f x y := by
  rw [sieve h d hp hq]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ _root_.ite_eq_right ?_
  rw [← redTile_redTile hd d x, ← redTile_redTile hd d y,
    (mem_lifts ..).mp hx, (mem_lifts ..).mp hy, redTile_redTile, redTile_redTile, hp, hq]
  simp [box]

def batch (d : D ∣ L) (e : ℓ ∣ L) (j : Rung ℓ) (X : Tile D) : Finset (Tile L) :=
  {x ∈ lifts d X | admits j (redTile e x)}

lemma mem_batch (j : Rung ℓ) (X : Tile D) (x : Tile L) :
    x ∈ batch d e j X ↔ redTile d x = X ∧ admits j (redTile e x) := by
  simp [batch, mem_lifts]

lemma incidence (h : L = D * ℓ) (d : D ∣ L)
    (hp : redTile e P = ![1,0]) (hq : redTile e Q = ![0,1])
    (f : Tile L → Tile L → A) :
    ∑ g : (redLabel d).ker, f (display g.val P) (display g.val Q) =
      ∑ j, mult j • ∑ x ∈ batch d e j (redTile d P), ∑ y ∈ batch d e j (redTile d Q), f x y := by
  have row (j) (X Y : Tile D) :
      mult j • ∑ x ∈ batch d e j X, ∑ y ∈ batch d e j Y, f x y =
        ∑ x ∈ lifts d X, ∑ y ∈ lifts d Y, m (redTile e x) (redTile e y) j • f x y := by
    rw [Finset.smul_sum, batch, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [Finset.smul_sum, batch, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy <;> simp [m,hx,hy]
    · simp [m,hx]
  rw [sieve h d hp hq]
  symm
  simp_rw [row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul, mass]
  split <;> simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
