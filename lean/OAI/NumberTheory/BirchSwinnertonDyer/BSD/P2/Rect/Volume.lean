module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Lengths, scaling with width. Binary splittings give the product
volume formula (enough to know the coefficient from one box).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


theorem linear_nonneg (f : ℝ → ℝ)
    (add : ∀ {x y}, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (nn : ∀ x, 0 ≤ x → 0 ≤ f x) (x) (hx : 0 ≤ x) : f x = f 1 * x := by
  have f0 : f 0 = 0 := by simpa using add (le_refl 0) (le_refl 0)
  have mul (n : ℕ) (t) (h : 0 ≤ t) : f (n*t) = n*f t := by
    induction n with
    | zero => simp [f0]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
        add (mul_nonneg (Nat.cast_nonneg n) h) h,ih]
  have cast (n : ℕ) : f n = n*f 1 := by simpa using mul n 1 zero_le_one
  have mono {a b} (ha : 0 ≤ a) (k : a ≤ b) : f a ≤ f b := by
    have h := sub_nonneg.mpr k
    simpa [← add h ha] using add_le_add_left (nn _ h) (f a)
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / |f x - f 1 * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))] at hn
  have nx := mul_nonneg (Nat.cast_nonneg n) hx
  have fl := Nat.floor_le nx
  have cl := (Nat.lt_floor_add_one ((n : ℝ)*x)).le
  have l := mono (Nat.cast_nonneg _) fl
  have u := mono nx cl
  rw [cast,mul n x hx] at l
  rw [mul n x hx, add (Nat.cast_nonneg _) zero_le_one, cast] at u
  apply hn.not_ge
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul]
  exact abs_le.mpr (by
    constructor
    · linarith only [l,mul_le_mul_of_nonneg_left cl (nn 1 zero_le_one)]
    · linarith only [u,mul_le_mul_of_nonneg_left fl (nn 1 zero_le_one)])

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Flexible P]
  {o : I → ℝ} {V : Net (I → P) C} {F : Net (I → Arc P) C}
  {c : ℝ} {B D E : I → P}

theorem exists_mass (w : ℝ) : ∃ p : P, mass p = w := by
  rcases le_total 0 w with h|h
  · obtain ⟨p,_,e⟩ := fresh (le_refl (0 : P)) h
    exact ⟨p,e⟩
  · obtain ⟨p,_,e⟩ := fresh (le_refl (0 : P)) (neg_nonneg.mpr h)
    exact ⟨-p,by rw [map_neg,e,neg_neg]⟩

theorem exists_width (o w : ℝ) : ∃ p : P, mass p + o = w := by
  obtain ⟨p,e⟩ := exists_mass (P := P) (w-o)
  exact ⟨p,by rw [e,sub_add_cancel]⟩

theorem linear_width (o : ℝ) (f : P → ℝ) (nn : ∀ a, 0 ≤ f a)
    (same : ∀ a b, (mass a + o)⁺ = (mass b + o)⁺ → f a = f b)
    (add : ∀ {a b c d}, Tile a b c d → mass a + o = 0 → f d = f b + f c) :
    ∃ K, ∀ p, f p = K * (mass p + o)⁺ := by
  choose v w using exists_width (P := P) o
  have v_eq (p x) (e : mass p + o = x) : f (v x) = f p := same _ _ (by rw [w,e])
  refine ⟨f (v 1),fun p => ?_⟩
  have e : f p = f (v (mass p + o)⁺) :=
    same _ _ (by rw [w,posPart_eq_self.mpr (posPart_nonneg _)])
  rw [e]
  refine linear_nonneg (fun x => f (v x)) (fun {x y} hx hy => ?_) (fun _ _ => nn _) _
    (posPart_nonneg _)
  obtain ⟨a,l,z⟩ := exists_zero_below ((w x).symm ▸ hx : 0 ≤ mass (v x) + o)
  obtain ⟨q,h,m⟩ := fresh (sub_nonneg.mpr l) hy
  rw [v_eq (v x + q) (x+y) (by rw [width_add,w,m]),
    v_eq (a+q) y (by rw [width_add,z,m,zero_add]), add h.tile_add z]

/-- Scaling on many coordinates. -/
theorem scale_many [Finite I] {A : Type*} (f : (I → A) → ℝ) (x y : I → A) (r : I → ℝ)
    (h : ∀ i z, f (put i z (y i)) = f (put i z (x i)) * r i) :
    f y = f x * ∏ᶠ i, r i := by
  classical
  cases nonempty_fintype I
  suffices ∀ S : Finset I, f (fun i => if i ∈ S then y i else x i) = f x * ∏ i ∈ S, r i by
    simpa [finprod_eq_prod_of_fintype] using this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    let z := fun j => if j ∈ S then y j else x j
    have e : (fun j => if j ∈ insert i S then y j else x j) = put i z (y i) := by
      funext j; by_cases g : j = i <;> simp [g,z]
    rw [Finset.prod_insert hi,e,h, ← show z i = x i by simp [z,hi],put_rfl]
    change f z = _ at ih
    rw [ih,mul_assoc,mul_comm _ (r i)]

variable [Length C]

theorem Ses.length {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : Ses f g) :
    len Y = len X + len Z := by
  have := h.mono; have := h.epi
  rw [← size_kernel_add_rk g,h.kernel,size_imageSubobject,rk_of_mono f,rk_of_epi g]

section
variable {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}

theorem Duo.length (h : Duo f g) : len Z = len X + len Y := h.ses.length

theorem Duo.size_sup (h : Duo f g) (U : Subobject X) (T : Subobject Y) :
    size (push f U ⊔ push g T) = size U + size T := by
  have := h.mono; have := h.symm.mono
  have d := h.isCompl.disjoint.mono (push_le_image f U) (push_le_image g T)
  have e := size_inf_add_size_sup (push f U) (push g T)
  rw [d.eq_bot,size_bot,zero_add,size_push_of_mono,size_push_of_mono] at e
  exact e

end

theorem Binary.length {o : ℝ} {V : P ⥤ C} (h : Binary o V) :
    ∃ K, ∀ p, len (V.obj p) = K * (mass p + o)⁺ :=
  linear_width o _ (fun _ => len_nonneg _) (fun _ _ e => len_iso (h.iso e).some)
    (fun t w => (h.duo t w).length)

/-- The same scaling holds for any subobject defined independently
of this axis (functorially in the data on other axes). -/
theorem BoxLaw.size_axis (h : BoxLaw o V) (i : I) (B)
    (T : ∀ p : P, Subobject (V.obj (put i B p)))
    (natural : ∀ {p q} f, MapsTo (slide (lp i B p) (lp i B q) f) (T p) (T q)) :
    ∃ K, ∀ p, size (T p) = K * (mass p + o i)⁺ := by
  refine linear_width (o i) _ (fun _ => size_nonneg _) ?_ ?_
  · intro p q w
    obtain ⟨e⟩ := (h.on_axis i).iso w
    have g := push_slide _ _ e.hom (natural _) natural
    rw [← g,size_push_of_mono]
  · intro a b c d t w
    let s := (h.on_axis i).duo t w
    let f := (axis V i).go t.bd
    let g := (axis V i).go t.cd
    have m : Sums (slide (lp i B b) (lp i B d) f) (slide (lp i B c) (lp i B d) g)
        (slide (lp i B d) (lp i B b) s.fst) (slide (lp i B d) (lp i B c) s.snd) := by
      rw [slide_put,slide_put,slide_put,slide_put]
      exact s.sums.map ((evaluation _ _).obj B)
    rw [← m.decompose (natural _) (natural _) (natural _) (natural _), m.duo.size_sup]

/-- Product on complementary axes. -/
def outside (S : Set I) (f : I → ℝ) : ℝ :=
  ∏ᶠ i : {i // i ∉ S}, f i

theorem outside_congr {S : Set I} {f g : I → ℝ} (e : ∀ i, i ∉ S → f i = g i) :
    outside S f = outside S g :=
  finprod_congr (fun i => e i i.2)

theorem outside_nonneg (S : Set I) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ outside S f := finprod_nonneg (fun _ => h _)

variable [Finite I]

theorem fp_pos {f : I → ℝ} (h : ∀ i, 0 < f i) : 0 < ∏ᶠ i, f i := by
  cases nonempty_fintype I
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_pos fun i _ => h i

theorem fp_mul_fn (f g : I → ℝ) :
    ∏ᶠ i, f i * g i = (∏ᶠ i, f i) * (∏ᶠ i, g i) :=
  finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)

theorem fp_one (i : I) (f : I → ℝ) :
    ∏ᶠ j, f j = outside {i} f * f i := by
  classical
  cases nonempty_fintype I
  change _ = (∏ᶠ j : {j // j ≠ i}, f j) * f i
  rw [finprod_eq_prod_of_fintype,finprod_eq_prod_of_fintype,
    Fintype.prod_eq_mul_prod_subtype_ne f i, mul_comm]

variable {J : Type*}

theorem fp_slice (e : J ↪ I) (f : I → ℝ) :
    ∏ᶠ i, f i = outside (Set.range e) f * ∏ᶠ j, f (e j) := by
  classical
  cases nonempty_fintype I
  let g := Equiv.ofInjective e e.injective
  have h : ∏ᶠ j, f (e j) = ∏ᶠ i : {i // i ∈ Set.range e}, f i :=
    finprod_eq_of_bijective g g.bijective fun _ => rfl
  rw [h,mul_comm,outside]
  simp only [finprod_eq_prod_of_fintype]
  exact (Fintype.prod_subtype_mul_prod_subtype _ _).symm

omit [Finite I] in
theorem range_duoAxes {i j : I} (h : i ≠ j) : Set.range (duoAxes h) = {i,j} := by
  ext k
  constructor
  · rintro ⟨(_|_),rfl⟩ <;> simp
  · rintro (rfl|e)
    · exact ⟨false,rfl⟩
    · exact ⟨true,(Set.mem_singleton_iff.mp e).symm⟩

theorem fp_pair {i j : I} (h : i ≠ j) (f : I → ℝ) :
    ∏ᶠ k, f k = outside {i,j} f * (f i * f j) := by
  rw [fp_slice (duoAxes h),range_duoAxes,
    finprod_eq_prod_of_fintype,Fintype.prod_bool,mul_comm (f i)]
  rfl

theorem fp_option (f : Option I → ℝ) :
    ∏ᶠ i, f i = f none * ∏ᶠ i, f (some i) := by
  cases nonempty_fintype I
  simp only [finprod_eq_prod_of_fintype,Fintype.prod_option]

section
omit [Flexible P]

/-- Coefficient omitting selected axes. -/
def rest (o : I → ℝ) (B : I → P) (S : Set I) : ℝ :=
  outside S fun i => (mass (B i) + o i)⁺

theorem rest_congr {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    {o : I → ℝ} {B D : I → P} [Finite I]
    {S : Set I} {o' : I → ℝ}
    (e : ∀ i, i ∉ S → mass (B i) + o i = mass (D i) + o' i) :
    rest o B S = rest o' D S :=
  outside_congr (fun i h => by rw [e i h])

variable (o B)

theorem vol_nonneg {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    (o : I → ℝ) (B : I → P) [Finite I] : 0 ≤ vol o B := finprod_nonneg fun _ => posPart_nonneg _

theorem rest_nonneg {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    (o : I → ℝ) (B : I → P) [Finite I]
    (S) : 0 ≤ rest o B S := outside_nonneg S fun _ => posPart_nonneg _

theorem vol_one {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    (o : I → ℝ) (B : I → P) [Finite I]
    (i : I) : vol o B = rest o B {i} * (mass (B i) + o i)⁺ := fp_one ..

theorem vol_pair {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    (o : I → ℝ) (B : I → P) [Finite I]
    {i j : I} (h : i ≠ j) :
    vol o B = rest o B {i,j} * ((mass (B i) + o i)⁺ * (mass (B j) + o j)⁺) :=
  fp_pair h _

variable {o B}

theorem vol_congr {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    {o : I → ℝ} {B D : I → P} [Finite I]
    {o' : I → ℝ} (e : ∀ i, mass (B i) + o i = mass (D i) + o' i) :
    vol o B = vol o' D := finprod_congr fun i => by rw [e i]

theorem vol_pos {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    {o : I → ℝ} {B : I → P} [Finite I]
    (h : ∀ i, 0 < mass (B i) + o i) : 0 < vol o B :=
  fp_pos fun i => (h i).trans_le (le_posPart _)

theorem vol_zero (i : I) (h : mass (B i) + o i ≤ 0) : vol o B = 0 := by
  rw [vol_one o B i,posPart_eq_zero.mpr h,mul_zero]

theorem vol_pos_iff : 0 < vol o B ↔ ∀ i, 0 < mass (B i) + o i :=
  ⟨fun h i => lt_of_not_ge fun g => h.ne' (vol_zero i g),vol_pos⟩

theorem vol_put (o : I → ℝ) (B : I → P) (i : I) (p : P) :
    vol o (put i B p) = rest o B {i} * (mass p + o i)⁺ := by
  rw [vol_one _ _ i,put_self]
  exact congrArg (· * _) (rest_congr fun j h => by rw [put_ne _ _ _ h])

theorem vol_puts {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Finite I] {J : Type*}
    (o : I → ℝ) (e : J ↪ I) (B : I → P) (D : J → P) :
    vol o (puts e B D) = rest o B (Set.range e) * vol (o ∘ e) D := by
  rw [vol,fp_slice e]
  exact congrArg₂ (· * ·)
    (outside_congr fun i h => by rw [puts_out _ _ _ h])
    (finprod_congr fun _ => by simp)

theorem vol_mono {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    {o : I → ℝ} {B D : I → P} [Finite I]
    {o' : I → ℝ} (h : ∀ i, mass (B i) + o i ≤ mass (D i) + o' i) :
    vol o B ≤ vol o' D := by
  cases nonempty_fintype I
  simp only [vol,finprod_eq_prod_of_fintype]
  exact Finset.prod_le_prod₀ (fun _ _ => posPart_nonneg _) (fun i _ => sup_le_sup_right (h i) _)

theorem vol_tile {a b c d : P} (B : I → P) (i : I) (t : Tile a b c d)
    (w : mass a + o i = 0) :
    vol o (put i B d) = vol o (put i B b) + vol o (put i B c) := by
  rw [vol_put,vol_put,vol_put,
    posPart_eq_self.mpr (width_mp w.ge t.ad),posPart_eq_self.mpr (width_mp w.ge t.ab),
    posPart_eq_self.mpr (width_mp w.ge t.ac),← mul_add]
  have h := congrArg mass t.sum
  rw [map_add,map_add] at h
  congr 1; linarith

theorem factor_pos (I : Type*) [Finite I] {b : ℝ} (hb : 0 < b) :
    0 < factor I b := fp_pos fun _ => inv_pos.mpr hb

theorem factor_option (I : Type*) [Finite I] (b : ℝ) :
    factor (Option I) b = b⁻¹ * factor I b := fp_option _

theorem factor_cancel {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    {o : I → ℝ} {B : I → P} [Finite I]
    {b : ℝ} (hb : 0 < b) (w : ∀ i, mass (B i) + o i = b) :
    factor I b * vol o B = 1 := by
  rw [factor,vol,← fp_mul_fn]
  simp [w,posPart_eq_self.mpr hb.le,hb.ne']

theorem factor_rest {b : ℝ} (hb : 0 < b) (e : J ↪ I)
    (w : ∀ i, i ∉ Set.range e → mass (B i) + o i = b) :
    factor I b * rest o B (Set.range e) = factor J b := by
  rw [factor,fp_slice e,mul_right_comm]
  suffices outside (Set.range e) (fun _ => b⁻¹) * rest o B (Set.range e) = 1 by rw [this,one_mul]; rfl
  exact factor_cancel (o := fun i : {i // i ∉ Set.range e} => o i) (B := fun i => B i)
    hb (fun i => w i i.2)

end

theorem exists_vol_one {I : Type*}
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Flexible P] [Finite I]
    (o : I → ℝ) :
    ∃ B : I → P, (∀ i, mass (B i) + o i = 1) ∧ vol o B = 1 := by
  choose B w using fun i => exists_width (P := P) (o i) 1
  exact ⟨B,w,by simp [vol,w]⟩

theorem BoxLaw.length (h : BoxLaw o V) : ∃ c, VolumeLaw o c V := by
  obtain ⟨B,w,_⟩ := exists_vol_one (P := P) o
  refine ⟨_,fun D => scale_many (fun X => len (V.obj X)) B D
    (fun i => (mass (D i)+o i)⁺) ?_⟩
  intro i s
  obtain ⟨k,g⟩ := (h i s).length
  change ∀ p, len (V.obj (put i s p)) = _ at g
  rw [g,g,w,posPart_eq_self.mpr zero_le_one,mul_one]

theorem BoxLaw.volume (h : BoxLaw o V) (pos : 0 < vol o B)
    (eq : len (V.obj B) = c * vol o B) :
    VolumeLaw o c V := by
  obtain ⟨c',k⟩ := h.length
  rw [k B] at eq
  exact mul_right_cancel₀ pos.ne' eq ▸ k

theorem BoxLaw.volume_ref (h : BoxLaw o V) {b : ℝ} (hb : 0 < b)
    (w : ∀ i, mass (B i) + o i = b) (ref : len (V.obj B) = 1) :
    VolumeLaw o (factor I b) V :=
  h.volume (vol_pos fun i => (w i).symm ▸ hb) (ref.trans (factor_cancel hb w).symm)

theorem VolumeLaw.nonneg (h : VolumeLaw o c V) : 0 ≤ c := by
  obtain ⟨B,_,e⟩ := exists_vol_one (P := P) o
  simpa only [h B,e,mul_one] using len_nonneg (V.obj B)

theorem VolumeLaw.of_iso {C : Type*} [Category* C] {I : Type*} [Abelian C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Flexible P] {o : I → ℝ} {V : Net (I → P) C} {c : ℝ} [Length C] [Finite I]
    (h : VolumeLaw o c V)
    {V' : Net (I → P) C} (e : V' ≅ V) : VolumeLaw o c V' :=
  fun B => (len_iso (e.app B)).trans (h B)

theorem VolumeLaw.slice {C : Type*} [Category* C] {I : Type*} [Abelian C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Flexible P] {o : I → ℝ} {V : Net (I → P) C} {c : ℝ} [Length C] [Finite I] {J : Type*}
    (h : VolumeLaw o c V) (e : J ↪ I) (B) :
    VolumeLaw (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) := by
  intro D
  exact (h (puts e B D)).trans (by rw [vol_puts,mul_assoc])

theorem ArcLaw.length (h : ArcLaw o F) (m : VolumeLaw o c (secsNet F))
    (x : I → Arc P) :
    len (F.obj x) = c * ∏ᶠ i, (x i).span (o i) := by
  let z : ∀ i, Zoom P (o i) := fun _ => Classical.ofNonempty
  obtain ⟨e⟩ := h.iso_reps z x
  exact (len_iso e).trans ((m _).trans (congrArg (c * ·)
    (finprod_congr fun i => (z i).span_rep (x i))))

/-- Measured binary rectangle, with specified volume coefficient. -/
structure Measured (o : I → ℝ) (c : ℝ) (V : Net (I → P) C) : Prop where
  box : BoxLaw o V
  volume : VolumeLaw o c V

namespace Measured
variable (h : Measured o c V)
include h

theorem nonneg : 0 ≤ c := h.volume.nonneg
omit h in
theorem len_obj {C : Type*} [Category* C] {I : Type*} [Abelian C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Flexible P] {o : I → ℝ} {V : Net (I → P) C} {c : ℝ} [Length C] [Finite I]
    (h : Measured o c V)
    (B) : len (V.obj B) = c * vol o B := h.volume B

theorem of_iso {V' : Net (I → P) C} (e : V' ≅ V) : Measured o c V' :=
  ⟨h.box.of_iso e,h.volume.of_iso e⟩

theorem slice (e : J ↪ I) (B) :
    Measured (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) :=
  ⟨h.box.slice e B,h.volume.slice e B⟩

variable [Fine P]

theorem size_image (g : B ≤ D) : size (imageSubobject (V.go g)) = c * vol o B := by
  have := h.box.mono g
  rw [size_imageSubobject,rk_of_mono,h.len_obj]

variable {p q : P}

theorem size_cut (B i) (hp : 0 ≤ p) :
    size (cut V B i hp) = c * rest o B {i} * (mass (B i) + o i - mass p)⁺ := by
  rw [cut,h.size_image,lower,vol_put,width_sub,mul_assoc]

omit h in
theorem pos_sub (x y : ℝ) (hy : 0 ≤ y) : (x - y)⁺ = x⁺ - min x⁺ y := by
  rcases le_total x 0 with g|g
  · rw [posPart_eq_zero.mpr g, min_eq_left hy, sub_self,
      posPart_eq_zero.mpr (sub_nonpos.mpr (g.trans hy))]
  rw [posPart_eq_self.mpr g,sub_inf,sub_self,sup_comm]
  rfl

theorem codim_cut (B i) (hp : 0 ≤ p) :
    len (V.obj B) - size (cut V B i hp) =
      c * rest o B {i} * min (mass (B i) + o i)⁺ (mass p) := by
  rw [h.len_obj,h.size_cut,vol_one o B i,pos_sub _ _ (map_nonneg mass hp)]
  ring

theorem codim_query {i j} (ne : i ≠ j) (B) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    len (V.obj B) - size (query V B i j hp hq) =
      c * rest o B {i,j} *
      (min (mass (B i) + o i)⁺ (mass p) * min (mass (B j) + o j)⁺ (mass q)) := by
  have vol' (a b : P) : vol o (lower (lower B i a) j b) =
      rest o B {i,j} * ((mass (B i) + o i - mass a)⁺ * (mass (B j) + o j - mass b)⁺) := by
    rw [vol_pair _ _ ne,lower_ne _ _ _ ne,lower_self,lower_self,lower_ne _ _ _ ne.symm,
      width_sub,width_sub]
    congr 1
    apply rest_congr
    intro k g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at g
    rw [lower_ne _ _ _ g.2,lower_ne _ _ _ g.1]
  have vx := vol' p 0; have vy := vol' 0 q
  rw [lower_zero,map_zero,sub_zero] at vx vy
  have t : Trims (B j - lower B i p j) q q := by
    rw [lower_ne _ _ _ ne.symm,sub_self]
    exact .zero hq
  have e := size_inf_add_size_sup (cut V B i hp) (cut V B j hq)
  rw [← query,cut, ← push_pull,h.box.pull_cut _ hq t,cut,push_go,cut,
    h.size_image,h.size_image,h.size_image,vx,vy,vol'] at e
  rw [h.len_obj,vol_pair o B ne,eq_sub_of_add_eq' e,
    pos_sub _ _ (map_nonneg mass hp),pos_sub _ _ (map_nonneg mass hq)]
  ring

end Measured

theorem measured_of_meet
    (m : VolumeLaw o c V)
    (mono : ∀ {B D} (g : B ≤ D), Mono (V.go g))
    (meet : ∀ {B D E} (g : B ≤ D) (k : E ≤ D),
      imageSubobject (V.go g) ⊓ imageSubobject (V.go k) =
        imageSubobject (V.go (show B ⊓ E ≤ D from inf_le_left.trans g))) :
    Measured o c V := by
  refine ⟨fun i B => Binary.of_linear (fun a w => ?_) ?_,m⟩
  · change IsZero (V.obj (put i B a))
    rw [← len_eq_zero,m _,vol_put,posPart_eq_zero.mpr w,mul_zero,mul_zero]
  intro a b c' d t w
  let f := V.go (put_mono i B t.bd)
  let g := V.go (put_mono i B t.cd)
  have : Mono f := mono _
  have : Mono g := mono _
  have e : imageSubobject f ⊓ imageSubobject g = ⊥ := by
    unfold f g
    rw [meet]
    have z : put i B b ⊓ put i B c' = put i B a := by
      funext j
      by_cases k : j = i <;> simp [k,t.inf_eq]
    rw [image_go_eq V z (r := put_mono i B t.ad)]
    rw [← size_eq_zero,size_imageSubobject,(rk_eq_len_source_iff _).mpr (mono _),
      m _,vol_put,posPart_eq_zero.mpr w.le,mul_zero,mul_zero]
  change Duo f g
  refine duo_of_isCompl inferInstance inferInstance ⟨disjoint_iff.mpr e,codisjoint_iff.mpr ?_⟩
  have p := size_inf_add_size_sup (imageSubobject f) (imageSubobject g)
  rw [e,size_bot,zero_add,size_imageSubobject,size_imageSubobject,rk_of_mono,rk_of_mono] at p
  rw [← size_eq_len_iff,p,m _,m _,m _,vol_tile B i t w,mul_add]

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
