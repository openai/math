module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin

/-!
# Four colors of cusps; partial symbols

By reduction at 3. Using explicit compact intersections instead
of general reduction on the local projective line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OnePoint
open scoped MatrixGroups

namespace BSD.Modular.Auto.Cofree

abbrev Cusp := OnePoint ℚ

abbrev Hue := OnePoint (ZMod prime3)

def star : Hue := ↑(0 : ZMod prime3)

lemma star_ne : star ≠ ∞ := coe_ne_infty _

/-- Compact subgroup. -/
def large : Subgroup G := (⊤ : Level).sub

def safe : Subgroup G := (neat prime3).image.comap (G.eval prime3)

lemma neat_safe : neat.sub ≤ safe := fun _ h => h prime3

lemma level_safe {K : Level} (hk : K ≤ neat) : K.sub ≤ safe :=
  (Level.sub_mono hk).trans neat_safe

lemma level_large (K : Level) : K.sub ≤ large := Level.sub_mono le_top

lemma here_safe {q : Nat.Primes} (h : q ≠ prime3) (u : GL2 ℚ_[q]) :
    here q u ∈ safe := by
  change here q u prime3 ∈ (neat prime3).image
  simp [h.symm]

lemma mem_large {g : G} : g ∈ large ↔ g ∈ includeG.range := by rw [large, Level.sub_top]

lemma int_large (γ : SL(2, ℤ)) : ratG (GQ.int γ) ∈ large := by
  simp [mem_large, rat_int]


/-- Normalize cusp and adèle simultaneously. -/
lemma normalize (g : G) (a : Cusp) :
    ∃ r : GQ, ∃ k ∈ large, ratG r * k = g ∧ r • (∞ : Cusp) = a := by
  obtain ⟨s, k, rfl⟩ := g.exists_rat_integral
  obtain ⟨γ, h⟩ := GQ.exists_int (s⁻¹ • a)
  refine ⟨s * GQ.int γ, (ratG (GQ.int γ))⁻¹ * includeG k,
    mul_mem (inv_mem (int_large γ)) (mem_large.mpr ⟨_,rfl⟩), by simp, ?_⟩
  rw [mul_smul, h, smul_inv_smul]

local notation "incl" => includeK prime3
local notation "red" => reduceK prime3
local notation "at3" => ratAt prime3

private lemma color_unique {r s : GQ} {x y : GL2 ℤ_[prime3]}
    (h : at3 r * incl x = at3 s * incl y)
    (ha : r • (∞ : Cusp) = s • (∞ : Cusp)) :
    (red x)⁻¹ • (∞ : Hue) = (red y)⁻¹ • (∞ : Hue) := by
  have hc : (s⁻¹*r) 1 0 = 0 :=
    (GQ.smul_infty_eq _).mp (by rw [mul_smul, ha, inv_smul_smul])
  have hm : incl (y * x⁻¹) = at3 (s⁻¹*r) := by
    rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_iff_eq_mul,
      mul_assoc, h, inv_mul_cancel_left]
  have hu : (y*x⁻¹) 1 0 = 0 := by
    apply Subtype.ext
    change incl (y*x⁻¹) 1 0 = 0
    rw [hm, ratAt_apply, hc, Rat.cast_zero]
  rw [← smul_eq_iff_eq_inv_smul, ← mul_smul, ← map_inv, ← map_mul, GL2.smul_infty_eq]
  rw [reduceK_apply, hu, map_zero]

private lemma color_exists (g : G) (a : Cusp) :
    ∃ c : Hue, ∀ (r : GQ) (x : GL2 ℤ_[prime3]), at3 r * incl x = g prime3 →
      r • (∞ : Cusp) = a → c = (red x)⁻¹ • (∞ : Hue) := by
  obtain ⟨s, k, hk, rfl, rfl⟩ := normalize g a
  obtain ⟨l,rfl⟩ := mem_large.mp hk
  refine ⟨(red (l prime3))⁻¹ • ∞, ?_⟩
  exact fun r x h ha => color_unique (r := s) h.symm ha.symm

@[no_expose] def color (g : G) (a : Cusp) : Hue :=
  (color_exists g a).choose

lemma color_spec (g : G) (a : Cusp) (r : GQ) (x : GL2 ℤ_[prime3])
    (h : at3 r * incl x = g prime3) (ha : r • (∞ : Cusp) = a) :
    color g a = (red x)⁻¹ • (∞ : Hue) :=
  (color_exists g a).choose_spec r x h ha

lemma color_rat (r : GQ) (g : G) (a : Cusp) :
    color (ratG r * g) (r • a) = color g a := by
  obtain ⟨s, k, hk, rfl, rfl⟩ := normalize g a
  obtain ⟨l,rfl⟩ := mem_large.mp hk
  rw [color_spec _ _ s (l prime3) rfl rfl]
  exact color_spec _ _ (r*s) _ (by simp [mul_assoc]) (mul_smul ..)

lemma color_mul (g h : G) (a : Cusp) (x : GL2 ℤ_[prime3]) (hx : incl x = h prime3) :
    color (g*h) a = (red x)⁻¹ • color g a := by
  obtain ⟨s, k, hk, rfl, rfl⟩ := normalize g a
  obtain ⟨l,rfl⟩ := mem_large.mp hk
  rw [color_spec _ _ s (l prime3 * x) (by simp [hx, mul_assoc]) rfl,
    color_spec _ _ s (l prime3) rfl rfl, map_mul, mul_inv_rev, mul_smul]

lemma color_safe (g : G) {h} (hh : h ∈ safe) (a : Cusp) :
    color (g*h) a = color g a := by
  obtain ⟨x,hx,he⟩ := hh
  rw [neat_self] at hx
  obtain ⟨_,hs⟩ := (LocalLevel.mem_ball_one_center x).mp hx
  rw [color_mul g h a x he,hs,← map_inv,GL2.scalar_smul]

lemma color_max (k : Khat) (a : Cusp) :
    color (includeG k) a = (red (k prime3))⁻¹ • color 1 a := by
  simpa using color_mul 1 (includeG k) a (k prime3) rfl

lemma color_inf : color 1 ∞ = ∞ := by
  simp [color_spec 1 ∞ 1 1 (by simp) (by simp)]


/-- Matrix taking ∞ to m. -/
def toInt (m : ℤ) : SL(2, ℤ) :=
  ⟨!![m, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

def pt (m : ℤ) : Cusp := ↑(m : ℚ)

lemma pt_inj {m n} : pt m = pt n ↔ m = n := by simp [pt]
lemma pt_ne (m : ℤ) : pt m ≠ ∞ := coe_ne_infty _
lemma pt_zero : pt 0 = ↑(0 : ℚ) := by simp [pt]

lemma toInt_inf (m : ℤ) : GQ.int (toInt m) • (∞ : Cusp) = pt m := by
  simp [GQ.smul_infty, toInt, pt]

lemma color_pt (m : ℤ) :
    color 1 (pt m) = ↑(m : ZMod prime3) := by
  have hc := color_rat (GQ.int (toInt m)) 1 ∞
  rw [mul_one, toInt_inf, color_inf, rat_int, color_max, inv_smul_eq_iff] at hc
  rw [hc, GL2.smul_infty]
  simp [toInt]

lemma color_eq_iff {g} (hg : g ∈ large) (a b : Cusp) :
    color g a = color g b ↔ color 1 a = color 1 b := by
  obtain ⟨k,rfl⟩ := mem_large.mp hg
  rw [color_max,color_max]
  exact (MulAction.injective _).eq_iff

lemma color_pt_eq {g} (hg : g ∈ large) (m n : ℤ) :
    color g (pt m) = color g (pt n) ↔ (3 : ℤ) ∣ m-n := by
  rw [color_eq_iff hg,color_pt,color_pt,coe_eq_coe,← sub_eq_zero,← Int.cast_sub]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd ..

lemma color_adj {g} (hg : g ∈ large) {a b} (e : Farey a b) :
    color g a ≠ color g b := by
  obtain ⟨γ,rfl,rfl⟩ := e
  let h := (ratG (GQ.int γ))⁻¹ * g
  have hh : h ∈ large := mul_mem (inv_mem (int_large γ)) hg
  have he : ratG (GQ.int γ) * h = g := mul_inv_cancel_left ..
  rw [← he,color_rat,color_rat,Ne,color_eq_iff hh,color_inf,← pt_zero,color_pt]
  exact (coe_ne_infty _).symm

private lemma color_four_one (c : Hue) :
    color 1 ∞ = c ∨ color 1 (pt 0) = c ∨ color 1 (pt 1) = c ∨ color 1 (pt (-1)) = c := by
  cases c using OnePoint.rec with
  | infty => exact .inl color_inf
  | coe x =>
    right
    simp only [color_pt,coe_eq_coe]
    revert x
    decide

lemma color_four {g} (hg : g ∈ large) (c : Hue) :
    color g ∞ = c ∨ color g (pt 0) = c ∨ color g (pt 1) = c ∨ color g (pt (-1)) = c := by
  obtain ⟨k,rfl⟩ := mem_large.mp hg
  simp only [color_max, inv_smul_eq_iff]
  exact color_four_one _

lemma color_surjective (g : G) (c : Hue) : ∃ a, color g a = c := by
  obtain ⟨r,k,hk,rfl,_⟩ := normalize g ∞
  suffices ∃ a, color k a = c from
    this.imp' (r • ·) (fun a ha => (color_rat ..).trans ha)
  rcases color_four hk c with h|h|h|h <;> exact ⟨_,h⟩

/-! ### Neighbors of special colors -/

lemma adj_inf (m) : Farey ∞ (pt m) := by
  have h := Farey.basic (toInt m)
  rw [toInt_inf, GQ.smul_zero] at h
  simpa [toInt] using h.symm

lemma adj_plus : Farey (pt 0) (pt 1) := by
  simpa [pt] using Farey.zero_one

lemma adj_minus : Farey (pt 0) (pt (-1)) := by
  have h := (adj_inf 1).smul ModularGroup.S
  rw [GQ.int_S, GQ.rot_infty] at h
  simpa [pt,GQ.smul_coe] using h

lemma color_subdivide {g} (hg : g ∈ large) {a b} (e : Farey a b)
    (c : Hue) (ha : color g a ≠ c) (hb : color g b ≠ c) :
    ∃ d, Farey a d ∧ Farey b d ∧ color g d = c := by
  obtain ⟨γ,rfl,rfl⟩ := e
  let h := (ratG (GQ.int γ))⁻¹ * g
  have hh : h ∈ large := mul_mem (inv_mem (int_large γ)) hg
  have he : ratG (GQ.int γ) * h = g := mul_inv_cancel_left ..
  rw [← pt_zero, ← he] at hb ⊢
  rw [← he] at ha
  rw [color_rat] at ha hb
  rcases ((color_four hh c).resolve_left ha).resolve_left hb with hd | hd
  · exact ⟨_, (adj_inf 1).smul γ, adj_plus.smul γ, (color_rat ..).trans hd⟩
  · exact ⟨_, (adj_inf (-1)).smul γ, adj_minus.smul γ, (color_rat ..).trans hd⟩

/-! ## Windows and probe endpoints -/

/-- A and B windows. -/
inductive Window | A | B

def inside (W : Window) (g : G) (a : Cusp) : Prop :=
  match W with
  | .A => color g a = ∞
  | .B => color g a ≠ ∞

lemma inside_ne {g : G} {a b} (ha : inside .A g a) (hb : inside .B g b) :
    a ≠ b := by
  rintro rfl
  exact hb ha

lemma inside_rat (W) (r : GQ) (g : G) (a : Cusp) :
    inside W (ratG r * g) (r • a) ↔ inside W g a := by
  cases W <;> simp only [inside,color_rat]

lemma inside_safe (W) (g : G) {h} (hh : h ∈ safe) (a) :
    inside W (g*h) a ↔ inside W g a := by
  cases W <;> simp only [inside,color_safe _ hh]

lemma inside_exists (W) (g : G) : ∃ a, inside W g a := by
  cases W with
  | A => exact color_surjective _ _
  | B =>
    obtain ⟨a,ha⟩ := color_surjective g star
    exact ⟨a, fun h => star_ne (ha.symm.trans h)⟩

lemma edge_hit {g} (hg : g ∈ large) {a b} (e : Farey a b) :
    inside .B g a ∨ inside .B g b := by
  simp only [inside]
  exact or_iff_not_imp_left.mpr fun ha hb =>
    color_adj hg e ((not_not.mp ha).trans hb.symm)

/-- Retained label. -/
def Label (g : G) : Prop := inside .B g ∞ ∧ color g (pt 0) = star

lemma Label.zero {g} (hg : Label g) : inside .B g (pt 0) := by
  rw [inside,hg.2]
  exact star_ne

lemma label_safe (g : G) {h} (hh : h ∈ safe) : Label (g*h) ↔ Label g := by
  rw [Label,Label,inside_safe _ _ hh,color_safe _ hh]

lemma label_coset {g h} (hh : g⁻¹*h ∈ safe) : Label g ↔ Label h := by
  simpa using (label_safe g hh).symm

open Classical in
def ends (g : G) : ℤ × ℤ :=
  if Label g then (if inside .A g (pt 1) then (1,-2) else (2,-1)) else (0,0)

lemma ends_safe (g : G) {h} (hh : h ∈ safe) : ends (g*h) = ends g := by
  classical
  simp only [ends,label_safe _ hh,inside_safe _ _ hh]

lemma ends_deg {g} (hg : ¬ Label g) : ends g = (0,0) := by
  simp [ends,hg]

lemma Label.ends_ok {g} (hl : Label g) (hg : g ∈ large) :
    inside .A g (pt (ends g).1) ∧ inside .A g (pt (ends g).2) ∧
    1 ≤ (ends g).1 ∧ (ends g).1 ≤ 2 ∧ -2 ≤ (ends g).2 ∧ (ends g).2 ≤ -1 := by
  rw [ends,_root_.ite_eq_left hl]
  split
  next h =>
    exact ⟨h, ((color_pt_eq hg (-2) 1).mpr (by decide)).trans h, by decide⟩
  next h =>
    have he := (((color_four hg ∞).resolve_left hl.1).resolve_left hl.zero).resolve_left h
    exact ⟨((color_pt_eq hg 2 (-1)).mpr (by decide)).trans he, he, by decide⟩

/-!
## Partial symbols

Packaged as a predicate on all arc functions, so we can still use
the full G-action on the ambient space. Here a partial symbol does
not assume smoothness.
-/

@[ext] structure Arc where
  g : G
  a : Cusp
  b : Cusp

namespace Arc

def shift (Q : Arc) (h : G) : Arc := ⟨Q.g*h, Q.a, Q.b⟩
def rat (Q : Arc) (r : GQ) : Arc := ⟨ratG r * Q.g, r • Q.a, r • Q.b⟩

@[simp] lemma shift_one (Q : Arc) : Q.shift 1 = Q := by simp [shift]
lemma shift_mul (Q : Arc) (g h) : Q.shift (g*h) = (Q.shift g).shift h := by
  simp [shift,mul_assoc]

@[simp] lemma rat_one (Q : Arc) : Q.rat 1 = Q := by simp [rat]
lemma rat_mul (Q : Arc) (r s) : Q.rat (r*s) = (Q.rat s).rat r := by
  simp [rat,mul_assoc,mul_smul]

lemma rat_shift (Q : Arc) (r h) : (Q.rat r).shift h = (Q.shift h).rat r := by
  simp [rat,shift,mul_assoc]

def In (Q : Arc) (W : Window) := inside W Q.g Q.a ∧ inside W Q.g Q.b

@[simp] lemma in_rat (Q : Arc) (r W) : (Q.rat r).In W ↔ Q.In W := by
  simp [In,rat,inside_rat]

lemma in_shift (Q : Arc) {h} (hh : h ∈ safe) (W) :
    (Q.shift h).In W ↔ Q.In W := by
  simp [In,shift,inside_safe _ _ hh]

end Arc

def edge (g : G) : Arc := ⟨g, ∞, pt 0⟩

lemma Label.edge_in {g} (hl : Label g) : (edge g).In .B := ⟨hl.1,hl.zero⟩

def probe (g : G) : Arc := ⟨g, pt (ends g).1, pt (ends g).2⟩

lemma Label.probe_in {g} (hl : Label g) (hg : g ∈ large) :
    (probe g).In .A := ⟨(hl.ends_ok hg).1,(hl.ends_ok hg).2.1⟩

lemma probe_shift (g) {h} (hh : h ∈ safe) :
    probe (g*h) = (probe g).shift h := by
  simp [probe,ends_safe _ hh,Arc.shift]

def V (M : Type*) := Arc → M

variable {M N : Type*}

namespace V

def val (v : V M) : Arc → M := v
def mk (v : Arc → M) : V M := v

instance : CoeFun (V M) (fun _ => Arc → M) := ⟨val⟩

@[simp] lemma mk_apply (v : Arc → M) (Q) : mk v Q = v Q := rfl

@[ext] lemma ext {v w : V M} (h : ∀ Q, v Q = w Q) : v = w := funext h

instance : MulAction G (V M) where
  smul h v := mk fun Q => v (Q.shift h)
  one_smul _ := ext fun Q => congrArg _ (Q.shift_one)
  mul_smul _ _ _ := ext fun Q => congrArg _ (Q.shift_mul ..)

@[simp] lemma smul_apply (h : G) (v : V M) (Q) : (h • v) Q = v (Q.shift h) := rfl

lemma fixed_iff (v : V M) (K : Level) :
    Fixed K v ↔ ∀ k ∈ K.sub, ∀ Q : Arc, v (Q.shift k) = v Q :=
  forall_congr' fun _ => forall_congr' fun _ => V.ext_iff

lemma shift {v : V M} {K} (hv : Fixed K v) {h} (hh : h ∈ K.sub) (Q : Arc) :
    v (Q.shift h) = v Q :=
  (fixed_iff ..).mp hv _ hh Q

variable [AddCommGroup M] [AddCommGroup N]

instance : AddCommGroup (V M) := inferInstanceAs (AddCommGroup (Arc → M))

@[simp] lemma zero_apply (Q) : (0 : V M) Q = 0 := rfl
@[simp] lemma add_apply (v w : V M) (Q) : (v+w) Q = v Q + w Q := rfl
@[simp] lemma sub_apply (v w : V M) (Q) : (v-w) Q = v Q - w Q := rfl
@[simp] lemma neg_apply (v : V M) (Q) : (-v) Q = -v Q := rfl
@[simp] lemma nsmul_apply (n : ℕ) (v : V M) (Q) : (n • v) Q = n • v Q := rfl
@[simp] lemma zsmul_apply (n : ℤ) (v : V M) (Q) : (n • v) Q = n • v Q := rfl

instance : DistribMulAction G (V M) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

def eval (Q : Arc) : V M →+ M where
  toFun v := v Q
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → V M) (Q) :
    (∑ i ∈ s, f i) Q = ∑ i ∈ s, f i Q :=
  map_sum (eval Q) f s

def map (f : M →+ N) : V M →+ V N where
  toFun v := mk fun Q => f (v Q)
  map_zero' := ext fun _ => f.map_zero
  map_add' _ _ := ext fun _ => f.map_add _ _

@[simp] lemma map_apply (f : M →+ N) (v : V M) (Q) : map f v Q = f (v Q) := rfl
lemma map_translate (f : M →+ N) (g : G) (v) : map f (g • v) = g • map f v := rfl

lemma fixed_map (f : M →+ N) {v} {K} (hv : Fixed K v) : Fixed K (map f v) :=
  fun g hg => congrArg (map f) (hv g hg)

end V

variable [AddCommGroup M] [AddCommGroup N]
  {W : Window} {v w : V M}

structure Partial (W : Window) (v : V M) : Prop where
  out {Q : Arc} : ¬ Q.In W → v Q = 0
  rat (Q : Arc) (r) : v (Q.rat r) = v Q
  cocycle {g a b c} : inside W g a → inside W g b → inside W g c →
    v ⟨g,a,b⟩ + v ⟨g,b,c⟩ = v ⟨g,a,c⟩

namespace Partial

lemma self (hv : Partial W v) (g a) : v ⟨g,a,a⟩ = 0 := by
  by_cases ha : inside W g a
  · simpa using hv.cocycle ha ha ha
  · exact hv.out (fun h => ha h.1)

lemma swap (hv : Partial W v) {g a b} (ha : inside W g a) (hb : inside W g b) :
    v ⟨g,b,a⟩ = -v ⟨g,a,b⟩ := by
  rw [eq_neg_iff_add_eq_zero,hv.cocycle hb ha hb,hv.self]

lemma rel (hv : Partial W v) {w : V N} {R : M → N → Prop}
    (z : R 0 0) (add : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b))
    (uniq : ∀ {x a b}, R x a → R x b → a = b)
    (h : ∀ Q, R (v Q) (w Q)) :
    Partial W w where
  out hout := uniq (h _) (by rw [hv.out hout]; exact z)
  rat Q r := uniq (h _) (by rw [hv.rat]; exact h Q)
  cocycle ha hb hc := uniq (add (h _) (h _)) (by rw [hv.cocycle ha hb hc]; exact h _)

lemma map (hv : Partial W v) (f : M →+ N) : Partial W (V.map f v) :=
  hv.rel (R := fun x a => f x = a) f.map_zero
    (by rintro _ _ _ _ rfl rfl; exact f.map_add ..)
    (fun ha hb => ha.symm.trans hb) (fun _ => rfl)

lemma sub (hv : Partial W v) (hw : Partial W w) : Partial W (v-w) where
  out h := by rw [V.sub_apply,hv.out h,hw.out h,sub_self]
  rat _ _ := by rw [V.sub_apply,hv.rat,hw.rat]; rfl
  cocycle ha hb hc := by
    rw [V.sub_apply,V.sub_apply,sub_add_sub_comm,hv.cocycle ha hb hc,hw.cocycle ha hb hc]
    rfl

lemma sum {ι : Type*} (s : Finset ι) {f : ι → V M} (h : ∀ i ∈ s, Partial W (f i)) :
    Partial W (∑ i ∈ s, f i) where
  out hout := by rw [V.sum_apply]; exact Finset.sum_eq_zero (fun i hi => (h i hi).out hout)
  rat Q r := by
    rw [V.sum_apply,V.sum_apply]
    exact Finset.sum_congr rfl (fun i hi => (h i hi).rat Q r)
  cocycle ha hb hc := by
    rw [V.sum_apply,V.sum_apply,V.sum_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => (h i hi).cocycle ha hb hc)

lemma function {v : V (V M)} (h : ∀ R, Partial W (V.map (V.eval R) v)) : Partial W v where
  out ho := V.ext fun R => (h R).out ho
  rat Q r := V.ext fun R => (h R).rat Q r
  cocycle ha hb hc := V.ext fun R => (h R).cocycle ha hb hc

/-! ## Detection of B symbols by retained edges -/

lemma label_zero (hv : Partial .B v)
    (h : ∀ g ∈ large, Label g → v (edge g) = 0) :
    v = 0 := by
  have kept {g} (hg : g ∈ large) {a b} (e : Farey a b)
      (ha : inside .B g a) (hb : color g b = star) :
      v ⟨g,a,b⟩ = 0 := by
    obtain ⟨γ,rfl,rfl⟩ := e
    let k := (ratG (GQ.int γ))⁻¹ * g
    have he : ratG (GQ.int γ) * k = g := mul_inv_cancel_left ..
    rw [← pt_zero] at hb ⊢
    rw [← he] at ha hb ⊢
    rw [inside_rat] at ha
    rw [color_rat] at hb
    exact (hv.rat (edge k) (GQ.int γ)).trans
      (h k (mul_mem (inv_mem (int_large γ)) hg) ⟨ha,hb⟩)
  have adj {g} (hg : g ∈ large) {a b} (e : Farey a b)
      (ha : inside .B g a) (hb : inside .B g b) :
      v ⟨g,a,b⟩ = 0 := by
    by_cases hn : color g b = star
    · exact kept hg e ha hn
    by_cases hm : color g a = star
    · rw [hv.swap hb ha, kept hg e.symm hb hm, neg_zero]
    obtain ⟨d,ed,fd,hc⟩ := color_subdivide hg e star hm hn
    have hd : inside .B g d := by rw [inside,hc]; exact star_ne
    rw [← hv.cocycle ha hd hb, hv.swap hb hd, kept hg ed ha hc, kept hg fd hb hc,
        neg_zero,add_zero]
  suffices ∀ Q : Arc, Q.g ∈ large → v Q = 0 by
    refine V.ext fun Q => ?_
    obtain ⟨r,k,hk,he,_⟩ := normalize Q.g Q.a
    rw [← hv.rat Q r⁻¹]
    exact this _ (by simpa [Arc.rat,← he])
  rintro ⟨g,a,b⟩ hg
  by_cases hab : (Arc.mk g a b).In .B
  · refine Farey.connected_on (inside .B g) (fun c => v ⟨g,a,c⟩ = 0)
      (fun e => edge_hit hg e) ?_ hab.1 hab.2 (hv.self g a)
    intro c d e hc hd ih
    rw [← hv.cocycle hab.1 hc hd, ih, adj hg e hc hd, add_zero]
  · exact hv.out hab

lemma label_ext (hv : Partial .B v) (hw : Partial .B w)
    (h : ∀ g ∈ large, Label g → v (edge g) = w (edge g)) :
    v = w :=
  sub_eq_zero.mp ((hv.sub hw).label_zero fun g hg hl => sub_eq_zero.mpr (h g hg hl))

end Partial

/-! ## Restriction -/

open Classical in
def res (W : Window) : Raw M →+ V M where
  toFun x := V.mk fun Q => if Q.In W then x Q.g Q.a Q.b else 0
  map_zero' := V.ext fun Q => by simp
  map_add' _ _ := V.ext fun Q => by by_cases h : Q.In W <;> simp [h]

lemma res_in (x : Raw M) {Q : Arc} (h : Q.In W) :
    res W x Q = x Q.g Q.a Q.b := _root_.ite_eq_left h

lemma res_out (x : Raw M) {Q : Arc} (h : ¬ Q.In W) : res W x Q = 0 := _root_.ite_eq_right h

lemma res_translate (W) {h} (hh : h ∈ safe) (x : Raw M) :
    res W (h • x) = h • res W x := by
  refine V.ext fun Q => ?_
  rw [V.smul_apply]
  by_cases hq : Q.In W
  · rw [res_in _ hq,res_in _ ((Q.in_shift hh W).mpr hq)]
    rfl
  · rw [res_out _ hq,res_out _ (mt (Q.in_shift hh W).mp hq)]

lemma partial_res (W) (x : Raw M) : Partial W (res W x) where
  out := res_out x
  rat Q r := by
    by_cases hq : Q.In W
    · rw [res_in _ hq,res_in _ ((Q.in_rat r W).mpr hq)]
      exact x.covariant ..
    · rw [res_out _ hq,res_out _ (mt (Q.in_rat r W).mp hq)]
  cocycle ha hb hc := by
    rw [res_in,res_in,res_in]
    · exact x.cocycle ..
    · exact ⟨ha,hc⟩
    · exact ⟨hb,hc⟩
    · exact ⟨ha,hb⟩

end BSD.Modular.Auto.Cofree

end OAI.NumberTheory.BirchSwinnertonDyer
