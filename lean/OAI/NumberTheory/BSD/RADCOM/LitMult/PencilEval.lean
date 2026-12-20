module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Key
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Eval
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Column

/-!
# Evaluating pencils and keys
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter

variable {E : Curve} {q : Nat.Primes} {v : Abs (some q)} {b : ℝ}

@[expose] public section

namespace Coord

/-- Local hypothesis on a pencil for the evaluation lemmas. -/
structure Sound (d : Coord) (E : Curve) (i : ℕ) : Prop where
  standard : (d.baseWidth i).Standard True color
  nice (b : Bool) : (E.wLine (d.baseWidth i)).Nice (d.pencil E i b) (pencilCost E)

abbrev ellKey (d : Coord) (E : Curve) (i : ℕ) (a : Option KB) (r : ℚ) : Key E :=
  ⟨d.width i r, d.ell E i a r⟩

abbrev brKey (d : Coord) (E : Curve) (i j q : ℕ) (r : ℚ) : Key E :=
  ⟨d.brWidth i j q r, d.bracket E i j q r⟩

end Coord

variable {S : Type*} [CommRing S]
variable (u : SectionEval (HMat ℕ) E.world.Fn S) (D : ℕ)

/-- A proposed value for a key. -/
def Eval (k : Key E) (x : S) : Prop :=
  u.Val (D^2 • k.d) (k.m D) x

/-- Every value for a key is zero. -/
def Killed (k : Key E) : Prop :=
  ∀ ⦃x⦄, Eval u D k x → x = 0

/-- Proposed values for a pencil pair at i. -/
def Pair (d : Coord) (i : ℕ) (p : Bool → S) : Prop :=
  ∀ b, u.Val (d.baseWidth i) (d.pencil E i b) (p b)

/-- Proposed values for column a. -/
structure Column (a : Option KB) (A : Bool → S) : Prop where
  val (b : Bool) : u.Val 0 (algebraMap _ _ (LitMult.column a b)) (A b)
  unit : ∃ b, IsUnit (A b)
  denom : IsUnit (denom a : S)

end

section
variable {k : Key E} {ks : List (Key E)}

public theorem Key.Against.of_eval (h : ∀ᶠ D in divFilter,
    ∀ (S : Type 1) [CommRing S] (u : SectionEval (HMat ℕ) E.world.Fn S),
      Covers u → All (Killed u D) ks → Eval u D k 0) :
    Against ks k := by
  intro A hA
  apply ImgLE.of_eval hA
  filter_upwards [h] with D hD
  intro S _ u hu hk
  exact hD _ _ hu (.of_get hk)

public theorem Key.AgainstAt.of_eval (h : ∀ᶠ (D : ℕ) in divFilter,
    ∃ n : ℕ, b * D^2 ≤ n * Real.log q.val ∧
      ∀ (S : Type 1) [CommRing S] (u : SectionEval (HMat ℕ) E.world.Fn S),
        CoversAt v u → (q.val : S)^n = 0 → All (Killed u D) ks → Eval u D k 0) :
    AgainstAt v b ks k := by
  intro A hA
  apply ImgLEAt.of_eval hA
  filter_upwards [h] with D hD
  obtain ⟨n,hb,hD⟩ := hD
  exact ⟨n,hb,fun _ _ _ hu hq hk => hD _ _ hu hq (.of_get hk)⟩

end
variable {S : Type*} [CommRing S] {u : SectionEval (HMat ℕ) E.world.Fn S} {D : ℕ}

public section

namespace Eval
variable {k j : Key E} {x y : S}

lemma eq_of (h : Eval u D k x) (e : x = y) : Eval u D k y := e ▸ h

lemma one (u : SectionEval (HMat ℕ) E.world.Fn S) (D) : Eval u D 1 1 := by
  change u.Val (_ • (0 : HMat ℕ)) 1 1
  rw [smul_zero]; exact u.one

lemma mul (hk : Eval u D k x) (hj : Eval u D j y) :
    Eval u D (k * j) (x * y) := by
  rw [Eval, Key.d_mul, smul_add]
  exact u.mul hk hj

lemma pow (hk : Eval u D k x) (n : ℕ) :
    Eval u D (k ^ n) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one ..
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hk

end Eval

variable {d : Coord} {i j : ℕ} {a c : Option KB} {p p' A B : Bool → S}

lemma Covers.pair (h : Covers u) (hi : d.Sound E i) : ∃ p, Pair u d i p := by
  choose p hp using fun b => h hi.standard (hi.nice b).mem
  exact ⟨p,hp⟩

lemma CoversAt.pair (h : CoversAt v u) (hi : d.Sound E i) : ∃ p, Pair u d i p := by
  choose p hp using fun b => h hi.standard ⟨(hi.nice b).mem, (hi.nice b).le v⟩
  exact ⟨p,hp⟩

lemma Covers.column (h : Covers u) (a : Option KB) : ∃ A, Column u a A := by
  choose A hA using fun b => h.scalar (LitMult.column a b)
  refine ⟨A,hA,?_,h.isUnit (denom_ne a) ?_⟩
  · obtain ⟨b,hb⟩ : ∃ b, LitMult.column a b ≠ 0 := by
      cases a
      · exact ⟨true, by simp⟩
      · exact ⟨false, by simp⟩
    exact ⟨b, h.isUnit hb (hA b)⟩
  · rw [map_natCast]; exact u.natCast _

lemma CoversAt.column (h : CoversAt v u) (ha : UnitDen v a) : ∃ A, Column u a A := by
  choose A hA using fun b => h.scalar (ha.column b)
  obtain ⟨b,hb⟩ := exists_column_unit v a
  refine ⟨A,hA,⟨b,h.isUnit hb (hA b)⟩,h.isUnit ha ?_⟩
  rw [map_natCast]; exact u.natCast _

lemma Column.brkt_val (ha : Column u a A) (hc : Column u c B) (n : ℕ) :
    u.Val 0 (algebraMap _ _ (brkt (column a) (column c ^ n))) (brkt A (B ^ n)) := by
  simp only [brkt, Pi.pow_apply, map_sub, map_mul, map_pow]
  exact (((ha.val _).mul ((hc.val _).pow₀ n)).sub
    ((ha.val _).mul ((hc.val _).pow₀ n))).cast (zero_add _)

lemma CoversAt.dvd (h : CoversAt v u) {x : KB} {y : S}
    (hx : v.abs x ≤ v.abs q.val) (hy : u.Val 0 (algebraMap _ _ x) y) :
    (q.val : S) ∣ y := by
  have hq : (q.val : KB) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  obtain ⟨z,hz⟩ := h.scalar (c := x / q.val) (by
    rwa [map_div₀, div_le_one (v.abs.pos hq)])
  refine ⟨z,hy.unique ?_⟩
  have eq : algebraMap KB E.world.Fn x = q.val * algebraMap _ _ (x / q.val) := by
    rw [← map_natCast (algebraMap KB E.world.Fn), ← map_mul, mul_div_cancel₀ _ hq]
  rw [eq]
  exact ((u.natCast q.val).mul hz).cast (zero_add _)

namespace Pair

lemma form_val (hi : Pair u d i p) (ha : Column u a A) :
    u.Val (d.baseWidth i) (d.form E i a) (denom a * brkt A p) := by
  rw [d.form_column]
  refine SectionEval.Val.smul (by rw [map_natCast]; exact u.natCast _) ?_
  exact (((ha.val _).mul (hi _)).sub ((ha.val _).mul (hi _))).cast (zero_add _)

variable {r : ℚ}

lemma eval_ell (hi : Pair u d i p) (ha : Column u a A)
    (hr : (k r D : ℚ) = r * D^2) :
    Eval u D (d.ellKey E i a r) ((denom a * brkt A p) ^ k r D) := by
  change u.Val (_ • d.width i r) _ _
  rw [d.width_eq]
  exact (hi.form_val ha).bake hr

lemma brkt_zero_of_killed (hi : Pair u d i p) (ha : Column u a A)
    (hr : (k r D : ℚ) = r * D^2) (h : Killed u D (d.ellKey E i a r)) :
    brkt A p ^ k r D = 0 := by
  have e := h (hi.eval_ell ha hr)
  rw [mul_pow] at e
  exact (ha.denom.pow _).mul_right_eq_zero.mp e

lemma eval_pencil (hi : Pair u d i p) (b : Bool)
    (hr : (k r D : ℚ) = r * D^2) :
    Eval u D (d.ellKey E i (basic b) r) (p b ^ k r D) := by
  change u.Val (_ • d.width i r) _ _
  rw [d.width_eq]
  exact (hi b).bake hr

lemma eval_br (hi : Pair u d i p) (hj : Pair u d j p') (n : ℕ)
    (hr : (k r D : ℚ) = r * D^2) :
    Eval u D (d.brKey E i j n r) (brkt p (p' ^ n) ^ k r D) := by
  change u.Val (_ • d.brWidth i j n r) _ _
  rw [d.brWidth_eq]
  exact (((hi _).mul ((hj _).pow n)).sub ((hi _).mul ((hj _).pow n))).bake hr

lemma eval_br_one (hi : Pair u d i p) (hj : Pair u d j p')
    (hr : (k r D : ℚ) = r * D^2) :
    Eval u D (d.brKey E i j 1 r) (brkt p p' ^ k r D) := by
  simpa only [pow_one] using hi.eval_br hj 1 hr

end Pair
end
end OAI.NumberTheory.BSD.RADCOM.LitMult
