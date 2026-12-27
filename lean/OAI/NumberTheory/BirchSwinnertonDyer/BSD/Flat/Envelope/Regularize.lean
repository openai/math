module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Rate.Stabilize

/-!
# Power-regularized rates and attaining TFs

For a rate, passing to powers with bounded additive slack
gives the requisite root property while retaining binary
sum bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Envelope.Rate

variable {P K : Type} [Field K] {l : LogVal K} {C : Finset P → ℝ}
  (R : Rate l C)
  {t u v : Ten P K} {r : ℝ}

def Asym (t : Ten P K) (r : ℝ) : Prop :=
  ∃ h : ℝ, ∀ n : ℕ, R.cheap (t^n) (n*r+h)

lemma asym_of (ht : R.cheap t r) : R.Asym t r :=
  ⟨0,fun n => by simpa using R.pow ht n⟩

lemma asym_mono (ht : R.Asym t r) {r'} (hle : r ≤ r') :
    R.Asym t r' := by
  obtain ⟨h,ht⟩ := ht
  exact ⟨h,fun n => R.mono (ht n)
    (add_le_add_left (mul_le_mul_of_nonneg_left hle (by positivity)) _)⟩

/-- A bound with slack on multiples suffices; absorb remainder. -/
lemma asym_root {m : ℕ} (hm : 0 < m) (ht : R.Asym (t^m) (m*r)) :
    R.Asym t r := by
  obtain ⟨b,hb⟩ := ht
  obtain ⟨x,hx⟩ := R.finite t
  refine ⟨b + m*|x-r|, ?_⟩
  suffices h : ∀ a d : ℕ, d < m →
      R.cheap (t^(m*a+d)) ((m*a+d : ℕ) * r + (b+m*|x-r|)) by
    intro n
    rw [← Nat.div_add_mod n m]
    exact h _ _ (Nat.mod_lt _ hm)
  intro a d hd
  rw [R.iso (.powAdd ..), R.iso ((Ten.Iso.powMul ..).mul (.refl _))]
  apply R.mono (R.mul (hb a) (R.pow hx d))
  push_cast
  have : (d : ℝ)*(x-r) ≤ m*|x-r| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd.le) (by positivity))
  linarith

lemma asym_scalar (x : K) (r : ℝ) :
    R.Asym (Ten.scalar x) r ↔ l x ≤ (r : WithBot ℝ) := by
  refine ⟨?_,fun h => R.asym_of ((R.scalar ..).mpr h)⟩
  rintro ⟨b,hb⟩
  generalize hx : l.toFun x = y
  induction y
  · exact bot_le
  · rename_i y
    apply WithBot.coe_le_coe.mpr
    by_contra! he
    obtain ⟨n,hn⟩ := exists_nat_gt (b/(y-r))
    have := R.price_le (hb n)
    rw [((sharp_scalar hx).pow _).price, WithBot.coe_le_coe] at this
    linarith [(div_lt_iff₀ (by linarith : 0 < y-r)).mp hn]

lemma add_with (s : Finset P) {b : Box P} (hb : b.On s) {x y : b.I → K}
    (hx : R.cheap (u*(t*b.tensor x)) r)
    (hy : R.cheap (u*(t*b.tensor y)) r) :
    R.cheap (u*(t*b.tensor (x+y))) (r + C s) :=
  R.assoc.mp (R.add s hb (R.assoc.mpr hx) (R.assoc.mpr hy))

lemma asym_add (s : Finset P) {b : Box P} (hb : b.On s) {x y : b.I → K}
    (hx : R.Asym (t*b.tensor x) r)
    (hy : R.Asym (t*b.tensor y) r) :
    R.Asym (t*b.tensor (x+y)) (r + C s) := by
  obtain ⟨d,hd⟩ := hx
  obtain ⟨e,he⟩ := hy
  let X := t*b.tensor x
  let Y := t*b.tensor y
  let Z := t*b.tensor (x+y)
  suffices h : ∀ n i j : ℕ,
      R.cheap (Z^n * (X^i * Y^j)) (n*(r+C s) + ((i*r+d)+(j*r+e))) by
    refine ⟨d+e,fun n => ?_⟩
    specialize h n 0 0
    have eq : (X^0 * Y^0).Iso 1 :=
      ((Ten.Iso.powZero X).mul (.powZero _)).trans (.oneMul _)
    rw [R.iso ((Ten.Iso.refl _).mul eq), R.mul_one] at h
    simpa using h
  intro n
  induction n with
  | zero =>
    intro i j
    rw [R.iso ((Ten.Iso.powZero _).mul (.refl _)), R.one_mul]
    simpa [X,Y] using R.mul (hd i) (he j)
  | succ n ih =>
    intro i j
    let flip (a b c : Ten P K) : (a*b*c).Iso (a*c*b) :=
      (.trans (.mulAssoc ..)
       (.trans (.mul (.refl _) (.mulComm ..))
         (Ten.Iso.mulAssoc ..).symm))
    rw [R.iso ((Ten.Iso.powSucc ..).mul (.refl _)), R.iso (flip ..)]
    have eq : (↑(n+1:ℕ):ℝ)*(r+C s) + ((i*r+d)+(j*r+e)) =
        (n*(r+C s) + ((i*r+d)+(j*r+e)) + r) + C s := by
      push_cast; ring
    rw [eq]
    apply R.add_with s hb
    · change R.cheap (_ * X) _
      have eqX : ((X^i * Y^j) * X).Iso (X^(i+1)*Y^j) :=
        (flip ..).trans ((Ten.Iso.powSucc ..).symm.mul (.refl _))
      rw [R.assoc, R.iso ((Ten.Iso.refl _).mul eqX)]
      exact R.mono (ih (i+1) j) (by push_cast; linarith)
    · change R.cheap (_ * Y) _
      have eqY : ((X^i * Y^j) * Y).Iso (X^i*Y^(j+1)) :=
        (.trans (.mulAssoc ..) (.mul (.refl _) (Ten.Iso.powSucc ..).symm))
      rw [R.assoc, R.iso ((Ten.Iso.refl _).mul eqY)]
      exact R.mono (ih i (j+1)) (by push_cast; linarith)

def regularize : Rate l C where
  cheap := R.Asym
  finite t := (R.finite t).imp fun _ => R.asym_of
  mono h e := R.asym_mono h e
  scalar := R.asym_scalar
  restrict := by
    rintro t u r ⟨b,hb⟩ h
    exact ⟨b,fun n => R.restrict (hb n) (h.pow n)⟩
  mul := by
    rintro t u r s ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,fun n => ?_⟩
    rw [R.iso (.mulPow ..)]
    exact R.mono (R.mul (ha n) (hb n)) (by linarith)
  add s hb h g := R.asym_add s hb h g

open Filter

/-- Attainment for a target, certified by powers with cheap witnesses. -/
theorem minorant (t : Ten P K) :
    ∃ F : TF P K, F.logVal = l ∧ (∀ u, F u ≤ R.price u) ∧
      ∀ r : ℝ, F t < ↑r → ∀ᶠ n : ℕ in atTop, R.cheap (t^n) (n*r) := by
  obtain ⟨F,hf,ht⟩ := attaining (R := R.regularize)
    (fun _ _ _ hn h => R.asym_root hn h) t
  refine ⟨F,hf.logVal,fun u =>
    (hf.le u).trans (R.le_price fun _ h => R.regularize.price_le (R.asym_of h)),?_⟩
  intro r h; rw [ht] at h
  obtain ⟨z,hz,hzr⟩ := exists_between h
  induction z
  · exact False.elim (hz.not_ge bot_le)
  · rename_i z
    rw [WithBot.coe_lt_coe] at hzr
    obtain ⟨b,hb⟩ := R.regularize.cheap_of_price_lt hz
    obtain ⟨m,hm⟩ := exists_nat_gt (b/(r-z))
    filter_upwards [eventually_ge_atTop m] with n hn
    apply R.mono (hb n)
    have : b < n*(r-z) :=
      (div_lt_iff₀ (by linarith)).mp (hm.trans_le (by exact_mod_cast hn))
    linarith

end BSD.Flat.Envelope.Rate

/-! ### Binary generation -/

namespace BSD.Flat.Envelope

variable {P K : Type} [Field K]

/-- A generating family. Restrictions and products should already
be included before closing under ordinary sums. -/
structure Base (P : Type) {K : Type} [Field K] (l : LogVal K) where
  leaf : Ten P K → ℝ → Prop
  scalar (x r) : leaf (Ten.scalar x) r ↔ l x ≤ (r : WithBot ℝ)
  restrict {t u r} : leaf u r → l.Restr t u → leaf t r
  mul {t u r s} : leaf t r → leaf u s → leaf (t*u) (r+s)

namespace Base

variable {l : LogVal K} (B : Base P l)

/-- Binary sum closure, charging maximum plus the binary allowance. -/
inductive Tree (c : ℝ) (b : Box P) : (b.I → K) → ℝ → Prop
| leaf {x r} : B.leaf (b.tensor x) r → Tree c b x r
| mono {x r s} : Tree c b x r → r ≤ s → Tree c b x s
| add {x y r} : Tree c b x r → Tree c b y r → Tree c b (x+y) (r+c)

abbrev Wrap (c : ℝ) (t : Ten P K) (r : ℝ) : Prop :=
  B.Tree c t.toBox t.val r

variable {c r s : ℝ} {a b : Box P} {t u : Ten P K}

lemma act {x : a.I → K} {k : Ker a b K}
    (hk : l.Allows k) (hx : B.Tree c a x r) :
    B.Tree c b (k.act x) r := by
  induction hx with
  | leaf h => exact .leaf (B.restrict h (hk.restrict _))
  | mono _ hrs ih => exact .mono ih hrs
  | add _ _ ix iy => rw [Ker.act_add]; exact .add ix iy

lemma prod {x : a.I → K} {y : b.I → K}
    (hx : B.Tree c a x r) (hy : B.Tree c b y s) :
    B.Tree c (a.prod b) (fun i => x i.1 * y i.2) (r+s) := by
  induction hx with
  | @leaf x r h =>
    induction hy with
    | @leaf y s g =>
      exact .leaf (B.mul h g)
    | mono _ e ih => exact .mono ih (by linarith)
    | @add y y' r' _ _ ix iy =>
      have eq :
          (fun i : (a.prod b).I => x i.1 * (y+y') i.2) =
            (fun i => x i.1 * y i.2) + (fun i => x i.1 * y' i.2) :=
        funext fun _ => mul_add ..
      rw [eq, ← add_assoc]; exact .add ix iy
  | mono _ e ih => exact .mono ih (by linarith)
  | @add x x' r _ _ ix iy =>
    have eq :
        (fun i : (a.prod b).I => (x+x') i.1 * y i.2) =
          (fun i => x i.1 * y i.2) + (fun i => x' i.1 * y i.2) :=
      funext fun _ => add_mul ..
    rw [eq, add_right_comm]; exact .add ix iy

lemma entry_le (hc : 0 ≤ c) {x : a.I → K}
    (h : B.Tree c a x r) (i) :
    l (x i) ≤ (r : WithBot ℝ) := by
  induction h with
  | @leaf x r h =>
    exact (B.scalar ..).mp (B.restrict h (l.restrict_entry (a.tensor x) i))
  | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr e)
  | add _ _ ix iy =>
    exact (l.map_add_le_max ..).trans
      ((max_le ix iy).trans (WithBot.coe_le_coe.mpr (by linarith)))

open Classical in
lemma single {a : Box P} (i : a.I) (x : K) :
    ∃ r, B.Tree c a (fun j => if i=j then x else 0) r := by
  have hx : ∃ r : ℝ, l x ≤ (r : WithBot ℝ) := by
    generalize l.toFun x = y
    induction y
    · exact ⟨0,bot_le⟩
    · exact ⟨_,le_rfl⟩
  obtain ⟨r,hx⟩ := hx
  let f : (Box.unit P).I → a.I := fun _ => i
  have hf : (Box.unit P).fmt.Morph a.fmt f := fun _ _ _ _ => a.fmt.refl _ _
  refine ⟨r,.leaf (B.restrict ((B.scalar ..).mpr hx)
    ⟨_,l.allows_delta f hf,funext fun j => ?_⟩)⟩
  change _ = if i=j then x else 0
  simp [Ker.act_apply,Ker.delta_val,f]
  change (∑ᶠ _ : Unit, if i=j then x else 0) = _
  simp [finsum_eq_sum_of_fintype]

lemma finite (a : Box P) (x : a.I → K) :
    ∃ r, B.Tree c a x r := by
  classical
  let := Fintype.ofFinite a.I
  let f (i j : a.I) := if i=j then x i else 0
  have eq : x = ∑ i, f i := by ext; simp [f,Finset.sum_apply]
  rw [eq]
  generalize (Finset.univ : Finset a.I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,.leaf (B.restrict ((B.scalar 0 _).mpr (by simp))
      (l.restrict_of_not_nz (by simp [Ten.NZ]) _))⟩
  | @insert i s hi ih =>
    obtain ⟨r,h⟩ := ih
    obtain ⟨q,g⟩ : ∃ r, B.Tree c a (f i) r := B.single i _
    rw [Finset.sum_insert hi]
    exact ⟨_,.add (.mono g (le_max_left ..)) (.mono h (le_max_right ..))⟩

def rate (c : ℝ) (hc : 0 ≤ c) :
    Rate l (fun _ : Finset P => c) where
  cheap := B.Wrap c
  finite t := B.finite _ _
  mono h e := .mono h e
  scalar _ _ :=
    ⟨fun h => B.entry_le hc h (), fun h => .leaf ((B.scalar ..).mpr h)⟩
  restrict := by
    rintro t u r h ⟨k,hk,he⟩
    simpa only [he] using B.act hk h
  mul h g := B.prod h g
  add := by
    intro t b x y r s _ hx hy
    have eq :
        (fun i : (t.toBox.prod b).I => t.val i.1 * (x+y) i.2) =
          (fun i => t.val i.1 * x i.2) + (fun i => t.val i.1 * y i.2) :=
      funext fun _ => mul_add ..
    change B.Tree c (t.toBox.prod b) (fun i => t.val i.1 * (x+y) i.2) _
    rw [eq]
    exact .add hx hy

end Base
end BSD.Flat.Envelope

end OAI.NumberTheory.BirchSwinnertonDyer
