module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Order.Filter.Cofinite

/-!
# Hilbert argument: interpolation lemma

This is a divided-difference variant of the Hilbert argument in
`OAI.NumberTheory.RankCircuits.XL.EC.Ballast`. Working over a local domain with
parameter τ in its maximal ideal, under a grid discreteness hypothesis, we
use divided differences to construct an exact polynomial root if many
fibers (along τ times rationals) have roots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Filter

namespace BSD.Modular.Switch.Hit

variable {O R : Type} [CommRing O] [CommRing R]

/-- Specialize a bivariate polynomial at the first coordinate. -/
def spec (g : ℚ[X][X]) (h : ℚ →+* O) (t : O) : O[X] :=
  g.map (eval₂RingHom h t)

variable {g : ℚ[X][X]}

theorem monic_spec (hg : g.Monic) (h : ℚ →+* O) (t : O) : (spec g h t).Monic := hg.map _

theorem map_spec (h : ℚ →+* O) (t : O) (f : O →+* R) :
    (spec g h t).map f = spec g (f.comp h) (f t) := by
  rw [spec, spec, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem apply_eval (f : O →+* R) (p : O[X]) (x : O) :
    f (p.eval x) = (p.map f).eval (f x) := by rw [eval_map, eval₂_at_apply]

theorem apply_eval_spec (f : O →+* R) (h : ℚ →+* O) (t x : O) :
    f ((spec g h t).eval x) = (spec g (f.comp h) (f t)).eval (f x) := by
  rw [apply_eval, map_spec]

structure Clean (g : ℚ[X][X]) : Prop where
  monic : g.Monic
  simple : ∀ {k : Type} [Field k] (h : ℚ →+* k) (x : k),
    (spec g h 0).eval x = 0 → (derivative (spec g h 0)).eval x ≠ 0

structure Thin (g : ℚ[X][X]) : Prop extends Clean g where
  generic : ∀ {k : Type} [Field k] [IsAlgClosed k] (h : ℚ →+* k) (x : k[X]),
    (spec g (C.comp h) X).eval x ≠ 0

/-- Substitution of a polynomial for the second variable. -/
def subst (g : ℚ[X][X]) (h : ℚ →+* O) (p : O[X]) : O[X] :=
  (spec g (C.comp h) X).eval p

variable {h : ℚ →+* O}

theorem eval_subst (p : O[X]) (t : O) :
    (subst g h p).eval t = (spec g h t).eval (p.eval t) := by
  show evalRingHom t (subst g h p) = _
  rw [subst, apply_eval_spec, show (evalRingHom t).comp (C.comp h) = h from by ext; simp]
  simp

open IsLocalRing
variable [IsLocalRing O]

theorem subst_ne (hg : Thin g) (p : O[X]) : subst g h p ≠ 0 := by
  intro H
  let f := (algebraMap _ (AlgebraicClosure (ResidueField O))).comp (residue O)
  have he : (mapRingHom f).comp (C.comp h) = C.comp (f.comp h) := by
    ext
    simp
  apply hg.generic (f.comp h) ((mapRingHom f) p)
  have := congrArg (mapRingHom f) H
  rw [subst, apply_eval_spec, he] at this
  simpa using this

variable {t x y : O}

theorem mod_root (ht : residue O t = 0) (hx : (spec g h t).eval x = 0) :
    (spec g ((residue O).comp h) 0).eval (residue O x) = 0 := by
  nth_rw 1 [← ht]; rw [← apply_eval_spec, hx, map_zero]

theorem simple_rule (hg : Clean g) (ht : residue O t = 0)
    (hy : (spec g h t).eval y = 0) (hx : residue O x = residue O y) :
    (spec g h t).eval x ∣ y - x := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hy
  have hu : IsUnit (q.eval x) := by
    by_contra hh
    apply hg.simple _ _ (mod_root ht hy)
    nth_rw 1 [← ht]; rw [← map_spec, hq]
    have h0 := (residue_eq_zero_iff (q.eval x)).mpr hh
    rw [apply_eval, hx] at h0
    simp [derivative_mul, h0]
  rw [hq, eval_mul, eval_sub, eval_X, eval_C, ← neg_sub x y, dvd_neg]
  exact hu.dvd_mul_right.mp dvd_rfl

/-- Discrete ℚ-grid, in affine form. -/
structure Grid (O : Type) [CommRing O] [IsLocalRing O] where
  c : ℚ →+* O
  τ : O
  ne : τ ≠ 0
  small : residue O τ = 0
  L : O → Prop
  affine : ∀ (q : ℚ) {x y z : O}, L x → L y → L z → L (x + (y-z)*c q)
  discrete : ∃ k : ℕ, ∀ x y, L x → L y → τ^k ∣ y-x → y = x

namespace Grid
variable (G : Grid O)

def atQ (j : ℚ) := G.τ * G.c j

@[simp] theorem residue_atQ (j : ℚ) : residue O (G.atQ j) = 0 := by simp [atQ, G.small]

structure Fits (g : ℚ[X][X]) (r : ResidueField O) (k : ℕ) (p w : O[X]) : Prop where
  /-- `w` records nodes used in interpolation so far. -/
  roots : w ∣ subst g G.c p
  shape : ∀ i, ∃ q, w.eval (G.atQ i) = G.τ^k * G.c q
  grid : ∀ i, G.L (p.eval (G.atQ i))
  res : ∀ i, residue O (p.eval (G.atQ i)) = r

variable {G} {r : ResidueField O} {k : ℕ} {p w : O[X]} {j : ℚ}

theorem Fits.difference (F : G.Fits g r k p w) (hg : Clean g)
    (hy : (spec g G.c (G.atQ j)).eval y = 0)
    (hr : residue O y = r) :
    w.eval (G.atQ j) ∣ y - p.eval (G.atQ j) := by
  refine dvd_trans ?_ (simple_rule hg (G.residue_atQ _) hy ((F.res j).trans hr.symm))
  rw [← eval_subst]
  exact map_dvd (evalRingHom _) F.roots

theorem Fits.relative (F : G.Fits g r k p w) (hj : w.eval (G.atQ j) ≠ 0) (i : ℚ) :
    ∃ q, w.eval (G.atQ i) = w.eval (G.atQ j) * G.c q := by
  obtain ⟨a, ha⟩ := F.shape i
  obtain ⟨b, hb⟩ := F.shape j
  have : b ≠ 0 := fun e => hj (by rw [hb, e, map_zero, mul_zero])
  exact ⟨a/b, by rw [ha, hb, mul_assoc, ← map_mul, mul_div_cancel₀ _ this]⟩

variable [IsDomain O]

/-- Add a node at which the fiber has a root of the desired residue class. -/
theorem Fits.step (F : G.Fits g r k p w) (hg : Clean g) (hj : w.eval (G.atQ j) ≠ 0)
    (hy : (spec g G.c (G.atQ j)).eval y = 0)
    (hl : G.L y) (hr : residue O y = r) :
    ∃ p' w', G.Fits g r (k+1) p' w' := by
  obtain ⟨a,ha⟩ := F.difference hg hy hr
  let p' := p + w * C a
  have hnew : p'.eval (G.atQ j) = y := by simp [p', ← ha]
  refine ⟨p', w * (X - C (G.atQ j)), ?_, ?_, ?_, ?_⟩
  · have hd : w ∣ subst g G.c p' := by
      apply (dvd_sub_left F.roots).mp
      refine dvd_trans ?_ (sub_dvd_eval_sub p' p _)
      simp [p']
    obtain ⟨q,hq⟩ := hd
    rw [hq]
    apply mul_dvd_mul_left
    rw [dvd_iff_isRoot, IsRoot]
    have := congrArg (eval (G.atQ j)) hq
    rw [eval_subst, hnew, hy, eval_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hj
  · intro i
    obtain ⟨q,hq⟩ := F.shape i
    refine ⟨q * (i-j), ?_⟩
    rw [eval_mul, hq, eval_sub, eval_X, eval_C, map_mul, map_sub]
    unfold atQ
    ring
  · intro i
    obtain ⟨q,hq⟩ := F.relative hj i
    convert G.affine q (F.grid i) hl (F.grid j) using 1
    simp only [p', eval_add, eval_mul, eval_C, hq, ha]
    ring
  · intro i
    rw [← hr, ← hnew, apply_eval, apply_eval (residue O) p', residue_atQ, residue_atQ]

variable (G)

theorem fresh {p : O[X]} (hne : p ≠ 0) : ∀ᶠ j in cofinite, p.eval (G.atQ j) ≠ 0 := by
  have hi : Function.Injective G.atQ := fun _ _ e =>
    G.c.injective (mul_left_cancel₀ G.ne e)
  simpa [Filter.eventually_cofinite] using (_root_.Polynomial.finite_setOfPred_isRoot hne).preimage hi.injOn

theorem interpolates (hg : Clean g) (hn : ∀ p, subst g G.c p ≠ 0)
    (hr : ∃ᶠ j in cofinite, ∃ y, G.L y ∧ (spec g G.c (G.atQ j)).eval y = 0 ∧ residue O y = r)
    (k : ℕ) : ∃ p w, G.Fits g r k p w := by
  induction k with
  | zero =>
    obtain ⟨-,y,hy,-,e⟩ := hr.exists
    exact ⟨C y, 1, one_dvd _, fun _ => ⟨1, by simp⟩, by simpa, by simpa⟩
  | succ k ih =>
    obtain ⟨p,w,F⟩ := ih
    have hw : w ≠ 0 := ne_zero_of_dvd_ne_zero (hn p) F.roots
    obtain ⟨j,⟨y,hl,hy,e⟩,hj⟩ := (hr.and_eventually (G.fresh hw)).exists
    exact F.step hg hj hy hl e

/-- Outside finitely many rational nodes, no fiber root in the grid. -/
theorem avoids (hg : Clean g) (hn : ∀ p, subst g G.c p ≠ 0) :
    ∀ᶠ j in cofinite, ∀ y, G.L y → (spec g G.c (G.atQ j)).eval y ≠ 0 := by
  by_contra! hh
  let s := {x | (spec g ((residue O).comp G.c) 0).IsRoot x}
  have : Finite s := (_root_.Polynomial.finite_setOfPred_isRoot (monic_spec hg.monic _ _).ne_zero).to_subtype
  have hr : ∃ᶠ j in cofinite, ∃ r : s, ∃ y, G.L y ∧
      (spec g G.c (G.atQ j)).eval y = 0 ∧ residue O y = r :=
    hh.mono fun j ⟨y,hl,hy⟩ => ⟨⟨_, mod_root (G.residue_atQ _) hy⟩, y, hl, hy, rfl⟩
  obtain ⟨r,hr⟩ := frequently_exists.mp hr
  obtain ⟨k,hk⟩ := G.discrete
  obtain ⟨p,w,F⟩ := G.interpolates hg hn hr k
  obtain ⟨j,⟨y,hl,hy,e⟩,hj⟩ :=
    (hr.and_eventually (G.fresh (hn p))).exists
  obtain ⟨q,hq⟩ := F.shape j
  have he := hk _ _ (F.grid j) hl (dvd_trans ⟨_, hq⟩ (F.difference hg hy e))
  exact hj (by rw [eval_subst, ← he, hy])

end Grid

/-! A pair of subrings giving a discrete grid and bounding denominators. -/

variable {K : Type} [Field K] {S : Subring K}

/-- Bézout condition: for any y choose b so by and (1-by)y integral. -/
def Bez (S : Subring K) : Prop :=
  ∀ y : K, ∃ b ∈ S, b*y ∈ S ∧ (1-b*y)*y ∈ S

/-- Rational root test. -/
theorem Bez.bound (hs : Bez S) {p : K[X]} (hp : p.Monic) {c y : K}
    (hc : ∀ i, c * p.coeff i ∈ S) (hy : p.eval y = 0) :
    c * y ∈ S := by
  obtain ⟨b,hb,hby,h1⟩ := hs y
  have hc0 : c ∈ S := by simpa [hp.coeff_natDegree] using hc p.natDegree
  suffices ∀ n, (b*y)^n * (c*y) ∈ S → c*y ∈ S by
    apply this p.natDegree
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hy
    have he := eq_neg_of_add_eq_zero_right hy
    let m := p.natDegree
    rw [show (b*y)^m * (c*y) = (b^m*c*y) * y^m by ring, he, mul_neg, Finset.mul_sum]
    apply S.neg_mem
    apply S.sum_mem
    intro i hi
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.mp hi)
    rw [show b^m*c*y*(p.coeff i*y^i) =
      (b*y)^(i+1)*(c*p.coeff i)*b^k by unfold m; rw [hk, Nat.succ_eq_add_one]; ring]
    exact S.mul_mem (S.mul_mem (S.pow_mem hby _) (hc _)) (S.pow_mem hb _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    apply ih
    rw [show (b*y)^n*(c*y) =
      (b*y)^n * ((1-b*y)*y) * c + (b*y)^(n+1)*(c*y) by ring]
    exact S.add_mem (S.mul_mem (S.mul_mem (S.pow_mem hby _) h1) hc0) hn

def height (g : ℚ[X][X]) := g.support.sup (fun i => (g.coeff i).natDegree)

theorem Bez.weigh (hs : Bez S) {c : ℚ →+* K} (hc : ∀ q, c q ∈ S)
    {b t y : K} (hb : b ∈ S) (ht : b * t ∈ S) (hg : g.Monic)
    (hy : (spec g c t).eval y = 0) : b ^ height g * y ∈ S := by
  refine hs.bound (monic_spec hg _ _) ?_ hy
  intro i
  rw [spec, coeff_map, coe_eval₂RingHom]
  by_cases hi : g.coeff i = 0
  · simp [hi]
  have hd : (g.coeff i).natDegree ≤ height g := Finset.le_sup (f := fun i => (g.coeff i).natDegree)
    (mem_support_iff.mpr hi)
  rw [eval₂_eq_sum_range, Finset.mul_sum]
  apply S.sum_mem
  intro j hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ((Finset.mem_range.mp hj).le_pred.trans hd)
  generalize (g.coeff i).coeff j = q
  rw [hk, show b^(j+k) * (c q * t^j) = c q * (b*t)^j * b^k by ring]
  exact S.mul_mem (S.mul_mem (hc _) (S.pow_mem ht _)) (S.pow_mem hb _)

/-- Hilbert argument over a field with two subrings. T is local at 0;
S controls denominators. The parameter is small enough to give
discreteness. -/
theorem avoids_pair {T : Subring K} [IsLocalRing T]
    (hs : Bez S) (ht : Bez T)
    (c : ℚ →+* K) (hcs : ∀ q, c q ∈ S) (hct : ∀ q, c q ∈ T)
    (b : K) (hb : b ∈ S) (τ : T) (he : b * τ = 1)
    (hd : ∀ x : T, (τ:K) * x ∈ S → (τ:K) * x = 0)
    (hg : Clean g) (hn : ∀ p, subst g (c.codRestrict T hct) p ≠ 0) :
    ∀ᶠ j in cofinite, ∀ y, (spec g c (τ * c j)).eval y ≠ 0 := by
  have hb0 : b ≠ 0 := left_ne_zero_of_mul_eq_one he
  let d := height g
  let G : Grid T := {
    c := c.codRestrict T hct
    τ := τ
    ne := by intro e; simp [e] at he
    small := by
      rw [residue_eq_zero_iff]
      change ¬ IsUnit τ
      rintro ⟨u,e⟩
      have e' : (τ:K) * ((u⁻¹ : Tˣ):T) = 1 := by rw [← e, ← T.coe_mul]; simp
      exact one_ne_zero (e'.symm.trans (hd _ (by rw [e']; exact S.one_mem)))
    L := fun x => b^d * x ∈ S
    affine := by
      intro q x y z hx hy hz
      change b^d * ((x:K) + ((y:K) - z)*c q) ∈ S
      rw [mul_add, ← mul_assoc, mul_sub]
      exact S.add_mem hx (S.mul_mem (S.sub_mem hy hz) (hcs _))
    discrete := by
      refine ⟨d+1, ?_⟩
      rintro x y hx hy ⟨a,ha⟩
      have e' : b^d * ((y:K) - x) = (τ:K) * a := by
        rw [← T.coe_sub, ha, T.coe_mul, T.coe_pow, pow_succ,
          ← mul_assoc, ← mul_assoc, ← mul_pow, he]; simp
      have := hd a (by rw [← e', mul_sub]; exact S.sub_mem hy hx)
      rw [← e', mul_eq_zero, sub_eq_zero] at this
      exact Subtype.ext (this.resolve_left (pow_ne_zero _ hb0))
  }
  filter_upwards [G.avoids hg hn] with j hj
  intro y hy
  have hyT : y ∈ T := by
    simpa using ht.weigh hct T.one_mem (by rw [one_mul]; exact T.mul_mem τ.property (hct _))
      hg.monic hy
  have hyS := hs.weigh hcs hb (by rw [← mul_assoc, he, one_mul]; exact hcs _) hg.monic hy
  apply hj ⟨y,hyT⟩ hyS
  apply Subtype.ext
  change T.subtype _ = 0
  rw [apply_eval_spec]
  exact hy

end BSD.Modular.Switch.Hit

end OAI.NumberTheory.BirchSwinnertonDyer
