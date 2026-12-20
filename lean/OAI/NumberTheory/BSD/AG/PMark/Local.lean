module

public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations

/-!
# Triangle: local divisibility

For line sections a,b,c with (schematic) common zero of a,b a zero of c, the powered
section c^k is a combination of a^m, b^n when m+n ≤ k, near any point admitting a
basis of affine neighborhoods. The assertion about zeros is tested on all local-ring
points (including nonreduced).
-/

namespace OAI.NumberTheory.BSD.AG.Triangle
open Filter Topology
variable {X Y : Space} {A A' B B' C D : Line X} {a b c d : Val X}

/-- `c` is a linear combination of `a,b` with global line section coefficients. -/
@[expose] public def Comb (A : Line X) (a : Val X) (B : Line X) (b : Val X)
    (C : Line X) (c : Val X) : Prop :=
  ∃ u, (C - A).Section u ∧ ∃ v, (C - B).Section v ∧ c = a * u + b * v

public theorem Comb.pull (h : Comb A a B b C c) (f : Hom Y X) :
    Comb (A.pull f) (f.val a) (B.pull f) (f.val b) (C.pull f) (f.val c) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  exact ⟨_, by simpa using hu.pull f, _, by simpa using hv.pull f, by rw [map_add,map_mul,map_mul]⟩

public theorem Comb.change (h : Comb A a B b C c) (e : A.Iso A') (f : B.Iso B') :
    Comb A' (e.val * a) B' (f.val * b) C c := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  refine ⟨u * e.symm.val, ?_, v * f.symm.val, ?_, ?_⟩
  · simpa only [sub_add_sub_cancel] using hu.mul e.symm.isSection
  · simpa only [sub_add_sub_cancel] using hv.mul f.symm.isSection
  · rw [mul_comm u, mul_comm v,
        mul_mul_mul_comm e.val, mul_mul_mul_comm f.val,
        e.val_mul_symm, f.val_mul_symm, one_mul, one_mul]

public theorem Comb.times (h : Comb A a B b C c) (hd : (D - C).Section d) :
    Comb A a B b D (d * c) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  refine ⟨d * u, ?_, d * v, ?_, ?_⟩
  · simpa only [sub_add_sub_cancel] using hd.mul hu
  · simpa only [sub_add_sub_cancel] using hd.mul hv
  · rw [mul_add, mul_left_comm d a, mul_left_comm d b]

variable {m n k : ℕ}

private theorem scalar_span {s t r : O X} [Affine X]
    (h : ∀ p : Point X, s.val p.x = 0 → t.val p.x = 0 → r.val p.x = 0) :
    r ∈ Ideal.span {s,t} := by
  obtain ⟨R, _, f, g, _, eg⟩ := Affine.witness (X := X)
  let I := Ideal.span {f.eval s, f.eval t}
  have hr : f.eval r ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    refine eq_of_lr fun S i => ?_
    rw [map_zero, ← RingHom.comp_apply, Hom.apply_eval]
    apply h ⟨S, _⟩
    · rw [← Hom.apply_eval, RingHom.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]
    · rw [← Hom.apply_eval, RingHom.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hr
  let φ : R →+* O X := g.reg.comp (Spec.scalar R)
  have inv (z : O X) : φ (f.eval z) = z := by
    rw [show φ (f.eval z) = g.reg (Spec.scalar R (f.eval z)) from rfl, Hom.scalar_eval]
    change (f.comp g).reg z = z
    rw [eg]; rfl
  exact Ideal.mem_span_pair.mpr ⟨φ u, φ v, by
    simpa only [map_add,map_mul,inv] using congrArg φ e⟩

private theorem scalar_comb {s t r : O X} [Affine X]
    (h : ∀ p : Point X, s.val p.x = 0 → t.val p.x = 0 → r.val p.x = 0)
    (hk : m+n ≤ k) :
    Comb 0 (s.val ^ m) 0 (t.val ^ n) 0 (r.val ^ k) := by
  have hr := scalar_span h
  rw [Ideal.span_insert] at hr
  have hp : r^k ∈ Ideal.span {s^m,t^n} := by
    rw [Ideal.span_insert, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hr k))
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hp
  exact ⟨u.val, by simpa using u.reg, v.val, by simpa using v.reg, by
    rw [mul_comm u, mul_comm v] at e
    have := congrArg O.toVal e.symm
    simp only [map_pow,map_add,map_mul] at this
    exact this⟩

private theorem normalize (e : Line.Iso 0 A) (ha : A.Section a) (m : ℕ) :
    ∃ (s : O X) (e' : Line.Iso 0 (m • A)),
      e'.val * s.val ^ m = a ^ m ∧ (∀ p : Point X, s.val p.x = 0 ↔ a p.x = 0) := by
  refine ⟨⟨e.symm.val * a, Line.zero_section_iff.mp (e.symm.transport ha)⟩, ⟨e.unit ^ m, ?_⟩, ?_, ?_⟩
  · simpa using e.isSection.pow m
  · change e.val ^ m * (e.symm.val * a) ^ m = _
    rw [← mul_pow, ← mul_assoc, e.val_mul_symm, one_mul]
  · intro p
    exact (e.symm.isUnit.map (Val.eval p.x)).mul_right_eq_zero

private theorem trivialized [Affine X]
    (ha : A.Section a) (hb : B.Section b) (hc : C.Section c)
    (ea : Line.Iso 0 A) (eb : Line.Iso 0 B) (ec : Line.Iso 0 C)
    (h : ∀ p : Point X, a p.x = 0 → b p.x = 0 → c p.x = 0)
    (hk : m+n ≤ k) :
    Comb (m • A) (a ^ m) (n • B) (b ^ n) (k • C) (c ^ k) := by
  obtain ⟨s, es, he, hs⟩ := normalize ea ha m
  obtain ⟨t, et, he', ht⟩ := normalize eb hb n
  obtain ⟨r, er, he'', hr⟩ := normalize ec hc k
  have h' (p : Point X) : s.val p.x = 0 → t.val p.x = 0 → r.val p.x = 0 := by
    rw [hs,ht,hr]
    exact h p
  rw [← he, ← he', ← he'']
  exact ((scalar_comb h' hk).change es et).times er.isSection

/-- A `Comb` on some open containing all simultaneous zeros over fields. -/
@[expose] public def Near (A : Line X) (a : Val X) (B : Line X) (b : Val X)
    (C : Line X) (c : Val X) : Prop :=
  ∃ U : Open X,
    (∀ (K : Type) [Field K] (x : X (LR.of K)), a x = 0 → b x = 0 → (⟨_, x⟩ : Point X) ∈ U) ∧
    Comb (A.pull U.incl) (U.incl.val a) (B.pull U.incl) (U.incl.val b) (C.pull U.incl) (U.incl.val c)

public theorem Near.pull (h : Near A a B b C c) (f : Hom Y X) :
    Near (A.pull f) (f.val a) (B.pull f) (f.val b) (C.pull f) (f.val c) := by
  obtain ⟨U,hU,hcc⟩ := h
  exact ⟨f.pre U, fun K _ x => hU K (f x), hcc.pull (f.restrict U)⟩

public theorem Near.change (h : Near A a B b C c) (e : A.Iso A') (f : B.Iso B') :
    Near A' (e.val * a) B' (f.val * b) C c := by
  obtain ⟨U,hU,hcc⟩ := h
  refine ⟨U, fun K _ x hx hy => ?_, ?_⟩
  · exact hU K x ((e.isUnit.map (Val.eval x)).mul_right_eq_zero.mp hx)
      ((f.isUnit.map (Val.eval x)).mul_right_eq_zero.mp hy)
  · rw [map_mul,map_mul]
    exact hcc.change (e.pull _) (f.pull _)

public theorem Near.times (h : Near A a B b C c) (hd : (D - C).Section d) :
    Near A a B b D (d * c) := by
  obtain ⟨U,hU,hcc⟩ := h
  refine ⟨U,hU, ?_⟩
  rw [map_mul]
  apply hcc.times
  rw [← Line.sub_pull]
  exact hd.pull _

private noncomputable def trivialize (U : Open X) (u : (Val X)ˣ)
    (h : ∀ x ∈ U, A.RegAt x u.val) : Line.Iso 0 (A.pull U.incl) where
  unit := Units.map U.incl.val.toMonoidHom u
  isSection' := by
    rw [sub_zero]
    exact fun p => (h (U.incl.point p) p.x.property).pull

/-- Local triangle near a common zero `p`. Every common zero is assumed
to lie in any neighborhood of `p`, so we obtain a single open. -/
public theorem near_point (ha : A.Section a) (hb : B.Section b) (hc : C.Section c)
    (h : ∀ q : Point X, a q.x = 0 → b q.x = 0 → c q.x = 0)
    (p : Point X)
    (hz : ∀ U : Open X, p ∈ U → ∀ q : Point X, a q.x = 0 → b q.x = 0 → q ∈ U)
    (aff : ∀ S ∈ 𝓝 p, ∃ U : Open X, p ∈ U ∧ ↑U ⊆ S ∧ Affine U.space)
    (hk : m+n ≤ k) :
    Near (m • A) (a ^ m) (n • B) (b ^ n) (k • C) (c ^ k) := by
  obtain ⟨U,hp,hs,_⟩ := aff _ (((A.regAt_frame p).eventually.and
    (B.regAt_frame p).eventually).and (C.regAt_frame p).eventually)
  refine ⟨U, ?_, ?_⟩
  · intro K _ x hx hy
    rw [Val.pow_apply] at hx hy
    exact hz U hp ⟨_,x⟩
      (eq_zero_of_pow_eq_zero (R := K) hx) (eq_zero_of_pow_eq_zero (R := K) hy)
  · simp only [Line.nsmul_pull,map_pow]
    exact trivialized (ha.pull _) (hb.pull _) (hc.pull _)
      (trivialize U _ fun _ hx => (hs hx).1.1)
      (trivialize U _ fun _ hx => (hs hx).1.2)
      (trivialize U _ fun _ hx => (hs hx).2)
      (fun q => h (U.incl.point q))
      hk

section
open RankCircuits.EC (Geo)
open Curve
variable {E : Geo} [Curve.CoordAPI] [Curve.ThetaAPI]
variable {K : Type} [Field K]
local notation "S" => Curve.over E (Curve.over E (Spec K))

public theorem near_curve
    (aff : ∀ p : Point S, ∀ s ∈ 𝓝 p, ∃ U : Open S, p ∈ U ∧ ↑U ⊆ s ∧ Affine U.space)
    (base : Hom X (Spec K)) (x y z : Hom X (Curve E)) (a b : ℤ)
    (hz : z = a • x + b • y) (hk : m+n ≤ k) :
    Near (m • (θ E).pull x) (x.val (Z E) ^ m)
      (n • (θ E).pull y) (y.val (Z E) ^ n)
      (k • (θ E).pull z) (z.val (Z E) ^ k) := by
  let f : Hom S (Curve E) := (Hom.snd ..).comp (Hom.fst ..)
  let g : Hom S (Curve E) := Hom.snd ..
  let r := a • f + b • g
  let p : Point S := ⟨LR.of K, (RingHom.id K, 0), 0⟩
  have van (q : Point S) (hf : Z E (f q.x) = 0) (hg : Z E (g q.x) = 0) :
      Z E (r q.x) = 0 := by
    rw [Z_eq_zero] at *
    simp [r, hf, hg]
  have open_all (U : Open S) (hp : p ∈ U) (q : Point S)
      (hf : Z E (f q.x) = 0) (hg : Z E (g q.x) = 0) : q ∈ U := by
    rcases q with ⟨R, ⟨⟨i,u⟩,v⟩⟩
    have : u = 0 := Z_eq_zero.mp hf
    have : v = 0 := Z_eq_zero.mp hg
    subst u v
    have htest : test p.x = ((Hom.id _).pair 0).pair 0 := by
      apply test_ext
      simp
      rfl
    have := U.piece.stable (x := p.x) (T := R) hp i
    rw [htest] at this
    exact this
  have H := near_point (section_pull_Z f) (section_pull_Z g) (section_pull_Z r)
    van p open_all (aff p) hk
  let j : Hom X S := (base.pair x).pair y
  have hz' : z = r.comp j := by
    rw [hz]
    ext
    simp [r]
    rfl
  have T := H.pull j
  simp only [Line.nsmul_pull, map_pow] at T
  rw [hz']
  exact T

end

end OAI.NumberTheory.BSD.AG.Triangle
