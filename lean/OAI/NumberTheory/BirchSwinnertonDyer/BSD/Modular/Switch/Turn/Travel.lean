module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Turn.Binary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# Transport along the switching family

For each point of E[5], the [binary construction](Binary.lean)
gives a torsion section through that point at parameter zero.
Away from finitely many parameters these sections exhaust the
5-torsion of the fiber. A sum or Galois conjugate thus agrees
with one of the chosen sections at infinitely many rational
parameters. The equations expressing this equality are polynomial,
so it holds throughout the nonsingular locus. Its value at zero
identifies the section. Thus the bijection on 5-torsion respects
both addition and Galois action.

`Turn.switch` specializes where the [mod-3 image is big](Sharp.lean)
and the coefficients are as close to those of E as prescribed at
finitely many primes. For prior Lean work on switching and Hilbert
specialization, see the modules `Turn` and `Ballast` in
`OAI.NumberTheory.RankCircuits.XL.EC`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Modular.Switch.Turn

open BSD.Common Brief Filter

structure Trip (E : Brief ℚ) where
  A : ℚ[X]
  B : ℚ[X]
  a : A.eval 0 = E.a
  b : B.eval 0 = E.b
  ready : Ready A B
  paths (P : E.bar.Pt) : P ≠ 0 → (5:ℕ) • P = 0 →
    Section P (A.map (algebraMap ℚ Ω)) (B.map (algebraMap ℚ Ω))

abbrev inc := algebraMap ℚ Ω
abbrev gal (g : Gℚ) := g.toAlgHom.toRingHom

theorem gal_inc (g : Gℚ) (x : ℚ) : gal g (inc x) = inc x :=
  DFunLike.congr_fun (show (gal g).comp inc = inc from Subsingleton.elim ..) x

theorem descends {A : Polynomial Ω} {a : ℚ} (ha : A.eval 0 = inc a)
    (h : ∀ g, A.map (gal g) = A) : ∃ B : ℚ[X], B.map inc = A ∧ B.eval 0 = a := by
  have : A ∈ lifts inc := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine invariant fun g => ?_
    change gal g (A.coeff n) = _
    rw [← coeff_map, h]
  obtain ⟨B,e⟩ := this
  refine ⟨B,e, inc.injective ?_⟩
  change B.map inc = _ at e
  rw [Hit.apply_eval, e, map_zero, ha]

theorem trip (E : Brief ℚ) : Nonempty (Trip E) := by
  obtain ⟨L⟩ := frame E fifth (by decide)
  obtain ⟨A,B,Z,H,F,ha,hb,S,-⟩ := marked (L.axis 0) (L.axis_ne _) (L.axis_tors _)
  change A.eval 0 = inc E.a at ha
  change B.eval 0 = inc E.b at hb
  have hg (g : Gℚ) : A.map (gal g) = A ∧ B.map (gal g) = B := by
    apply (F.map (gal g)).unique F
    · calc
        _ = gal g (A.eval 0) := by rw [Hit.apply_eval, map_zero]
        _ = _ := by rw [ha, gal_inc]
    · calc
        _ = gal g (B.eval 0) := by rw [Hit.apply_eval, map_zero]
        _ = _ := by rw [hb, gal_inc]
  obtain ⟨A,rfl,a⟩ := descends ha fun g => (hg g).1
  obtain ⟨B,rfl,b⟩ := descends hb fun g => (hg g).2
  refine ⟨A,B,a,b,⟨by rw [a,b]; exact E.Δ_ne, S⟩, ?_⟩
  intro P hP h5
  obtain ⟨A',B',Z',H',G,a',b',-,T⟩ := marked P hP h5
  obtain ⟨rfl,rfl⟩ := F.unique G (ha.trans a'.symm) (hb.trans b'.symm)
  exact T

namespace Trip
variable {E : Brief ℚ} (F : Trip E)

structure Fiber where
  t : ℚ
  D : Brief ℚ
  a : F.A.eval t = D.a
  b : F.B.eval t = D.b

def base : F.Fiber := ⟨0,E,F.a,F.b⟩

def test : Filter F.Fiber := comap Fiber.t Hit.sample

variable {F}

def Fiber.x (s : F.Fiber) := inc s.t

theorem tendsto_t : Tendsto Fiber.t F.test Hit.sample := tendsto_comap

theorem tendsto_x : Tendsto Fiber.x F.test cofinite :=
  inc.injective.tendsto_cofinite.comp (tendsto_t.mono_right Hit.sample_cofinite)

theorem misses {K : Type} [Field K] (p : K[X]) (hp : p ≠ 0) :
    ∀ᶠ x in cofinite, p.eval x ≠ 0 := by
  rw [eventually_cofinite]
  simpa [IsRoot] using _root_.Polynomial.finite_setOfPred_isRoot hp

instance : F.test.NeBot := by
  apply comap_neBot_iff_frequently.mpr
  apply Eventually.frequently
  apply Eventually.filter_mono Hit.sample_cofinite
  have ne : delta F.A F.B ≠ 0 := by
    intro e
    apply F.ready.ne
    exact (map_delta (evalRingHom (0 : ℚ)) _ _).symm.trans (by rw [e, map_zero])
  filter_upwards [misses _ ne] with t ht
  have hd : delta (F.A.eval t) (F.B.eval t) ≠ 0 := (map_delta (evalRingHom t) _ _) ▸ ht
  exact ⟨⟨t, ⟨_,_,right_ne_zero_of_mul hd⟩, rfl, rfl⟩, rfl⟩

/-- Polynomial data on the family. -/
def Poly (f : F.Fiber → Ω) : Prop := ∃ p : Polynomial Ω, ∀ s, f s = p.eval s.x

namespace Poly
variable {f g : F.Fiber → Ω}

theorem const (x : Ω) : Poly (fun _ : F.Fiber => x) := ⟨C x, by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun s => f s + g s) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, by simp [hp,hq]⟩

theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun s => f s - g s) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by simp [hp,hq]⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun s => f s * g s) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp,hq]⟩

theorem sq (hf : Poly f) : Poly (fun s => f s ^ 2) := by simpa [pow_two] using hf.mul hf

theorem neg (hf : Poly f) : Poly (fun s => -f s) := by simpa using (const 0).sub hf

theorem gal_op (hf : Poly f) (σ : Gℚ) : Poly (fun s => σ (f s)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p.map (gal σ), fun s => ?_⟩
  change gal σ (f s) = _
  rw [hp, Hit.apply_eval, Fiber.x, gal_inc]

/-- Polynomial equalities are closed. -/
theorem closed (hf : Poly f) (hg : Poly g) (h : ∃ᶠ s in F.test, f s = g s) : ∀ s, f s = g s := by
  obtain ⟨p,hp⟩ := hf.sub hg
  have he : p = 0 := by
    by_contra hn
    obtain ⟨s,e,n⟩ := (h.and_eventually (tendsto_x.eventually (misses _ hn))).exists
    exact n ((hp s).symm.trans (sub_eq_zero.mpr e))
  intro s
  exact sub_eq_zero.mp ((hp s).trans (by simp [he]))

end Poly

section
variable {K : Type} [Field K] {D : Brief K}

def Chord (P Q R : D.Pt) (d m : K) : Prop :=
  (R.X+P.X+Q.X)*d^2 = m^2 ∧ (R.Y+P.Y)*d = m*(P.X-R.X)

def Both (P Q R : D.Pt) : Prop :=
  Chord P Q R (P.X-Q.X) (P.Y-Q.Y) ∧
  Chord P Q R (P.Y+Q.Y) (P.X^2+P.X*Q.X+Q.X^2+D.a)

variable [CharZero K] {P Q R R' : D.Pt} {d m : K}

theorem Chord.unique (h : Chord P Q R d m) (h' : Chord P Q R' d m)
    (n : d ≠ 0) (r : R ≠ 0) (r' : R' ≠ 0) : R = R' := by
  have e := mul_right_cancel₀ (pow_ne_zero _ n) (h.1.trans h'.1.symm)
  simp only [add_left_inj] at e
  apply Pt.ext r r' e
  apply add_right_cancel (b := P.Y)
  apply mul_right_cancel₀ n
  rw [h.2,h'.2,e]

omit [CharZero K] in
theorem on_chord {s : K} (x : R.X = s^2-P.X-Q.X) (y : R.Y = s*(P.X-R.X)-P.Y)
    (e : s*d = m) : Chord P Q R d m := by
  constructor
  · rw [x, ← e]; ring
  · rw [y, ← e]; ring

theorem add_iff (p : P ≠ 0) (q : Q ≠ 0) (r : R ≠ 0) (hy : P.Y ≠ 0) :
    P+Q = R ↔ Both P Q R := by
  by_cases hx : P.X = Q.X
  · by_cases he : P = Q
    · subst Q
      obtain ⟨n,x,y⟩ := Pt.double hy
      rw [two_mul, ← sub_sub] at x
      have b : Both P P (P+P) :=
        ⟨on_chord x y (by simp), on_chord x y (by splash [D.a,P.X,P.Y] using [hy])⟩
      exact ⟨fun h => h ▸ b, fun h => b.2.unique h.2
        (by rw [← two_mul]; exact mul_ne_zero (by norm_num) hy) n r⟩
    · constructor
      · rintro rfl
        exact (r (eq_neg_iff_add_eq_zero.mp (((Pt.X_eq p q).mp hx).resolve_left he))).elim
      · intro h
        have ey : P.Y = Q.Y := by simpa [hx, sub_eq_zero] using h.1.1.symm
        exact (he (Pt.ext p q hx ey)).elim
  · obtain ⟨n,x,y⟩ := Pt.plus p q hx
    have b : Both P Q (P+Q) := by
      refine ⟨on_chord x y (div_mul_cancel₀ _ (sub_ne_zero.mpr hx)), on_chord x y ?_⟩
      splash [D.b,D.a,P.X,Q.X,P.Y,Q.Y] using [hx, Pt.eqn p, Pt.eqn q]
    exact ⟨fun h => h ▸ b, fun h => b.1.unique h.1 (sub_ne_zero.mpr hx) n r⟩

end

abbrev Thread (F : Trip E) := (s : F.Fiber) → s.D.bar.Pt

/-- Polynomial torsion section on all fibers. -/
structure Track (p : Thread F) : Prop where
  tor : ∀ s, (5:ℕ) • p s = 0
  x : Poly fun s => (p s).X
  y : Poly fun s => (p s).Y
  zero_or : (∀ s, p s = 0) ∨ ∀ s, p s ≠ 0

namespace Track
variable {p q r : Thread F}

theorem zero : Track (0 : Thread F) :=
  ⟨by simp, by simpa using Poly.const 0, by simpa using Poly.const 0, .inl fun _ => rfl⟩

theorem neg (hp : Track p) : Track (-p) :=
  ⟨by simp [hp.tor], by simpa using hp.x, by simpa using hp.y.neg, by simpa using hp.zero_or⟩

theorem conjugate (hp : Track p) (g : Gℚ) : Track (fun s => s.D.act g (p s)) where
  tor s := by rw [← map_nsmul, hp.tor, _root_.map_zero]
  x := by simpa only [act_X] using hp.x.gal_op g
  y := by simpa only [act_Y] using hp.y.gal_op g
  zero_or := by simpa [act] using hp.zero_or

theorem equal (hp : Track p) (hq : Track q) (h : ∃ᶠ s in F.test, p s = q s) :
    ∀ s, p s = q s := by
  intro s
  obtain ⟨t,e⟩ := h.exists
  rcases hp.zero_or with hp0|hp0 <;> rcases hq.zero_or with hq0|hq0
  · rw [hp0,hq0]
  · exact (hq0 t (e.symm.trans (hp0 t))).elim
  · exact (hp0 t (e.trans (hq0 t))).elim
  exact Pt.ext (hp0 s) (hq0 s)
    (hp.x.closed hq.x (h.mono (fun _ => congrArg Pt.X)) s)
    (hp.y.closed hq.y (h.mono (fun _ => congrArg Pt.Y)) s)

theorem on (hp : Track p) (hq : Track q) (hr : Track r)
    {d m : F.Fiber → Ω} (hd : Poly d) (hm : Poly m)
    (h : ∃ᶠ s in F.test, Chord (p s) (q s) (r s) (d s) (m s)) :
    ∀ s, Chord (p s) (q s) (r s) (d s) (m s) := fun s =>
  ⟨(((hr.x.add hp.x).add hq.x).mul hd.sq).closed hm.sq (h.mono fun _ hs => hs.1) s,
    ((hr.y.add hp.y).mul hd).closed (hm.mul (hp.x.sub hr.x)) (h.mono fun _ hs => hs.2) s⟩

end Track

theorem a_eval (s : F.Fiber) : (F.A.map inc).eval s.x = s.D.bar.a := by
  rw [Fiber.x, ← Hit.apply_eval, s.a]; rfl

theorem b_eval (s : F.Fiber) : (F.B.map inc).eval s.x = s.D.bar.b := by
  rw [Fiber.x, ← Hit.apply_eval, s.b]; rfl

theorem Track.add {p q r : Thread F} (hp : Track p) (hq : Track q) (hr : Track r)
    (h : ∃ᶠ s in F.test, p s + q s = r s) : ∀ s, p s + q s = r s := by
  rcases hp.zero_or with hp0|hp0
  · simp only [hp0, zero_add] at h ⊢
    exact hq.equal hr h
  rcases hq.zero_or with hq0|hq0
  · simp only [hq0, add_zero] at h ⊢
    exact hp.equal hr h
  rcases hr.zero_or with hr0|hr0
  · simp only [hr0, ← eq_neg_iff_add_eq_zero] at h ⊢
    exact hp.equal hq.neg h
  have hy (s : F.Fiber) : (p s).Y ≠ 0 :=
    mt Pt.Y_zero_iff.mp (Pt.twice_ne (hp0 s) (hp.tor s))
  simp only [add_iff (hp0 _) (hq0 _) (hr0 _) (hy _)] at h ⊢
  have pa : Poly (fun s : F.Fiber => s.D.bar.a) := ⟨_, fun s => (a_eval s).symm⟩
  intro s
  exact ⟨hp.on hq hr (hp.x.sub hq.x) (hp.y.sub hq.y) (h.mono fun _ hs => hs.1) s,
    hp.on hq hr (hp.y.add hq.y) (((hp.x.sq.add (hp.x.mul hq.x)).add hq.x.sq).add pa)
      (h.mono fun _ hs => hs.2) s⟩

variable (F)

theorem exists_thread (P : E.deck 5) : ∃ p : Thread F, Track p ∧ p F.base = P.1 := by
  by_cases n : P.1 = 0
  · exact ⟨0, Track.zero, n.symm⟩
  obtain ⟨x,y,x0,y0,h⟩ := F.paths _ n P.2
  choose e he using fun s => h _ _ (a_eval s) (b_eval s)
  refine ⟨fun s => (e s).pt, ⟨he, ⟨x, fun _ => rfl⟩, ⟨y, fun _ => rfl⟩,
    .inr fun s => (e s).pt_ne⟩, ?_⟩
  apply Pt.ext (e F.base).pt_ne n
  · simpa [base, Fiber.x] using x0
  · simpa [base, Fiber.x] using y0

def thread (P : E.deck 5) : Thread F := (F.exists_thread P).choose

theorem track (P : E.deck 5) : Track (F.thread P) := (F.exists_thread P).choose_spec.1

theorem initial (P : E.deck 5) : F.thread P F.base = P.1 := (F.exists_thread P).choose_spec.2

def lift (s : F.Fiber) (P : E.deck 5) : s.D.deck 5 :=
  ⟨F.thread P s, (F.track P).tor s⟩

private def basis (E : Brief ℚ) : (Fin 2 → ZMod 5) ≃ E.deck 5 :=
  (frame E fifth (by decide)).some.basis.toEquiv

theorem bijective : ∀ᶠ s in F.test, Function.Bijective (F.lift s) := by
  have : Finite (E.deck 5) := Finite.of_equiv _ (basis E)
  have h : ∀ᶠ s in F.test, ∀ P Q, F.thread P s = F.thread Q s → P = Q := by
    simp only [eventually_all]
    intro P Q
    by_contra! hn
    have e := (F.track P).equal (F.track Q) (hn.mono fun _ hs => hs.1) F.base
    rw [initial, initial] at e
    exact hn.exists.choose_spec.2 (Subtype.ext e)
  filter_upwards [h] with s hs
  have hi : Function.Injective (F.lift s) := fun _ _ e => hs _ _ (congrArg Subtype.val e)
  exact ⟨hi, (Finite.injective_iff_surjective_of_equiv
    ((basis E).symm.trans (basis s.D))).mp hi⟩

/-- A thread with closed equality relation against each chosen
thread must itself be a chosen one, determined by its initial value. -/
theorem match_thread (p : Thread F) (P : E.deck 5)
    (tor : ∀ s, (5:ℕ) • p s = 0) (init : p F.base = P.1)
    (closed : ∀ Q, (∃ᶠ s in F.test, p s = F.thread Q s) → ∀ s, p s = F.thread Q s) :
    ∀ s, p s = F.thread P s := by
  have : Finite (E.deck 5) := Finite.of_equiv _ (basis E)
  have h : ∀ᶠ s in F.test, ∃ Q, p s = F.thread Q s := by
    filter_upwards [F.bijective] with s hs
    obtain ⟨Q,e⟩ := hs.surjective ⟨p s, tor s⟩
    exact ⟨Q, (congrArg Subtype.val e).symm⟩
  obtain ⟨Q,hQ⟩ := frequently_exists.mp h.frequently
  have e := closed Q hQ F.base
  rw [init, initial] at e
  exact (show Q = P from Subtype.ext e.symm) ▸ closed Q hQ

theorem thread_add (P Q : E.deck 5) :
    ∀ s, F.thread P s + F.thread Q s = F.thread (P+Q) s := by
  apply F.match_thread (fun s => F.thread P s + F.thread Q s)
  · intro s
    rw [smul_add, (F.track P).tor, (F.track Q).tor, add_zero]
  · rw [initial, initial]; rfl
  · exact fun R => (F.track P).add (F.track Q) (F.track R)

theorem thread_gal (g : Gℚ) (P Q : E.deck 5) (e : E.act g P.1 = Q.1) :
    ∀ s, s.D.act g (F.thread P s) = F.thread Q s := by
  have h := (F.track P).conjugate g
  apply F.match_thread _ _ h.tor
  · rw [initial]; exact e
  · exact fun _ => h.equal (F.track _)

theorem congruence : ∀ᶠ s in F.test, Congruent E.ec s.D.ec fifth := by
  filter_upwards [F.bijective] with s hs
  let f : E.deck 5 ≃+ s.D.deck 5 := {
    __ := Equiv.ofBijective _ hs
    map_add' P Q := Subtype.ext (F.thread_add P Q s).symm
  }
  exact Brief.congruent f fun g x y h => (F.thread_gal g x y h.symm s).symm

theorem big : ∀ᶠ s in F.test, Big s.D.ec third := by
  filter_upwards [tendsto_t.eventually F.ready.specialize] with s hs
  simp only [s.a, s.b] at hs
  by_contra n
  rcases small_of_not_big n with ⟨x,h⟩|⟨u,v,h⟩
  · exact (hs x).2 h
  · exact (hs _).1 h.cube

open Topology

theorem close (q : Nat.Primes) (p : ℚ[X]) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in F.test, ‖((p.eval 0 : ℚ) : ℚ_[q]) - (p.eval s.t : ℚ)‖ < ε := by
  let f := Rat.castHom ℚ_[q]
  have ht : Tendsto (fun s => f s.t) F.test (𝓝 (f 0)) := by
    rw [map_zero]
    exact (Hit.sample_padic _).comp tendsto_t
  have h := ((p.map f).continuous.tendsto (f 0)).comp ht
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with s hs
  change ‖f _ - f _‖ < _
  rw [Hit.apply_eval, Hit.apply_eval, ← dist_eq_norm, dist_comm]
  exact hs

end Trip

theorem switch (E : Brief ℚ) (S : Finset Nat.Primes) (ε : Nat.Primes → ℝ)
    (h : ∀ q ∈ S, 0 < ε q) :
    ∃ D : Brief ℚ, Congruent E.ec D.ec fifth ∧ Big D.ec third ∧
      ∀ q ∈ S, ‖(E.a : ℚ_[q]) - D.a‖ < ε q ∧ ‖(E.b : ℚ_[q]) - D.b‖ < ε q := by
  obtain ⟨F⟩ := trip E
  have hc : ∀ᶠ s in F.test, ∀ q ∈ S,
      ‖(E.a : ℚ_[q]) - s.D.a‖ < ε q ∧ ‖(E.b : ℚ_[q]) - s.D.b‖ < ε q := by
    rw [eventually_all_finset]
    intro q hq
    filter_upwards [F.close q F.A _ (h q hq), F.close q F.B _ (h q hq)] with s ha hb
    rw [F.a, s.a] at ha
    rw [F.b, s.b] at hb
    exact ⟨ha,hb⟩
  obtain ⟨s,hs⟩ := (F.congruence.and (F.big.and hc)).exists
  exact ⟨_,hs⟩

end BSD.Modular.Switch.Turn

end OAI.NumberTheory.BirchSwinnertonDyer
