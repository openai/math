module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.WittListen

/-!
# Projection on ordinary Witt vectors

Over a band algebra we can define the projection directly using ghost
coordinates. On ordinary coordinates it preserves integrality by the
triangular rule: express any integral vector as a Witt sum of
Teichmüller vectors each supported on one cell, plus a Verschiebung.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open WittVector

variable {p : Nat.Primes}

section
variable {R S : Type*} [CommRing R] [CommRing S]
  {x y : WittVector p R} {k : ℕ}

lemma ghost_map (f : R →+* S) (x : WittVector p R) (n : ℕ) :
    ghostComponent n (map f x) = f (ghostComponent n x) := by
  simp [ghostComponent_apply, aeval_wittPolynomial]

lemma wcoeff_succ (a : R) (x : WittVector p R) (n : ℕ) :
    (teichmuller p a + verschiebung x).coeff (n+1) = x.coeff n := by
  rw [coeff_add_of_disjoint, teichmuller_coeff_pos _ _ _ (by omega), zero_add,
    verschiebung_coeff_succ]
  rintro (_|i)
  · exact .inr (verschiebung_coeff_zero x)
  · exact .inl (teichmuller_coeff_pos _ _ _ (by omega))

lemma wcons (x : WittVector p R) :
    ∃ y, x = teichmuller p (x.coeff 0) + verschiebung y := by
  refine ⟨WittVector.mk p (fun i => x.coeff (i+1)), WittVector.ext ?_⟩
  rintro (_|i)
  · rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
  · rw [wcoeff_succ]; rfl

lemma exists_verschiebung (h : x.coeff 0 = 0) : ∃ y, verschiebung y = x := by
  obtain ⟨y,e⟩ := wcons x
  exact ⟨y,by simpa [h] using e.symm⟩

def WQuiet (k : ℕ) (x : WittVector p R) : Prop :=
  ∀ i < k, x.coeff i = 0

lemma wQuiet_sub : WQuiet k (x-y) ↔ ∀ i < k, x.coeff i = y.coeff i :=
  le_coeff_eq_iff_le_sub_coeff_eq_zero.symm

lemma wQuiet_truncate : WQuiet k x ↔ truncate k x = 0 := by
  constructor
  · exact fun h => TruncatedWittVector.ext (fun i => by simpa using h i i.isLt)
  · intro h i hi
    simpa using congrArg (TruncatedWittVector.coeff ⟨i,hi⟩) h

lemma wQuiet_verschiebung : WQuiet (k+1) (verschiebung x) ↔ WQuiet k x := by
  constructor
  · exact fun h i hi => by rw [← verschiebung_coeff_succ]; exact h _ (by omega)
  · rintro h (_|i) hi
    · exact verschiebung_coeff_zero x
    · rw [verschiebung_coeff_succ]; exact h i (by omega)

namespace WQuiet

lemma mono (h : WQuiet k x) {i : ℕ} (le : i ≤ k) : WQuiet i x :=
  fun j hj => h j (hj.trans_le le)

@[simp] lemma zero : WQuiet k (0 : WittVector p R) := by simp [wQuiet_truncate]
@[simp] lemma zero_left : WQuiet 0 x := by simp [WQuiet]

lemma add (h : WQuiet k x) (g : WQuiet k y) : WQuiet k (x+y) := by
  rw [wQuiet_truncate, map_add, wQuiet_truncate.mp h, wQuiet_truncate.mp g, zero_add]

lemma neg (h : WQuiet k x) : WQuiet k (-x) := by
  rw [wQuiet_truncate, map_neg, wQuiet_truncate.mp h, neg_zero]

lemma sub (h : WQuiet k x) (g : WQuiet k y) : WQuiet k (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → WittVector p R} (h : ∀ i ∈ s, WQuiet k (f i)) :
    WQuiet k (∑ i ∈ s, f i) := by
  rw [wQuiet_truncate, map_sum]
  exact Finset.sum_eq_zero fun i hi => wQuiet_truncate.mp (h i hi)

lemma coeff_add (h : WQuiet k y) (x : WittVector p R) :
    (x+y).coeff k = x.coeff k + y.coeff k := by
  induction k generalizing x y with
  | zero => exact add_coeff_zero ..
  | succ k ih =>
    obtain ⟨y,rfl⟩ := exists_verschiebung (h 0 (by omega))
    obtain ⟨x',hx⟩ := wcons x
    conv_lhs => rw [hx, add_assoc, ← map_add, wcoeff_succ]
    conv_rhs => rw [hx, wcoeff_succ, verschiebung_coeff_succ]
    exact ih (wQuiet_verschiebung.mp h) x'

lemma coeff_of_sub (h : WQuiet k (x-y)) :
    (x-y).coeff k = x.coeff k - y.coeff k :=
  (eq_sub_iff_add_eq').mpr (by simpa using (h.coeff_add y).symm)

end WQuiet
end

namespace BandAlg

variable (A : BandAlg (CPlus p)) (P : Page) (U V : Cell)

lemma bijective_ghost :
    Function.Bijective (ghostMap : WittVector p A → ℕ → A) :=
  letI : Invertible (p : A) := WPrime.isUnit_p.invertible
  ghostMap.bijective_of_invertible ..

lemma wext {x y : WittVector p A} (h : ∀ i, ghostComponent i x = ghostComponent i y) :
    x = y :=
  A.bijective_ghost.injective (funext h)

lemma proj_ghost_exists (x : WittVector p A) :
    ∃ y : WittVector p A, ∀ i, ghostComponent i y =
      A.pr.proj P (U.dilate ((p:ℝ)^i)) (ghostComponent i x) := by
  obtain ⟨y,hy⟩ := A.bijective_ghost.surjective
    (fun i => A.pr.proj P (U.dilate ((p:ℝ)^i)) (ghostComponent i x))
  exact ⟨y, congrFun hy⟩

def wPrism : Prism (WittVector p A) :=
  A.pr.induce ghostComponent (fun _ _ => A.wext) (fun i => (p:ℝ)^i)
    (fun i => pow_pos (Ink.p_pos _) i)
    (fun P U x => (A.proj_ghost_exists P U x).choose)
    (fun i P U x => (A.proj_ghost_exists P U x).choose_spec i)

def wProj : WittVector p A →+ WittVector p A := A.wPrism.proj P U

lemma ghost_wProj (x : WittVector p A) (i : ℕ) :
    ghostComponent i (A.wProj P U x) =
      A.pr.proj P (U.dilate ((p:ℝ)^i)) (ghostComponent i x) :=
  (A.proj_ghost_exists P U x).choose_spec i

lemma wProj_proj (x : WittVector p A) :
    A.wProj P U (A.wProj P V x) = A.wProj P (U ⊓ V) x :=
  A.wPrism.proj_proj P U V x

lemma wProj_mono {U V : Cell} (h : U ≤ V) (x : WittVector p A) :
    A.wProj P U (A.wProj P V x) = A.wProj P U x := by
  rw [wProj_proj, inf_eq_left.mpr h]

lemma wProj_verschiebung (x : WittVector p A) :
    A.wProj P U (verschiebung x) =
      verschiebung (A.wProj P (U.dilate p) x) := by
  apply A.wext
  rintro (_|i)
  · rw [ghost_wProj, ghostComponent_zero_verschiebung, ghostComponent_zero_verschiebung, map_zero]
  · rw [ghost_wProj, ghostComponent_verschiebung, ghostComponent_verschiebung, ghost_wProj,
      pow_succ, Cell.dilate_mul, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

lemma frobenius_wProj (x : WittVector p A) :
    WittVector.frobenius (A.wProj P U x) =
      A.wProj P (U.dilate p) (WittVector.frobenius x) := by
  apply A.wext; intro i
  rw [ghostComponent_frobenius, ghost_wProj, ghost_wProj, ghostComponent_frobenius,
    pow_succ, Cell.dilate_mul]

lemma wProj_teich {a : A} (h : A.pr.proj P U a = a) :
    A.wProj P U (teichmuller p a) = teichmuller p a := by
  apply A.wext; intro i
  rw [ghost_wProj, ghostComponent_teichmuller]
  simpa using A.pr.proj_dilate_pow h (pow_pos p.2.pos i)

lemma wProj_coeff_zero (x : WittVector p A) :
    (A.wProj P U x).coeff 0 = A.pr.proj P U (x.coeff 0) := by
  simpa [ghostComponent_apply, aeval_wittPolynomial] using A.ghost_wProj P U x 0

lemma support_coeff {x : WittVector p A} (h : A.wProj P U x = x) (i : ℕ) :
    A.pr.proj P (U.dilate ((p:ℝ)^i)) (x.coeff i) = x.coeff i := by
  induction i generalizing U x with
  | zero => rw [pow_zero, Cell.dilate_one, ← wProj_coeff_zero, h]
  | succ i ih =>
    obtain ⟨y,hy⟩ := wcons x
    have h0 : A.pr.proj P U (x.coeff 0) = _ := (A.wProj_coeff_zero P U x).symm.trans
      (congrArg (fun z => z.coeff 0) h)
    rw [hy, map_add, A.wProj_teich P U h0, wProj_verschiebung, add_right_inj] at h
    rw [hy, wcoeff_succ, pow_succ, Cell.dilate_mul]
    exact ih _ (verschiebung_injective _ _ h)

lemma wProj_support (x : WittVector p A) (i : ℕ) :
    A.pr.proj P (U.dilate ((p:ℝ)^i)) ((A.wProj P U x).coeff i) =
      (A.wProj P U x).coeff i :=
  A.support_coeff P U (A.wProj_mono P le_rfl x) i

end BandAlg

variable {A : BandAlg (CPlus p)}

namespace WQuiet
variable {k : ℕ} {x : WittVector p A}

lemma coeff_proj (h : WQuiet k x) (P : Page) (U : Cell) :
    (A.wProj P U x).coeff k = A.pr.proj P (U.dilate ((p:ℝ)^k)) (x.coeff k) := by
  induction k generalizing x U with
  | zero => simp [A.wProj_coeff_zero]
  | succ k ih =>
    obtain ⟨y,rfl⟩ := exists_verschiebung (h 0 (by omega))
    rw [A.wProj_verschiebung, verschiebung_coeff_succ, verschiebung_coeff_succ, pow_succ,
      Cell.dilate_mul]
    exact ih (wQuiet_verschiebung.mp h) _

lemma proj (h : WQuiet k x) (P : Page) (U : Cell) : WQuiet k (A.wProj P U x) := by
  intro i hi
  rw [(h.mono hi.le).coeff_proj, h i hi, map_zero]

end WQuiet

namespace BandAlg

variable (A) (P : Page) (U : Cell)

lemma norm_wProj_coeff {x : WittVector p (BallRing A)} {k : ℕ}
    (h : map (Ideal.Quotient.mk (Ideal.span {(p : BallRing A)^k})) x = 0) (i : ℕ) :
    ‖(A.wProj P U (map (ballRing A).subtype x)).coeff i‖ ≤ (p:ℝ)⁻¹ ^ k := by
  let Q := Ideal.Quotient.mk (Ideal.span {(p : BallRing A)^k})
  have zero (a) : Q a = 0 ↔ ‖(a : A)‖ ≤ (p:ℝ)⁻¹ ^ k := by
    unfold Q; rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, BallRing.p_pow_dvd]; rfl
  have base (z) (hz : map Q (z : WittVector p _) = 0) : ‖(z.coeff 0 : A)‖ ≤ (p:ℝ)⁻¹ ^ k := by
    rw [← zero, ← map_coeff, hz, zero_coeff]
  induction i generalizing x U with
  | zero =>
    rw [wProj_coeff_zero, map_coeff]
    exact (A.proj_norm_le ..).trans (base x h)
  | succ i ih =>
    obtain ⟨s,hs,hu⟩ := U.exists_tiles_mem
    let a (V : Cell) : BallRing A :=
      ⟨A.pr.proj P V (x.coeff 0), (A.proj_norm_le ..).trans (x.coeff 0).prop⟩
    let f V := teichmuller (p:ℕ) (a V)
    have h0 : (x - ∑ V ∈ s, f V).coeff 0 = 0 := by
      change constantCoeff (x - _) = _
      rw [map_sub, map_sum, sub_eq_zero]
      apply (ballRing A).subtype_injective
      rw [map_sum]
      simpa only [A.pr.proj_top] using! (A.pr.proj_tiling P hs ↑(x.coeff 0)).symm
    obtain ⟨y,hy⟩ := exists_verschiebung h0
    have gy : map Q y = 0 := by
      have gz (V) : Q (a V) = 0 := (zero _).mpr ((A.proj_norm_le ..).trans (base x h))
      apply verschiebung_injective
      rw [← map_verschiebung, hy, map_sub, map_sum]
      change map Q x = 0 at h
      simp [h, f, gz]
    have fixed (V) : A.wProj P V (map (ballRing A).subtype (f V)) = map (ballRing A).subtype (f V) := by
      rw [show f V = teichmuller _ _ from rfl, map_teichmuller]
      exact A.wProj_teich P V (A.pr.proj_idem ..)
    rw [(eq_sub_iff_add_eq'.mp hy).symm, map_add, map_add, map_sum, map_sum,
      Finset.sum_eq_single_of_mem U hu]
    · rw [fixed, map_verschiebung, wProj_verschiebung, show f U = teichmuller _ _ from rfl,
        map_teichmuller, wcoeff_succ]
      exact ih _ gy
    · intro V hv ne
      rw [← fixed V]
      exact A.wPrism.proj_disjoint (hs.disjoint hu hv ne.symm) P _

lemma exists_wProj_ball (x : WittVector p (BallRing A)) :
    ∃ y : WittVector p (BallRing A),
      map (ballRing A).subtype y = A.wProj P U (map (ballRing A).subtype x) := by
  let z := A.wProj P U (map (ballRing A).subtype x)
  have hz (i) : ‖z.coeff i‖ ≤ 1 := by
    rw [← pow_zero (p:ℝ)⁻¹]
    apply A.norm_wProj_coeff
    exact WittVector.ext (fun i => by rw [map_coeff, zero_coeff,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_zero]; exact one_dvd _)
  exact ⟨WittVector.mk p (fun i => ⟨z.coeff i, hz i⟩), WittVector.ext (fun i => rfl)⟩

def wbProj (x : WittVector p (BallRing A)) : WittVector p (BallRing A) :=
  (A.exists_wProj_ball P U x).choose

lemma map_wbProj (x : WittVector p (BallRing A)) :
    map (ballRing A).subtype (A.wbProj P U x) = A.wProj P U (map (ballRing A).subtype x) :=
  (A.exists_wProj_ball P U x).choose_spec

lemma wbProj_sub (x y : WittVector p (BallRing A)) :
    A.wbProj P U (x-y) = A.wbProj P U x - A.wbProj P U y := by
  apply map_injective _ (ballRing A).subtype_injective
  rw [map_wbProj, map_sub, map_sub, map_sub, map_wbProj, map_wbProj]

lemma frobenius_wbProj (x : WittVector p (BallRing A)) :
    WittVector.frobenius (A.wbProj P U x) =
      A.wbProj P (U.dilate p) (WittVector.frobenius x) := by
  apply map_injective _ (ballRing A).subtype_injective
  rw [(frobenius_isPoly p).map, map_wbProj, map_wbProj, (frobenius_isPoly p).map,
    frobenius_wProj]

lemma wbProj_residue {x y : WittVector p (BallRing A)}
    (h : map (Ideal.Quotient.mk (Ideal.span {(p : BallRing A)})) x =
      map (Ideal.Quotient.mk _) y) :
    map (Ideal.Quotient.mk (Ideal.span {(p : BallRing A)})) (A.wbProj P U x) =
      map (Ideal.Quotient.mk _) (A.wbProj P U y) := by
  rw [← sub_eq_zero, ← map_sub, ← wbProj_sub]
  apply WittVector.ext
  intro i
  rw [map_coeff, zero_coeff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    ← pow_one (p : BallRing A), BallRing.p_pow_dvd]
  change ‖(ballRing A).subtype _‖ ≤ _
  rw [← map_coeff, map_wbProj]
  exact A.norm_wProj_coeff _ _ (by rw [pow_one, map_sub, h, sub_self]) i

end BandAlg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
