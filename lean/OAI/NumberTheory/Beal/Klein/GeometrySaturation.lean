module
public import OAI.NumberTheory.Beal.Klein.GeometryCanonical

/-!
## The mod-p saturation test

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Vec Mat
variable {L X : Mat ℝ} {p : ℕ}

private lemma residue_decomp (hp : 0 < p) (v : ℤ) :
    ∃ (r : ℕ) (q : ℤ), r < p ∧ (v:ℝ) = r + (p:ℝ) * q := by
  let r := (v % (p:ℤ)).toNat
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hr : (r:ℤ) = v % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  refine ⟨r, v / (p:ℤ), ?_, ?_⟩
  · have h : (r:ℤ) < p := by rw [hr]; exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  · have h : v = r + (p:ℤ) * (v / (p:ℤ)) := by rw [hr, Int.emod_add_mul_ediv]
    exact_mod_cast h

private lemma gamma_neg (hL : Ready L) {x} (hx : Gamma L x) : Gamma L (-x) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_scale, Vec.one_scale] using gamma_scale hL hx (-1)

/-- If X is blocked and a vector of Gamma is in the lattice after
multiplying by p, it was already in the lattice (of X). -/
lemma saturate (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {x} (hx : Gamma L x)
    (h : InL X (x.scale (p:ℝ))) : InL X x := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨v, hv⟩ := h
  obtain ⟨a,f,ha,ea⟩ := residue_decomp hp v.x
  obtain ⟨b,g,hhb,eb⟩ := residue_decomp hp v.y
  obtain ⟨c,k,hc,ec⟩ := residue_decomp hp v.z
  let w : Vec ℤ := ⟨f,g,k⟩
  have e : v.cast = (⟨a,b,c⟩ : Vec ℝ) + w.cast.scale (p:ℝ) := Vec.ext ea eb ec
  rw [e, mulVec_add, mulVec_scale] at hv
  have eq : (X.mulVec ⟨a,b,c⟩).scale (p:ℝ)⁻¹ + X.mulVec w.cast = x := by
    have h' := congrArg (Vec.scale (p:ℝ)⁻¹) hv
    simpa only [Vec.scale_add, Vec.scale_scale, inv_mul_cancel₀ hp', Vec.one_scale] using h'
  obtain ⟨rfl,rfl,rfl⟩ := hb a b c ha hhb hc (by
    rw [eq_sub_iff_add_eq.mpr eq, sub_eq_add_neg]
    exact (gamma_add hL hx (gamma_neg hL (gamma_comb hL hX w))).2)
  simp only [Nat.cast_zero] at eq
  change (X.mulVec 0).scale _ + _ = x at eq
  exact ⟨w, by simpa using eq⟩

/-- The X-lattice contains m times Gamma. -/
private def Covers (L X : Mat ℝ) (m : ℤ) : Prop :=
  ∀ x, Gamma L x → InL X (x.scale (m:ℝ))

private lemma covers_basic (hL : Ready L) (hX : X.Cols (Gamma L)) {d n : ℤ}
    (h : X.vol * d = n) : Covers L X (108*n) := by
  intro x hx
  have hx' := gamma_coord hL hX (gamma_scale hL hx d)
  rwa [Int.cast_mul, Int.cast_ofNat, ← h, ← mul_assoc, ← Vec.scale_scale]

private lemma peel (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {m : ℤ}
    (h : Covers L X ((p:ℤ)*m)) : Covers L X m := by
  intro x hx
  apply saturate hL hX hp hb (gamma_scale hL hx m)
  rw [Vec.scale_scale, ← Int.cast_natCast (R := ℝ) p, ← Int.cast_mul]
  exact h x hx

private lemma basis (hL : Ready L) {m d n : ℤ} (h : Covers L X m)
    (hv : X.vol * d = n) :
    ∃ U : Mat ℤ, X * U.cast = L.scale (m:ℝ) ∧ n * U.det = m^3 * d := by
  obtain ⟨ga,gb,gc⟩ := gamma_cols hL
  obtain ⟨a,ea⟩ := h _ ga
  obtain ⟨b,eb⟩ := h _ gb
  obtain ⟨c,ec⟩ := h _ gc
  let U : Mat ℤ := ⟨a,b,c⟩
  have e : X * U.cast = L.scale (m:ℝ) := Mat.ext ea eb ec
  refine ⟨U,e,?_⟩
  have e' : (n:ℝ) * U.det = (m:ℝ)^3 * d := by
    rw [← hv, mul_right_comm, ← vol_mul_int, e, vol_scale, hL.vol, mul_one]
  exact_mod_cast e'

/-- If X is blocked at p, its volume cannot have positive p-order. -/
lemma obstruction {n d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hp : p.Prime) (hb : Blocked X p)
    (hv : X.vol * d = n) (hn : n ≠ 0) (hpn : (p:ℤ) ∣ n) (hpd : ¬(p:ℤ) ∣ d) :
    False := by
  obtain ⟨m, ⟨hm,hc⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {m | m ≠ 0 ∧ Covers L X m}
      ⟨_, mul_ne_zero (by decide) hn, covers_basic hL hX hv⟩
  obtain ⟨U, _, hdet⟩ := basis hL hc hv
  have hdvd : (p:ℤ) ∣ m^3 * d := by rw [← hdet]; exact dvd_mul_of_dvd_left hpn _
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k,rfl⟩ := hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd hdvd).resolve_right hpd)
  exact hmin k ⟨right_ne_zero_of_mul hm, peel hL hX hp.pos hb hc⟩ (denom_step hp hm)

private lemma content_dvd_det (U : Mat ℤ) : (U.a.content : ℤ) ∣ U.det := by
  have h : (U.a.content : ℤ) ∣ U.a.x.gcd U.a.y := by
    exact_mod_cast (Nat.gcd_dvd_left (U.a.x.gcd U.a.y) U.a.z.natAbs)
  have hz : (U.a.content : ℤ) ∣ U.a.z :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  exact dvd_add (dvd_add
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_right ..)) _))
    (dvd_mul_of_dvd_left hz _)

/-- If X is blocked at 2 and 3 with volume 1/d, its lattice contains Gamma.
In particular this gives coordinates of L's first basis vector. -/
lemma coords {d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hv : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d := by
  have hv' : X.vol * d = ((1:ℤ):ℝ) := by simpa using hv
  have hc : Covers L X 1 := by
    iterate 2 apply peel hL hX (by decide) b2
    iterate 3 apply peel hL hX (by decide) b3
    exact covers_basic hL hX hv'
  obtain ⟨U, e, ed⟩ := basis hL hc hv'
  simp only [Int.cast_one, Mat.one_scale] at e
  rw [one_mul, one_pow, one_mul] at ed
  exact ⟨U.a, congrArg Mat.a e, ed ▸ content_dvd_det U⟩

end OAI.NumberTheory.Beal.Klein.Geo
