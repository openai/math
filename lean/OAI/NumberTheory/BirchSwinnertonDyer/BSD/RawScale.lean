module
-- Adapted from [SpotCheck](P4/WX/SpotCheck.lean).
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label

/-!
# Denominators of a rationalized inverse

The spot-check principle. Membership after localization
away from a set of primes. Also: if integral family is good
after rationalizing, it's good already.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 Log P3.Vol

namespace P2.Realization

variable (R : Realization)

/-- Single-entry division. -/
lemma divide_iAQ (x : R.A) (n : ℕ) (hn : n ≠ 0)
    (h : R.reduce n x = 0) (z : R.AQ) (e : R.W.aAQ x = n • z) :
    z ∈ R.W.iAQ := by
  have h0 : R.red (dvd_zero n) (R.reduce 0 x) = 0 := (R.red_reduce ..).trans h
  obtain ⟨y,hy⟩ := R.red_divide (mul_zero n).symm hn _ h0
  rw [R.red_rfl, R.reduce_zero] at hy
  refine R.W.mem_iAQ_arch.mpr ⟨y,?_⟩

  let f := (n : ℚ)⁻¹ • 𝟙 R.W.arch
  have hf : n • f.hom = 𝟙 _ := by
    rw [← Ban.nsmul_hom, ← Nat.cast_smul_eq_nsmul ℚ]
    simp [f, ← mul_smul, hn]
  have mono := mono_of_mono_fac (show (n • 𝟙 _) ≫ f.hom = 𝟙 _ from by simpa)
  unfold Lat.HasDisc
  rw [← cancel_mono (n • 𝟙 _)]
  simp only [Preadditive.comp_nsmul, Category.comp_id]
  rw [← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul]

  change (n • y).coeHom ≫ _ = _ ≫ (n • R.W.archAQ z).coeHom.hom
  rw [hy, ← map_nsmul, ← e]
  exact Lat.discAct_incl _ _ _

private lemma smatrix {T : Type*} [Ring T] {X Y : Raw T} (f : X ⟶ Y) (d : ℕ) (i j) :
    (d • f).matrix i j = d • f.matrix i j := by
  induction d with
  | zero => simp
  | succ d ih => simp [succ_nsmul, ih, add_mul]


abbrev extend : Raw R.A ⥤ Raw R.AQ := Raw.baseChange R.W.aAQ

def Factors (S : Set Nat.Primes) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : Nat.Primes, p.val ∣ n → p ∈ S

def Den (S : Set Nat.Primes) {X Y : Raw R.A} (g : R.extend.obj X ⟶ R.extend.obj Y) : Prop :=
  ∃ d, Factors S d ∧ ∃ u, R.extend.map u = d • g

private lemma local_test {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (x : G)
    (S : Set Nat.Primes) (n : ℕ) (hn : 0 < n) (h : n • x ∈ H)
    (hi : ∀ p ∉ S, ∃ k : ℕ, ¬ p.val ∣ k ∧ k • x ∈ H) :
    ∃ d, Factors S d ∧ d • x ∈ H := by
  have dvd (m : ℕ) (hm : m • x ∈ H) : addOrderOf (x : G ⧸ H) ∣ m :=
    addOrderOf_dvd_of_nsmul_eq_zero ((QuotientAddGroup.eq_zero_iff _).mpr hm)
  refine ⟨_, ⟨Nat.pos_of_dvd_of_pos (dvd n h) hn, fun p hp => ?_⟩,
    (QuotientAddGroup.eq_zero_iff _).mp (addOrderOf_nsmul_eq_zero (x : G ⧸ H))⟩
  by_contra ne
  obtain ⟨m,hp',hm⟩ := hi p ne
  exact hp' (hp.trans (dvd m hm))

lemma den_scale (S : Set Nat.Primes) (n : ℕ) {X Y Z : Raw R.A}
    (g : (Raw.baseChange R.W.aAQ).obj X ⟶ (Raw.baseChange R.W.aAQ).obj Y)
    (f : Y ⟶ Z)
    (hm : ∀ p ∉ S, ∀ (k : ℕ),
      CatCenter.Invertible n ((Raw.baseChange (R.reduce (p.val ^ k))).map f))
    (h : X ⟶ Z)
    (e : g ≫ (Raw.baseChange R.W.aAQ).map f = (Raw.baseChange R.W.aAQ).map h) :
    R.Den S (n • g) := by
  have := Raw.faithful_baseChange _ R.W.aAQ_injective
  obtain ⟨d, hd, cd⟩ := RatSpan.cleared_family
    (f := fun t : _ × _ => g.matrix t.1 t.2) (fun _ => R.W.clears_iAQ _)
  obtain ⟨u, eu⟩ := Columns.lift_hom R.W.aAQ (d • g) (fun i j => by
    rw [smatrix]
    exact R.W.mem_iAQ_iff.mp (cd (i,j)))
  refine local_test R.extend.mapAddHom.range _ _ d hd
    ⟨n • u, show R.extend.map (n • u) = _ by
      rw [Functor.map_nsmul, eu, smul_comm n]⟩ fun p hp => ?_
  obtain ⟨k,c,prime,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' _ p.prop.ne_one
  refine ⟨c, prime, Columns.lift_hom _ _ fun i j => R.W.mem_iAQ_iff.mp ?_⟩
  refine R.divide_iAQ ((n • u).matrix i j) (p.val ^ k)
    (pow_ne_zero _ p.prop.ne_zero) ?_ _ ?_
  · let F := Raw.baseChange (R.reduce (p.val ^ k))
    have cp : u ≫ f = (p.val ^ k * c) • h := by
      apply (Raw.baseChange R.W.aAQ).map_injective
      rw [Functor.map_comp, eu, Preadditive.nsmul_comp, e, Functor.map_nsmul]
    have z : F.map u ≫ F.map f = 0 := by
      rw [← Functor.map_comp, cp, mul_smul, Functor.map_nsmul]
      apply Proj.Hom.ext_matrix
      ext
      rw [smatrix, nsmul_eq_mul, R.Wmod_end_char, zero_mul]
      rfl
    obtain ⟨_, l, _⟩ := hm p hp k
    rw [CatCenter.app_natCast] at l
    have : F.map (n • u) = 0 := by
      rw [F.map_nsmul, ← Category.comp_id (F.map u), ← Preadditive.comp_nsmul, ← l,
          ← Category.assoc, z, Limits.zero_comp]
    exact congrArg (fun t => t.matrix i j) this
  · rw [← smatrix, ← mul_smul, smul_comm _ n, ← eu, ← Functor.map_nsmul]
    rfl

/-- If g rational descends after composing with f, and f admits
n-scaled inverses modulo every prime power, then n•g descends. -/
lemma raw_scale (n : ℕ) {X Y Z : Raw R.A}
    (g : (Raw.baseChange R.W.aAQ).obj X ⟶ (Raw.baseChange R.W.aAQ).obj Y)
    (f : Y ⟶ Z)
    (hm : ∀ (p : Nat.Primes) (k : ℕ),
      CatCenter.Invertible n ((Raw.baseChange (R.reduce (p.val ^ k))).map f))
    (h : X ⟶ Z)
    (e : g ≫ (Raw.baseChange R.W.aAQ).map f = (Raw.baseChange R.W.aAQ).map h) :
    ∃ a, (Raw.baseChange R.W.aAQ).map a = n • g := by
  obtain ⟨d, ⟨_, hd⟩, u, hu⟩ := R.den_scale ∅ n g f (fun p _ => hm p) h e
  have : d = 1 := by
    by_contra ne
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
    exact hd ⟨p,hp⟩ dvd
  exact ⟨u, by simpa [this] using hu⟩

end P2.Realization

namespace P4.Sep

variable {α : Type} {b : Budget α}

section
variable {T T' : Type*} [Ring T] [Ring T'] {L : Plot T} {L' : Plot T'}
  {S : α → Subring T} {S' : α → Subring T'} {x y : VP L b S}
  (f : x ⟶ y)

lemma good_after (F : PlotHom L L') (hs : ∀ i, ∀ t ∈ S i, F.f t ∈ S' i)
    (u : (F.vp hs).obj y ⟶ (F.vp hs).obj x)
    {v : ∀ i, y.raw i ⟶ x.raw i}
    (hv : ∀ i, (Raw.baseChange F.f).map (v i) = u.raw i)
    {p q} (hp : y.Licensed p) (hq : x.Licensed q) :
    L'.Good b (fun i => (present p q v i).map F.f) := by
  refine (u.good (F.licensed hs hp) (F.licensed hs hq)).congr fun i => ?_
  simpa only [hv] using! Presentation.encode_baseChange F.f (p i) (q i) (v i)

/-- Inverse Good after base change. -/
lemma good_map_reverse (F : PlotHom L L') (hs : ∀ i, ∀ t ∈ S i, F.f t ∈ S' i)
    (h : IsIso ((F.vp hs).map f))
    {v : ∀ i, y.raw i ⟶ x.raw i} (e : ∀ i, f.raw i ≫ v i = 𝟙 _)
    {p q} (hp : y.Licensed p) (hq : x.Licensed q) :
    L'.Good b (fun i => (present p q v i).map F.f) := by
  obtain ⟨⟨u,_,r⟩⟩ := h
  refine good_after F hs u (fun i => ?_) hp hq
  have hi : u.raw i ≫ (Raw.baseChange F.f).map (f.raw i) = 𝟙 _ :=
    congrArg (·.raw i) r
  have hv : (Raw.baseChange F.f).map (v i) = u.raw i := by
    erw [← Category.id_comp ((Raw.baseChange F.f).map (v i)), ← hi, Category.assoc,
      ← Functor.map_comp, e, CategoryTheory.Functor.map_id, Category.comp_id]
  exact hv

end
end P4.Sep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
