module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer

/-!
# Reading two-torsion cohomology via a root

Compose with the sign character at that root and invert
multiplicative Kummer. This is functorial, and gives the expected
value on the curve's Kummer classes (by the digit on a half point).
If the curve splits, two such readouts give an isomorphism.
-/

@[expose] public noncomputable section

/-!
## A square root on the doubling cover

With its character under translations by two-torsion, including at
the exceptional evaluation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Star.Two.Root
open Common Common.Cubic

variable {K : Type} [Field K] {V : WeierstrassCurve K} (r s : Root V)

/-- Generic formula for the square root. -/
def radical (P : Point V) : K :=
  ((x P - r.a)^2 - r.d) / (2 * ordinate P)

variable [V.IsElliptic] {P : Point V}

open scoped Classical in
/-- For 2P nonzero, a square root of the value there. -/
def digit (P : Point V) : K :=
  if x (2 • P) = r.a then x P - r.a else r.radical P

variable [CharZero K]

private lemma x_double (h : 2 • P ≠ 0) :
    x (2 • P) = (rhs' V (x P) / (2 * ordinate P))^2 - coeff2 V - 2*x P := by
  let n := rhs' V (x P) / (2 * ordinate P)
  change _ = n^2 - _ - _
  have hn : n * (2 * ordinate P) = rhs' V (x P) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ordinate_ne h))
  have hp := ne_zero_of_dup h
  rw [two_nsmul] at h ⊢
  rw [(tangent (n - V.a₁/2) hp (mt (dup_zero_iff hp).mpr h) ?_).2.1]
  · rw [coeff2]; ring
  · unfold ordinate shear rhs' coeff2 coeff1 at hn
    linear_combination hn

lemma radical_sq (h : 2 • P ≠ 0) : (r.radical P)^2 = x (2 • P) - r.a := by
  have hp := ordinate_sq (ne_zero_of_dup h)
  rw [r.rhs_expand] at hp
  rw [x_double h, r.rhs'_expand, radical]
  rw [show ∀ n : K, n^2 - coeff2 V - 2*x P - r.a =
      n^2 - ((coeff2 V + 3*r.a) + 2*(x P-r.a)) from fun _ => by ring]
  generalize coeff2 V + 3*r.a = b, x P - r.a = u at *
  have := ordinate_ne h
  field_simp
  linear_combination 4 * (b + 2*u) * hp

lemma gap_sq (h : 2 • P ≠ 0) (hx : x (2 • P) = r.a) :
    (x P - r.a)^2 = r.d := by
  have e := r.radical_sq h
  rwa [hx, sub_self, sq_eq_zero_iff, radical, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (by norm_num) (ordinate_ne h)),
    sub_eq_zero] at e

lemma digit_sq (h : 2 • P ≠ 0) :
    (r.digit P)^2 = r.value (2 • P) := by
  rw [value, _root_.ite_eq_right h, digit]
  split
  · exact r.gap_sq h ‹_›
  · exact r.radical_sq h

lemma digit_ne (h : 2 • P ≠ 0) : r.digit P ≠ 0 :=
  fun e => r.value_ne (2 • P) (by rw [← digit_sq r h, e]; simp)

lemma translate (h : 2 • P ≠ 0) :
    x (P + r.point) = r.a + r.d / (x P - r.a) ∧
    ordinate (P + r.point) = -(r.d * ordinate P / (x P - r.a)^2) := by
  have hu := sub_ne_zero.mpr (r.x_ne h)
  let n := ordinate P / (x P - r.a)
  have hn : n * (x P - r.a) = ordinate P := div_mul_cancel₀ _ hu
  obtain ⟨-, hx, hy⟩ := chord (n - V.a₁/2) (ne_zero_of_dup h) r.point_ne_zero
    (by rw [x_point]; exact r.x_ne h) (by
      rw [x_point, y_point]; unfold ordinate shear at *; linear_combination hn)
  have X : x (P + r.point) = r.a + r.d / (x P - r.a) := by
    rw [hx, x_point]
    calc
      _ = n^2 - (coeff2 V + 3*r.a) - (x P - r.a) + r.a := by rw [coeff2]; ring
      _ = _ := by
        rw [add_comm r.a, add_left_inj]
        have hp := ordinate_sq (ne_zero_of_dup h)
        rw [r.rhs_expand] at hp
        unfold n
        field_simp
        linear_combination hp
  refine ⟨X, ?_⟩
  calc
    _ = n * (r.a - x (P + r.point)) := by
      unfold ordinate shear at *
      linear_combination hy + hn
    _ = _ := by rw [X]; unfold n; field_simp; ring

lemma digit_own (h : 2 • P ≠ 0) :
    r.digit (P + r.point) = r.digit P := by
  classical
  have hu := sub_ne_zero.mpr (r.x_ne h)
  obtain ⟨hx,hy⟩ := r.translate h
  rw [digit, digit]
  simp only [smul_add, two_point, add_zero]
  split
  · rw [hx, add_sub_cancel_left, ← r.gap_sq h ‹_›]
    field_simp
  · rw [radical, radical, hx, hy, add_sub_cancel_left]
    have := r.d_ne
    have := ordinate_ne h
    field_simp
    ring

lemma digit_other (h : 2 • P ≠ 0) (hne : r.a ≠ s.a) :
    r.digit (P + s.point) = -r.digit P := by
  classical
  have hu := sub_ne_zero.mpr (s.x_ne h)
  obtain ⟨hx,hy⟩ := s.translate h
  rw [digit, digit]
  simp only [smul_add, two_point, add_zero]
  have hd := r.d_add s hne
  split
  · rw [hx]
    field_simp
    linear_combination r.gap_sq h ‹_› + hd
  · rw [radical, radical, hx, hy, show r.d = (r.a - s.a)^2 - s.d from eq_sub_of_add_eq hd]
    have := s.d_ne
    have := ordinate_ne h
    field_simp
    ring

open scoped Classical in
def sign (Q : Point V) : K := if Q = 0 ∨ Q = r.point then 1 else -1

@[simp] lemma sign_zero : r.sign 0 = 1 := _root_.ite_eq_left (.inl rfl)

@[simp] lemma sign_point : r.sign r.point = 1 := _root_.ite_eq_left (.inr rfl)

lemma sign_eq_one (Q) : r.sign Q = 1 ↔ Q = 0 ∨ Q = r.point := by
  unfold sign
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by norm_num) ‹_›

lemma sign_sq (Q) : (r.sign Q)^2 = 1 := by unfold sign; split <;> norm_num

lemma sign_other (hne : r.a ≠ s.a) : r.sign s.point = -1 := by
  rw [sign, _root_.ite_eq_right]
  simpa [← r.x_eq s.point_ne_zero] using hne.symm

lemma sign_detect (hne : r.a ≠ s.a) (Q) (hr : r.sign Q = 1) (hs : s.sign Q = 1) :
    Q = 0 := by
  rcases (s.sign_eq_one Q).mp hs with h|rfl
  · exact h
  rw [r.sign_other s hne] at hr
  norm_num at hr

lemma digit_add (h : 2 • P ≠ 0) {Q} (hQ : 2 • Q = 0) :
    r.digit (P + Q) = r.sign Q * r.digit P := by
  rcases eq_or_ne Q 0 with rfl|hne
  · simp
  obtain ⟨t, rfl⟩ := exists_point hne hQ
  rcases eq_or_ne r.a t.a with he|he
  · obtain rfl : r = t := Root.ext he
    rw [r.digit_own h, sign_point, one_mul]
  · rw [r.digit_other t h he, r.sign_other t he, neg_one_mul]

lemma sign_add (h : 2 • P ≠ 0) {Q T} (hQ : 2 • Q = 0) (hT : 2 • T = 0) :
    r.sign (Q + T) = r.sign Q * r.sign T := by
  have h' : 2 • (P + Q) ≠ 0 := by rwa [smul_add, hQ, add_zero]
  apply mul_right_cancel₀ (r.digit_ne h)
  rw [← digit_add r h (by rw [smul_add, hQ, hT, add_zero]), ← add_assoc, digit_add r h' hT,
    digit_add r h hQ, ← mul_assoc, mul_comm (r.sign T)]

variable {L : Type} [Field L] {U : WeierstrassCurve L} [U.IsElliptic]
    (i : K →+* L) (e : V.map i = U) (t : Root U)

lemma map_sign [CharZero L] (h : i r.a = t.a) (Q) :
    i (r.sign Q) = t.sign (push i e Q) := by
  classical
  simp [sign, ← r.map_point t i e h, (push_injective i e).eq_iff, apply_ite i]

omit [CharZero K] in
lemma map_digit (h : i r.a = t.a) (Q) :
    i (r.digit Q) = t.digit (push i e Q) := by
  classical
  simp [digit, radical, ← map_nsmul, ← h, apply_ite i,
    i.injective.eq_iff, r.map_d t i e h, map_ofNat]

end BSD.P6.Star.Two.Root

/-! ## Reading -/

namespace BSD.P6.Star.Two
open Common Common.Cubic CRep
open CategoryTheory Function

private theorem bijective_H1 {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {M N P : CRep R G} [DiscreteTopology N] [DiscreteTopology P]
    (f : M ⟶ N) (g : M ⟶ P) (h : Bijective fun x => (f x, g x)) :
    Bijective fun c => (f.H1 c, g.H1 c) := by
  constructor
  · suffices Injective (f.H1.prod g.H1) from this
    rw [injective_iff_map_eq_zero]
    intro c
    obtain ⟨z, rfl⟩ := H1.mk_surjective c
    intro hc
    obtain ⟨a, ha⟩ := (H1.mk_eq_zero_iff (f.Z1 z)).mp (congrArg Prod.fst hc)
    obtain ⟨b, hb⟩ := (H1.mk_eq_zero_iff (g.Z1 z)).mp (congrArg Prod.snd hc)
    obtain ⟨x,hx⟩ := h.surjective (a,b)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    rw [← Hom.Z1_coboundary] at ha hb
    exact (H1.mk_eq_zero_iff _).mpr ⟨x, Z1.ext fun σ =>
      h.injective (Prod.ext (DFunLike.congr_fun ha σ) (DFunLike.congr_fun hb σ))⟩
  · rintro ⟨c,d⟩
    obtain ⟨u, rfl⟩ := H1.mk_surjective c
    obtain ⟨v, rfl⟩ := H1.mk_surjective d
    let e := Equiv.ofBijective _ h
    let w σ := e.symm (u σ, v σ)
    have hf σ : f (w σ) = u σ := congrArg Prod.fst (e.apply_symm_apply _)
    have hg σ : g (w σ) = v σ := congrArg Prod.snd (e.apply_symm_apply _)
    let z : M.Z1 := .mk w
      (continuous_of_discreteTopology.comp (u.continuous.prodMk v.continuous)) (by
        intro σ τ
        apply h.injective
        dsimp only
        rw [map_add, map_add, f.comm, g.comm, hf, hf, hf, hg, hg, hg, u.mul, v.mul])
    exact ⟨H1.mk z, Prod.ext (congrArg H1.mk (Z1.ext hf)) (congrArg H1.mk (Z1.ext hg))⟩

namespace Sq

variable (K : Type) [Field K] [CharZero K]

def kummer : Sq K ≃+ (muRep K 2).H1 := by
  let f := lift (muRep.kummer K 2) (fun x => by
    rw [← map_nsmul, muRep.kummer_eq_zero_iff]
    exact ⟨_, rfl⟩)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c
    obtain ⟨x, rfl⟩ := mk_surjective K c
    exact fun he => (mk_eq_zero _).mpr ((muRep.kummer_eq_zero_iff x).mp he)
  · intro c
    obtain ⟨x, rfl⟩ := muRep.kummer_surjective K 2 c
    exact ⟨mk K x, rfl⟩

lemma kummer_mk (x) : kummer K (mk K x) = muRep.kummer K 2 x := rfl

lemma kummer_map {L : Type} [Field L] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (c) :
    kummer L (map (algebraMap K L) c) =
    mapH1 (GalAbs.restrict i) (muRep.along 2 i) (kummer K c) := by
  obtain ⟨x, rfl⟩ := mk_surjective K c
  exact (muRep.kummer_along i x).symm

end Sq

namespace Root

variable {K : Type} [Field K] {V : WeierstrassCurve K}

abbrev geo (r : Root V) := r.map (algebraMap K (AlgebraicClosure K))

lemma geo_a_gal (r : Root V) (σ : GalAbs K) :
    σ r.geo.a = r.geo.a := σ.commutes _

variable [V.IsElliptic] [CharZero K] (r s : Root V)

include r in
private lemma exists_dup :
    ∃ P : Point (V.map (algebraMap K (AlgebraicClosure K))), 2 • P ≠ 0 := by
  obtain ⟨P,hP⟩ := (grp V).surjective_nsmul (algebraMap K (AlgebraicClosure K)) 2 r.geo.point
  exact ⟨P, fun he => r.geo.point_ne_zero (hP.symm.trans he)⟩

lemma sign_add_geo (x y : (grp V).torsGal 2) :
    r.geo.sign (x+y).val = r.geo.sign x.val * r.geo.sign y.val := by
  obtain ⟨_, h⟩ := exists_dup r
  exact r.geo.sign_add h x.property y.property

/-- Sign character at the root. -/
def character : (grp V).torsGal 2 ⟶ muRep K 2 :=
  Hom.ofAdd {
    toFun x := muRep.mk _ (r.geo.sign_sq x.val)
    map_zero' := muRep.ext r.geo.sign_zero
    map_add' x y := muRep.ext (r.sign_add_geo x y)
  } (fun σ x => muRep.ext
    (r.geo.map_sign _ (map_triangle V σ.toAlgHom.comp_algebraMap) _
      (r.geo_a_gal σ) x.val).symm)
    continuous_of_discreteTopology

lemma character_val (x : (grp V).torsGal 2) :
    muRep.val (r.character x) = r.geo.sign x.val := rfl

lemma tors_card : Nat.card ((grp V).torsGal 2) = 4 := by
  change Nat.card (ntors ((grp V).pt (algebraMap K (AlgebraicClosure K))) 2) = _
  rw [GS.card_ntors, Cubic.dim]
  decide

lemma chars_bijective (h : r.a ≠ s.a) :
    Bijective fun x => (r.character x, s.character x) := by
  rw [Nat.bijective_iff_injective_and_card, Nat.card_prod, muRep.card, tors_card]
  refine ⟨?_, rfl⟩
  change Injective (r.character.hom.prod s.character.hom)
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Subtype.ext (r.geo.sign_detect s.geo ((algebraMap _ _).injective.ne h) x.val
    (congrArg (muRep.val ∘ Prod.fst) hx) (congrArg (muRep.val ∘ Prod.snd) hx))

lemma split_card_ntors (h : r.a ≠ s.a) :
    Nat.card (ntors (Point V) 2) = 4 := by
  have mu (σ : GalAbs K) (z : muRep K 2) : (muRep K 2).ρ σ z = z := by
    apply muRep.ext
    rw [muRep.val_ρ]
    rcases sq_eq_one_iff.mp (muRep.pow_val z) with e|e <;> simp [e]
  have trivial (x : (grp V).torsGal 2) (σ : GalAbs K) :
      ((grp V).torsGal 2).ρ σ x = x := by
    apply (r.chars_bijective s h).injective
    simp only [r.character.comm, s.character.comm, mu]
  rw [← tors_card (V := V)]
  change Nat.card (ntors ((grp V).pts K) 2) = _
  refine Nat.card_congr (Equiv.ofBijective (ntors.map 2 (grp V).galPoint) ⟨?_,?_⟩)
  · intro x y he
    exact Subtype.ext ((grp V).galPoint_injective (congrArg Subtype.val he))
  · intro x
    obtain ⟨P,hP⟩ := (grp V).galPoint_surj x.val
      (fun σ => congrArg Subtype.val (trivial x σ))
    refine ⟨⟨P, ntors.mem_iff.mpr ((grp V).galPoint_injective ?_)⟩, Subtype.ext hP⟩
    rw [map_nsmul, hP, map_zero]
    exact x.property

/-- Read a square class at a root. -/
def read : Classes (ec V).toAV →+ Sq K :=
  (Sq.kummer K).symm.toAddMonoidHom.comp r.character.H1.toAddMonoidHom

lemma kummer_read (c) : Sq.kummer K (r.read c) = r.character.H1 c :=
  (Sq.kummer K).apply_symm_apply _

def readPair : Classes (ec V).toAV →+ Sq K × Sq K :=
  r.read.prod s.read

lemma readPair_bijective (h : r.a ≠ s.a) :
    Bijective (r.readPair s) :=
  ((Sq.kummer K).symm.prodCongr (Sq.kummer K).symm).bijective.comp
    (bijective_H1 _ _ (r.chars_bijective s h))

section

variable {L : Type} [Field L] [CharZero L] [Algebra K L]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

lemma character_restrict :
    r.character.res (GalAbs.restrict i) ≫ muRep.along 2 i =
      ((grp V).galPtsRes i).ctors 2 ≫ (r.map (algebraMap K L)).character := by
  have he (x) :
      i (algebraMap K _ x) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L x) :=
    (i.commutes x).trans (IsScalarTower.algebraMap_apply ..)
  have e : (V.map (algebraMap K _)).map i.toRingHom =
      (V.map (algebraMap K L)).map (algebraMap L (AlgebraicClosure L)) :=
    map_triangle V (g := (algebraMap L _).comp (algebraMap K L)) (RingHom.ext he)
  ext x
  exact muRep.ext (r.geo.map_sign _ e (r.map (algebraMap K L)).geo (he _) x.val)

lemma read_restrict (c) :
    (r.map (algebraMap K L)).read (Classes.restrict (ec V).toAV i c) =
    Sq.map (algebraMap K L) (r.read c) := by
  apply (Sq.kummer L).injective
  rw [kummer_read, Sq.kummer_map K i, kummer_read]
  exact DFunLike.congr_fun (mapH1_square _ _ _ _ _ (r.character_restrict i)).symm c

lemma readPair_restrict (c) :
    (r.map (algebraMap K L)).readPair (s.map (algebraMap K L))
      (Classes.restrict (ec V).toAV i c) =
    Sq.pairMap (algebraMap K L) (r.readPair s c) :=
  Prod.ext (r.read_restrict i c) (s.read_restrict i c)

end

/-- Curve Kummer map (abbreviation to help point definitional equalities). -/
abbrev curveKummer (W : WeierstrassCurve K) [W.IsElliptic] :
    Point W →+ Classes (ec W).toAV :=
  (grp W).kummerMod 2

/-- On curve Kummer classes, `read` gives exactly the square class
of the evaluation. -/
lemma read_kummer (P : Point V) :
    r.read (curveKummer V P) = sc (r.value P) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  obtain ⟨z,hz⟩ := H1.mk_surjective (curveKummer V P)
  obtain ⟨U,hU,hd⟩ := ((grp V).kummerMod_eq_mk_iff 2 P z).mp hz.symm
  change Point (V.map (algebraMap K (AlgebraicClosure K))) at U
  change 2 • U = push (algebraMap K _) rfl P at hU
  have hu : 2 • U ≠ 0 := by rwa [hU, Ne, push_eq_zero]

  apply (Sq.kummer K).injective
  rw [kummer_read, ← hz, sc_of_ne (r.value_ne P), Sq.kummer_mk]
  symm
  apply (muRep.kummer_eq_mk_iff _ (r.character.Z1 z)).mpr
  refine ⟨r.geo.digit U, ?_, ?_⟩
  · rw [digit_sq _ hu, hU]
    exact (r.map_value r.geo _ rfl rfl P).symm
  · intro σ
    rw [eq_div_iff (r.geo.digit_ne hu)]
    change r.geo.sign (z σ).val * _ = _
    rw [← digit_add _ hu (z σ).property]
    have he : (z σ).val =
        (push _ (map_triangle V σ.toAlgHom.comp_algebraMap) U - U :
          Point (V.map (algebraMap K _))) :=
      hd σ
    rw [he, add_sub_cancel]
    exact (r.geo.map_digit _ _ _ (r.geo_a_gal σ) U).symm

lemma descent_add (P Q) :
    sc (r.value (P+Q)) = sc (r.value P) + sc (r.value Q) := by
  rw [← read_kummer, map_add, map_add, read_kummer, read_kummer]

end Root
end BSD.P6.Star.Two

end OAI.NumberTheory.BirchSwinnertonDyer
