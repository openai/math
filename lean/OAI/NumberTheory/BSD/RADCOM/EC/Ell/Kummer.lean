module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Proj

/-!
# Kummer coordinates

The pair x,z² alone only remembers a point up to sign.
Adjoining yz gives a closed model, with a quadratic equation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

/-- Kummer triples. Weights (1,1,2). -/
@[ext] structure Kum (R : Type) where
  x : R
  u : R
  v : R

variable {R S : Type} {ι : Type} {A : ι → Type} {E : Curve}

namespace Kum

@[simps!] def map (f : R → S) (K : Kum R) : Kum S := ⟨f K.x, f K.u, f K.v⟩

theorem map_injective {f : R → S} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro K L h
  exact Kum.ext (hf (congrArg x h)) (hf (congrArg u h)) (hf (congrArg v h))

@[simps!] def pi (K : ∀ i, Kum (A i)) : Kum (∀ i, A i) :=
  ⟨fun i => (K i).x, fun i => (K i).u, fun i => (K i).v⟩

/-- Index the pair (x,u) by Bool. -/
def pair (K : Kum R) : Bool → R
  | false => K.x
  | true => K.u

@[simp] theorem pair_false (K : Kum R) : K.pair false = K.x := rfl
@[simp] theorem pair_true (K : Kum R) : K.pair true = K.u := rfl

@[simp] theorem map_pair (K : Kum R) (f : R → S) (i) :
    (K.map f).pair i = f (K.pair i) := by cases i <;> rfl

@[simp] theorem pi_pair (K : ∀ i, Kum (A i)) (j i) :
    (pi K).pair j i = (K i).pair j := by cases j <;> rfl

end Kum

variable [CommRing R] [CommRing S] [∀ i, CommRing (A i)]

namespace Kum

/-- A triple with an invertible entry in the pair. -/
def Prim (K : Kum R) : Prop := ∃ i, IsUnit (K.pair i)

theorem prim_iff (K : Kum R) : K.Prim ↔ IsUnit K.x ∨ IsUnit K.u := by
  simp [Prim]

theorem Prim.map {K : Kum R} (h : K.Prim) (f : R →+* S) : (K.map f).Prim := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa using hi.map f⟩

theorem prim_map_iff (K : Kum R) (f : R →+* S) [IsLocalHom f] :
    (K.map f).Prim ↔ K.Prim := by
  simp only [Prim, map_pair, isUnit_map_iff f]

@[simps!] def scale (K : Kum R) (a : R) : Kum R :=
  ⟨K.x * a, K.u * a, K.v * a ^ 2⟩

@[simp] theorem scale_pair (K : Kum R) (a i) :
    (K.scale a).pair i = K.pair i * a := by cases i <;> rfl

@[simp] theorem scale_one (K : Kum R) : K.scale 1 = K := by simp [scale]

theorem scale_scale (K : Kum R) (a b) :
    (K.scale a).scale b = K.scale (a * b) := by
  simp [scale, mul_assoc, mul_pow]

theorem map_scale (K : Kum R) (f : R →+* S) (a) :
    (K.scale a).map f = (K.map f).scale (f a) := by
  simp [scale, Kum.map]

theorem prim_scale_iff (K : Kum R) (a) :
    (K.scale a).Prim ↔ K.Prim ∧ IsUnit a := by
  simp only [Prim, scale_pair, IsUnit.mul_iff, exists_and_right]

/-- A representation by a (possibly nonprimitive) triple. -/
def Rep (K L : Kum R) : Prop := ∃ a, K = L.scale a

variable {K L M : Kum R}

theorem Rep.refl (K : Kum R) : K.Rep K := ⟨1, (K.scale_one).symm⟩

theorem Rep.map (h : K.Rep L) (f : R →+* S) : (K.map f).Rep (L.map f) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨f a, map_scale ..⟩

theorem Rep.trans (h : K.Rep L) (g : L.Rep M) : K.Rep M := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨b*a, scale_scale ..⟩

theorem Rep.of_scale {a} (ha : IsUnit a) (h : (K.scale a).Rep L) : K.Rep L := by
  refine Rep.trans ⟨↑ha.unit⁻¹, ?_⟩ h
  rw [scale_scale, ha.mul_val_inv, scale_one]

theorem pi_rep {K L : ∀ i, Kum (A i)} (h : ∀ i, (K i).Rep (L i)) :
    (pi K).Rep (pi L) := by
  choose a ha using h
  have hh : K = fun i => (L i).scale (a i) := funext ha
  subst K
  exact ⟨a, by ext i <;> rfl⟩

theorem rep_of_map (hl : L.Prim) {f : R →+* S} (hf : Function.Injective f)
    (h : (K.map f).Rep (L.map f)) : K.Rep L := by
  obtain ⟨i, hi⟩ := hl
  let a := ↑hi.unit⁻¹ * K.pair i
  have he : L.pair i * a = K.pair i := by
    rw [show a = _ * _ from rfl, ← mul_assoc, hi.mul_val_inv, one_mul]
  obtain ⟨b, hb⟩ := h
  have e : f a = b := by
    apply (hi.map f).mul_left_cancel
    rw [← map_mul, he, ← K.map_pair f, hb, scale_pair, map_pair]
  exact ⟨a, map_injective hf (by rw [map_scale, e]; exact hb)⟩

def cubic (K : Kum R) (E : Curve) : R :=
  K.x ^ 3 + E.a * K.x * K.u ^ 2 + E.b * K.u ^ 3

theorem cubic_scale (K : Kum R) (E : Curve) (a) :
    (K.scale a).cubic E = K.cubic E * a ^ 3 := by
  simp only [cubic, scale_x, scale_u]
  ring

theorem cubic_map (K : Kum R) (E : Curve) (f : R →+* S) :
    (K.map f).cubic E = f (K.cubic E) := by
  simp [cubic]

def Eqn (K : Kum R) (E : Curve) : Prop := K.v ^ 2 = K.u * K.cubic E

theorem Eqn.scale (h : K.Eqn E) (a) : (K.scale a).Eqn E := by
  rw [Eqn, scale_v, mul_pow, h, scale_u, cubic_scale]
  ring

theorem Rep.eqn (h : K.Rep L) (h' : L.Eqn E) : K.Eqn E := by
  obtain ⟨_, rfl⟩ := h
  apply h'.scale

theorem eqn_of_map {f : R →+* S} (hf : Function.Injective f)
    (h : (K.map f).Eqn E) : K.Eqn E := by
  apply hf
  rw [map_pow, map_mul, ← cubic_map]
  exact h

end Kum

namespace Proj

@[simps!] def kum (P : E.Proj R) : Kum R := ⟨P.x, P.z ^ 2, P.y * P.z⟩

theorem kum_cubic (P : E.Proj R) : P.kum.cubic E = P.y ^ 2 := by
  rw [Kum.cubic, kum_x, kum_u, ← pow_mul, ← pow_mul]
  exact P.eqn.symm

theorem kum_eqn (P : E.Proj R) : P.kum.Eqn E := by
  rw [Kum.Eqn, kum_cubic, kum_v, kum_u, mul_pow, mul_comm]

theorem kum_prim (P : E.Proj R) : P.kum.Prim :=
  (Kum.prim_iff _).mpr (P.x_or_z.imp id (·.pow 2))

/-- Normalization uniqueness in Kummer coordinates. -/
theorem kum_scale_unique {P Q : E.Proj R} {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (h : P.kum.scale a = Q.kum.scale b) : P = Q ∧ a = b := by
  obtain ⟨hx, hu, hv⟩ := Kum.ext_iff.mp h
  simp only [Kum.scale_x, Kum.scale_u, Kum.scale_v, kum_x, kum_u, kum_v] at hx hu hv
  have hz : IsUnit P.z ↔ IsUnit Q.z := by
    simpa [IsUnit.mul_iff, ha, hb] using (congrArg IsUnit hu).to_iff
  by_cases hp : IsUnit P.z
  · have h1 := P.z_eq_one hp
    have h2 := Q.z_eq_one (hz.mp hp)
    simp only [h1, h2, one_pow, one_mul, mul_one] at hu hv
    subst b
    exact ⟨ext (ha.mul_right_cancel hx) ((ha.pow 2).mul_right_cancel hv)
      (h1.trans h2.symm), rfl⟩
  obtain ⟨hxp, he⟩ := P.near hp
  obtain ⟨_, he'⟩ := Q.near (hz.not.mp hp)
  have hc := congrArg (fun K => K.cubic E) h
  rw [Kum.cubic_scale, Kum.cubic_scale, kum_cubic, kum_cubic, he, he',
    pow_succ a, pow_succ b, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← hx] at hc
  have hab := ((hxp.mul ha).pow 2).mul_left_cancel hc
  subst b
  have hx' := ha.mul_right_cancel hx
  rw [he, he', ← hx'] at hv
  exact ⟨ext hx' (he.trans (hx'.trans he'.symm))
    (hxp.mul_left_cancel ((ha.pow 2).mul_right_cancel hv)), rfl⟩

theorem unique_of_rep {P Q : E.Proj R} {K : Kum R} (h : K.Prim)
    (hp : K.Rep P.kum) (hq : K.Rep Q.kum) : P = Q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact (kum_scale_unique (((Kum.prim_scale_iff ..).mp (ha ▸ h)).2)
    (((Kum.prim_scale_iff ..).mp (hb ▸ h)).2) (ha.symm.trans hb)).1

theorem kum_of_raw {P : E.Proj R} {x y z a : R} (h : (⟨x,y,z⟩ : Raw R) = P.scale a) :
    (⟨x,z^2,y*z⟩ : Kum R) = P.kum.scale (a^2) := by
  obtain ⟨hx, hy, hz⟩ := Raw.ext_iff.mp h
  simp only [Raw.scale_x, Raw.scale_y, Raw.scale_z] at hx hy hz
  subst x y z
  ext
  · rfl
  · exact mul_pow _ _ _
  · change P.y * a^3 * (P.z * a) = P.y * P.z * (a^2)^2
    ring

variable [IsLocalRing S]

theorem map_kum (P : E.Proj R) (f : R →+* S) :
    P.kum.map f = (P.map f).kum.scale ((P.factor f : S)^2) := by
  simp only [Kum.map, kum_x, kum_u, kum_v, map_pow, map_mul]
  exact kum_of_raw (P.map_spec f)

theorem rep_map {P : E.Proj R} {K : Kum R} (h : K.Rep P.kum) (f : R →+* S) :
    (K.map f).Rep (P.map f).kum :=
  (h.map f).trans ⟨_, P.map_kum f⟩

theorem rep_of_map {P : E.Proj R} {K : Kum R} {f : R →+* S} (hf : Function.Injective f)
    (h : (K.map f).Rep (P.map f).kum) : K.Rep P.kum := by
  apply Kum.rep_of_map P.kum_prim hf
  apply h.trans
  apply Kum.Rep.of_scale ((P.factor f).isUnit.pow 2)
  rw [← map_kum]
  exact .refl _

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Proj.map (E := E) f) := by
  intro P Q h
  apply unique_of_rep P.kum_prim (.refl _)
  apply rep_of_map hf
  rw [← h]
  exact ⟨_, P.map_kum f⟩

theorem kum_neg (P : E.Proj R) :
    (-P).kum = ⟨P.kum.x, P.kum.u, -P.kum.v⟩ :=
  Kum.ext P.x_neg P.z_neg_sq P.yz_neg

@[simp] theorem pair_neg (P : E.Proj R) (i) : (-P).kum.pair i = P.kum.pair i := by
  rw [kum_neg]; cases i <;> rfl

theorem map_neg (f : R →+* S) (P : E.Proj R) : (-P).map f = -(P.map f) := by
  refine (kum_scale_unique (((-P).factor f).isUnit.pow 2)
    ((P.factor f).isUnit.pow 2) ?_).1
  rw [← map_kum, kum_neg, kum_neg]
  obtain ⟨hx, hu, hv⟩ := Kum.ext_iff.mp (P.map_kum f)
  refine Kum.ext hx hu ?_
  simp only [Kum.map_v, _root_.map_neg, Kum.scale_v, neg_mul] at hv ⊢
  rw [hv]

end Proj

namespace Kum

variable {K : Kum R}

private theorem reconstruct_affine (h : K.Eqn E) (hu : K.u = 1) :
    ∃ P : E.Proj R, K = P.kum := by
  have hon : E.On K.x K.v := by simpa [Eqn, cubic, hu, On] using h
  exact ⟨Proj.affine K.x K.v hon, by ext <;> simp [hu]⟩

private theorem reconstruct_near (h : K.Eqn E) (hx : IsUnit K.x) (hu : ¬ IsUnit K.u)
    (hc : K.cubic E = K.x ^ 2) :
    ∃ P : E.Proj R, K = P.kum := by
  let z := K.v * ↑hx.unit⁻¹
  have hv : K.v = K.x * z := by
    rw [show z = _ * _ from rfl, mul_left_comm, hx.mul_val_inv, mul_one]
  have hz : K.u = z ^ 2 := by
    apply (hx.pow 2).mul_right_cancel
    rw [← hc, ← h, hc, hv, mul_pow, mul_comm]
  have hn : ¬ IsUnit z := fun h' => hu (hz ▸ h'.pow _)
  let P : E.Proj R :=
    ⟨⟨K.x, K.x, z⟩, by simpa [cubic, hz, ← pow_mul] using hc.symm,
      .inr ⟨hn, hx, rfl⟩⟩
  exact ⟨P, Kum.ext rfl hz hv⟩

private theorem of_reconstruct {a : R} (ha : IsUnit a)
    (h : ∃ P : E.Proj R, K.scale a = P.kum) :
    ∃ P : E.Proj R, K.Rep P.kum := by
  obtain ⟨P,hp⟩ := h
  exact ⟨P, Rep.of_scale ha (by rw [hp]; exact .refl _)⟩

open IsLocalRing in
theorem exists_rep [IsLocalRing R] (hp : K.Prim) (h : K.Eqn E) :
    ∃ P : E.Proj R, K.Rep P.kum := by
  by_cases hu : IsUnit K.u
  · exact of_reconstruct hu.unit⁻¹.isUnit
      (reconstruct_affine (h.scale _) hu.mul_val_inv)
  have hx := ((prim_iff _).mp hp).resolve_right hu
  have hc : IsUnit (K.cubic E) := by
    rw [← residue_ne_zero_iff_isUnit] at hu hx ⊢
    rw [not_ne_iff] at hu
    simpa [cubic, hu] using pow_ne_zero 3 hx
  let a := K.x ^ 2 * ↑hc.unit⁻¹
  have ha : IsUnit a := (hx.pow 2).mul (Units.isUnit _)
  apply of_reconstruct ha
  apply reconstruct_near (h.scale a) (hx.mul ha)
    (fun hh => hu (isUnit_of_mul_isUnit_left hh))
  have e : K.cubic E * a = K.x ^ 2 := by
    rw [show a = _ * _ from rfl, mul_left_comm, hc.mul_val_inv, mul_one]
  rw [cubic_scale, pow_succ', ← mul_assoc, e, scale_x, mul_pow K.x]

end Kum

end OAI.NumberTheory.BSD.RADCOM.Curve
