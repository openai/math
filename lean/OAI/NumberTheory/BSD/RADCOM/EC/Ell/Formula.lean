module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Kummer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Kum

variable {R S : Type} [CommRing R] [CommRing S]

section
variable (a b : R) (P Q : Kum R)

def g : R :=
  (P.x * Q.x - a * P.u * Q.u)^2 -
    4 * b * P.u * Q.u * (P.x * Q.u + Q.x * P.u)

def h : R :=
  (P.x * Q.u + Q.x * P.u) * (P.x * Q.x + a * P.u * Q.u) +
    2 * b * (P.u * Q.u)^2

def r : R := (P.x * Q.u - Q.x * P.u)^2

def w₁ : R :=
  (Q.x^4 + 3 * a * Q.x^2 * Q.u^2 + 4 * b * Q.x * Q.u^3) * P.x^2
    + 2 * (a * Q.x^2 + 6 * b * Q.x * Q.u - a^2 * Q.u^2) * Q.x * Q.u * P.x * P.u
    + (4 * b * Q.x^3 * Q.u - 3 * a^2 * Q.x^2 * Q.u^2 -
      4 * a * b * Q.x * Q.u^3 - (a^3 + 8 * b^2) * Q.u^4) * P.u^2

def w₂ : R :=
  (Q.x * P.u - Q.u * P.x) *
    ((3 * Q.x^2 * Q.u + a * Q.u^3) * P.x +
     (Q.x^3 + 3 * a * Q.x * Q.u^2 + 4 * b * Q.u^3) * P.u)

def col : Bool → Kum R
  | false => ⟨g a b P Q, h a b P Q + 2 * (P.v * Q.v),
      P.v * w₁ a b P Q + Q.v * w₁ a b Q P⟩
  | true => ⟨h a b P Q - 2 * (P.v * Q.v), r P Q,
      P.v * w₂ a b P Q + Q.v * w₂ a b Q P⟩

end

variable (a b : R) (P Q : Kum R)

theorem g_comm : g a b P Q = g a b Q P := by
  unfold g
  ring

theorem h_comm : h a b P Q = h a b Q P := by
  unfold h
  ring

theorem r_comm : r P Q = r Q P := by
  unfold r
  ring

theorem col_comm (i) : col a b P Q i = col a b Q P i := by
  cases i
  · rw [col, col, g_comm a b P Q, h_comm a b P Q, mul_comm P.v Q.v]
    rw [add_comm (P.v * w₁ ..)]
  · rw [col, col, h_comm a b P Q, r_comm P Q, mul_comm P.v Q.v]
    rw [add_comm (P.v * w₂ ..)]

variable (s t : R)

theorem g_scale :
    g a b (P.scale s) (Q.scale t) = g a b P Q * (s^2 * t^2) := by
  simp only [g, scale_x, scale_u]
  grind only

theorem map_g (f : R →+* S) :
    f (g a b P Q) = g (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, g]

theorem h_scale :
    h a b (P.scale s) (Q.scale t) = h a b P Q * (s^2 * t^2) := by
  simp only [h, scale_x, scale_u]
  grind only

theorem map_h (f : R →+* S) :
    f (h a b P Q) = h (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, h]

theorem r_scale :
    r (P.scale s) (Q.scale t) = r P Q * (s^2 * t^2) := by
  simp only [r, scale_x, scale_u]
  grind only

theorem map_r (f : R →+* S) :
    f (r P Q) = r (P.map f) (Q.map f) := by
  simp [r]

theorem w₁_scale :
    w₁ a b (P.scale s) (Q.scale t) = w₁ a b P Q * (s^2 * t^4) := by
  simp only [w₁, scale_x, scale_u]
  grind only

theorem map_w₁ (f : R →+* S) :
    f (w₁ a b P Q) = w₁ (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, w₁]

theorem w₂_scale :
    w₂ a b (P.scale s) (Q.scale t) = w₂ a b P Q * (s^2 * t^4) := by
  simp only [w₂, scale_x, scale_u]
  grind only

theorem map_w₂ (f : R →+* S) :
    f (w₂ a b P Q) = w₂ (f a) (f b) (P.map f) (Q.map f) := by
  simp [map_ofNat, w₂]

theorem col_scale (i) :
    col a b (P.scale s) (Q.scale t) i = (col a b P Q i).scale (s^2 * t^2) := by
  cases i <;> simp only [col, g_scale, h_scale, r_scale, w₁_scale, w₂_scale, scale_v] <;>
    simp [scale] <;> grind only

theorem map_col (f : R →+* S) (i) :
    (col a b P Q i).map f = col (f a) (f b) (P.map f) (Q.map f) i := by
  cases i <;> apply Kum.ext <;>
    simp [col, map_ofNat, map_g, map_h, map_r, map_w₁, map_w₂]

theorem col_origin (i) :
    col a b P ⟨1,0,0⟩ i = P.scale (P.pair i) := by
  cases i <;> simp [col, g, h, r, w₁, w₂, scale] <;> grind only

end OAI.NumberTheory.BSD.RADCOM.Curve.Kum

namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {R S : Type} [CommRing R] [CommRing S]

def colK (E : Curve) (K L : Kum R) : Bool → Kum R :=
  Kum.col E.a E.b K L

variable (E : Curve) (K L : Kum R)

theorem map_colK (f : R →+* S) (i) :
    (E.colK K L i).map f = E.colK (K.map f) (L.map f) i := by
  rw [colK, Kum.map_col, map_intCast, map_intCast]
  rfl

theorem map_colK_of_scale (f : R →+* S) {K' L' : Kum S} {s t : S}
    (hK : K.map f = K'.scale s) (hL : L.map f = L'.scale t) (i) :
    (E.colK K L i).map f = (E.colK K' L' i).scale (s^2 * t^2) := by
  rw [map_colK, hK, hL]
  exact Kum.col_scale ..

theorem pi_colK {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)]
    (K L : ∀ i, Kum (A i)) (j) :
    (Kum.pi fun i => E.colK (K i) (L i) j) =
      E.colK (Kum.pi K) (Kum.pi L) j := by
  have e := fun i => E.map_colK (Kum.pi K) (Kum.pi L) (Pi.evalRingHom A i) j
  refine Kum.ext (funext fun i => (congrArg Kum.x (e i)).symm)
    (funext fun i => (congrArg Kum.u (e i)).symm)
    (funext fun i => (congrArg Kum.v (e i)).symm)

variable {E}

namespace Proj

def col (P Q : E.Proj R) : Bool → Kum R := E.colK P.kum Q.kum

variable (P Q : E.Proj R)

theorem col_comm (i) : P.col Q i = Q.col P i := Kum.col_comm ..

theorem kum_zero [IsLocalRing R] : (0 : E.Proj R).kum = ⟨1,0,0⟩ := by
  simp [kum]

theorem col_zero [IsLocalRing R] (i) :
    P.col 0 i = P.kum.scale (P.kum.pair i) := by
  rw [col, kum_zero]
  exact Kum.col_origin ..

theorem kum_affine (x y : R) (h : E.On x y) : (affine x y h).kum = ⟨x,1,y⟩ := by
  simp [kum]

theorem col_neg_pair (i j) :
    (P.col (-Q) i).pair j = (P.col Q j).pair i := by
  cases i <;> cases j <;> simp [col, colK, Kum.col, kum_neg, Kum.g, Kum.h, Kum.r]
  rw [sub_eq_add_neg]

theorem map_col [IsLocalRing S] (f : R →+* S) (i) :
    (P.col Q i).map f = ((P.map f).col (Q.map f) i).scale
      ((P.factor f : S)^4 * (Q.factor f : S)^4) := by
  rw [show 4 = 2*2 from rfl, pow_mul, pow_mul]
  exact E.map_colK_of_scale _ _ f (P.map_kum f) (Q.map_kum f) i

theorem col_prim_zero [IsLocalRing R] : ∃ i, (P.col 0 i).Prim := by
  obtain ⟨i, hi⟩ := P.kum_prim
  exact ⟨i, by rw [col_zero, Kum.prim_scale_iff]; exact ⟨P.kum_prim, hi⟩⟩

/-- Both columns represent the sum. -/
def AddRel (P Q T : E.Proj R) : Prop :=
  ∀ i, (P.col Q i).Rep T.kum

theorem addRel_zero [IsLocalRing R] : P.AddRel 0 P :=
  fun i => ⟨_, col_zero P i⟩

variable {P Q} {T : E.Proj R}

theorem AddRel.comm (h : P.AddRel Q T) : Q.AddRel P T := by
  intro i
  rw [col_comm]
  exact h i

theorem AddRel.map [IsLocalRing S] (h : P.AddRel Q T) (f : R →+* S) :
    (P.map f).AddRel (Q.map f) (T.map f) := by
  intro i
  have hh := rep_map (h i) f
  rw [map_col] at hh
  exact Kum.Rep.of_scale (((Units.isUnit _).pow 4).mul ((Units.isUnit _).pow 4)) hh

end Proj
end OAI.NumberTheory.BSD.RADCOM.Curve
