module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Plume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Willow.Balcony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Edging
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Shell
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# The two rows and the auxiliary prime
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

namespace Willow

open Esis Polar Edge

variable {Φ : Sea p ≃+* ℂ} {s : Stair p} {a j : ℕ} {J : Subgroup (Zephyr p)}

open Y Fleece Garden
open UpperHalfPlane

structure Goblet (Φ : Sea p ≃+* ℂ) (s : Stair p) where
  theta : {m : ℕ} → Smoother s → Tile (s.D m) → Label (s.D m) → (Rift p)ˣ
  d : {m : ℕ} → Smoother s → Tile (s.D m) → Label (s.D m) → Rift p
  theta_edge {m : ℕ} (g) {P : Tile (s.D m)} (h : P ≠ 0) :
    Edging Φ (s.D m) (fun M τ => thetaAt g.c τ (spot M P)) (fun M => theta g P M)
  theta_inv {m : ℕ} (g) {P : Tile (s.D m)} (h : P ≠ 0) (M) :
    Mists Φ (s.D m) (fun τ => (thetaAt g.c τ (spot M P))⁻¹) (theta g P M)⁻¹.val
  slope {m : ℕ} (g) {P : Tile (s.D m)} (h : P ≠ 0) :
    Edging Φ (s.D m) (fun M τ => V g.c P M τ) (d g P)


lemma tile_ne {D c : ℕ} (hc : c.Coprime D) {P : Tile D} (h : P ≠ 0) : c • P ≠ 0 :=
  fun z => h (two_scalars hc z (tile_order P))

lemma Goblet.face (G : Goblet Φ s) (g : Smoother s) {P : Tile (s.D j)} (h : P ≠ 0)
    (M) : Face Φ g.c P M (G.theta g P M) (G.d g P M) :=
  ⟨tile_ne (g.coprime j) h, (G.theta_edge g h).mists _, G.theta_inv _ h _, (G.slope g h).mists _⟩

lemma Goblet.theta_eq (G : Goblet Φ s) (g : Smoother s) {P Q : Tile (s.D j)}
    (h : P ≠ 0) (k : Q ≠ 0) {M N} (e : spot M P = spot N Q) :
    G.theta g P M = G.theta g Q N :=
  Units.ext <| (G.face g h M).val.unique (by rw [e]; exact (G.face g k N).val)

/-- Auxiliary multiplier. We can (and below do) choose a large prime. -/
structure Flute (s : Stair p) (a : ℕ) where
  k : ℕ
  gt : 1 < k
  congr : k ≡ 1 [MOD s.D a]

lemma exists_flute (s : Stair p) (a n : ℕ) :
    ∃ f : Flute s a, f.k.Prime ∧ n < f.k := by
  obtain ⟨k,h,l,e⟩ := Nat.exists_prime_gt_modEq_one n (NeZero.ne (s.D a))
  exact ⟨⟨k,h.one_lt,e⟩,h,l⟩


lemma Flute.scale (f : Flute s a) (P : Tile (s.D a)) : f.k • P = P := by
  ext i
  rw [Pi.smul_apply,nsmul_eq_mul,(ZMod.natCast_eq_natCast_iff ..).mpr f.congr]
  simp

lemma Flute.coprime (f : Flute s a) (j) : f.k.Coprime (s.D (a+j)) := by
  have h : f.k.Coprime (s.D a) := f.congr.gcd_eq.trans (by simp)
  rw [s.add]
  exact h.mul_right ((h.of_dvd_right (s.prime a)).pow_right j)

/-- One row. -/
structure Bough (s : Stair p) (a : ℕ) where
  f : Flute s a
  g : Smoother s
  P (m : ℕ) : Tile (s.D m)
  nz (m) : P m ≠ 0
  down {u v : ℕ} (h : u ≤ v) : redTile (s.step h) (P v) = P u

namespace Bough

variable (r : Bough s a) (G : Goblet Φ s)

def Wild : Prop := ∃ n : ℕ, (p.val ^ n) • r.P a = 0

lemma tame (h : ¬ r.Wild) (j n) : (r.g.c * p.val ^ n) • r.P (a+j) ≠ 0 := by
  rw [mul_smul]
  apply tile_ne (r.g.coprime _)
  intro z
  exact h ⟨n, by rw [← r.down (Nat.le_add_right a j),← map_nsmul,z,map_zero]⟩

open scoped Classical

def cost : ℕ := if r.Wild then r.f.k - 1 else 1

lemma cost_ne : r.cost ≠ 0 := by have := r.f.gt; unfold cost; split <;> omega


local notation "Pj" => r.P (a+j)
local notation "k" => r.f.k

lemma shifted_ne (j) : r.f.k • r.P (a+j) ≠ 0 := tile_ne (r.f.coprime j) (r.nz _)

def green (M : Label (s.D (a+j))) : (Rift p)ˣ :=
  if r.Wild then G.theta r.g (k • Pj) M / G.theta r.g Pj M else G.theta r.g Pj M

def weight (M : Label (s.D (a+j))) : Rift p :=
  if r.Wild then k * G.d r.g (k • Pj) M - G.d r.g Pj M else G.d r.g Pj M

lemma clean (M : Label (s.D (a+j))) : Clean Φ Pj M (r.green G M) (r.weight G M) := by
  unfold green weight
  split
  · exact (G.face r.g (r.nz _) M).quotient r.g.coprime6 (r.g.coprime _)
      (G.face r.g (r.shifted_ne _) M) (r.f.coprime _)
  · rename_i h
    exact (G.face r.g (r.nz _) M).regular r.g.coprime6 (r.g.coprime _) (r.tame h _)

lemma base (M : Label (s.D a)) :
    r.weight G (j:=0) M = r.cost * G.d r.g (r.P a) M := by
  unfold weight cost
  split
  · rw [Nat.cast_sub r.f.gt.le,r.f.scale,Nat.cast_one,sub_mul,one_mul]; rfl
  · rw [Nat.cast_one,one_mul]; rfl


lemma green_eq {M N : Label (s.D (a+j))} (h : spot M Pj = spot N Pj) :
    r.green G M = r.green G N := by
  have v : spot M (k • Pj) = spot N (k • Pj) := by rw [map_nsmul,map_nsmul,h]
  rw [green,green,G.theta_eq r.g (r.nz _) (r.nz _) h,
    G.theta_eq r.g (r.shifted_ne _) (r.shifted_ne _) v]

open Balcony

variable {B : Balcony Φ s a J}

/-- The unit at a label. -/
def u (i : B.I j) : Sea p := sip j (G.theta r.g Pj i.val)

/-- The adjusted unit. -/
def v (i : B.I j) : Sea p := sip j (r.green G i.val)

/-- The weight (adjusted). -/
def w (i : B.I j) : Sea p := sip j (r.weight G i.val)

lemma u_smul (g : J) (i : B.I j) {P : Tile (s.D (a+j))} (h : P ≠ 0) :
    g • sip (p:=p) j (G.theta r.g P i.val) = sip (p:=p) j (G.theta r.g P (g • i).val) :=
  (G.theta_edge _ h).roll (windth ..) (bud_pow ..) g.val i.val

lemma units : Strings J (r.u G : B.I j → _) :=
  ⟨fun _ => ((Units.isUnit _).map (sip j)).ne_zero, fun g i => r.u_smul G g i (r.nz _)⟩

lemma v_tame (h : ¬r.Wild) (i : B.I j) : r.v G i = r.u G i := by simp [v,u,green,h]


lemma v_wild (h : r.Wild) (i : B.I j) :
    r.v G i = sip j (G.theta r.g (k • Pj) i.val) / r.u G i := by
  let f := Units.map (sip (p:=p) j).toMonoidHom
  change (f (r.green G i.val)).val = _
  rw [green,_root_.ite_eq_left h,map_div,Units.val_div_eq_div_val]
  rfl

lemma adjusted : Strings J (r.v G : B.I j → _) where
  ne _ := ((Units.isUnit _).map (sip j)).ne_zero
  smul g i := by
    have divvy (x y : Sea p) : g • (x/y) = g • x / g • y :=
      map_div₀ (MulSemiringAction.toRingHom J (Sea p) g) _ _
    by_cases h : r.Wild
    · rw [v_wild _ _ h,v_wild _ _ h,divvy,r.u_smul G g i (r.shifted_ne _),
        (r.units G).smul]
    · rw [v_tame _ _ h,v_tame _ _ h,(r.units G).smul]

lemma w_smul (g : J) (i : B.I j) : g • r.w G i = r.w G (g • i) := by
  have step {P} (h : P ≠ 0) :
      g • sip j (G.d r.g P i.val) = sip j (G.d r.g P (g • i).val) :=
    (G.slope _ h).roll (windth ..) (bud_pow ..) g.val i.val
  unfold w weight
  split
  · simp only [map_sub,map_mul,map_natCast]
    rw [smul_sub,smul_mul',step (r.nz _),step (r.shifted_ne _)]
    rw [show g • (k : Sea p) = k from map_natCast (MulSemiringAction.toRingHom J (Sea p) g) _]
  · exact step (r.nz _)


lemma bound (i : B.I j) : ‖r.w G i‖ ≤ 1 := by
  obtain ⟨d,h⟩ := r.clean G i.val
  rw [w,sip,Rift.norm_pour]
  exact d.dlog_bound (norm_mon ..).le h

lemma vertical (i : B.I j) :
    Vertical Φ (plies p (s.D a) j) j (clock Pj i) (r.v G i) (r.w G i) := by
  obtain ⟨d,h⟩ := r.clean G i.val
  exact d.vertical Φ (norm_mon ..).le h (full_width ..) (bud_pow ..)


lemma u_eq {i y : B.I j} (h : spot y.val Pj = spot i.val Pj) : r.u G y = r.u G i := by
  rw [u,u,G.theta_eq r.g (r.nz _) (r.nz _) h]

lemma v_eq {i y : B.I j} (h : spot y.val Pj = spot i.val Pj) : r.v G y = r.v G i := by
  rw [v,v,r.green_eq G h]

lemma shift (t : B.I j → Sea p) (π : Equiv.Perm (B.I j))
    (act : ∀ (g : J) i, π (g • i) = g • π i)
    (move : ∀ i, spot (π i).val Pj = k • spot i.val Pj)
    (stay : ∀ i, t (π i) = t i)
    (pen : ∀ i, ink i = k * ink (π i)) :
    Shift J r.cost ink (r.u G) (r.v G) t := by
  by_cases h : r.Wild
  · refine .inr ⟨π, act, fun i => ?_,stay,fun i => ?_⟩
    · rw [r.v_wild G h i,u,u,
        G.theta_eq r.g (r.nz _) (r.shifted_ne _) ((move i).trans (map_nsmul ..).symm)]
    · rw [← Nat.cast_add_one,cost,_root_.ite_eq_left h,Nat.sub_add_cancel r.f.gt.le, ← pen]
  · exact .inl ⟨funext (r.v_tame G h), _root_.ite_eq_right h⟩


/-- Archimedean analog of weight. -/
def haze (τ : ℍ) (x : Tor) :=
  if r.Wild then k * thetaSlope r.g.c τ (k • x) - thetaSlope r.g.c τ x
    else thetaSlope r.g.c τ x

lemma haze_weight (M : Label (s.D (a+j))) :
    Mists Φ (s.D (a+j)) (fun τ => r.haze τ (spot M Pj)) (r.weight G M) := by
  have h := (G.face r.g (r.nz _) M).slope
  by_cases e : r.Wild
  · simp only [haze, weight, _root_.ite_eq_left e, ← map_nsmul]
    exact ((MistsNat k).mul (G.face r.g (r.shifted_ne _) M).slope).sub h
  · simp only [haze, weight, _root_.ite_eq_right e]
    exact h


private lemma div_bij {n l : ℕ} (h : l.Coprime n) (x : Tor) :
    Function.Bijective (fun y : {y // n • y = x} =>
      (⟨l • y.val, by rw [smul_comm n l,y.property]⟩ : {y // n • y = l • x})) := by
  constructor
  · intro y z e
    apply Subtype.ext
    exact sub_eq_zero.mp (two_scalars h (by rw [smul_sub,Subtype.mk.inj e,sub_self])
      (by rw [smul_sub,y.property,z.property,sub_self]))
  · obtain ⟨u,v,d⟩ := h.isCoprime
    have c (w : Tor) : u • l • w + v • n • w = w := by
      simpa only [add_smul,mul_smul,natCast_zsmul,one_smul] using congrArg (· • w) d
    rintro ⟨y,e⟩
    exact ⟨⟨u • y + v • x,by rw [smul_add,smul_comm n u,e,smul_comm n v,c]⟩,
      Subtype.ext (show l • (u • y + v • x) = y from by
        rw [smul_add,smul_comm l u,smul_comm l v,← e,c])⟩


lemma haze_trace (τ : ℍ) (M : Label (s.D (a+j))) :
    (∑ᶠ y : {y // p.val • y = spot M Pj}, r.haze τ y) = p.val * r.haze τ (spot M Pj) := by
  let x := spot M Pj
  have raw (z : Tor) := fun (hz : r.g.c • z ≠ 0) =>
    sum_thetaSlope r.g.coprime6 τ.2 p.val r.g.coprime_p hz
  have hx := raw x (nsmul_spot_ne (tile_ne (r.g.coprime _) (r.nz _)) M)
  by_cases h : r.Wild
  · have hz : r.g.c • k • x ≠ 0 := by
      unfold x
      rw [← map_nsmul]
      exact nsmul_spot_ne (tile_ne (r.g.coprime _) (r.shifted_ne _)) M
    have hy : (∑ᶠ y : {y // p.val • y = x}, thetaSlope r.g.c τ (k • y.val))
        = p.val * thetaSlope r.g.c τ (k • x) :=
      (finsum_comp_equiv (Equiv.ofBijective _ (div_bij
        ((r.f.coprime j).of_dvd_right (s.prime _)) x))).trans (raw _ hz)
    simp only [haze, _root_.ite_eq_left h]
    rw [finsum_sub_distrib,← mul_finsum,hx,hy]
    · unfold x
      ring
    all_goals exact Set.toFinite _
  · simp only [haze, _root_.ite_eq_right h]
    exact hx

end Bough

end Willow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
