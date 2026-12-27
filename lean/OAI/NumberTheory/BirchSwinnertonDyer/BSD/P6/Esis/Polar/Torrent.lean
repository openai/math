module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Firn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Wave

/-!
# Distribution of the series

A diagonal change on the torus: Fourier sums over the fiber, then
the flurry reindexing. Includes scalar cases. Used both with the holomorphic
series and (elsewhere) the primitive itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Function Edge
open FiberCalc

/-- Reindexing along an additive injection. -/
lemma HasFlurry.extend {G H E : Type} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : G →+ H) (hi : Injective i) {f : H → E} {x : E}
    (hoff : ∀ v ∉ Set.range i, f v = 0)
    (h : HasFlurry (fun w => f (i w)) x) : HasFlurry f x := by
  obtain ⟨_,_,_,r,hr⟩ := h
  refine .of_avg (i ∘ r) ((hi.hasSum_iff ?_).mp ?_)
  · intro v hv
    have e (w) : f (v + i w) = 0 := hoff _ fun ⟨u,hu⟩ => hv
      ⟨u-w, by rw [map_sub,hu,add_sub_cancel_right]⟩
    simp [e]
  · refine hr.congr_fun fun w => ?_
    simp [Function.comp_apply]

/-- Diagonal scaling on a row group. -/
def drizzle (a b : ℕ) {R : Type*} [AddCommGroup R] : Row R →+ Row R where
  toFun x := ![a • x 0,b • x 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp

variable {a b e f : ℕ}

@[simp] lemma drizzle_first {R : Type*} [AddCommGroup R] (x : Row R) :
    drizzle a b x 0 = a • x 0 := rfl
@[simp] lemma drizzle_second {R : Type*} [AddCommGroup R] (x : Row R) :
    drizzle a b x 1 = b • x 1 := rfl

lemma drizzle_self {R : Type*} [AddCommGroup R] (x : Row R) :
    drizzle a a x = a • x := funext fun i => by fin_cases i <;> rfl

lemma drizzle_injective (ha : a ≠ 0) (hb : b ≠ 0) : Injective (drizzle (R := ℤ) a b) := by
  intro v w h
  ext i; fin_cases i
  · exact nsmul_right_injective ha (congrFun h 0)
  · exact nsmul_right_injective hb (congrFun h 1)

lemma drizzle_proj (x : Row ℝ) : drizzle a b (proj x) = proj (drizzle a b x) := by
  ext i
  fin_cases i <;> simp [proj_apply, -nsmul_eq_mul]

private lemma wave_drizzle (v) (x) : wave (drizzle e f v) x = wave v (drizzle f e x) := by
  obtain ⟨y,rfl⟩ := proj_surjective x
  rw [drizzle_proj,wave_proj,wave_proj]
  congr 1; simp; ring

section
variable {D : ℕ} [NeZero D]

private lemma circ (x : UnitAddCircle) :
    (∃ t : ZMod D, ZMod.toAddCircle t = x) ↔ D • x = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [← map_nsmul]
    simp
  · intro h
    obtain ⟨P,hP⟩ := (exists_mark (fun _ => x)).mpr (funext fun _ => h)
    exact ⟨_,congrFun hP 0⟩

end

lemma drizzle_surjective (ha : a ≠ 0) (hb : b ≠ 0) : Surjective (drizzle (R := UnitAddCircle) a b) := by
  intro x
  obtain ⟨y,rfl⟩ := proj_surjective x
  refine ⟨proj ![y 0/a,y 1/b], ?_⟩
  rw [drizzle_proj]; congr 1
  ext i; fin_cases i <;> simp <;> field_simp

section
variable [NeZero e] [NeZero f]

private def droplet (p : ZMod e × ZMod f) : Tor :=
  ![ZMod.toAddCircle p.2,ZMod.toAddCircle p.1]

private lemma drizzle_kernel (x) :
    (∃ p : ZMod e × ZMod f, droplet p = x) ↔ drizzle f e x = 0 := by
  constructor
  · rintro ⟨p,rfl⟩
    ext i; fin_cases i
    · exact (circ _).mp ⟨_,rfl⟩
    · exact (circ _).mp ⟨_,rfl⟩
  · intro h
    obtain ⟨a,ha⟩ := (circ (x 1)).mpr (congrFun h 1)
    obtain ⟨b,hb⟩ := (circ (x 0)).mpr (congrFun h 0)
    exact ⟨(a,b), funext fun i => by fin_cases i; exact hb; exact ha⟩

private lemma droplet_injective : Injective (droplet (e:=e) (f:=f)) := fun _ _ h =>
  Prod.ext (ZMod.toAddCircle_injective _ (congrFun h 1))
    (ZMod.toAddCircle_injective _ (congrFun h 0))

private lemma droplet_wave (p : ZMod e × ZMod f) (v : Row ℤ) :
    wave (-v) (droplet p) =
      ZMod.stdAddChar (p.2 * (v 1 : ZMod f)) * ZMod.stdAddChar (p.1 * -(v 0 : ZMod e)) := by
  change (∏ i, fourier (turn (-v) i) (droplet p i)) = _
  rw [Fin.prod_univ_two]
  change fourier (- -v 1) (ZMod.toAddCircle p.2) * fourier (-v 0) (ZMod.toAddCircle p.1) = _
  rw [neg_neg, fourier_apply,fourier_apply, ← map_zsmul,← map_zsmul, zsmul_eq_mul,zsmul_eq_mul,
    Int.cast_neg, mul_comm _ p.1, mul_comm _ p.2]
  rfl

private lemma droplet_zero (v : Row ℤ) (hv : v ∉ Set.range (drizzle e f)) :
    ∑ p : ZMod e × ZMod f, wave (-v) (droplet p) = 0 := by
  simp_rw [droplet_wave, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs with h h'
  · obtain ⟨v₁,h₁⟩ := h
    obtain ⟨v₀,h₀⟩ := h'
    exact False.elim (hv ⟨![v₀,v₁], by ext i; fin_cases i <;> simp [h₀,h₁]⟩)
  all_goals simp

end

variable {D L : ℕ} [NeZero D] [NeZero L]

/-- Tiles giving all preimages under the diagonal torus map (f,e). -/
def Splits (f e : ℕ) (M : Label L) (A : Finset (Tile L)) (N : Label D) (P : Tile D) : Prop :=
  ∀ x, (∃ Q ∈ A, spot M Q = x) ↔ drizzle f e x = spot N P

namespace Splits

variable {M : Label L} {N : Label D} {P : Tile D} {A : Finset (Tile L)}
  (s : Splits f e M A N P)
include s

lemma maps {Q} (hQ : Q ∈ A) : drizzle f e (spot M Q) = spot N P :=
  (s _).mp ⟨_,hQ,rfl⟩

lemma ne (hP : P ≠ 0) {Q} (hQ : Q ∈ A) : Q ≠ 0 := by
  rintro rfl
  exact hP (spot_injective N (by rw [← s.maps hQ, map_zero,map_zero,map_zero]))

section
variable [NeZero f] [NeZero e]

private lemma rain {H : Type*} [AddCommMonoid H] (F : Tor → H)
    (x) (hx : drizzle f e x = spot N P) :
    ∑ Q ∈ A, F (spot M Q) = ∑ p : ZMod e × ZMod f, F (droplet p + x) := by
  have ok (p : ZMod e × ZMod f) : ∃ Q ∈ A, spot M Q = droplet p + x :=
    (s _).mpr (by rw [map_add, (drizzle_kernel _).mp ⟨p,rfl⟩, zero_add,hx])
  choose q hq eq using ok
  symm
  refine Finset.sum_bij (fun p _ => q p) (fun p _ => hq p) ?_ ?_ (fun p _ => by rw [eq])

  · exact fun _ _ _ _ h => droplet_injective (add_right_cancel (b := x)
      (by rw [← eq, ← eq,h]))
  · intro Q hQ
    obtain ⟨p,hp⟩ := (drizzle_kernel (spot M Q - x)).mpr (by rw [map_sub,s.maps hQ,hx,sub_self])
    exact ⟨p,Finset.mem_univ p, spot_injective M (by rw [eq,hp,sub_add_cancel])⟩

lemma card : A.card = e * f := by
  obtain ⟨x,hx⟩ := drizzle_surjective (NeZero.ne f) (NeZero.ne e) (spot N P)
  simpa using s.rain (fun _ => 1 : Tor → ℕ) x hx

lemma bright (w : Row ℤ) :
    ∑ Q ∈ A, flash M Q (drizzle e f w) = e * f * flash N P w := by
  have h Q (hQ : Q ∈ A) : flash M Q (drizzle e f w) = flash N P w := by
    rw [← wave_spot, ← map_neg,wave_drizzle,s.maps hQ,wave_spot]
  rw [Finset.sum_congr rfl h, Finset.sum_const,s.card,nsmul_eq_mul,Nat.cast_mul]

lemma dark (v : Row ℤ) (hv : v ∉ Set.range (drizzle e f)) :
    ∑ Q ∈ A, flash M Q v = 0 := by
  obtain ⟨x,hx⟩ := drizzle_surjective (NeZero.ne f) (NeZero.ne e) (spot N P)
  simp_rw [← wave_spot]
  rw [s.rain _ x hx]
  simp_rw [wave_at_add, ← Finset.sum_mul,droplet_zero _ hv,zero_mul]

/-- Transfer between flurries across a split. -/
theorem transfer {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]
    (ψ : ℂ →+ ℂ) (F G : Row ℤ → H) (c : ℂ) {u : Tile L → H} {h : H}
    (hc : ∀ w, F (drizzle e f w) = c • G w)
    (hu : ∀ Q ∈ A, HasFlurry (fun v => ψ (flash M Q v) • F v) (u Q))
    (hh : HasFlurry (fun v => ψ (flash N P v) • G v) h) :
    ∑ Q ∈ A, u Q = (e * f * c) • h := by
  have this := HasFlurry.sum A hu
  simp_rw [← Finset.sum_smul, ← map_sum] at this
  refine this.unique (.extend _ (drizzle_injective (NeZero.ne e) (NeZero.ne f))
    (fun v hv => by rw [s.dark _ hv,map_zero,zero_smul])
    ((hh.smul _).congr fun w => ?_))
  rw [s.bright,hc, ← Nat.cast_mul, ← nsmul_eq_mul _ (flash N P w), map_nsmul,
    nsmul_eq_mul, smul_smul, smul_smul,mul_right_comm]

omit s [NeZero e] in
lemma vz_drizzle (w) (z : ℂ) :
    vz (drizzle e f w) z = f * vz w (e / (f:ℂ) * z) := by
  simp [vz]
  have : (f:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne f
  field_simp

lemma ice {m : ℕ} (hm : 0 < m) (hP : P ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ∑ Q ∈ A, ice m (glint M (dot Q)) z =
      (e * f / (f:ℂ)^m) * ice m (glint N (dot P)) (e / (f:ℂ) * z) := by
  have hpos : 0 < (e / (f:ℂ) * z).im := by
    simp
    have := NeZero.pos e
    have := NeZero.pos f
    positivity
  rw [div_eq_mul_inv _ ((f:ℂ)^m), ← smul_eq_mul]
  refine s.transfer (.id _) (fun v => (vz v z ^ m)⁻¹)
    (fun w => (vz w (e / (f:ℂ) * z) ^ m)⁻¹) _ ?_ ?_ ?_
  · intro w; rw [vz_drizzle,mul_pow,mul_inv,smul_eq_mul]
  · exact fun Q hQ => (ice_flurry_glint hm (dot_else (s.ne hP hQ).symm) M hz).congr
      fun v => by rw [comet,glint_dot,div_eq_mul_inv]; rfl
  · exact (ice_flurry_glint hm (dot_else hP.symm) N hpos).congr
      fun v => by rw [comet,glint_dot,div_eq_mul_inv]; rfl

end
end Splits

lemma splits_inside (M : Label D) (hd : f ∣ D) {P : Tile D} (h : ∃ Q, f • Q = P) :
    Splits f f M ({Q | f • Q = P} : Finset _) M P := by
  obtain ⟨Q,rfl⟩ := h
  intro x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,drizzle_self]
  constructor
  · rintro ⟨_,e,rfl⟩; rw [← map_nsmul,e]
  · intro hx
    obtain ⟨R,rfl⟩ : ∃ R, spot M R = x := by
      rw [exists_spot]
      obtain ⟨d,e⟩ := hd
      have : D • x = d • f • x := by rw [smul_smul, mul_comm d, ← e]
      rw [this,hx, ← map_nsmul, smul_smul,mul_comm d, ← e,tile_order,map_zero]
    exact ⟨R,spot_injective M (by rw [map_nsmul _ f R,hx]),rfl⟩

lemma splits_red (e : L = D*f) (d : D ∣ L) (M : Label L) (P : Tile D) :
    Splits f f M ({Q | redTile d Q = P} : Finset _) (redLabel d M) P := by
  intro x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,drizzle_self]
  constructor
  · rintro ⟨Q,rfl,rfl⟩; exact nsmul_spot e ..
  · intro hx
    obtain ⟨Q,rfl⟩ : ∃ Q, spot M Q = x := (exists_spot ..).mpr (by
      rw [e,mul_smul,hx, ← map_nsmul,tile_order,map_zero])
    rw [nsmul_spot e] at hx
    exact ⟨Q,spot_injective _ hx,rfl⟩

lemma ice_thick {m : ℕ} (hm : 0 < m) (e : L = D*f) (d : D ∣ L) (M : Label L)
    {P : Tile D} (hP : P ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ice m (glint M (dot (thick e P))) z = ice m (glint (redLabel d M) (dot P)) z := by
  have s : Splits 1 1 M {thick e P} (redLabel d M) P := by
    intro x; simp [drizzle_self,spot_thick,eq_comm]
  simpa using s.ice hm hP hz

lemma ice_red {m : ℕ} (hm : 0 < m) (e : L = D*f) (d : D ∣ L) (M : Label L)
    {P : Tile D} (hP : P ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ∑ Q with redTile d Q = P, ice m (glint M (dot Q)) z =
      ((f:ℂ)^2 / (f:ℂ)^m) * ice m (glint (redLabel d M) (dot P)) z := by
  have : NeZero f := ⟨fun hf => NeZero.ne L (by rw [e,hf,mul_zero])⟩
  rw [(splits_red e d M P).ice hm hP hz, sq, div_self (by exact_mod_cast NeZero.ne f), one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
