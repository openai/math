module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Tassel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Finial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Sequin

/-!
# Plume: vertical differentiation for theta products at all slopes
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spray.Drop.Filterglass

open BSD.Modular GF Ell.Tate Tinsel UpperHalfPlane
open BSD.P6.Esis.Y.Fleece

@[expose] public def Q : Film := fun τ _ => q τ
@[expose] public def pl (c : ℕ) (F : Film) : Film :=
  fun τ z => tinsel c (q τ) (F τ z)

private def front (m : ℕ) (F : Film) : Film := if m = 0 then 1-F else 1

variable {p : Nat.Primes} {Φ : Sea p ≃+* ℂ} {D : ℕ} [NeZero D] {x : Rift p}

private lemma qne (τ) : q τ ≠ 0 := v_ne _

private lemma fan_factor (hq : Atom Φ D x Q) (hx : ‖x‖ ≤ 1)
    {F : Film} (h : Atom Φ D x F) {m : ℕ} (hm : m < D) (hf : ∀ τ, F τ 0 ^ D = q τ ^ m)
    {k} (hk : k.Coprime D) :
    ∃ H, Plays Φ D x H ∧ ∀ τ z,
      fan (q τ) (F τ z ^ k) = front m (F^k) τ z * H τ z := by
  by_cases m0 : m = 0

  · subst m
    have hz τ : (F τ 0 ^ k)^D = 1 := by rw [pow_right_comm,hf,pow_zero,one_pow]
    have i := (hq.mul (h.pow k)).positive hx (NeZero.pos D)
      (fun τ => by simp [Q,mul_pow,hz])
    have j := (hq.mul (h.pow k).inv).positive hx (NeZero.pos D)
      (fun τ => by simp [Q,mul_pow,hz])
    refine ⟨_,i.mul j,fun τ z => ?_⟩
    rw [fan,veil_step (qnorm τ) (F τ z ^ k),mul_assoc]
    simp [front,Q]

  let r := k*m / D
  let s := k*m % D
  have ns : 0 < s :=
    Nat.pos_of_ne_zero (fun z => m0 <| Nat.eq_zero_of_dvd_of_lt
      (hk.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero z)) hm)
  have ls : s < D := Nat.mod_lt _ (NeZero.pos _)
  let G := F^k / Q^r
  have g : Atom Φ D x G := (h.pow k).div (hq.pow r)
  have slope τ : G τ 0 ^ D = q τ ^ s := by
    change (F τ 0 ^ k / q τ ^ r)^D = _
    rw [div_pow,pow_right_comm _ k,hf,← pow_mul, mul_comm m,
      show k*m = D*r+s from (Nat.div_add_mod ..).symm, pow_add,pow_mul',
      mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ (qne τ)))]

  have i := g.positive hx ns slope
  have j := (hq.mul g.inv).positive hx (Nat.sub_pos_of_lt ls) (fun τ => by
    rw [pow_sub₀ _ (qne τ) ls.le]
    simp [Q,mul_pow,slope])
  refine ⟨_,(i.mul j).div ((g.plays.neg.pow r).mul (hq.plays.pow (r.choose 2))),fun τ z => ?_⟩
  have e : F τ z ^ k = q τ ^ r * G τ z := by simp [G,Q]; field_simp [qne]
  rw [front,_root_.ite_eq_right m0,Pi.one_apply,Pi.one_apply,one_mul,e]
  exact fan_translate (qnorm τ) (qne τ) (g.nz τ z) _

private def crest (c m : ℕ) (F : Film) :=
  front m F ^ (c^2) / front m (F^c)

variable (hq : Atom Φ D x Q) (hx : ‖x‖ ≤ 1)
  {F : Film} (h : Atom Φ D x F) {m : ℕ} (hm : m < D) (hf : ∀ τ, F τ 0 ^ D = q τ ^ m)
  {c : ℕ} (hc : c.Coprime D)
include hq hx h hm hf hc

private lemma plume_factor {k} (hk : k.Coprime D) :
    ∃ H, Plays Φ D x H ∧ pl c (F^k) = crest c m (F^k) * H := by
  obtain ⟨A,a,i⟩ := fan_factor hq hx h hm hf hk
  obtain ⟨B,b,j⟩ := fan_factor hq hx h hm hf (hk.mul_left hc)

  refine ⟨_,(((hq.plays.pow ((c^2-1)/12)).mul (a.pow (c^2))).div
    ((((h.plays.pow k).pow c).neg).pow ((c-1)/2))).div b, ?_⟩
  simp_rw [pow_mul] at j
  funext τ z
  simp only [pl,tinsel,crest,Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Q]
  rw [i,j,mul_pow,mul_left_comm, mul_div_assoc, mul_div_mul_comm]

public lemma plays_pl (n : m = 0 → ∀ τ (j : ℕ), (F τ 0 ^ c) ^ (p.val ^ j) ≠ 1) :
    Plays Φ D x (pl c F) := by
  obtain ⟨A,a,i⟩ := plume_factor hq hx h hm hf hc (Nat.coprime_one_left _)
  rw [pow_one] at i
  rw [i]
  refine Plays.mul ?_ a
  by_cases m0 : m = 0
  · have v τ : F τ 0 ^ D = 1 := by rw [hf,m0,pow_zero]
    have k := h.lip hx v (fun τ j z => n m0 τ j (by rw [pow_right_comm,z,one_pow]))
    have l := (h.pow c).lip hx (fun τ => by
      rw [Pi.pow_apply,Pi.pow_apply,pow_right_comm,v,one_pow]) (n m0)
    simpa [crest,front,m0] using (k.pow (c^2)).div l
  · simp [crest,front,m0]; exact .one

public lemma plays_pl_ratio (n : m = 0 → ∀ τ, F τ 0 ^ c ≠ 1)
    {l : ℕ} (hl : l.Coprime D) :
    Plays Φ D x (pl c (F^l) / pl c F) := by
  obtain ⟨A,a,i⟩ := plume_factor hq hx h hm hf hc (Nat.coprime_one_left _)
  obtain ⟨B,b,j⟩ := plume_factor hq hx h hm hf hc hl
  rw [pow_one] at i
  rw [i,j,mul_div_mul_comm]
  refine Plays.mul ?_ (b.div a)

  by_cases m0 : m = 0
  · have v τ : F τ 0 ^ D = 1 := by rw [hf,m0,pow_zero]
    have k := h.lip_ratio hx v (fun τ z => n m0 τ (by rw [z,one_pow])) hl
    have w := (h.pow c).lip_ratio hx (fun τ => by
      rw [Pi.pow_apply,Pi.pow_apply,pow_right_comm,v,one_pow]) (n m0) hl
    rw [crest,crest,div_div_div_comm,← div_pow,pow_right_comm F]
    simpa [front,m0] using (k.pow (c^2)).div w
  · simp [crest,front,m0]; exact .one

end BSD.P6.Spray.Drop.Filterglass

namespace BSD.P6.Spray.Drop.Willow

open Filter BSD.Common Hodge
open Esis Edge Polar Y Fleece Garden
open BSD.Modular hiding Cp
open GF Ell.Tate Tinsel UpperHalfPlane
open Filterglass
local notation "e" => Ell.Tate.v

variable {p : Nat.Primes} {Φ : Sea p ≃+* ℂ}
variable {D : ℕ} [NeZero D]

private lemma qpD (D : ℕ) [NeZero D] (τ : ℍ) : qp D τ ^ D = q τ := by
  have : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [qp,Function.Periodic.qParam,q,Ell.Tate.v,rho,← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

omit [NeZero D] in
private lemma qp_reciprocal (Φ : Sea p ≃+* ℂ) (D : ℕ) :
    ∃ b, Mists Φ D (fun τ => (qp D τ)⁻¹) b := by
  obtain ⟨b,h⟩ := (Rift.isUnit_X (p := p)).exists_right_inv
  refine ⟨b,.of_forall fun τ => ?_⟩
  have a := shot_X_pow Φ 1
  simp only [pow_one,Nat.cast_one] at a
  have r : shot Φ b = HahnSeries.single (-1) 1 := by
    rw [← one_mul ((HahnSeries.single _ ) _), ← map_one (shot Φ), ← h,map_mul,
      mul_comm ((shot Φ) _),mul_assoc,a]
    simp
  rw [r]
  simpa using (Reads.single (z := qp D τ) (-1) 1)

public lemma norm_mon (Φ : Sea p ≃+* ℂ) (P : Tile D) : ‖mon Φ P‖ = 1 := by
  simp [mon, norm_algebraMap', norm_zeta]

private lemma qAtom {x : Rift p} : Atom Φ D x Q := by
  have m : Mists Φ D (fun τ => Q τ 0) (Rift.X ^ D) :=
    (Mists.X.pow D).cong (qpD D)
  have d (τ) : HasDerivAt (Q τ) 0 0 := hasDerivAt_const 0 (q τ)
  have w : Whorl D x (Rift.X ^ D) 0 := by
    simpa [Rift.pull_X] using (Whorl.quiet (x := x) (NeZero.pos D)
      (Rift.X_rim (J := Set.univ)) ((Rift.calm p).zero_mem))
  have t : Take Φ D x Q (Rift.X ^ D) := ⟨_,Screen.make m Mists.zero d,w⟩
  refine ⟨fun τ _ => v_ne _,t.plays (by simp),⟨0,by simpa⟩,⟨_,m⟩,?_⟩
  exact ⟨_, ((qp_reciprocal Φ D).choose_spec.pow D).cong (fun τ => by rw [inv_pow,qpD]; rfl)⟩

private def reel (P : Tile D) : Film := fun τ z => e (Ell.loc P τ + z / rho)

omit [NeZero D] in
private lemma reel_value (P : Tile D) (τ) :
    reel P τ 0 = root D (P 1) * qp D τ ^ (P 0).val := by
  simp only [reel,zero_div,add_zero,Ell.Tate.v,rho,Ell.loc,root,qp,Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1; push_cast; ring

private lemma reel_slope (P : Tile D) (τ) :
    reel P τ 0 ^ D = q τ ^ (P 0).val := by
  rw [reel_value,root,mul_pow,pow_right_comm,(qp_primitive D).pow_eq_one,
    one_pow,one_mul,pow_right_comm,qpD]

private lemma reel_atom (P : Tile D) : Atom Φ D (mon Φ P) (reel P) := by
  have m : Mists Φ D (fun τ => reel P τ 0) (mon Φ P) :=
    (mists_mon Φ P).cong (fun τ => (reel_value P τ).symm)
  have d τ : HasDerivAt (reel P τ) (reel P τ 0) 0 := by
    convert! (deriv_v _).comp 0
      (((hasDerivAt_id' (0:ℂ)).div_const rho).const_add (Ell.loc P τ)) using 1
    unfold reel
    field_simp [rho_ne]
  have t : Take Φ D (mon Φ P) (reel P) (mon Φ P) :=
    ⟨_, Screen.make m m d,.pulse⟩
  refine ⟨fun _ _ => v_ne _, t.plays (norm_mon ..), ⟨1,by simpa⟩,⟨_,m⟩,?_⟩
  refine ⟨_, ((Mists.C (zeta Φ (P 1))⁻¹).mul
    ((qp_reciprocal Φ D).choose_spec.pow (P 0).val)).cong ?_⟩
  intro τ
  rw [reel_value,map_inv₀,thru_zeta,mul_inv,inv_pow]

private lemma e_pow (z) (k : ℕ) : e z ^ k = e (k • z) := by
  unfold Ell.Tate.v
  rw [← Complex.exp_nat_mul,nsmul_eq_mul,mul_left_comm]

variable {c k : ℕ} {P : Tile D}

private lemma reel_ne (hp : c • P ≠ 0) (M : Label D) (τ) :
    reel (display M P) τ 0 ^ c ≠ 1 := by
  have q : c • Ell.loc (display M P) τ ∉ Ell.lattice τ := by
    rw [← Wave.per_lattice,map_nsmul,Wave.per_loc]
    exact nsmul_spot_ne hp M
  rw [reel,zero_div,add_zero,e_pow]
  simpa using (ok_v q).2 0

private lemma reel_pl (hc : c.Coprime 6) (hp : c • k • P ≠ 0) (M : Label D) (τ) :
    let F := pl c (reel (display M P)^k) τ
    let t := thetaAt c τ (spot M (k • P))
    F 0 = t ∧ HasDerivAt F (t * (k * V c (k • P) M τ)) 0 := by
  let w := k • Ell.loc (display M P) τ
  have a : per τ w = spot M (k • P) := by rw [map_nsmul,map_nsmul,Wave.per_loc]; rfl
  have b : c • per τ w ≠ 0 := by rw [a]; exact nsmul_spot_ne hp _
  constructor
  · rw [← a,thetaAt_tinsel τ hc w b,pl, Pi.pow_apply,Pi.pow_apply,
      reel,zero_div,add_zero,e_pow]
  have d := tinsel_fiber hc hp M τ w a
  have e0 : (k:ℂ) * (0/ rho) = 0 := by simp
  rw [← e0] at d
  convert! d.comp 0 (((hasDerivAt_id' (0:ℂ)).div_const rho).const_mul (k:ℂ)) using 1
  · funext z
    simp [pl,reel,Function.comp,w,e_pow,smul_add]
  · field_simp [rho_ne]

private lemma reel_pl_one (hc : c.Coprime 6) (hp : c • P ≠ 0) (M : Label D) (τ) :
    let F := pl c (reel (display M P)) τ
    let t := thetaAt c τ (spot M P)
    F 0 = t ∧ HasDerivAt F (t * V c P M τ) 0 := by
  simpa using reel_pl hc (k := 1) (P := P) (by simpa using hp) M τ

@[expose] public section

structure Face (Φ : Sea p ≃+* ℂ) (c : ℕ) (P : Tile D) (M : Label D)
    (t : (Rift p)ˣ) (d : Rift p) : Prop where
  nz : c • P ≠ 0
  val : Mists Φ D (fun τ => thetaAt c τ (spot M P)) t
  reciprocal : Mists Φ D (fun τ => (thetaAt c τ (spot M P))⁻¹) (t⁻¹ : (Rift p)ˣ)
  slope : Mists Φ D (fun τ => V c P M τ) d

def Clean (Φ : Sea p ≃+* ℂ) (P : Tile D) (M : Label D)
    (t : (Rift p)ˣ) (d : Rift p) : Prop :=
  Whorl D (mon Φ (display M P)) t (t*d) ∧ ‖(t : Rift p)‖ = 1

omit [NeZero D] in
lemma MistsNat (n : ℕ) : Mists Φ D (fun _ => (n:ℂ)) n :=
  by simpa using Mists.intCast (Φ := Φ) (D := D) n

variable (hc : c.Coprime 6) (hcd : c.Coprime D)
  {M : Label D} {t t' : (Rift p)ˣ} {d d' : Rift p}

include hc hcd

lemma Face.regular (f : Face Φ c P M t d)
    (n : ∀ j : ℕ, (c*p.val^j) • P ≠ 0) :
    Clean Φ P M t d := by
  refine (plays_pl qAtom (norm_mon ..).le (reel_atom (display M P)) (ZMod.val_lt _)
    (reel_slope _) hcd ?_).read ?_
  · intro _ τ j
    rw [← pow_mul]
    exact reel_ne (n j) M τ
  exact Screen.make (f.val.cong (fun τ => (reel_pl_one hc f.nz M τ).1.symm))
    (f.val.mul f.slope) (fun τ => (reel_pl_one hc f.nz M τ).2)

lemma Face.quotient (f : Face Φ c P M t d) (g : Face Φ c (k • P) M t' d')
    (hk : k.Coprime D) :
    Clean Φ P M (t'/t) (k*d'-d) := by
  refine (plays_pl_ratio qAtom (norm_mon ..).le (reel_atom (display M P)) (ZMod.val_lt _)
    (reel_slope _) hcd (fun _ => reel_ne f.nz M) hk).read ?_
  let a := g.val.mul f.reciprocal
  refine Screen.make (a.cong ?_) (a.mul (((MistsNat k).mul g.slope).sub f.slope)) ?_
  all_goals
    intro τ
    obtain ⟨u,s⟩ := reel_pl_one hc f.nz M τ
    obtain ⟨v,r⟩ := reel_pl hc g.nz M τ

  · rw [Pi.div_apply,Pi.div_apply,v,u,div_eq_mul_inv]
  · have h := thetaAt_ne hc τ.2 (nsmul_spot_ne f.nz M)
    convert! r.div s (by rwa [u]) using 1
    rw [u,v]
    field_simp

end

end BSD.P6.Spray.Drop.Willow

end OAI.NumberTheory.BirchSwinnertonDyer
