module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Tempo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Podium
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coset

/-!
# Ready points under Hecke operators

`stone` (diamond) and `drum` (prime Hecke operator).
For modular invariance the calculation works the same way
as for modular forms. For Galois invariance the p upper
terms are permuted according to the cyclotomic character.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct


open UpperHalfPlane Auto CongruenceSubgroup Hecke
open scoped MatrixGroups ModularForm

variable {N : ℕ} {A : AV ℚ} {x : A.pt (via F)}

lemma turn_mul (g h : GQ) : turn (g*h) x = turn h (turn g x) := by
  rw [turn,turn,turn,remap_remap]
  congr 2
  exact RingHom.ext (F.slash_mul g h)


lemma stone_unit (γ : SL(2,ℤ)) (h : γ ∈ Gamma0 N) : IsUnit (γ 1 1 : ZMod N) :=
  (Group.isUnit (⟨γ,h⟩ : Gamma0 N)).map (Gamma0Map N)

private lemma move (hx : Ready N x) (a b : Gamma0 N) (e : Gamma0Map N a = Gamma0Map N b) :
    turn (GQ.int a) x = turn (GQ.int b) x := by
  let p := a * b⁻¹
  have hp : (p : SL(2,ℤ)) ∈ Gamma1 N := by
    refine gamma1_of p (Gamma0_mem.mp p.property) ?_
    change Gamma0Map N p = 1
    rw [show p = a * b⁻¹ from rfl,map_mul,e,←map_mul,mul_inv_cancel,map_one]
  rw [show a = p*b by simp [p], Subgroup.coe_mul,map_mul,turn_mul,hx.slash p hp]

variable [NeZero N]

lemma stone_diag (u : (ZMod N)ˣ) : ∃ γ : SL(2,ℤ), γ ∈ Gamma0 N ∧
    (γ 1 1 : ZMod N) = u ∧ GF.red N γ = GL2.diag u⁻¹ u := by
  obtain ⟨γ,e⟩ := exists_red (GL2.diag u⁻¹ u) (by simp)
  refine ⟨γ,Gamma0_mem.mpr ?_,?_,e⟩
  · simpa using congrArg (fun M => M 1 0) e
  · simpa using congrArg (fun M => M 1 1) e

open scoped Classical in
def stone (d : ZMod N) (x : A.pt (via F)) : A.pt (via F) :=
  if h : IsUnit d then turn (GQ.int (stone_diag h.unit).choose) x else 0


lemma stone_zero {d : ZMod N} (h : ¬ IsUnit d) : stone d x = 0 := by
  simp [stone,h]

lemma stone_turn (hx : Ready N x) {d : ZMod N} {γ : SL(2,ℤ)} (hg : γ ∈ Gamma0 N)
    (hd : (γ 1 1 : ZMod N) = d) :
    stone d x = turn (GQ.int γ) x := by
  have hu := hd ▸ stone_unit γ hg
  rw [stone,_root_.dite_eq_left hu]
  obtain ⟨h,k,-⟩ := (stone_diag hu.unit).choose_spec
  exact move hx ⟨_,h⟩ ⟨_,hg⟩ (k.trans hd.symm)

lemma stone_ready (hx : Ready N x) (d : ZMod N) : Ready N (stone d x) := by
  by_cases hu : IsUnit d
  swap
  · rw [stone_zero hu]
    constructor <;> intros <;> simp
  obtain ⟨a,ha,k,e⟩ := stone_diag hu.unit
  change _ = d at k
  rw [stone_turn hx ha k]
  constructor
  · intro γ hγ
    rw [← turn_mul, ← map_mul]
    let b : Gamma0 N := ⟨_,Gamma1_in_Gamma0 _ hγ⟩
    have h : Gamma0Map N b = 1 := ((Gamma1_mem ..).mp hγ).2.1
    let a' : Gamma0 N := ⟨a,ha⟩
    have e' := move hx (a'*b) a' (by rw [map_mul,h,mul_one])
    exact e'
  · intro σ
    rw [shine,turn,remap_remap]
    apply hx.compare
    intro f hf
    change F.gal σ _ = F.slash _ f
    have eq : GF.red N a * dmat N σ = dmat N σ * GF.red N a := by
      rw [e]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply,dmat,mul_comm]
    exact (F.gal_slash σ hf.level eq).trans (by rw [hf.gal])

variable {p : ℕ} [NeZero p]

private lemma qp_upper (p : ℕ) (b : ℤ) [NeZero p] :
    qp 1 ((b / p : ℚ) : ℂ) = root p b := by
  rw [root_int]
  simp [qp,Function.Periodic.qParam,mul_div_assoc]

omit [NeZero N] in
private lemma upper_gal {f : F} (hf : Rational N f)
    (σ : ℂ ≃+* ℂ) (b c : ℤ) (h : (b : ZMod p) * (cyc p σ).val = c) :
    F.gal σ (F.slash (GQ.upper (b / p)) f) = F.slash (GQ.upper (c / p)) f := by
  have hq : f.mer.HasQ 1 (F.qexp 1 f) := by
    apply F.qexp_spec (by decide)
    suffices GQ.upper (1 : ℕ) = GQ.int ModularGroup.T by
      rw [Mer.Period, ← F.mer_slash,this,hf.slash _ T_mem]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]
  have hb := hq.upper (b / p)
  rw [← F.mer_slash] at hb
  have eq := (F.q_gal σ hq).unique (by rw [hf.gal]; exact hq)
  apply F.ext
  refine (F.q_gal σ hb).ext ?_
  rw [coeffMap_scale,eq,F.mer_slash]
  · exact hq.upper _
  · simp only [Units.val_mk0,qp_upper,map_root,h]


private lemma u_gal (hx : Ready N x) (σ : ℂ ≃+* ℂ) (b c : ℤ)
    (h : (b : ZMod p) * (cyc p σ).val = c) :
    shine σ (turn (uMat p b) x) = turn (uMat p c) x := by
  rw [shine,turn,turn,remap_remap]
  apply hx.compare
  intro f hf
  change F.gal σ (F.slash _ f) = F.slash _ f
  have m (a : ℚ) :
      uMat p a = GQ.upper (a / p) * GQ.diag 1 p (by simpa using NeZero.pos p) := by
    have hp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,hp]
  rw [m,m,F.slash_mul,F.slash_mul,F.gal_diag,upper_gal hf σ b c h]

private lemma u_eq (hx : Ready N x) (b c : ℤ) (h : (b : ZMod p) = c) :
    turn (uMat p b) x = turn (uMat p c) x := by
  let σ := RingEquiv.refl ℂ
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective ((b : ZMod p) * ((cyc p σ)⁻¹).val)
  have e : (a : ZMod p) * (cyc p σ).val = b := by rw [ha,mul_assoc]; simp
  rw [← u_gal hx σ a b e, ← u_gal hx σ a c (e.trans h)]

def wheels (p : ℕ) [NeZero p] (x : A.pt (via F)) : A.pt (via F) :=
  ∑ b : ZMod p, turn (uMat p b.val) x


private lemma wheels_gal (hx : Ready N x) (σ : ℂ ≃+* ℂ) :
    shine σ (wheels p x) = wheels p x := by
  rw [wheels,map_sum]
  refine Fintype.sum_equiv (cyc p σ).mulRight _ _ fun b => ?_
  let c := (cyc p σ).mulRight b
  have e : ((b.val : ℤ) : ZMod p) * (cyc p σ).val = ((c.val : ℤ) : ZMod p) := by simp [c]
  simpa [c] using u_gal hx σ b.val c.val e

open scoped Fin.CommRing in
lemma wheels_low (hx : Ready N x) (q : Nat.Primes) (hq : ¬ q.val ∣ N) :
    wheels q x = ∑ u, turn (low N q u) x := by
  rw [wheels]
  symm
  have hu : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime ..).mpr
    (q.prop.coprime_iff_not_dvd.mpr hq).symm
  refine Fintype.sum_equiv ((ZMod.finEquiv q).toEquiv.trans hu.unit.mulLeft) _ _ fun i => ?_
  let b := hu.unit.mulLeft (ZMod.finEquiv q i)
  have e : low N q i = uMat q ((N * (i.val:ℤ):ℤ):ℚ) := by
    ext k j; fin_cases k <;> fin_cases j <;> simp [low,GQ.mul_apply]
  have hi : ZMod.finEquiv q i = (i.val : ZMod q) := by
    rw [←map_natCast (ZMod.finEquiv q) i.val]
    simp
  rw [e]
  have h : ((N * (i.val:ℤ):ℤ) : ZMod q) = ((b.val : ℤ) : ZMod q) := by simp [b,hi]
  simpa only [Int.cast_natCast] using! u_eq hx _ _ h

private lemma transition (hx : Ready N x) (d e : ZMod N) (δ : SL(2,ℤ))
    (hd : d = (δ 0 0 : ZMod N) * e)
    (hz : 0 = (δ 1 0 : ZMod N) * e) :
    turn (GQ.int δ) (stone d x) = stone e x := by
  have det := congrArg (fun n : ℤ => (n : ZMod N)) δ.property
  rw [Matrix.det_fin_two] at det
  simp at det
  have he : d * (δ 1 1 : ZMod N) = e := by
    rw [hd]
    linear_combination e * det - (δ 0 1 : ZMod N) * hz
  by_cases hu : IsUnit d
  · have hv : IsUnit e := isUnit_of_dvd_unit (Dvd.intro_left _ hd.symm) hu
    have hδ : δ ∈ Gamma0 N := Gamma0_mem.mpr (hv.mul_left_eq_zero.mp hz.symm)
    obtain ⟨γ,hγ,h,-⟩ := stone_diag hu.unit
    change _ = d at h
    rw [stone_turn hx hγ h, ←turn_mul, ←map_mul]
    exact (stone_turn hx (mul_mem hγ hδ) (by
      change Gamma0Map N (⟨γ,hγ⟩ * ⟨δ,hδ⟩) = _
      rw [map_mul]
      change (γ 1 1 : ZMod N) * _ = _
      rw [h]
      exact he)).symm
  · have hv : ¬ IsUnit e := fun h => hu (isUnit_of_dvd_unit ⟨_,he.symm⟩ h)
    rw [stone_zero hu, stone_zero hv, map_zero]

private lemma stone_one (hx : Ready N x) : stone (1 : ZMod N) x = x := by
  rw [stone_turn hx (one_mem _) (by simp)]
  exact hx.slash 1 (one_mem _)

def drum (N : ℕ) [NeZero N] (q : Nat.Primes) (x : A.pt (via F)) : A.pt (via F) :=
  wheels q x + turn (vMat q) (stone (q.val : ZMod N) x)

open Delta

private lemma drum_sum (hx : Ready N x) (q : Nat.Primes) :
    drum N q x = ∑ i : Idx q,
      turn (rat (rep i)) (stone ((rep i).1 0 0 : ZMod N) x) := by
  rw [Fintype.sum_option,rat_none,drum,add_comm,wheels]
  simp only [rat_some]
  simp [rep,stone_one hx]


lemma drum_ready (hx : Ready N x) (q : Nat.Primes) : Ready N (drum N q x) := by
  constructor
  · intro γ hg
    obtain ⟨π,hπ⟩ := perm (ℓ:=q) γ
    rw [drum_sum hx,map_sum]
    refine Fintype.sum_equiv π _ _ fun i => ?_
    obtain ⟨δ,e⟩ := hπ i
    have z (j : Idx q) : (rep j).1 1 0 = 0 := by cases j <;> rfl
    have a := congrArg (fun m => (m.1 0 0 : ZMod N)) e
    have b := congrArg (fun m => (m.1 1 0 : ZMod N)) e
    rw [Gamma1_mem] at hg
    simp [val_right,val_smul,Matrix.mul_apply,Fin.sum_univ_two,z,hg] at a b
    rw [←turn_mul,←rat_right,e,rat_smul,turn_mul,transition hx _ _ _ a b]
  · intro σ
    have commute (y : A.pt (via F)) :
        shine σ (turn (vMat q) y) = turn (vMat q) (shine σ y) := by
      simp only [shine,turn,remap_remap]
      congr 2
      exact RingHom.ext (F.gal_diag σ q 1 (by simpa using q.prop.pos))
    rw [drum,map_add,wheels_gal hx,commute,(stone_ready hx _).gal]

lemma tune_drum (q : Nat.Primes) (w : Forms A) :
    tune (drum N q x) w = U q (tune x w) + V q (tune (stone (q.val : ZMod N) x) w) := by
  rw [drum,map_add,LinearMap.add_apply,wheels,map_sum,LinearMap.sum_apply]
  simp only [tune_turn,U_apply,V_apply]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
