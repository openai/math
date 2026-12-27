module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ModelThm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Dowse

/-!
# Kato claim from the determinant on screens
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Common Patch Brand PowerSeries Function
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {τ : Branch p}
    {y : E.cofShape → ℤ} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
    (h : E.Kato S τ y b z)

local notation "R" => Λ p
local notation "Z" => ℤ_[p]
local notation "η" => wind τ

private theorem axle :
    ∃ g, ∃ a : Z, a ≠ 0 ∧ (E.gear p η g - 1).det = C a := by
  obtain ⟨k,hk⟩ := E.exists_comm_det p
  exact ⟨_,_,hk,E.axle_det p η k⟩

private theorem beacon (q : Primes) (hne : q ≠ p) :
    Nonempty (Beacon q (E.cof.act p) η (E.token p η q)) :=
  ⟨{ rep := E.cof.atPrime q p
     action := fun _ => rfl
     poly := E.localPoly p q
     start := E.coeff_zero_localPoly p q
     value := rfl
     matches_poly := by rw [E.map_localPoly hne, E.ash_charpoly hne.symm, EC.reverse_map] }⟩

private def cuff (v : E.cofShape → R) : (E.cofShape → R) →ₗ[R] R where
  toFun := E.brace v
  map_add' := E.brace_add_right v
  map_smul' := fun r x => E.brace_smul_right v x r

local notation "π" => GalS.proj ℚ S
local notation "M" => Crew h.eligible τ
local notation "v" => (fun i => (y i : R))

private lemma lower_column {w : Γ → E.cofShape → R} (r : Relative S (E.gear p η) w) :
    ∃ W : (M).Pr, ∀ g, W.val (π g) = w g :=
  descend M w r.continuous r.law r.quiet r.arch

/-- Second column before the Euler factors. -/
def pilot : (M).Pr := (lower_column h h.relative).choose

lemma pilot_val (g) : (pilot h).val (π g) = z g :=
  (lower_column h h.relative).choose_spec g

/-- First column. -/
def post : (M).Pr := (lower_column h h.mast).choose

lemma post_val (g) : (post h).val (π g) = E.mast y τ g :=
  (lower_column h h.mast).choose_spec g

theorem receipt {D : Screen R (Γ × E.cofShape)}
    (m : Model S (E.gear p η) D) :
    Receipt D ![uncurry (E.mast y τ), uncurry (E.fare p η S • z)]
      (post h) (E.fare p η S • pilot h) := by
  refine roster_receipt (h.eligible.ready_wind τ) m h.eligible.mem E.card_shape _ _ _
    (fun i g j => ?_)
  fin_cases i
  · exact congrFun (post_val h g).symm j
  · exact congrArg (E.fare p η S • ·) (congrFun (pilot_val h g).symm j)

private theorem anchor : Anchor M v (post h) := by
  obtain ⟨w,hw⟩ := h.vane.pair_cast R
  refine ⟨fun σ => ?_,fun x hx => ?_,?_⟩
  · obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
    exact (post_val h g).symm
  · obtain ⟨a,ha⟩ := h.vane.spans_gear (wind_conj τ) (.of_ne_zero (by norm_num))
      ((act_eq (E.gear p η qbarConj) x).symm.trans hx)
    exact ⟨a,ha.symm⟩
  · refine ⟨-cuff w,?_⟩
    change -E.brace w v = 1
    rw [← E.brace_comm,hw]

private theorem standard (credit : Backed h) :
    ∃ Y W : (M).Pr,
      (∀ g, Y.val (π g) = E.mast y τ g) ∧
      (∀ g, W.val (π g) = z g) ∧
      BaseSettlement p _ (forgetPr _ W) (C b)
        (fun w => C (E.brace (fun i => (y i : Z)) w)) := by
  have hp := h.eligible.mem
  have hr := h.eligible.ready_wind τ
  obtain ⟨D,m⟩ := exists_model hp hr
  have cap := (receipt h m).capture (fun _ _ hh => dvr_slot _ hh) _ (credit D m)
  obtain ⟨w,hw⟩ := h.vane.pair_cast Z
  exact ⟨_,_,post_val h,pilot_val h,
    settle_lattice hp hail (E.token p η) (fun q => beacon q q.prop.2)
      hr axle (anchor h) ((map_ne_zero_iff C C_injective).mpr h.ne) cap
      _ ⟨w, by rw [hw,map_one]⟩⟩

theorem clearance_kato
    (li : LinearIndependent R ![post h,E.fare p η S • pilot h])
    (P : Ideal R) [P.IsPrime] (hh : P.height = 1) :
    Clearance p P.primeCompl (post h) (pilot h) (E.fare p η S) :=
  clearance_lattice h.eligible.mem hail (E.token p η) (fun q => beacon q q.prop.2)
    (h.eligible.ready_wind τ) (anchor h) li P hh

open _root_.CategoryTheory CategoryTheory
open _root_.Matrix Matrix

/-- A certificate exhibiting the lattice as another standard one, and
compatibly transporting reciprocity to a backed class there. -/
@[expose] def Ferry (_ : E.Kato S τ y b z) (L : Berth (E.cof.act p)) : Prop :=
  ∃ (A : EC ℚ) (u : Matrix A.cofShape E.cofShape Z)
    (n k : Z) (y' : A.cofShape → ℤ),
    n ≠ 0 ∧
    (∀ g, u * E.cof.act p g = A.cof.act p g * u) ∧
    (∀ x, ∃ w, u *ᵥ (L.mat *ᵥ x) = n • w) ∧
    (∀ w, ∃ x, u *ᵥ (L.mat *ᵥ x) = n • w) ∧
    (∀ w, A.brace (fun i => (y' i : Z)) (u *ᵥ w) =
      k * E.brace (fun i => (y i : Z)) w) ∧
    ∃ h' : A.Kato S τ y' (k*b) (fun g => u.map C *ᵥ z g), Backed h'


section
variable {I J : Type} [Fintype I] [Fintype J]

private theorem square_bij {D : Type} [CommRing D]
    (same : Fintype.card I = Fintype.card J)
    (U : Matrix J I D) (onto : Surjective U.mulVec) :
    Bijective U.mulVec := by
  classical
  let e := LinearEquiv.funCongrLeft D D (Fintype.equivOfCardEq same)
  let f := e.toLinearMap.comp U.toLin'
  have hs : Surjective f := e.surjective.comp onto
  exact ⟨fun _ _ h => Module.End.injective_of_surjective _ _ hs (congrArg e h), onto⟩

private theorem map_onto (U : Matrix J I Z) (onto : Surjective U.mulVec) :
    Surjective (U.map C).mulVec := by
  classical
  let f := (U.map C).toLin'
  have top := (Pi.basisFun R J).span_eq
  refine LinearMap.range_eq_top (f := f) |>.mp <|
    top_unique (top.symm.le.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  obtain ⟨x,hx⟩ := onto (Pi.single j 1)
  refine ⟨C ∘ x, (funext (C.map_mulVec U x)).symm.trans (funext fun k => ?_)⟩
  simp [hx, Pi.single_apply]


omit [Fintype J] in
private theorem divide (T : Matrix J I Z) {n : Z} (hn : n ≠ 0)
    (h : ∀ x, ∃ w, T *ᵥ x = n • w)
    (g : ∀ w, ∃ x, T *ᵥ x = n • w) :
    ∃ U : Matrix J I Z, T = n • U ∧ Surjective U.mulVec := by
  classical
  choose c hc using fun i => h (Pi.single i 1)
  let U := Matrix.of fun j i => c i j
  have eq : T = n • U := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [hc,smul_mulVec]
    congr 1
    simp [U]
    rfl
  refine ⟨U,eq,fun y => ?_⟩
  obtain ⟨x,hx⟩ := g y
  rw [eq,smul_mulVec] at hx
  exact ⟨x,smul_right_injective _ hn hx⟩

variable [DecidableEq I] [DecidableEq J]

private def across {ρ : RepMat Γ I Z} {σ : RepMat Γ J Z}
    (l : Ready S (ocean ρ η)) (r : Ready S (ocean σ η))
    (u : Matrix J I Z) (comm : ∀ g, u * ρ g = σ g * u) :
    roster l R ⟶ roster r R where
  hom := actL R (u.map C)
  cont := IsModuleTopology.continuous_of_linearMap _
  comm g x := by
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ g
    change act _ (act (η g • (ρ g).map C) _) = act (η g • (σ g).map C) (act _ _)
    rw [← mul_act, ← mul_act, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, comm]

end


/-- The screen result plus certificates imply both the determinant and
length conclusions. This implication doesn't use P7. -/
theorem claim_of_credit (credit : Backed h)
    (each : ∀ L, Ferry h L) : Claim h := by
  obtain ⟨Y,W,e,w,base⟩ := standard h credit
  refine ⟨Y,W,e,w,credit,fun L => ?_⟩
  obtain ⟨A,u,n,k,y',hn,comm,inc,out,pair,h',credit'⟩ := each L
  simp only [mulVec_mulVec] at inc out
  obtain ⟨U,eq,onto⟩ := divide _ hn inc out
  obtain ⟨_,W',_,w',base'⟩ := standard h' credit'
  have uc g : U * L.action g = A.cof.act p g * U := by
    apply smul_right_injective _ hn
    beta_reduce
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← eq,
      Matrix.mul_assoc, L.comm, ← Matrix.mul_assoc, comm, Matrix.mul_assoc]
  have left := h.eligible.ready_wind τ
  have right := h'.eligible.ready_wind τ
  have here := (L.float τ).ready left
  let f := across left right u comm
  let j := across here right U uc
  have same := E.card_shape.trans A.card_shape.symm
  have : IsIso j := by
    have bij : Bijective j.hom := square_bij same _ (map_onto U onto)
    exact j.isIso (j.cont.isClosedEmbedding bij.1).isEmbedding bij.2
  let s := Equiv.ofBijective U.mulVec (square_bij same U onto)

  have fw : f.H1 (forgetPr _ W) = forgetPr _ W' := by
    suffices f.pr W = W' from congrArg (forgetPr _) this
    apply Subtype.ext
    funext g
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ g
    rw [w']
    exact congrArg ((u.map C).mulVec) (w g)
  have hk : k ≠ 0 := left_ne_zero_of_mul h'.ne
  refine @Length.change _ _ _ _ _ _ _ _ _ _ _ _ (C b) _ (hail.unram _ here) _ base
    f s j this (C k) (C n)
    ((map_ne_zero_iff C C_injective).mpr hk) ((map_ne_zero_iff C C_injective).mpr hn)
    (fun x => ?_) (fun w => C (A.brace (fun i => (y' i : Z)) w)) (fun x => ?_) ?_
  · have e : (n • U).map C = C n • U.map C := by ext; simp
    change act (u.map C) (act (L.mat.map C) _) = _ • act (U.map C) _
    rw [← mul_act, ← Matrix.map_mul, eq,e,smul_act]
  · change C n * C (A.brace _ (U *ᵥ x)) = C k * C (E.brace _ (L.mat *ᵥ x))
    rw [← map_mul,← map_mul, ← pair, mulVec_mulVec,eq,smul_mulVec,A.brace_smul_right]
  · erw [← map_mul,fw]
    exact base'

end BSD.P6.Length

namespace BSD.P6.Length

/-! ## Large primes via absolute irreducibility -/

open Common Patch PowerSeries Function _root_.Matrix Matrix
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Z" => ℤ_[p]

private theorem full {F : Type} [CommRing F]
    {ρ σ : RepMat Γ ι F}
    (span : Submodule.span F (Set.range ρ) = ⊤)
    (U : Matrix ι ι F) (h : ∀ g, U * σ g = ρ g * U)
    {i j : ι} (one : U i j = 1) : Surjective U.mulVec := by
  let x : ι → F := Pi.single j (1 : F)
  let y := U *ᵥ x
  have e : y i = 1 := by simpa [y,x] using one
  have cover (A : Matrix ι ι F) : A *ᵥ y ∈ U.toLin'.range := by
    have mem : A ∈ Submodule.span F (Set.range ρ) := span.symm ▸ trivial
    induction mem using Submodule.span_induction with
    | mem A hm =>
      obtain ⟨g,rfl⟩ := hm
      exact ⟨σ g *ᵥ x, show U *ᵥ _ = _ *ᵥ U *ᵥ x by rw [mulVec_mulVec,mulVec_mulVec,h]⟩
    | zero => rw [zero_mulVec]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [add_mulVec]; exact U.toLin'.range.add_mem ha hb
    | smul _ _ _ ha => rw [smul_mulVec]; exact U.toLin'.range.smul_mem _ ha

  intro z
  let A := Matrix.of fun k l => if l = i then z k else 0
  have hz : A *ᵥ y = z := funext fun k => by simp [A,mulVec,dotProduct,e]
  exact hz ▸ cover A

open IsDiscreteValuationRing in
private theorem homothetic [Nonempty ι] {ρ : RepMat Γ ι Z}
    (h : Vertical ρ 0) (L : Berth ρ) :
    ∃ (U : Matrix ι ι Z) (n : Z), n ≠ 0 ∧ L.mat = n • U ∧ Surjective U.mulVec := by
  obtain ⟨⟨i,j⟩,_,min⟩ := Finset.exists_min_image Finset.univ
    (fun ij : ι × ι => addVal Z (L.mat ij.1 ij.2)) Finset.univ_nonempty
  let n := L.mat i j
  choose w hw using fun a b => addVal_le_iff_dvd.mp (min (a,b) (Finset.mem_univ _))
  let U := Matrix.of w
  have eq : L.mat = n • U := Matrix.ext hw
  have hn : n ≠ 0 := by
    intro z
    exact L.det_ne (by rw [eq,z, zero_smul, det_zero])
  have one : U i j = 1 :=
    mul_left_cancel₀ hn ((hw i j).symm.trans (mul_one _).symm)
  refine ⟨U,n,hn,eq,?_⟩

  let f : Z →+* ZMod p.val := PadicInt.toZMod
  rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit f
  rw [f.map_det, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  change Surjective (f.mapMatrix U).mulVec
  refine full (σ := pushM f L.action) h.span _ (fun g => ?_)
    (show f (U i j) = 1 by rw [one,map_one])
  have uc : U * L.action g = ρ g * U := by
    apply smul_right_injective _ hn
    beta_reduce
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← eq, L.comm]
  exact (map_mul f.mapMatrix _ _).symm.trans
    ((congrArg f.mapMatrix uc).trans (map_mul _ _ _))


open Filter Brand

/-- At cofinitely many p, the determinant result for a single curve gives
the claim on every lattice, since a change of lattice amounts to homothety. -/
theorem claim_large (E : EC ℚ)
    (h : ∀ᶠ p in cofinite, ∀ {S : Finset Primes} {τ : Branch p} {y b z}
      (h : E.Kato S τ y b z), Backed h) :
    ∀ᶠ p in cofinite, ∀ {S : Finset Primes} {τ : Branch p} {y b z}
      (h : E.Kato S τ y b z), Claim h := by
  filter_upwards [E.patch_vertical,h] with p vert back S τ y b z h
  refine claim_of_credit h (back h) (fun L => ?_)
  have : Nonempty E.cof.ι := Fintype.card_pos_iff.mp (E.card_shape.symm ▸ (by decide : 0 < 2))
  obtain ⟨U,n,hn,eq,onto⟩ := homothetic (vert 0) L
  refine ⟨E,1,n,1,y,hn,by simp,fun x => ?_,fun w => ?_,by simp,?_⟩
  · exact ⟨U *ᵥ x, by rw [one_mulVec,eq,smul_mulVec]⟩
  · obtain ⟨x,rfl⟩ := onto w
    exact ⟨x, by rw [one_mulVec,eq,smul_mulVec]⟩
  · have m : (1 : Matrix E.cofShape E.cofShape ℤ_[p]).map C = 1 :=
      map_one C.mapMatrix
    simp only [m,one_mulVec,one_mul]
    exact ⟨h,back h⟩

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
