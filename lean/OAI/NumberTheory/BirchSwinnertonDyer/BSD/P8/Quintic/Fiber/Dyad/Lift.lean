module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.LocalImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-! # Quadratic solubility at two -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad
open Common CategoryTheory Cubic IsLocalRing
open scoped LocalIntAlgebra

open Local QuadraticAlgebra WeierstrassCurve
open scoped Classical LocalNorm

abbrev C := Ω K
abbrev U := LocalFld.ur K 5
abbrev V := P6.Three89.W (-4)
abbrev F := P6.Three89.F1

variable (c : Chart C)

def rise (g : GalAbs K) : C →ₐ[O] C :=
  g.toAlgHom.restrictScalars O

abbrev roll (g : GalAbs K) := E.mapPts (rise g)

def Pins (p : E.pts C) :=
  ∀ g, residueStep 5 g = 0 → roll g p = p

section

variable {A : Type} [CommRing A] [Algebra O A] (i : A →ₐ[O] C)

def pass : L A →ₐ[O] C where
  toFun z := i z.re + i z.im*(1+c.u)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp; ring
  map_mul' x y := by
    simp [map_ofNat]
    linear_combination -i x.im*i y.im*c.sq
  commutes' x := by
    change i (algebraMap O A x) + i 0*(1+c.u) = _
    simp

lemma pass_j : (pass c i).comp j = i := by
  ext x
  change i x + i 0*_ = _
  simp

lemma pass_g (g : GalAbs K) (e : ∀ x, g (i x) = i x) :
    (rise g).comp (pass c i) =
      if g c.u = c.u then pass c i else (pass c i).comp σ := by
  ext z
  change g (i z.re + i z.im*(1+c.u)) = _
  rw [map_add, map_mul, map_add, map_one, e, e]
  split
  · next h => rw [h]; rfl
  · next h =>
    rw [show g c.u = _ from (c.sign c (onQ g)).resolve_left h]
    change _ = i (star z).re + i (star z).im*_
    simp [map_ofNat]
    ring

lemma from_ring (x : E.pts A)
    (fixed : ∀ g : GalAbs K, residueStep 5 g = 0 → ∀ a, g (i a) = i a)
    (tr : ∃ z : E.pts (L A), z+E.mapPts σ z = E.mapPts j x) :
    ∃ y : E.pts C, ∀ g, residueStep 5 g = 0 →
      roll g y = if g c.u = c.u then y else E.mapPts i x-y := by
  obtain ⟨z, hz⟩ := tr
  have e := congrArg (E.mapPts (pass c i)) hz
  rw [map_add, GS.mapPts_mapPts, GS.mapPts_mapPts, pass_j] at e
  refine ⟨E.mapPts (pass c i) z, fun g hg => ?_⟩
  rw [roll, GS.mapPts_mapPts, pass_g c i g (fixed g hg)]
  split
  · rfl
  · exact eq_sub_of_add_eq' e

end

lemma from_field (T : Type) [NontriviallyNormedField T] [LocalFld T]
    [NormedAlgebra K T]
    (ur : localRam K T = 1)
    (f : T →ₐ[O] C) (hf : ∀ g : GalAbs K, residueStep 5 g = 0 → ∀ a, g (f a) = f a)
    (p : E.pts T) :
    ∃ y : E.pts C, ∀ g, residueStep 5 g = 0 →
      roll g y = if g c.u = c.u then y else E.mapPts f p-y := by
  let : IsScalarTower O (LocalInt T) T := LocalInt.scalarTower K T
  have span : Ideal.span {(2 : LocalInt T)} = maximalIdeal _ := by
    rw [← map_ofNat (algebraMap O _) 2, LocalFld.span_eq_maximalIdeal T]
    exact (LocalFld.val_algebraMap K T (2 : O)).trans (by
      rw [ur, pow_one]
      exact (LocalFld.span_eq_maximalIdeal K).mp span_two)
  let i := IsScalarTower.toAlgHom O (LocalInt T) T
  obtain ⟨x, hx⟩ := (space W).map_surjective_valuation i.comp_algebraMap p
  change E.mapPts i x = p at hx
  subst p
  simp only [GS.mapPts_mapPts]
  exact from_ring c _ x (fun _ hg _ => hf _ hg _)
    (trace_surjective (fun _ _ => mul_left_cancel₀ (by norm_num)) span x)

lemma fiber (p : E.pts C) (h : Pins p) :
    ∃ y : E.pts C, ∀ g, residueStep 5 g = 0 →
      roll g y = if g c.u = c.u then y else p-y := by
  obtain ⟨t, rfl⟩ := (here_iff (K:=K) 5 (E.bc (algebraMap O K)) p).mp h
  let f := (IsScalarTower.toAlgHom K U C).restrictScalars O
  exact from_field c U (LocalFld.localRam_ur K 5) f
    (fun g hg => (fix_step 5 g).mp hg) t

section Change

local notation "oc" => algebraMap O C
local notation "qc" => algebraMap ℚ C

lemma V_eq : V = ⟨0, -4, 0, -32, -16⟩ := rfl

def vc : VariableChange C where
  u := ⟨2*c.u/11, c.u/2, by linear_combination c.sq/11, by linear_combination c.sq/11⟩
  r := 0
  s := 0
  t := 4*c.u/121

lemma change_ok : vc c • V.map qc = W.map oc := by
  have := c.sq
  ext : 1 <;>
    simp [V_eq, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, vc, W, map_ofNat] <;> grind

def twist : E.pts C ≃+ F.pts C :=
  GS.isoPt (Change.iso (vc c) (change_ok c)) (.id C)

lemma twist_aff {x y} (e) :
    twist c (aff W oc x y e) =
      aff V qc _ _ (Change.affine (vc c) (change_ok c) e) :=
  Change.act_affine (vc c) (change_ok c) e

abbrev act (g : GalAbs K) := F.mapPts (onQ g)

lemma through (g : GalAbs K) (p : E.pts C) :
    act g (twist c p) = if g c.u = c.u then twist c (roll g p)
      else -twist c (roll g p) := by
  rcases aff_or_zero W oc p with ⟨x, y, h, rfl⟩ | rfl
  · rw [twist_aff]
    have hw := map_aff W _ (rise g).comp_algebraMap x y h
    erw [hw, twist_aff, map_aff V _ (onQ g).comp_algebraMap]
    split
    · next he =>
      rw [aff_eq_aff]
      simp [Change.xNew, Change.yNew, vc, he, onQ, rise, map_ofNat]
    · next he =>
      have hn : g c.u = -c.u := (c.sign c (onQ g)).resolve_left he
      apply (ofPt V qc).symm.injective
      rw [map_neg, ofPt_symm_aff, ofPt_symm_aff]
      unfold Affine.Point.mk
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      simp [Change.xNew, Change.yNew, vc, V_eq, Affine.negY, hn, onQ, rise, map_ofNat]
      exact ⟨.inl (by ring), by ring⟩
  · simp
end Change

lemma one (r : F.pts C)
    (hr : ∀ g, residueStep 5 g = 0 →
      act g r = if g c.u = c.u then r else -r) :
    ∃ y, ∀ g, residueStep 5 g = 0 →
      act g y - y = if g c.u = c.u then 0 else r := by
  obtain ⟨p, rfl⟩ := (twist c).surjective r
  have h : Pins p := by
    intro g hg
    apply (twist c).injective
    specialize hr g hg
    rw [through] at hr
    split at hr
    · exact hr
    · exact neg_injective hr
  obtain ⟨y, hy⟩ := fiber c p h
  refine ⟨-twist c y, fun g hg => ?_⟩
  rw [map_neg, through, hy g hg]
  split
  · exact sub_self _
  · rw [map_sub]; abel

abbrev two : Nat.Primes := ⟨2, by decide⟩

abbrev move (g : GalAbs K) : Tuple F C →+ Tuple F C :=
  c.act c (onQ g)

lemma plain (g : GalAbs K) (hg : residueStep 5 g = 0) (r : Tuple F C) (i : Five) :
    move c g r i = act g (r i) := by
  have ha : c.idx c (onQ g) = 0 := (a_step (p:=two) c (by decide) g).trans
    (mul_eq_zero_of_left hg _)
  rw [move, Chart.act_apply, ha, sub_zero]

variable (r : Tuple F C) (h : Opp two F c r) (hs : ∑ i, r i = 0)
local notation "z" => cocycle two F c r
include h hs

omit h in
lemma cycle (g : GalAbs K) : ∑ i, z g i = 0 := by
  unfold cocycle; split
  · simp
  · exact hs

lemma above :
    ∃ y : Tuple F C, (∑ i, y i) = 0 ∧ ∀ g, residueStep 5 g = 0 →
      move c g y - y = z g := by
  choose y hy using fun i => one c (r i) (by
    intro g hg
    rw [← plain c g hg]
    unfold move
    rw [h]
    split <;> rfl)
  have m g (hg : residueStep 5 g = 0) : move c g y - y = z g := by
    funext i
    rw [Pi.sub_apply, plain c g hg, hy i g hg]
    unfold cocycle
    split <;> rfl
  let a : Tuple F C := Pi.single (0:Five) (∑ i, y i)
  refine ⟨y-a, by simp [Finset.sum_sub_distrib, a], fun g hg => ?_⟩
  have fixed : act g (∑ i, y i) = ∑ i, y i := by
    rw [← sub_eq_zero, map_sum]
    simp_rw [← plain c g hg]
    rw [← Finset.sum_sub_distrib]
    simp only [← Pi.sub_apply, m g hg, cycle c r hs]
  have e : move c g a = a := by
    funext i; rw [plain c g hg]; by_cases hi : i=0 <;> simp [a, hi, fixed]
  rw [map_sub, e, sub_sub_sub_cancel_right, m g hg]

omit hs in
lemma coc (g k : GalAbs K) : z (g*k) = move c g (z k) + z g := by
  unfold cocycle
  change (if g (k c.u) = c.u then _ else _) = _
  by_cases hk : k c.u = c.u
  · simp [hk]
  rw [_root_.ite_eq_right hk, show k c.u = _ from (c.sign c (onQ k)).resolve_left hk,
    map_neg, move, h]
  by_cases hg : g c.u = c.u
  · simp [hg, c.u_ne.symm]
  · have : g c.u = -c.u := (c.sign c (onQ g)).resolve_left hg
    simp [this, c.u_ne.symm]

/-- Average the solution by summing its orbit under the affine action.
This takes care of 5 times the class; 4 times the class has a diagonal lift. -/
theorem second : Solves c z := by
  obtain ⟨y, hy, hy'⟩ := above c r h hs
  let orbit g := move c g y - z g
  have mul g k : orbit (g*k) = move c g (orbit k) - z g := by
    unfold orbit
    have : move c g (move c k y) = move c (g*k) y := Chart.act_act ..
    rw [map_sub, this, coc c r h, sub_add_eq_sub_sub]
  let ρ : GalAbs K → Five := residueStep (K := K) 5
  let w (a : Five) := localFrob K ^ a.val
  have hw a : ρ (w a) = a := (step_pow ..).trans (ZMod.natCast_zmod_val a)
  have equal g k (e : ρ g = ρ k) : orbit g = orbit k := by
    rw [← mul_inv_cancel_left k g, mul]
    have d := hy' (k⁻¹*g) ((step_mul ..).trans (by
      unfold ρ at e
      rw [step_inv, e]; exact neg_add_cancel _))
    rw [show orbit (k⁻¹*g) = y from sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp d)]
  let x := ∑ a, orbit (w a)
  refine ⟨x+r+r, ?_, fun g => ?_⟩
  · have hyw g : ∑ i, orbit g i = 0 := by
      simp [orbit, Finset.sum_sub_distrib, cycle c r hs, move, Chart.sum_act, hy]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hs, add_zero, x, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [hyw]
  · have hx : move c g x = x + (5:ℕ) • z g := by
      have hg a : move c g (orbit (w a)) = orbit (w (ρ g + a)) + z g := by
        rw [← sub_eq_iff_eq_add, ← mul]
        exact equal _ _ ((step_mul ..).trans
          ((congrArg (ρ g + ·) (hw a)).trans (hw _).symm))
      unfold x
      rw [map_sum]
      simp_rw [hg]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        show Fintype.card Five = 5 from ZMod.card _]
      exact congrArg (· + _) (Equiv.sum_comp (Equiv.addLeft (ρ g)) (fun a => orbit (w a)))
    change move c g _ - _ = z g
    rw [map_add, map_add, hx, move, h]
    unfold cocycle
    split <;> abel

omit h hs in
theorem soluble (s : Signed F) : Solves c (quadratic s c) :=
  second c (s.R c) (fun g => s.act_R c c (onQ g)) (s.sum_R c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad
