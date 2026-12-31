module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Echo
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.SheetDivision
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Disk

/-!
# Regular fractions on disks and sheets

Pull back a rational function regular everywhere on a guarded region.
The argument for sheets closely follows `../SheetDivision`
(including reusing its `residual`) but uses any number of denominators.
We add two variables there for the errors in polynomial approximation
of the *two coordinates* (not denominators). Thus a maximal-point candidate
from the proper division ideal has coordinates near actual pulled-back
coordinates; and these coordinates too satisfy the equation, so are on our
guarded region. But all denominators would vanish there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero

open AlgebraicGeometry.Langlands

open Study Panel
variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p

open Polynomial
variable {P : Panel p} {G : Set (Pt P)} {E : Subfield (Cp p)} {f : Pt P → Cp p}
  {b : Pin p}

def value (d : Polynomial K[X]) (x : Pt P) : K :=
  (baseEval d x.z).eval x.u

def Regular (G : Set (Pt P)) (E : Subfield K) (f : Pt P → K) : Prop :=
  ∀ x ∈ G, ∃ d n : Polynomial K[X], value d x ≠ 0 ∧
    (∀ i j, (d.coeff i).coeff j ∈ E) ∧ (∀ i j, (n.coeff i).coeff j ∈ E) ∧
    ∀ y ∈ G, f y * value d y = value n y

lemma Regular.mem (h : Regular G E f) {x} (hx : x ∈ G) (ho : Over E x) : f x ∈ E := by
  obtain ⟨d,n,ne,hd,hn,eq⟩ := h x hx
  rw [(eq_div_iff ne).mpr (eq x hx)]
  exact E.div_mem (eval_mem (coeff_baseEval_mem hn ho.1) ho.2)
    (eval_mem (coeff_baseEval_mem hd ho.1) ho.2)

lemma Regular.on (h : Regular G E f) (g : Guard b G) {x} (hx : x ∈ G) : b.On x f := by
  by_contra hn
  obtain ⟨y,hy,hz⟩ := Arena.div_zero diskEval
    (fun F => disk_reg_iff.mpr ⟨F,fun _ => rfl⟩) hn
  let t : DiskPt K := ⟨y (),hy ()⟩
  have mem v := g hx (b.ball_mem x v)
  obtain ⟨d,n,ne,-,-,eq⟩ := h _ (mem t)
  have reg q : (diskArena K).Reg (fun v => value q (b.ball x v)) :=
    (diskArena K).reg_eval₂ q (b.reg_ball x).1 (b.reg_ball x).2
  exact ne (by
    rw [← diskSeries_spec (reg d)]
    refine hz _ ?_
    simpa only [diskSeries_spec (reg d),eq _ (mem _)] using reg n)

variable {S : Study (Tilt p (Cp p))} {A : S.Star}

private lemma liftTwo (F : Polynomial K[X]) (i j : TateAlg (Fin 5) K) :
    ∃ H : TateAlg (Fin 5) K, ∀ e : TateAlg (Fin 5) K →ₐ[K] K,
      e H = (baseEval F (e i)).eval (e j) := by
  refine ⟨∑ n ∈ Finset.range (F.natDegree+1),
    (∑ m ∈ Finset.range ((F.coeff n).natDegree+1),
      algebraMap _ _ ((F.coeff n).coeff m) * i ^ m) * j ^ n, fun e => ?_⟩
  rw [baseEval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [map_sum, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_map, coe_evalRingHom, eval_eq_sum_range]

lemma Regular.sheet (h : Regular G E f) (g : Guard b G) {L : Sheet A}
    {t : SheetDom A → Pt P} (tr : Reg L.arena t) (tv : ∀ s, t s ∈ G) :
    L.Reg (fun s => f (t s)) := by
  rcases isEmpty_or_nonempty (SheetDom A) with hem | ⟨⟨s⟩⟩
  · convert L.arena.const 0
  obtain ⟨π,-⟩ := projection L s Set.univ isOpen_univ (Set.subset_univ _)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt K (lt_min b.pos (by norm_num : (0:ℝ) < 3/4))
  obtain ⟨u,ru,nu,D,hD⟩ := residual π tr.1 ha
  obtain ⟨v,rv,nv,F,hF⟩ := residual π tr.2 ha
  let c s : Fin 5 → K := ![π.t s,L.z s,L.u s,u s,v s]
  have hc s i : ‖c s i‖ ≤ 1 := by
    fin_cases i
    · exact π.norm_t s
    · exact L.norm_z s
    · exact L.norm_u s
    · exact nu s
    · exact nv s
  have rc i : L.Reg (fun s => c s i) := by
    fin_cases i
    · exact π.reg
    · exact L.reg_z
    · exact L.reg_u
    · exact ru
    · exact rv
  by_contra hn
  let e s := TateAlg.eval K (c s) (fun i => .of_norm_le_one (hc s i))
  have eX s i : e s (TateAlg.X i) = c s i := TateAlg.eval_X ..
  obtain ⟨x,hx,hz⟩ := Arena.div_zero e (Arena.reg_tate c hc rc) hn
  let φ := TateAlg.eval K x (fun i => .of_norm_le_one (hx i))
  have phi i : φ (TateAlg.X i) = x i := TateAlg.eval_X ..
  have eqn (P : Polynomial K[X]) i j
      (he : ∀ s, (baseEval P (c s i)).eval (c s j) = 0) :
      (baseEval P (x i)).eval (x j) = 0 := by
    obtain ⟨H,hH⟩ := lift₂ P i j
    rw [← phi i, ← phi j, ← hH]
    apply hz
    simp only [hH,eX,he,mul_zero]
    exact L.arena.const _
  obtain ⟨w,hw₀,hw₁,hw₂⟩ := π.surj (hx 0) (eqn _ 0 1 π.equation) (eqn _ 1 2 L.equation)
  rw [← phi] at hw₀ hw₁ hw₂
  let d i U := U + algebraMap _ _ a * (TateAlg.X i : TateAlg (Fin 5) K)
  let Z := d 3 D
  let V := d 4 F
  have ez s : e s Z = (t s).z := by
    simp only [Z,d,map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,eX]
    exact (hD s _ (eX s 0) (eX s 1) (eX s 2)).symm
  have ev s : e s V = (t s).u := by
    simp only [V,d,map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,eX]
    exact (hF s _ (eX s 0) (eX s 1) (eX s 2)).symm
  have close i U :
      dist (φ (d i U)) (φ U + a * c w i) ≤ ‖a‖ := by
    simp only [d,map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,
      phi,dist_add_left]
    rw [dist_eq_norm, ← mul_sub]
    exact Ultra.right le_rfl (Ultra.sub (hx i) (hc w i))
  have dz : dist (φ Z) (t w).z ≤ ‖a‖ := by
    rw [hD w φ hw₀.symm hw₁.symm hw₂.symm]
    exact close 3 D
  have dv : dist (φ V) (t w).u ≤ ‖a‖ := by
    rw [hF w φ hw₀.symm hw₁.symm hw₂.symm]
    exact close 4 F
  rw [lt_min_iff] at ha'
  have bz := dz.trans ha'.2.le
  let y := move (t w) (φ Z) bz
  have gy := g (tv w) (y := y) ((dist_move ..).trans_le (dz.trans ha'.1.le))
  have vy : φ V = y.u := by
    refine (start (t w) bz).unique ((dv.trans ha'.2.le).trans (by norm_num)) ?_
    obtain ⟨H,hH⟩ := liftTwo P.F Z V
    rw [← hH]
    apply hz
    simp only [hH,ez,ev,Pt.eqn,mul_zero]
    exact L.arena.const _
  obtain ⟨q,n,ne,-,-,eq⟩ := h y gy
  obtain ⟨H,hH⟩ := liftTwo q Z V
  apply ne
  rw [value,← vy, show y.z = φ Z from rfl, ← hH]
  apply hz
  unfold value at eq
  simpa only [hH,ez,ev,eq _ (tv _)] using (L.arena.reg_eval₂ n tr.1 tr.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero
