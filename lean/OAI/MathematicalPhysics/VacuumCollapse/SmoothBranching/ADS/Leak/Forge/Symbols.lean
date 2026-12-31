module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Forge.Operators
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

/-!
# Sense-scalar symbols for filter transport

In the leakage argument (ADS Y setup): passing cancellation to
operators on the common core (`Cloud`). We use completions of
R-micro operators to both sides of the wall, with real principal
symbols scalar on each sense. `Paint` is the resulting two-sided
calculus through depth 1. In particular the signed dispersion
`opHeart` (available through depth 2) acts by ray transport on
smooth, sense-preserving operators: `Paint.drive`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction
open Ultra RM Years Action Front Micro

open Rays
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Diagonal algebra -/

abbrev tone := Sense → ℝ
abbrev pal := Profile tone
abbrev fiber := Matrix WaveIx WaveIx ℂ

def plug : tone →L[ℝ] fiber := LinearMap.toContinuousLinearMap {
  toFun := fun f => Matrix.diagonal fun k => f k.1
  map_add' := by
    intro f g
    simp only [Pi.add_apply,Complex.ofReal_add,Matrix.diagonal_add]
  map_smul' := by
    intro r f
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply]
    rw [← Matrix.diagonal_smul]
    rfl
}

theorem plug_eq (f : tone) : plug f = Matrix.diagonal (fun k : WaveIx => (f k.1 : ℂ)) := rfl

private theorem plug_star (f : tone) : (plug f)ᴴ = plug f := by
  rw [plug_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp

private theorem plug_mul (f g : tone) : plug f * plug g = plug (f*g) := by
  simp only [plug_eq,Matrix.diagonal_mul_diagonal, Pi.mul_apply, Complex.ofReal_mul]

private theorem plug_one : plug 1 = 1 := by
  simp only [plug_eq,Pi.one_apply,Complex.ofReal_one,Matrix.diagonal_one]

theorem plug_const (c : ℝ) : plug (fun _ => c) = c • 1 := by
  rw [← plug_one,← map_smul]
  congr 1
  funext s
  simp

/-! ## Sense-preservation -/

def split (X : Grid) : Prop := senseOp ⊚ X = X ⊚ senseOp

namespace split

variable [JointAPI] {X Y : Grid}

private theorem tone_comm [BaseAPI] [Period] (h : split X) (f : tone) :
    matrixOp (fun _ => plug f) ⊚ X = X ⊚ matrixOp (fun _ => plug f) := by
  have e : matrixOp (fun _ => plug f) = MatOp.diag (fun q => f q.2.1) := by
    rw [matrixOp_const]
    refine MatOp.ext fun ⟨k, j⟩ ⟨l, i⟩ => ?_
    rw [MatOp.diag_get, MatOp.mmul_get, plug_eq]
    classical
    by_cases he : j = i
    · subst j; simp [unit_apply]
    · simp [unit_apply, he]
  rw [e]
  refine MatOp.ext fun p q => ?_
  rw [MatOp.diag_mul_get,MatOp.mul_diag_get]
  by_cases g : X.get p q = 0
  · rw [g,mul_zero,zero_mul]
  rw [senseOp_comm_iff.mp h p q g,mul_comm]

section
omit [JointAPI]

theorem zero : split 0 := by simp [split]
theorem one : split 1 := by simp [split]

theorem add (h : split X) (k : split Y) : split (X+Y) := by
  rw [split,MatOp.mul_add,MatOp.add_mul,h,k]

theorem sub (h : split X) (k : split Y) : split (X-Y) := by
  rw [split,MatOp.mul_sub,MatOp.sub_mul,h,k]

theorem sum {ι : Type} {f : ι → Grid} {s : Finset ι} (h : ∀ i ∈ s, split (f i)) :
    split (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem smul {R : Type} [SMul R ℂ] [IsScalarTower R ℂ ℂ]
    (h : split X) (r : R) : split (r • X) := by
  rw [split,MatOp.mul_smul,MatOp.smul_mul,h]

end

theorem dag (h : split X) : split X† := by
  simpa only [split,MatOp.dag_mul,dag_senseOp] using congrArg MatOp.dag h.symm

theorem mul (h : split X) (k : split Y) : split (X ⊚ Y) := by
  simp only [split,senseOp_diag] at h k ⊢
  rw [← MatOp.diag_mul_assoc,h,MatOp.mul_diag_assoc,k,MatOp.mul_assoc_diag]

theorem fold (X : Grid) : split (senseOp ⊚ X + X ⊚ senseOp) := by
  rw [split,MatOp.mul_add,MatOp.add_mul, colFin_senseOp.mul_assoc X senseOp,
    ← rowFin_senseOp.mul_assoc senseOp X, senseOp_sq,MatOp.one_mul,MatOp.mul_one,
    rowFin_senseOp.mul_assoc X senseOp,add_comm]

variable [Period]

theorem frame (i : Fin 4) : split (frameOp i) := by
  classical
  refine senseOp_comm_iff.mpr fun q p h => congrArg Prod.fst ?_
  by_contra e
  apply h
  rw [frameOp,fiberOp_get]
  split
  · rw [sliceFrame]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cases_zero,MatOp.smul_get,MatOp.one_get,unit_apply]
      simp [e]
    | succ i => rw [Fin.cases_succ,sframeOp_get,unit_apply,ite_eq_right e,mul_zero]
  · rfl

theorem momentum (v : ESU → V 4) : split (momOp v) := by
  have h : split (RM.diffOp v) := by
    rw [RM.diffOp]
    exact .sum fun i _ => mul (senseOp_comm_scalarOp _) (frame i)
  rw [momOp]
  exact (h.sub h.dag).smul _

end split

variable [Request] [Design] [Scene]
variable {c d : Hy ℝ} {m n : ℝ} {X Y : Hy Grid}

/-! ## Sense-scalar principal symbols on smooth operators -/

def Spec (c : Hy ℝ) (m : ℝ) (f : Hy pal) (X : Hy Grid) : Prop :=
  Principal faint c m X (fun q p => plug (f q p))

namespace Spec
variable {f g : Hy pal}

theorem get (h : Spec c m f X) :
    Principal faint c m X (fun q p => plug (f q p)) := h

theorem symbol (h : Spec c m f X) : Symbol faint c m f := by
  refine .pi fun s => ?_
  let k : WaveIx := (s,0,0)
  refine ((h.get.symbol.entry k k).map Complex.reCLM).congr (.of_forall ?_)
  intro; funext q p
  rw [plug_eq,Matrix.diagonal_apply_eq]; rfl

variable [SymbolAPI]

theorem congr (h : Spec c m f X) (e : Ev (∀ q p, 1 < ‖p‖ → f q p = g q p)) :
    Spec c m g X :=
  h.get.congr (.of_forall rfl) (e.mono fun h q p k => congrArg _ (h q p k))

theorem zero : Spec c m 0 0 :=
  Principal.zero.congr (.of_forall rfl) (.of_forall fun _ _ _ => (map_zero _).symm)

theorem one : Spec 1 0 1 1 :=
  Principal.one.congr (.of_forall rfl) (.of_forall fun _ _ _ => plug_one.symm)

theorem add (h : Spec c m f X) (k : Spec c m g Y) : Spec c m (f+g) (X+Y) :=
  (h.get.add k.get).congr (.of_forall rfl) (.of_forall fun _ _ _ => (map_add _ _ _).symm)

theorem sub (h : Spec c m f X) (k : Spec c m g Y) : Spec c m (f-g) (X-Y) :=
  (h.get.sub k.get).congr (.of_forall rfl) (.of_forall fun _ _ _ => (map_sub _ _ _).symm)

theorem sum {ι : Type} [Fintype ι] {f : Hy (ι → pal)} {X : Hy (ι → Grid)}
    (h : ∀ i, Spec c m (f i) (X i)) : Spec c m (∑ i, f i) (∑ i, X i) :=
  (Principal.sum fun i _ => (h i).get).congr (.of_forall rfl) (.of_forall (by
    intro _ q p _
    simp only [Finset.sum_apply,map_sum]))

theorem dag (h : Spec c m f X) : Spec c m f X† :=
  h.get.dag.congr (.of_forall rfl) (.of_forall fun _ _ _ => plug_star _)

theorem mul (h : Spec c m f X) (k : Spec d n g Y) : Spec (c*d) (m+n) (f*g) (X ⊚ Y) :=
  (h.get.mul k.get).congr (.of_forall rfl) (.of_forall fun _ _ _ => plug_mul ..)

theorem smul (h : Spec c m f X) {r : Hy ℝ} (hr : r ≲[faint] 1) : Spec c m (r • f) (r • X) :=
  ((h.get.rsmul r).adjust (by aprice [hr]) le_rfl).congr (.of_forall rfl)
    (.of_forall fun _ _ _ => (map_smul plug r _).symm)

end Spec

def signs : pal := fun _ _ => Sense.val

omit [Request] [Design] [Scene] in
theorem signs_sq : signs * signs = 1 := by
  funext _ _ s; change s.val * s.val = 1; cases s <;> norm_num [Sense.val]

theorem Spec.sign [JointAPI] [BaseAPI] [SymbolAPI] [RoughAPI] : Spec 1 0 signs senseOp :=
  (principal_senseOp _).congr (.of_forall rfl) (.of_forall fun _ _ _ => by
    rw [senseDiag,plug_eq]; rfl)

/-! ## Passing the Poisson bracket through sense diagonals -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def diff (f : Profile E) (q : ESU) (p : V 4) : Prop :=
  CmAt ESU 1 (fun y => f y p) q ∧ DifferentiableAt ℝ (f q) p

theorem regular [SymbolAlg] {f : Hy (Profile E)} (h : Symbol faint c m f) :
    Ev (∀ q p, 1 < ‖p‖ → diff f q p) := by
  have g := h.reg 1
  simp only [Nat.cast_one] at g
  exact g.mono fun e _ _ k => ⟨(e _ _ k).1,(e _ _ k).2.differentiableAt one_ne_zero⟩

omit [Request] [Design] [Scene]
variable [SymbolAlg]

private theorem plug_poisson {f g : pal} {q p} (hf : diff f q p) (hg : diff g q p) :
    -poisson (fun q p => plug (f q p)) (fun q p => plug (g q p)) q p =
      plug (-poisson f g q p) := by
  rw [map_neg]
  exact congrArg Neg.neg (poisson_map plug plug plug plug_mul hf.1 hg.1 hf.2 hg.2)

/-- Compute a component, with a constant prefactor in the first symbol. -/
theorem tone_poisson (f g : pal) (a : Profile ℝ) (b : Profile E)
    (L : E →L[ℝ] ℝ) (s : Sense) (r : ℝ)
    (ha : (fun q p => f q p s) = (fun q p => r * a q p))
    (hb : (fun q p => g q p s) = (fun q p => L (b q p)))
    {q p} (hf : diff f q p) (hg : diff g q p)
    (da : diff a q p) (db : diff b q p) :
    (-poisson f g q p) s = L ((-r) • poissonAct a b q p) := by
  let proj : tone →L[ℝ] ℝ := ContinuousLinearMap.proj s
  have e : poisson (fun q p => f q p s) (fun q p => g q p s) q p = poisson f g q p s :=
    poisson_map proj proj proj (fun _ _ => rfl) hf.1 hg.1 hf.2 hg.2
  have t : poisson (fun q p => r * a q p) (fun q p => L (b q p)) q p =
      r * L (poissonAct a b q p) := by
    let : HMul ℝ E E := ⟨(· • ·)⟩
    refine poisson_map (r • ContinuousLinearMap.id ℝ ℝ) L (r • L) (fun x y => ?_)
      da.1 db.1 da.2 db.2
    change r*x*L y = r*L (x • y)
    rw [map_smul,mul_assoc]; rfl
  rw [Pi.neg_apply, ← e,ha,hb,t,map_smul,smul_eq_mul,neg_mul]

end

def force (X Y : Grid) := (-Complex.I) • (X ⊚ Y - Y ⊚ X)

theorem Spec.force [SymbolAlg] [SymbolAPI] [JointAPI] [BaseAPI] {f g : Hy pal}
    (h : Spec c m f X) (k : Spec d n g Y)
    (sx : Ev (split X)) (sy : Ev (split Y)) :
    Spec (c*d) (m+n-1) (-poisson f g) (force X Y) := by
  have e := h.get.comm k.get
    (.of_forall fun _ _ _ _ _ _ => by rw [plug_mul,plug_mul,mul_comm])
    (sy.mono fun e _ _ _ => e.tone_comm _)
    (sx.mono fun e _ _ _ => e.tone_comm _)
  refine e.neg.congr (.of_forall (by intro; rw [Forge.force,neg_smul])) ?_
  filter_upwards [regular h.symbol,regular k.symbol] with _ h k
  exact fun q p hp => plug_poisson (h q p hp) (k q p hp)

/-! ## The two-sided calculus -/

abbrev ink := Bool → pal

variable [RoughAPI] {A B : Cloud} {f g : Hy ink}

/-- Two side principal symbols to depth 1. -/
def Paint (c : Hy ℝ) (m : ℝ) (f : Hy ink) (A : Cloud) : Prop :=
  ∃ (X : Hy Grid) (V : Hy (Bool → Grid)),
    A.Rep X ∧ Paired faint c m .F .F 1 X V ∧ ∀ s, Spec c m (f s) (V s)

namespace Paint

theorem strong (h : Paint c 0 f A) : Strong c A :=
  let ⟨_,_,r,h,_⟩ := h
  .of_rep r h.rough.shift.l2

omit [Request] [Design] [Scene] [RoughAPI] in
theorem freq_ne {p : V 4} (h : 1 < ‖p‖) : p ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans h)

/-- Principal cancellation, needed only for order one. -/
theorem lower [PairAPI] (h : Paint c 1 f A)
    (e : Ev (∀ s q, onSide s q → ∀ p, 1 < ‖p‖ → ∀ σ, f s q p σ = 0)) :
    Strong c A := by
  obtain ⟨X,V,r,k,p⟩ := h
  have g : Rough faint c (1-1) .F .F X :=
    k.lower_ff le_rfl (fun s => (p s).get)
      (e.mono fun h s q hq p hp => by
        have z : f s q p = 0 := funext (h s q hq p hp)
        exact (congrArg plug z).trans (map_zero _))
  rw [sub_self] at g
  exact .of_rep r g.shift.l2

theorem quant [PairAPI] (h : Twin faint c f) : ∃ A : Cloud, Paint c 0 f A := by
  obtain ⟨X,V,k,p⟩ := Sewn.quant_ff (fun s => (h.symbol s).map plug)
    (show (0:ℝ) < 100 by norm_num)
    (h.seam.mono fun e q p hp g => congrArg _ (e q p (freq_ne hp) g))
  exact ⟨_,X,V,.of_rep k.rough.shift.ready,k.toPaired,p⟩

variable [SeamAPI]

theorem of_spec {f : Hy pal} (r : A.Rep X) (p : Spec c m f X) : Paint c m (fun _ => f) A :=
  ⟨X,_,r,.smooth_ff p.get.smooth,fun _ => p⟩

variable [SymbolAPI]

theorem zero : Paint c m 0 0 := ⟨_,_,.zero,.zero,fun _ => .zero⟩

theorem add (h : Paint c m f A) (k : Paint c m g B) : Paint c m (f+g) (A+B) :=
  let ⟨_,_,r,h,p⟩ := h
  let ⟨_,_,t,k,q⟩ := k
  ⟨_,_,r.add t,h.add k,fun s => (p s).add (q s)⟩

theorem sub (h : Paint c m f A) (k : Paint c m g B) : Paint c m (f-g) (A-B) :=
  let ⟨_,_,r,h,p⟩ := h
  let ⟨_,_,t,k,q⟩ := k
  ⟨_,_,r.sub t,h.sub k,fun s => (p s).sub (q s)⟩

theorem mul (h : Paint c m f A) (k : Paint d n g B) : Paint (c*d) (m+n) (f*g) (A*B) :=
  let ⟨_,_,r,h,p⟩ := h
  let ⟨_,_,t,k,q⟩ := k
  ⟨_,_,r.mul' t,h.mul k,fun s => (p s).mul (q s)⟩

theorem dag (h : Paint c m f A) : Paint c m f (star A) :=
  let ⟨_,_,r,h,p⟩ := h
  ⟨_,_,r.star,h.dag,fun s => (p s).dag⟩

theorem sum {ι : Type} [Fintype ι] {f : Hy (ι → ink)} {A : ι → Cloud}
    (h : ∀ i, Paint c m (f i) (A i)) :
    Paint c m (∑ i, f i) (∑ i, A i) := by
  classical
  induction (Finset.univ (α := ι)) using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih => simpa [hi] using (h i).add ih

theorem gate {b : Prop} [Decidable b] (h : Paint c m f A) :
    Paint c m (if b then f else 0) (if b then A else 0) := by
  by_cases e : b
  · simpa only [ite_eq_left e]
  simp only [ite_eq_right e]
  exact zero

theorem left (h : Paint 1 0 f A) (k : Paint d n g B) : Paint d n (f*g) (A*B) := by
  simpa only [one_mul, zero_add] using h.mul k

theorem back (h : Paint c 0 f A) (k : Paint 1 n g B) : Paint c n (f*g) (A*B) := by
  simpa only [mul_one, zero_add] using h.mul k

theorem bracket (h : Paint c m f A) (k : Paint d n g B) :
    Paint (c*d) (m+n) 0 (br A B) := by
  have k'' : Paint (c*d) (m+n) (f*g) (B*A) := by
    rw [add_comm,
      show (fun [UIdx] => c*d) = (fun [UIdx] => d*c) from funext fun _ => mul_comm ..,
      show (fun [UIdx] => f*g) = (fun [UIdx] => g*f) from funext fun _ => mul_comm ..]
    exact k.mul h
  simpa only [sub_self,br_def] using (h.mul k).sub k''

variable [PairAPI]

theorem comm (h : Paint 1 0 f A) (k : Paint c 1 g B) : Strong c (br A B) := by
  have r := h.bracket k
  simp only [one_mul,zero_add] at r
  exact r.lower (.of_forall fun _ _ _ _ _ _ => rfl)

/-- Cost of one transport derivative for order-zero operators. -/
theorem pace (h : Paint 1 1 f A) (k : Paint c 0 g B) :
    PaceCost ((-Complex.I) • A) c B := by
  have r := h.bracket k
  simp only [one_mul,add_zero] at r
  refine ⟨k.strong,?_⟩
  rw [smul_br]
  exact (r.lower (.of_forall fun _ _ _ _ _ _ => rfl)).smul _

/-- Quietness for scalar operators. -/
theorem low (h : Paint 1 0 f A)
    {J : RayRow → Cloud} {G : Square}
    {j : Hy (RayRow → ink)} {g : Hy (RayRow → RayRow → ink)}
    (p : ∀ i, Paint toll 1 (j i) (J i))
    (q : ∀ i l, Paint 1 0 (g i l) (G i l)) :
    Low J G A := by
  refine ⟨h.strong, fun i => h.comm (p i), fun i l k => ?_⟩
  have b := h.bracket (q i l)
  simp only [one_mul,add_zero] at b
  exact (b.left (p k)).lower (.of_forall (by intros; rw [zero_mul]; rfl))

end Paint

/-! ## Transport by the Heart -/

def pitch [StagePt] : ink :=
  fun b q p s => disp s b q p

def accent [StagePt] : ink :=
  fun b => signs * pitch b

structure Driver [Stage] [Kit] (H : Cloud) : Prop where
  paint : Paint 1 1 accent H
  rep : H.Rep opHeart
  maps : Ev (MMaps (full 1) 1 opHeart)
  pitch_sym (b : Bool) : Symbol faint 1 1 (pitch b)
  drive {c : Hy ℝ} {m : ℝ} {g : Hy pal} {Y : Hy Grid} {B : Cloud}
    (rep : B.Rep Y) (spec : Spec c m g Y) (sym : Ev (split Y)) :
    Paint c m (fun b => -poisson (accent b) g) (br ((-Complex.I) • H) B)

section
variable [SeamAPI] [PairAPI] [SymbolAPI] [JointAPI] [BaseAPI] [SymbolAlg]

theorem Paint.drive {g : Hy pal} {V : Hy (Bool → Grid)}
    (a : A.Rep X)
    (h : Paired faint 1 1 .F .F 2 X V)
    (p : ∀ s, Spec 1 1 (f s) (V s)) (v : ∀ s, Ev (split (V s)))
    (b : B.Rep Y)
    (q : Spec c m g Y) (w : Ev (split Y)) :
    Paint c m (fun s => -poisson (f s) g) (br ((-Complex.I) • A) B) := by
  let k : Paired faint c m .F .F 2 Y (fun _ => Y) := .smooth_ff q.get.smooth
  have l := h.mul k
  have r := k.mul h
  simp only [one_mul,mul_one, add_comm 1 m] at l r
  have t := (l.sub r).smul (-Complex.I)
  simp only [norm_neg,Complex.norm_I,one_mul] at t
  have u s := (p s).force q (v s) w
  simp only [one_mul,add_comm 1 m] at u
  have down := t.drop_ff (by decide) (fun s => (u s).get.smooth)
  simp only [add_sub_cancel_right] at u down
  rw [smul_br,br_def]
  exact ⟨_,_,((a.mul' b).sub (b.mul' a)).smul _,down,u⟩

def double (X : Grid) := (0.5 : ℝ) • (senseOp ⊚ X + X ⊚ senseOp)

omit [SeamAPI] [PairAPI] [SymbolAlg] in
theorem Spec.double {g : Hy pal} (h : Spec c m g X) :
    Spec c m (signs * g) (double X) := by
  have l := Spec.sign.mul h
  have r := h.mul Spec.sign
  simp only [one_mul,mul_one,zero_add,add_zero] at l r
  refine ((l.add r).smul (.const 0.5)).congr (.of_forall ?_)
  intro _ q p _
  rw [mul_comm g signs, ← two_smul ℝ,smul_smul]
  norm_num

theorem driver [Stage] [KitSym] [Kit] [Gloss] [KitGloss] : ∃ H, Driver H := by
  have p : ∀ b : Bool, Spec 1 1 (pitch b) (sidePi b) :=
    fun b => ((KitGloss.pi.principal b).mono_budget (Budget.base_le faint)).congr
      (.of_forall rfl) (.of_forall fun _ _ _ => by rw [plug_eq]; rfl)
  let v : Hy (Bool → Grid) := fun b => double (sidePi b)
  have h : Paired faint 1 1 .F .F 2 opHeart v := by
    have s : Paired faint 1 0 .F .F 2 senseOp (fun _ => senseOp) :=
      .smooth_ff Spec.sign.get.smooth
    have k := KitGloss.pi.toPaired.mono_budget (Budget.base_le faint)
    have l := s.mul k
    have r := k.mul s
    simp only [mul_one,zero_add,add_zero] at l r
    exact ((l.add r).rsmul 0.5).mono (by aprice [])
  have q : ∀ b : Bool, Spec 1 1 (accent b) (v b) := fun b => (p b).double
  let H : Cloud := Arrow.of _ _ _ h.rough.shift.ready
  have a : H.Rep opHeart := .of_rep _
  refine ⟨H, ⟨_,_,a,h.depth (by decide),q⟩, a, h.rough.shift.omb_one.maps,
    fun b => (p b).symbol, ?_⟩
  exact Paint.drive (f := accent) a h q (fun _ => .of_forall ((split.fold _).smul _))
end

theorem Paint.symbol (h : Paint c m f A) (b) : Symbol faint c m (f b) :=
  let ⟨_,_,_,_,p⟩ := h
  (p b).symbol

theorem Paint.congr [SymbolAPI] (h : Paint c m f A)
    (e : ∀ b, Ev (∀ q p, 1 < ‖p‖ → f b q p = g b q p)) :
    Paint c m g A :=
  let ⟨_,_,a,h,p⟩ := h
  ⟨_,_,a,h,fun b => (p b).congr (e b)⟩

theorem Driver.action [Stage] [Kit] [SymbolAPI] [SymbolAlg]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Hy (Sense → Profile E)} {H : Cloud}
    (d : Driver H) (L : E →L[ℝ] ℝ)
    (sym : ∀ s, Symbol faint c m (w s))
    (a : A.Rep X) (k : Spec c m (fun q p s => L (w s q p)) X)
    (x : Ev (split X)) :
    Paint c m (fun b q p s => L (Rays.drift s b (w s) q p))
      (br ((-Complex.I) • H) A) := by
  refine (d.drive a k x).congr fun b => ?_
  have e : Ev (∀ s q p, 1 < ‖p‖ → diff (disp s b) q p) :=
    Filter.eventually_all.mpr fun s => regular ((d.pitch_sym b).apply s)
  have t : Ev (∀ s q p, 1 < ‖p‖ → diff (w s) q p) :=
    Filter.eventually_all.mpr fun s => regular (sym s)
  filter_upwards [e,t,regular (d.paint.symbol b),regular k.symbol] with _ e t h g
  intro q p hp
  funext s
  exact tone_poisson _ _ _ _ L s s.val rfl rfl (h _ _ hp) (g _ _ hp) (e s _ _ hp) (t s _ _ hp)

/-! ## Gram metric -/

omit [RoughAPI] in
theorem widen : faint ≤ coarse := Budget.subpow_le_poly ..

private theorem Spec.coarse {f : Hy pal} (h : Spec 1 0 f X) : OMB coarse 1 1 X 1 :=
  (h.get.smooth.mono_budget widen).shift.l2

section
variable [SymbolAPI] [JointAPI] [BaseAPI] [GalaxyAPI]

private theorem deep_double {f : Hy pal} (p : Spec 1 0 f X) (k : Deep X) :
    Deep (double X) := by
  have s : Deep senseOp :=
    (deep_matrixOp (.of_forall (MeasureTheory.memLp_const _))).congr
      (.of_forall senseOp_matrixOp.symm)
  have b := Spec.sign.coarse
  exact ((s.mul₀ k b p.coarse).add (k.mul₀ s p.coarse b)).smul_real (.const _)

/-- Quantization preserving the chosen sign decomposition. -/
theorem shellac {f : Hy pal} (h : Symbol faint 1 0 f) :
    ∃ X : Hy Grid, Spec 1 0 f X ∧ Ev (split X) ∧ Deep X := by
  let Y : Hy Grid := leftOp (fun q p => plug (f q p))
  have p : Spec 1 0 f Y := (h.map plug).principal_leftOp
  have k : Deep Y := .range fun i j d => by
    filter_upwards [(h.map plug).leftOp_range, FarArc.large d 8] with _ e v
    exact e i j v.le
  refine ⟨double (double Y), ?_, .of_forall ((split.fold _).smul _),
    deep_double p.double (deep_double p k)⟩
  simpa only [← mul_assoc,signs_sq,one_mul] using p.double.double

end

abbrev Scores := Sense → Profile Form

def face (g : Scores) (i j : RayRow) : pal :=
  fun q p s => g s q p i j

section
variable {r : Hy ℝ} {g u : Hy Scores} {X : Hy Array2}

omit [RoughAPI] in
private theorem gram_spec [SymbolAPI] (hr : r ≲[faint] 1)
    (p : ∀ i j, Spec 1 0 (face u i j) (X i j))
    (pos : Ev (∀ s q p, 1 < ‖p‖ → g s q p = r • (1 : Form) + (u s q p)ᵀ * u s q p))
    (i j : RayRow) : Spec 1 0 (face g i j) (gram r X i j) := by
  have a : Spec 1 0 (if i = j then r • 1 else 0) (if i = j then r • 1 else 0) := by
    by_cases e : i = j
    · simp only [ite_eq_left e]
      exact .smul .one hr
    · simp only [ite_eq_right e]
      exact .zero
  have b := Spec.sum fun k => (p k i).dag.mul (p k j)
  simp only [mul_one,add_zero] at b
  refine (a.add b).congr ?_
  filter_upwards [pos] with _ h
  intro q p hp; funext s
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply, face,h s q p hp,
    Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply]
  split <;> simp

omit [RoughAPI] in
private theorem gram_deep [GalaxyAPI] (hr : r ≲[coarse] 1)
    (p : ∀ i j, OMB coarse 1 1 (X i j) 1)
    (h : ∀ i j, Deep (X i j)) (i j : RayRow) :
    Deep (gram r X i j) := by
  refine Deep.add ?_ (.sum _ _ fun k _ =>
    ((h k i).dag₀ (p k i).maps).mul₀ (h k j) (p k i).dag_one (p k j))
  by_cases e : i = j
  · simp only [ite_eq_left e]
    exact .smul_real .one hr
  · simp only [ite_eq_right e]
    exact .zero

omit [Request] [Design] [Scene] [RoughAPI] in
private theorem gram_split [JointAPI]
    {X : Array2} (h : ∀ i j, split (X i j)) (i j : RayRow) (r : ℝ) :
    split (gram r X i j) := by
  refine split.add ?_ (.sum fun k _ => (h k i).dag.mul (h k j))
  split
  · exact .smul .one _
  · exact .zero

variable [JointAPI] [BaseAPI] [SymbolAPI] [GalaxyAPI]

/-- Metric quantization with exact coercivity, ready for the resolvent. -/
theorem gram_metric
    (hr : r ≐[faint] 1) (hp : Ev (0 < r))
    (hu : ∀ s, Symbol faint 1 0 (u s))
    (pos : Ev (∀ s q p, 1 < ‖p‖ → g s q p = r • (1 : Form) + (u s q p)ᵀ * u s q p)) :
    ∃ y : Hy Array2, Res.Good y ∧ ∀ i j, Ev (split (y i j)) ∧ Spec 1 0 (face g i j) (y i j) := by
  have hs i j : Symbol faint 1 0 (face u i j) := .pi fun s => (hu s).entry i j
  choose x p s d using fun i j => shellac (hs i j)
  let x' : Hy Array2 := fun i j => x i j
  have ps := gram_spec hr.1 p pos
  have b i j := (p i j).coarse
  exact ⟨gram r x',
    good_gram hr hp (fun i j => (b i j).maps)
      (fun i j => (ps i j).get.smooth)
      (gram_deep (hr.1.mono widen) b d),
    fun i j => ⟨by
      have h : Ev (∀ i j, split (x' i j)) :=
        Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (s i)
      exact h.mono fun h => gram_split h i j _, ps i j⟩⟩

end

/-! ## Readout from the criterion -/

theorem Spec.exists_rep {f : Hy pal} (h : Spec c m f X) : ∃ A : Cloud, A.Rep X :=
  ⟨_,.of_rep h.get.smooth.shift.ready⟩

def smear (w : ℝ → ℝ) : pal := fun q _ _ => w q.1

private theorem smear_spec [SymbolAPI] {w : Hy (ℝ → ℝ)} (h : OnTime 1 w) :
    Spec 1 0 (smear w) (clockMul w) :=
  (h.map Complex.ofRealCLM).principal_scalarOp.congr (.of_forall rfl) (.of_forall (by
    intro _ q p _
    unfold smear; rw [plug_const]; exact Complex.coe_smul ..))

section

variable [Stage] [Pace] [Span] [GoodSpan] [Kit] [GraphAPI] [RatioAPI] [SeamAPI] [SymbolAPI]

def outside [UIdx] (r : ℝ) : ink := fun _ => r⁻¹ • smear shield

theorem readout {r : Hy ℝ} (hr : r ≐[faint] 1) {H : Cloud} (d : Driver H) :
    ∃ S K : Cloud, Readout ((-Complex.I) • H) S K ∧
      Paint 1 0 (outside r) S ∧ Paint 1 0 (fun _ => smear hinge) K := by
  have s := smear_spec RatioAPI.shield_coeff
  have k := smear_spec RatioAPI.hinge_coeff
  have u : r⁻¹ ≲[faint] 1 := by aprice [hr]
  obtain ⟨S,a⟩ := (s.smul u).exists_rep
  obtain ⟨K,b⟩ := k.exists_rep
  have m := s.get.smooth.shift.l2.maps
  refine ⟨S,K, ⟨tiny.bound,shift_path.omb_one.maps,d.maps,m,d.rep.smul _,?_,b⟩,
    .of_spec a (s.smul u),.of_spec b k⟩
  intro x hx
  have l : Ev (wnorm 1 (raw S x) ≤ |r⁻¹| * wnorm 1 (clockMul shield x)) := by
    filter_upwards [(rep S).unique a,m,hx.l2] with _ e m hx
    rw [e,MatOp.smul_ap]
    exact ((m.maps.ap hx).self.rsmul _).wnorm_le
  aprice [u,l]

end

/-! ## Symbol criteria for transport -/

section

variable [SeamAPI] [PairAPI] [SymbolAPI]

omit [SeamAPI] [PairAPI] [SymbolAPI] in
private theorem i_pace {H : Cloud} (p : PaceCost H c A) : PaceCost H c (Complex.I • A) := by
  refine ⟨p.strong.smul _, ?_⟩
  rw [br_def,smul_mul_assoc,mul_smul_comm,← smul_sub]
  exact p.comm.smul _

/-- A multiple of the signed dispersion can be absorbed in the defect. -/
private theorem defect_of_paint
    {h : Hy ink} {H : Cloud}
    (p : Paint 1 1 h H)
    (a : Paint toll 1 f A)
    (b : Paint toll 0 g B)
    (e : Ev (∀ s q, onSide s q → ∀ p, 1 < ‖p‖ → ∀ σ,
      f s q p σ = g s q p σ * h s q p σ)) :
    Defect ((-Complex.I) • H) A := by
  refine ⟨_,_,i_pace (p.pace b), (a.sub (b.back p)).lower ?_,?_⟩
  · filter_upwards [e] with _ h
    exact fun _ _ hs _ hp _ => sub_eq_zero.mpr (h _ _ hs _ hp _)
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    simp

end

abbrev Lines := Sense → Split Form
abbrev Bands := Sense → Split (RayRow → ℝ)

def leaf (a : Lines) (i j : RayRow) : ink :=
  fun b q p s => a s b q p i j

def tail (z : Bands) (i : RayRow) : ink :=
  fun b q p s => s.val * z s b q p i

def entry (i j : RayRow) : Form →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)

omit [RoughAPI] in
private theorem as_twin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (Sense → Split E)} (h : ∀ s, Twin faint c (u s)) (L : Sense → E →L[ℝ] ℝ) :
    Twin faint c (fun b q p s => L s (u s b q p)) where
  symbol _ := .pi fun s => ((h s).symbol _).map (L s)
  seam := by
    have e := Filter.eventually_all.mpr fun s => (h s).seam
    filter_upwards [e] with _ e
    exact fun _ _ a b => funext fun s => congrArg (L s) (e s _ _ a b)

theorem leaf_op [PairAPI] {a : Hy Lines} (h : ∀ s, Twin faint c (a s)) :
    ∃ A : Square, ∀ i j, Paint c 0 (leaf a i j) (A i j) := by
  choose A p using fun i j => Paint.quant (as_twin h (fun _ => entry i j))
  exact ⟨A,p⟩

omit [Request] [Design] [Scene] [RoughAPI] in
private theorem decay_cell {g u a f d : Form} {r y : ℝ}
    (p : g = r • (1 : Form) + uᵀ * u)
    (h : d + g * a + aᵀ * g = (y/r)^2 • (1 : Form) - fᵀ * f)
    (i j : RayRow) :
    d i j + (∑ k, g i k * a k j) + (∑ k, g j k * a k i) =
      (if i=j then (r⁻¹*y)*(r⁻¹*y) else 0) - (∑ k, f k i * f k j) := by
  have e : gᵀ = g := by rw [p]; simp
  rw [show aᵀ * g = (g*a)ᵀ by rw [Matrix.transpose_mul,e]] at h
  simpa only [Matrix.add_apply,Matrix.transpose_apply,Matrix.mul_apply,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,div_eq_inv_mul,sq,mul_ite,mul_one,mul_zero]
    using congrArg (fun m : Form => m i j) h

variable [Stage] [Pace] [Kit] [Span] [SymbolAlg] [SymbolAPI] [PairAPI] [SeamAPI]

abbrev column [UIdx] (s : SeasonSlot) (a : Slide) :=
  RayRow.j (axle s a) (wheel s a)

def call [UIdx] (s : SeasonSlot) (a : Slide) (i : RayRow) : pal :=
  fun q p _ => column s a q p i

def Script [UIdx] (s : SeasonSlot) (a : Slide) (r : ℝ) (g u : Scores) (l f : Lines)
    (z : Bands) : Prop :=
  ∀ σ : Sense, Flux σ (axle s a) (wheel s a) (fun q => shield q.1) r
    (g σ) (u σ) (l σ) (f σ) (z σ)

variable {s : SeasonSlot} {a : Slide} {r : Hy ℝ}
variable {g u : Hy Scores} {l f : Hy Lines} {z : Hy Bands}
variable {A G F : Square} {H S : Cloud}

private theorem transport (d : Driver H) (flux : Ev (Script s a r g u l f z))
    (hg : ∀ σ, Symbol faint 1 0 (g σ))
    {y : Hy Array2} (rep : ∀ i j, (G i j).Rep (y i j))
    (metric : ∀ i j, Ev (split (y i j)) ∧ Spec 1 0 (face g i j) (y i j))
    (pa : ∀ i j, Paint 1 0 (leaf l i j) (A i j))
    (pf : ∀ i j, Paint 1 0 (leaf f i j) (F i j))
    (ps : Paint 1 0 (outside r) S)
    (i j : RayRow) {w : Hy ink} (pw : Paint toll 1 w B) :
    Strong toll ((Forge.drift ((-Complex.I) • H) G A i j - Spring.target S F i j) * B) := by
  have v := d.action (entry i j) hg (rep i j) (metric i j).2 (metric i j).1
  have m i j := Paint.sum fun k =>
    (Paint.of_spec (rep i k) (metric i k).2).left (pa k j)
  have drift := (v.add (m i j)).add (m j i).dag
  have target := (Paint.gate (b := i=j) (ps.dag.left ps)).sub
    (Paint.sum fun k => (pf k i).dag.left (pf k j))
  refine ((drift.sub target).left pw).lower ?_
  filter_upwards [flux] with _ h
  intro b q hq p hp σ
  have e := decay_cell ((h σ).positive q p (Paint.freq_ne hp))
    ((h σ).decay b q hq p (Paint.freq_ne hp)) i j
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, ite_apply]
  refine mul_eq_zero_of_left (sub_eq_zero.mpr ?_) _
  exact e

private theorem defect [JointAPI] (d : Driver H) (flux : Ev (Script s a r g u l f z))
    (pa : ∀ i j, Paint 1 0 (leaf l i j) (A i j))
    {J : RayRow → Cloud} (rep : ∀ i, (J i).Rep (Res.J s a i))
    (k : ∀ i, Spec toll 1 (call s a i) (Res.J s a i))
    (hz : ∀ σ, Twin faint toll (z σ))
    (i : RayRow) :
    Defect ((-Complex.I) • H) (br ((-Complex.I) • H) (J i) - ∑ j, A i j * J j) := by
  have hj : Symbol faint toll 1 (column s a) :=
    .pi fun j => (k j).symbol.apply .pos
  let L : (RayRow → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have v := d.action L (fun _ => hj) (rep i) (k i) (.of_forall (split.momentum _))
  have m := Paint.sum fun j => (pa i j).left (.of_spec (rep j) (k j))
  have t : Twin faint toll (tail z i) := as_twin hz (fun σ => σ.val • L)
  obtain ⟨_,p⟩ := Paint.quant t
  refine defect_of_paint d.paint (v.sub m) p ?_
  filter_upwards [flux] with _ h
  intro b q hq ξ hp σ
  have e := congrFun ((h σ).motion b q hq ξ (Paint.freq_ne hp)) i
  simp only [Pi.sub_apply,Pi.mul_apply, Finset.sum_apply]
  rw [show tail z i b q ξ σ * accent b q ξ σ = disp σ b q ξ * z σ b q ξ i by
        change (σ.val * _) * (σ.val * _) = _
        rw [mul_mul_mul_comm,
          show σ.val * σ.val = 1 by cases σ <;> norm_num [Sense.val],one_mul,mul_comm]
        rfl]
  exact sub_eq_of_eq_add' e

variable [ZAPI] [RatioAPI] [GoodSpan]

omit [Stage] [Kit] [SymbolAlg] [PairAPI] [SeamAPI] in
private theorem j_spec (s : SeasonSlot) (a : Slide) (i : RayRow) :
    Spec toll 1 (call s a i) (Res.J s a i) :=
  (axis_cost s a i).principal_momOp.congr (.of_forall rfl) (.of_forall (by
    intro _ q p _
    unfold call
    rw [plug_const,dotProduct_comm]; rfl))

variable [KitSym] [Gloss] [KitGloss] [KitCost] [KitBasic]
variable [GraphAPI] [Press] [PressAPI] [PressComm]
variable [ResolverAPI] [Stripe] [Timing]
variable [JointAPI] [BaseAPI] [GalaxyAPI]

private theorem finish
    (rp : Ev (0 < r)) (unit : r ≐[faint] 1)
    (hg : ∀ σ, Symbol faint 1 0 (g σ))
    (hu : ∀ σ, Symbol faint 1 0 (u σ))
    (hl : ∀ σ, Twin faint 1 (l σ))
    (hf : ∀ σ, Twin faint 1 (f σ))
    (hz : ∀ σ, Twin faint toll (z σ))
    (flux : Ev (Script s a r g u l f z)) :
    ∃ Q : Hy Grid, WaveOK s a Q ∧ WaveComm s Q := by
  obtain ⟨H,d⟩ := driver
  obtain ⟨S,K,o,ps,pk⟩ := readout unit d
  have j := j_spec s a
  choose J jr using fun i => (j i).exists_rep
  obtain ⟨A,pa⟩ := leaf_op hl
  obtain ⟨F,pf⟩ := leaf_op hf
  obtain ⟨y,good,m⟩ := gram_metric (g := g) unit rp hu
    (flux.mono fun h σ _ _ k => (h σ).positive _ _ (Paint.freq_ne k))
  choose G gr using fun i j => (m i j).2.exists_rep
  have pj i := Paint.of_spec (jr i) (j i)
  have pg i j := Paint.of_spec (gr i j) (m i j).2
  have sym i j := (m i j).1
  refine criteria o (pedal_drive o.drive) tiny jr ?_ gr good sym
    (fun i j => d.paint.pace (pg i j))
    (fun i j => (pa i j).strong)
    (defect d flux pa jr j hz)
    (ps.low pj pg) (pk.low pj pg) (fun i j => (pf i j).low pj pg)
    (fun i j k => transport d flux hg gr m pa pf ps i j (pj k))
    (phase jr gr good sym)
  exact fun i => ((jr i).star.eq_iff (jr i)).mpr (.of_forall (dag_momOp _))

/-! ## Assembly -/

omit [Span] [GoodSpan]

/-- The transported high pass. -/
theorem makeCommAPI [Transport] : CommAPI where
  wave s a := by
    obtain ⟨r,rp,u,h⟩ := Transport.lyapunov GoodSpan.timeOK (scale s a)
      RatioAPI.shield_coeff (RatioAPI.shield_off.mono fun e q => e q.1)
    choose g v l f z hg hv hl hf hz p using h
    exact finish rp u hg hv hl hf hz (Filter.eventually_all.mpr p)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Forge.makeCommAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Forge
