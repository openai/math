module
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.BDiag.Products
import OAI.NumberTheory.BSD.C04.RF.Piece
import OAI.NumberTheory.BSD.C03.Degree
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.RF.Strong

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function Filter

namespace OAI.NumberTheory.BSD.BDiag
open AC

variable {A : AC} {pr : Set Nat.Primes}
variable {ι : Type}

section
variable [Finite ι] {X : ι → RDiag A pr}

private theorem red_pi_zero {v : A.BarePlace} {t : ℝ} {j}
    {x : v.R t ((pi X).obj j)}
    (h : ∀ i, ((piEval X i).app j).red v t x = 0) : x = 0 := by
  let e := (v.red t).piIso (fun i => ((X i).obj j).obj)
  exact e.injective ((show e x = 0 from funext h).trans (map_zero e).symm)

theorem canCross_pi {v : A.BarePlace} {t : ℝ} {B C : Box} {w : ℝ}
    (h : ∀ i, (X i).CanCross v t B C w) :
    (pi X).CanCross v t B C w := by
  rintro x (hx : ((pi X).eval B w).red v t x = 0)
  apply red_pi_zero
  intro i
  refine (DFunLike.congr_fun ((piEval X i).natural_eval_red v t C w) x).trans ?_
  refine h i (x := ((piEval X i).tape w).red v t x) ?_
  exact (DFunLike.congr_fun ((piEval X i).natural_eval_red v t B w).symm x).trans
    (by rw [Obj.Hom.comp_apply, hx, map_zero])

theorem rLaw_pi (h : ∀ i, (X i).RLaw) : (pi X).RLaw := by
  apply RLaw.of_paths
  intro i j p q hp
  ext x
  refine funext fun k => ?_
  have he : (piEval X k).app j ∘ᵦ (pi X).path p = (piEval X k).app j ∘ᵦ (pi X).path q := by
    rw [Hom.natural_path, Hom.natural_path, hp (h k)]
  exact congrArg (fun f => f.obj x) he

end

section
variable [Fintype ι] (X : ι → RDiag A pr)

theorem rho_pi : (pi X).rho = ∑ i, (X i).rho :=
  Bundle.rank_pi _

theorem kerMass_pi (B : Box) (w : ℝ) :
    (pi X).kerMass B w = ∑ i, (X i).kerMass B w := by
  let f := fun i => ((X i).eval B w).obj
  have he : (Obj.Hom.piMap f).ker = Cut.pi (fun i => (f i).ker) := by
    ext
    exact funext_iff
  change A.dlen (Obj.Hom.piMap f).ker = ∑ i, A.dlen (f i).ker
  rw [he, A.dlen_pi]

theorem mass_slot_pi (B : Box) (w : ℝ) :
    ((pi X).slot B w).mass = ∑ i, ((X i).slot B w).mass :=
  Bundle.mass_pi _

theorem evalLoss_pi (B : Box) (w : ℝ) :
    (pi X).evalLoss B w = ∑ i, (X i).evalLoss B w := by
  simp only [evalLoss, mass_slot_pi, kerMass_pi, Finset.sum_add_distrib]

end

section

variable [Finite ι] {X : ι → RDiag A pr}

theorem degreeBound_pi {c : ℝ} (h : ∀ i, (X i).DegreeBound c) :
    (pi X).DegreeBound c := fun B w => by
  let := Fintype.ofFinite ι
  rw [mass_slot_pi, rho_pi, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i B w

variable [A.Tensor] {V : PlaceEnv A pr}

private theorem split_pi (h : ∀ i, (X i).Pre V)
    {p q : pr} (hpq : p ≠ q) {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = w) :
    WeakBij (((pi X).trad p (show a ≤ w by linarith)).fiber.desc
      ((pi X).trad q (show b ≤ w by linarith)).fiber) := by
  left
  intro x y eq
  have e (i : ι) : (x.1 i, x.2 i) = (y.1 i, y.2 i) :=
    ((h i).tape_ok.split_fiber_bijective hpq ha hb he).injective (congrFun eq i)
  exact Prod.ext (funext fun i => congrArg Prod.fst (e i)) (funext fun i => congrArg Prod.snd (e i))

private theorem joint_pi (h : ∀ i, (X i).Pre V)
    (p : pr) {s : Finset Band} {x : ℝ} (hs : Band.Parts s x (x + logp p)) {b : ℝ}
    (hh : 0 < b) (t : ℝ) :
    WeakBij ((pi X).jointRed (V.place p) t (fun j : s => ⟨j,b,hh⟩) (b * logp p)) := by
  left
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro y hy
  refine red_pi_zero fun i => ?_
  apply ((h i).period p hs hh t).injective
  rw [map_zero]
  exact (DFunLike.congr_fun ((piEval X i).natural_jointRed (V.place p) t
    (fun j : s => ⟨j,b,hh⟩) (b * logp p)).symm y).trans (by rw [Obj.Hom.comp_apply, hy, map_zero])

theorem pre_pi [SharpAPI] (h : ∀ i, (X i).Pre V) : (pi X).Pre V := by
  let := Fintype.ofFinite ι
  have hl := rLaw_pi fun i => (h i).toRLaw
  have hr (j) : ((pi X).obj j).rank = (pi X).rho * j.mass := by
    rw [rho_pi, Finset.sum_mul, pi_obj, Bundle.rank_pi]
    exact Finset.sum_congr rfl fun i _ => (h i).rank j
  refine {
    toRLaw := hl
    tape_ok := tapeCriterion hl (fun w => ?_) (fun w => hr (.tape w)) (split_pi h)
    slot_rank B w := hr _
    sharp B p _ _ hab := SharpAPI.sharp_pi _ _ (fun i => (h i).sharp B p hab)
    lower := ?_
    degree_bound := ?_
    period p _ _ hs _ hh t := periodCriterion _ (fun w => hr (.tape w))
      (fun B w => hr (.slot B w)) p hs hh t (joint_pi h p hs hh t)
    crossing := ?_
  }
  · exact Bundle.Neutral.pi (fun i => (h i).tape_neutral w)
  · intro B p a b hab
    apply Obj.Hom.ext
    intro x
    refine red_pi_zero fun i => ?_
    exact (DFunLike.congr_fun ((piEval X i).natural_srad_red (V.place p)
      (B.depthLo p (b-a)) B p hab) x).trans (by rw [(h i).lower, Obj.Hom.comp_apply]; rfl)
  · choose c hc using fun i => (h i).degree_bound
    obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
    exact ⟨d, degreeBound_pi fun i => (hc i).mono (hd (Set.mem_range_self i))⟩
  · intro p t B C hbc
    filter_upwards [eventually_all.mpr fun i => (h i).crossing p hbc] with w hw
    exact canCross_pi hw

theorem full_pi [SharpAPI] (h : ∀ i, (X i).Full V) : (pi X).Full V where
  toPre := pre_pi fun i => (h i).toPre
  fullness B := by
    let := Fintype.ofFinite ι
    rw [funext (evalLoss_pi _ _)]
    simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).fullness B

end

private theorem bool_bij (F : Bool → Type*) :
    Bijective (fun x : ∀ i, F i => (x false, x true)) := by
  constructor
  · intro x y h
    funext i
    cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨x,y⟩
    exact ⟨Bool.rec x y, rfl⟩

private def piBoolIso {I : Type} {E : I → I → Type} (X : Bool → BDiag A E) :
    pi X ≅ᴰ X false ×ᴰ X true :=
  let f := (piEval X false).prod (piEval X true)
  { app i := {
      obj := ⟨(f.app i).obj, bool_bij _⟩
      fiber := ⟨(f.app i).fiber, bool_bij _⟩
      comm := (f.app i).comm }
    natural := f.natural }

variable [SharpAPI] [A.Tensor] {V : PlaceEnv A pr} {X Y : RDiag A pr}

theorem pre_prod (hx : X.Pre V) (hy : Y.Pre V) : (X ×ᴰ Y).Pre V := by
  let Z : Bool → RDiag A pr := Bool.rec X Y
  refine (pre_pi (X := Z) ?_).of_iso (piBoolIso Z)
  rintro (_|_)
  · exact hx
  · exact hy

theorem full_prod (hx : X.Full V) (hy : Y.Full V) : (X ×ᴰ Y).Full V := by
  let Z : Bool → RDiag A pr := Bool.rec X Y
  refine (full_pi (X := Z) ?_).of_iso (piBoolIso Z)
  rintro (_|_)
  · exact hx
  · exact hy

end OAI.NumberTheory.BSD.BDiag
