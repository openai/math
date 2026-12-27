module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Fibre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Det
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark

/-!
# Evaluation on the vertical torus

We calibrate its standard cube once and for all.
Its evaluation takes value 1 on an integral cohomology class.
This gives primitivity without explicit orientation conventions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open Sing
open scoped unitInterval

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Type} [AddCommGroup M]

/-- Evaluating on a loop via a representative path. The loop can be
presented either by the path or by the edge (agreed pointwise). -/
lemma bEval_path {x : X} {γ : I → X} (hc : Continuous γ)
    (h : (Ch X).Cycle (edge hc))
    (loop : Path x x) (hl : ∀ s, γ s = loop s) (a : Betti X M) :
    bEval X M a ((Ch X).cl _ h) = evalLoop (.mk loop) a := by
  obtain rfl : γ = loop := funext hl
  obtain ⟨u,hu,rfl⟩ := exists_bQ_cl a
  rw [bEval_bQ_cl, bQ, DG.Hom.H_cl]
  exact (evalLoop_cl_q loop u hu).symm

lemma bEval_path_pull {y : Y} {γ : I → X} (hc : Continuous γ)
    (h : (Ch X).Cycle (edge hc)) {f : X → Y} (hf : Continuous f)
    (loop : Path y y) (hl : ∀ s, f (γ s) = loop s) (a : Betti Y M) :
    bEval X M (bPull hf M a) ((Ch X).cl _ h) = evalLoop (.mk loop) a := by
  rw [bEval_bPull, DG.Hom.H_cl]
  have e := (push_edge hf hc)
  rw [DG.cl_congr (hy := e ▸ (push hf).cycle h) e]
  exact bEval_path _ _ _ hl _

end

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : Type} [CommRing R] {m n : ℕ}

/-- Ordered product in Betti. -/
def bRows (a : Fin n → Betti X R) : Betti X R :=
  (List.ofFn a).foldr (fun x y => bCup X R x y) (bOne X R)

lemma bRows_zero (a : Fin 0 → Betti X R) : bRows a = bOne X R := by simp [bRows]

lemma bRows_succ (a : Fin (n+1) → Betti X R) :
    bRows a = bCup X R (a 0) (bRows (fun i => a i.succ)) := by
  rw [bRows,List.ofFn_succ]; rfl

lemma bRows_deg {a : Fin n → Betti X R} (ha : ∀ i, (Betti X R).Deg 1 (a i)) :
    (Betti X R).Deg n (bRows a) := by
  induction n with
  | zero => rw [bRows_zero,Nat.cast_zero]; exact deg_bOne ..
  | succ n ih =>
    rw [bRows_succ, Nat.cast_succ,add_comm]
    exact (bCup X R).deg (ha 0) (ih fun i => ha _)

lemma bRows_pull {f : X → Y} (hf : Continuous f) (a : Fin n → Betti Y R) :
    bPull hf R (bRows a) = bRows (fun i => bPull hf R (a i)) := by
  induction n with
  | zero => rw [bRows_zero,bRows_zero,bPull_bOne]
  | succ n ih =>
    conv_rhs => rw [bRows_succ]
    rw [bRows_succ,bPull_bCup,ih]

private lemma bFold_right (l : List (Betti X R)) (c) :
    l.foldr (fun x y => bCup X R x y) c =
      bCup X R (l.foldr (fun x y => bCup X R x y) (bOne X R)) c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons,List.foldr_cons,bCup_assoc,ih]

lemma bRows_append (a : Fin m → Betti X R) (b : Fin n → Betti X R) :
    bRows (Fin.append a b) = bCup X R (bRows a) (bRows b) := by
  rw [bRows,List.ofFn_add]
  have e (h : m ≤ m+n) (i) : Fin.append a b (Fin.castLE h i) = a i :=
    Fin.append_left a b i
  simp only [e,Fin.append_right,List.foldr_append]
  exact bFold_right (List.ofFn a) (bRows b)

end

open Esis Polar Edge

namespace Hearth

variable {t : ℕ}

lemma jarRolled : Rolled (jarBox t) := by
  intro i v
  exact jarBox_periodic i (by simp) (by simp) (by intro j hj; simp [hj])

/-- The grouped vertical axes as cycles. -/
def tick (i : Fin (t+t)) : (Ch (Jar t)).H :=
  jarRolled.edge continuous_jarBox i

/-- The vertical cube as cycle. -/
def tock (t : ℕ) : (Ch (Jar t)).H :=
  (Ch _).cl _ (jarRolled.cycle continuous_jarBox)

lemma tock_deg (t : ℕ) : (Ch (Jar t)).H.Deg (-((t+t:ℕ):ℤ)) (tock t) :=
  (deg_cube continuous_jarBox).cl _

/-- Vertical cube evaluation, via the two blocks of displayed markings. -/
theorem tock_det {R : Type} [CommRing R] (p q : Row R)
    (a b : Fin t → Betti (Jar t) R)
    (ha : ∀ i, (Betti (Jar t) R).Deg 1 (a i))
    (hb : ∀ i, (Betti (Jar t) R).Deg 1 (b i))
    (hpa : ∀ i j, bEval _ _ (a i) (tick j) = box p (rowCast R (peg j i)))
    (hqb : ∀ i j, bEval _ _ (b i) (tick j) = box q (rowCast R (peg j i))) :
    bEval _ _ (bCup _ _ (bRows a) (bRows b)) (tock t) = box p q ^ t := by
  rw [← bRows_append,bRows,tock,jarRolled.bEval]
  · exact band_det p q _
      (fun i j => by rw [Matrix.of_apply,Fin.append_left]; exact hpa i j)
      (fun i j => by rw [Matrix.of_apply,Fin.append_right]; exact hqb i j)
  · exact Fin.addCases (fun i => by simpa using ha i) (fun i => by rw [Fin.append_right]; exact hb i)

private lemma circleDetect : ∃ a : Betti Circle ℤ, (Betti Circle ℤ).Deg 1 a ∧
    ∀ n, evalLoop (.mk (CircleMark.turn n)) a = n := by
  let m := CircleMark.circle
  obtain ⟨a,⟨ha,h⟩,_⟩ := existsUnique_loopHom m.fundamentalGroup.symm.toMonoidHom
  refine ⟨a,ha,fun n => ?_⟩
  let k := Multiplicative.ofAdd n
  change (loopHom m.base a (m.fundamentalGroup k)).toAdd = n
  rw [h]
  exact congrArg Multiplicative.toAdd (m.fundamentalGroup.symm_apply_apply k)

/-- Dual to each axis as detected by circle projection. -/
lemma tick_dual (i : Fin (t+t)) :
    ∃ a : Betti (Jar t) ℤ, (Betti (Jar t) ℤ).Deg 1 a ∧
      ∀ j, bEval _ _ a (tick j) = if i = j then 1 else 0 := by
  obtain ⟨a,ha,h⟩ := circleDetect
  obtain ⟨⟨k,l⟩,rfl⟩ := (slots t).surjective i
  let f : Jar t → Circle := fun x => AddCircle.toCircle (x l k)
  have hf : Continuous f := AddCircle.continuous_toCircle.comp ((continuous_apply k).comp
    (continuous_apply l))
  refine ⟨bPull hf ℤ a,(bPull hf ℤ).deg₀ ha,fun j => ?_⟩
  rw [← h (if slots t (k,l) = j then 1 else 0)]
  rw [tick, Rolled.edge]
  refine bEval_path_pull _ _ _ _ (fun s => ?_) _
  change AddCircle.toCircle (proj (fun c => (Pi.single j s : Box (t+t)) (slots t (c,l))) k) = _
  rw [proj_apply,AddCircle.toCircle_apply_mk,CircleMark.turn_apply]
  by_cases he : slots t (k,l) = j <;> simp [he]

/-- The detecting cycle is primitive; witness by integral cup product. -/
lemma tock_primitive (t : ℕ) :
    ∃ x : Betti (Jar t) ℤ, (Betti (Jar t) ℤ).Deg ((t+t:ℕ):ℤ) x ∧
      bEval _ _ x (tock t) = 1 := by
  choose a ha h using fun i : Fin (t+t) => tick_dual i
  refine ⟨bRows a,bRows_deg ha,?_⟩
  rw [bRows,tock,jarRolled.bEval _ ha]
  refine Eq.trans ?_ (Matrix.det_one (n := Fin (t+t)))
  congr 1
  ext i j
  exact (h i j).trans (Matrix.one_apply ..).symm

end Hearth

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
