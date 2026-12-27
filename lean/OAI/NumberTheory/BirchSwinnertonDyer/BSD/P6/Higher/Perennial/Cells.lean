module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Specimen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

open BSDSpec.Periods Plate
open Plate.Sing hiding Box

namespace Perennial

variable {A : Type} [CommRing A]
variable {Y : Type}

/-- The locus matches a cubical shape: identification on points
such that the good cubes are exactly those coming from explicit cubes. -/
structure Cells (X : Set (A →+* ℂ)) (S : Shape Y) where
  points : X ≃ Y
  good : ∀ {n} (c : Cube X n), S.good (points ∘ c.map)
  all : ∀ {n} (f : Box n → Y), S.good f → ∃ c : Cube X n, points ∘ c.map = f

namespace Cells

variable {X : Set (A →+* ℂ)} {S : Shape Y} (p : Cells X S)
variable {n : ℕ}

def cube (c : Cube X n) : S.Cube n :=
  ⟨p.points ∘ c.map, p.good c⟩

lemma cube_surjective :
    Function.Surjective (p.cube (n := n)) := by
  rintro ⟨f,hf⟩
  obtain ⟨c,rfl⟩ := p.all f hf
  exact ⟨c,rfl⟩

def chain (cs : List (ℤ × Cube X n)) : S.ch :=
  (cs.map fun (k,c) => k • (p.cube c).gen).sum

@[simp] lemma chain_nil : p.chain (n := n) [] = 0 := rfl

@[simp] lemma chain_cons (k : ℤ) (c : Cube X n) (cs : List (ℤ × Cube X n)) :
    p.chain ((k,c) :: cs) = k • (p.cube c).gen + p.chain cs := by
  simp [chain]

@[simp] lemma chain_append (cs cs' : List (ℤ × Cube X n)) :
    p.chain (cs ++ cs') = p.chain cs + p.chain cs' := by
  simp [chain]

lemma chain_neg (cs : List (ℤ × Cube X n)) :
    p.chain (cs.map (fun (k,c) => (-k,c))) = -p.chain cs := by
  induction cs with
  | nil => simp
  | cons kc cs ih =>
    obtain ⟨k,c⟩ := kc
    simp only [List.map_cons, chain_cons, ih, neg_smul, neg_add]

lemma deg_chain (cs : List (ℤ × Cube X n)) : S.ch.Deg (-n) (p.chain cs) := by
  induction cs with
  | nil => exact S.ch.deg_zero _
  | cons kc cs ih =>
    obtain ⟨k,c⟩ := kc
    rw [p.chain_cons]
    unfold DG.Deg
    rw [map_add, map_zsmul, (p.cube c).deg_gen.eq, ih.eq]

lemma chain_exists (a : S.ch) (ha : S.ch.Deg (-n) a) :
    ∃ cs : List (ℤ × Cube X n), p.chain cs = a := by
  induction a, ha using Shape.chain_ind_dim with
  | zero => exact ⟨[],rfl⟩
  | gen c =>
    obtain ⟨c,rfl⟩ := p.cube_surjective c
    exact ⟨[(1,c)], by simp⟩
  | neg _ _ ih =>
    obtain ⟨cs,rfl⟩ := ih
    exact ⟨_, p.chain_neg cs⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨cs,rfl⟩ := ih
    obtain ⟨cs',rfl⟩ := ih'
    exact ⟨_, p.chain_append cs cs'⟩

/-! Testing boundaries against integer-valued normalized functions.
Relate a test function to an additive map on chains if they agree on cubes.
Each comes from an item on the other side. -/

private def Matches (e : S.ch →+ ℤ) (u : (Box n → X) → ℤ) : Prop :=
  ∀ (f : Box n → X) (h : S.good (p.points ∘ f)),
    e (Shape.Cube.gen (S := S) ⟨_, h⟩) = u f

private lemma test_exists (e : S.ch →+ ℤ) :
    ∃ u : (Box n → X) → ℤ, Normalized u ∧ p.Matches e u := by
  classical
  refine ⟨fun f => if h : S.good (p.points ∘ f)
    then e (Shape.Cube.gen (S := S) ⟨_, h⟩) else 0, ?_, fun _ h => by simp only [_root_.dite_eq_left h]⟩
  intro f i hi
  dsimp only
  split_ifs with h
  · have : Degen (p.points ∘ f) := (show Degen f from ⟨i,hi⟩).comp _
    rw [Shape.Cube.gen_zero _ this, map_zero]
  · rfl

private lemma hom_exists {u : (Box n → X) → ℤ} (hu : Normalized u) :
    ∃ e : S.ch →+ ℤ, p.Matches e u := by
  let v := Function.update (fun m => fun _ : S.Cube m => (0 : ℤ))
    n (fun c => u (p.points.symm ∘ c.fn))
  refine ⟨Shape.chainLift v, fun f h => ?_⟩
  let c : S.Cube n := ⟨_, h⟩
  have hv : v n c = u f := by
    suffices p.points.symm ∘ c.fn = f by
      simp only [v, Function.update_self, this]
    funext x
    exact p.points.symm_apply_apply _
  rw [Shape.chainLift_gen _ c, hv]
  intro h
  rw [hv]
  obtain ⟨i,hi⟩ := (show Degen (p.points ∘ f) from h).of_comp p.points.injective
  exact hu f i hi

private lemma sign (n : ℕ) (k : ℤ) :
    tw n k = (-1)^n * k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, tw_add_one, ih, pow_succ, mul_neg_one, neg_mul]

private lemma matches_chain {u : (Box n → X) → ℤ} {e : S.ch →+ ℤ}
    (he : p.Matches e u) (cs : List (ℤ × Cube X (n+1))) :
    e (S.ch.d (p.chain cs)) =
      (cs.map fun (k,c) => k * coboundary u c.map).sum := by
  induction cs with
  | nil => simp
  | cons kc cs ih =>
    obtain ⟨k,c⟩ := kc
    have face (i : Fin (n+1)) (t) :
        e ((p.cube c).face i t).gen = u (fun x => c.map (i.insertNth t x)) :=
      he _ ((p.cube c).face i t).good
    have d : e (S.ch.d (p.cube c).gen) = coboundary u c.map := by
      rw [Shape.Cube.d_gen, map_sum, coboundary]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_tw, sign, map_sub, face, face]
    rw [chain_cons, map_add, map_add, map_zsmul, map_zsmul, d, ih,
      List.map_cons, List.sum_cons, smul_eq_mul]

-- See OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison for freeness
lemma isCycle_iff [Module.Free ℤ S.ch] (cs : List (ℤ × Cube X n)) :
    IsCycle cs ↔ S.ch.Cycle (p.chain cs) := by
  cases n with
  | zero =>
    rw [IsCycle, true_iff]
    exact S.ch_LE (by decide) (p.deg_chain cs).d
  | succ n =>
    rw [IsCycle, DG.Cycle]
    constructor
    · intro h
      apply (Module.forall_dual_apply_eq_zero_iff ℤ _).mp
      intro e
      obtain ⟨u,hu,he⟩ := p.test_exists (n := n) e.toAddMonoidHom
      exact (p.matches_chain he cs).trans (h u hu)
    · intro h u hu
      obtain ⟨e,he⟩ := p.hom_exists hu
      rw [← p.matches_chain he, h, map_zero]

lemma cycle_exists [Module.Free ℤ S.ch] (a : S.ch) (ha : S.ch.Deg (-n) a)
    (ca : S.ch.Cycle a) :
    ∃ cs : Cycle X n, p.chain cs.val = a := by
  obtain ⟨cs,rfl⟩ := p.chain_exists a ha
  exact ⟨⟨cs,(p.isCycle_iff cs).mpr ca⟩,rfl⟩

lemma integral_chain (u : S.ch →+ ℂ) (w : Form A n)
    (hu : ∀ c : Cube X n, u (p.cube c).gen = c.integral w)
    (cs : Cycle X n) (hw : Closed w) :
    u (p.chain cs.val) = integral cs ⟨w, hw⟩ := by
  simp only [chain, map_list_sum, List.map_map, integral]
  congr 1
  apply congrArg (List.map · cs.val)
  ext ⟨k,c⟩
  rw [Function.comp_apply, map_zsmul, hu, zsmul_eq_mul]

/-! ### Rank factorization criterion

Given

* separating row evaluations from cycles,
* and that the closed forms, integrated over cycles, exactly match
  evaluations of D,
* and that D spans,

we get the rank factorization. -/

open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- A vector agrees with a form, via a smooth cubical cochain giving
both the evaluation pairing (on cycles) and the integral formula (on cubes). -/
def Agrees (e : S.ch → Module.Dual ℚ V)
    (v : ℂ ⊗[ℚ] V) (w : Form A n) : Prop :=
  ∃ u : S.ch →+ ℂ,
    (∀ a : S.ch, S.ch.Deg (-n) a → S.ch.Cycle a → (e a).baseChange ℂ v = u a) ∧
    (∀ c : Cube X n, u (p.cube c).gen = c.integral w)

lemma Agrees.integral [Module.Free ℤ S.ch]
    {e : S.ch → Module.Dual ℚ V}
    {v : ℂ ⊗[ℚ] V} {w : Form A n} {p : Cells X S}
    (h : p.Agrees e v w) (cs : Cycle X n) (hw : Closed w) :
    (e (p.chain cs.val)).baseChange ℂ v = integral cs ⟨w, hw⟩ := by
  obtain ⟨u,h₁,h₂⟩ := h
  rw [h₁ _ (p.deg_chain _) ((p.isCycle_iff _).mp cs.prop)]
  exact p.integral_chain u w h₂ cs hw

lemma factorsWith [Module.Free ℤ S.ch]
    (D : Set (ℂ ⊗[ℚ] V))
    (hD : Submodule.span ℂ D = ⊤)
    (e : S.ch → Module.Dual ℚ V)
    (he : ∀ x, (∀ a : S.ch, S.ch.Deg (-n) a → S.ch.Cycle a → e a x = 0) → x = 0)
    (v : {w : Form A n // Closed w} → ℂ ⊗[ℚ] V)
    (hv : Set.range v = D)
    (h : ∀ w, p.Agrees e (v w) w.val) :
    FactorsWith D integral (fun cs : Cycle X n => e (p.chain cs.val)) := by
  refine ⟨v, fun cs w => (h w).integral cs w.prop, hv, ?_, hD⟩
  intro x hx
  refine he x fun a ha ca => ?_
  obtain ⟨cs,rfl⟩ := p.cycle_exists a ha ca
  exact hx cs

end Cells

/-! ### Smooth cycles and the separating rows -/

open TensorProduct Module

variable [TopologicalSpace Y] (M : Stage Y) {n : ℕ}

def Palette.cells {M : Stage Y} {X : Set (A →+* ℂ)}
    (p : Palette X M) : Cells X (smShape M) where
  points := p.points
  good c := SmoothCube.of_near (fun x => p.extension_smooth c x.toReal_mem) (fun _ => rfl)
  all := by
    rintro n f ⟨u,hu,e⟩
    obtain ⟨c,rfl⟩ := p.extension_exists u (fun x _ => hu x)
    exact ⟨c,funext e⟩

open Classical in
def parcel (a : SmCh M) : (Ch Y).H :=
  if h : (SmCh M).Cycle a then (forgetCh M).H ((SmCh M).cl a h) else 0

def row (n : ℕ) (a : SmCh M) : Dual ℚ ((Betti Y ℚ).slice n) where
  toFun x := bEval Y ℚ x (parcel M a)
  map_add' := by simp
  map_smul' := by
    intro c x
    rw [DG.slice_coe_smul, bEval_linear Y ℚ ℚ]
    rfl

lemma row_separates (qi : (forgetCh M).QI) (x : (Betti Y ℚ).slice n)
    (h : ∀ a, (SmCh M).Deg (-n) a → (SmCh M).Cycle a → row M n a x = 0) :
    x = 0 := by
  refine Subtype.ext ((bEval_bijective_of_rat Y ℚ).injective ?_)
  rw [show ((0 : (Betti Y ℚ).slice n) : Betti Y ℚ) = 0 from rfl, map_zero]
  ext z
  rw [← ((bEval Y ℚ).graded (DG.mem_slice.mp x.property)).dual_part]
  obtain ⟨c,rfl⟩ := qi.surjective z
  rw [DG.Hom.part_apply₀]
  obtain ⟨a,ha,da,e⟩ := (DG.deg_part (SmCh M).H (-n) c).exists_cl
  rw [← e]
  have hp : parcel M a = (forgetCh M).H ((SmCh M).cl a ha) := _root_.dite_eq_left ha
  rw [← hp]
  exact h a da ha

def Extend (L : ℂ ⊗[ℚ] (Betti Y ℚ).slice n →ₗ[ℂ] Betti Y ℂ) : Prop :=
  ∀ (c : ℂ) x, L (c ⊗ₜ x) = c • bCoeff Y (algebraMap ℚ ℂ).toAddMonoidHom x

lemma row_bc {L : ℂ ⊗[ℚ] (Betti Y ℚ).slice n →ₗ[ℂ] Betti Y ℂ}
    (h : Extend L) (v) (a) :
    (row M n a).baseChange ℂ v = bEval Y ℂ (L v) (parcel M a) := by
  induction v with
  | tmul c x =>
    rw [Dual.baseChange_apply_tmul, h, bEval_linear Y ℂ ℂ,
      DG.dualOver.smul_apply, bEval_bCoeff, Algebra.smul_def, mul_comm]
    rfl
  | add x y hx hy => simp [hx, hy]

/-! ### Smooth cochains and forms -/

def window (u : (Fin n → ℝ) → Y) (α : M.Form) : ℂ :=
  ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
    Blade.eval (List.ofFn (fun j : Fin n => (Pi.single j 1 : Fin n → ℝ)))
      ((boxRoom n).pull M u α x)

/-- A smooth cubical cochain agrees with integration over n-cubes. -/
def Inked (n : ℕ) (w : SmCh M →+ ℂ) (α : M.Form) : Prop :=
  ∀ u (hu : (boxRoom n).Smooth M u), w (sCube hu) = window M u α

/-- A Betti class agrees with such a cochain on smooth cycles. -/
def WrittenOn (n : ℕ) (x : Betti Y ℂ) (α : M.Form) : Prop :=
  ∃ w, Inked M n w α ∧
    ∀ a ha, bEval Y ℂ x ((forgetCh M).H ((SmCh M).cl a ha)) = w a

lemma Inked.near {M : Stage Y} {w : SmCh M →+ ℂ} {α : M.Form}
    (hw : Inked M n w α) (c : (smShape M).Cube n) (u : (Fin n → ℝ) → Y)
    (hu : ∀ x ∈ Set.Icc 0 1, (boxRoom n).SmoothAt M u x)
    (e : ∀ x : Sing.Box n, u x.toReal = c.fn x) :
    w c.gen = window M u α := by
  obtain ⟨g,hg,hg',he⟩ := SmoothCube.clamp
    (s := {x | (boxRoom n).SmoothAt M u x}) (fun x => (hu _ x.toReal_mem).eventually)
  have hs : (boxRoom n).Smooth M (u ∘ g) := fun z => (hg z).trans (hg' z)
  have h : sCube hs = c.gen := congrArg Shape.Cube.gen (Shape.Cube.ext
    (fun x => (congrArg u (he x).self_of_nhds).trans (e x)))
  rw [← h, hw]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro x hx
  obtain ⟨x,rfl⟩ := (Sing.Box.range_toReal ▸ hx : x ∈ Set.range _)
  dsimp only
  rw [(boxRoom n).pull_congr M ((he x).mono fun _ h => congrArg u h : Filter.EventuallyEq _ (u ∘ g) u)]

/-! ### Factorization criterion -/

open scoped Common.Analytic

abbrev Square (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  ℂ ⊗[ℚ] (Betti Y ℚ).slice n

section

variable {X : Set (A →+* ℂ)}

/-- Rank factorization with rows prescribed by Betti evaluation.
Send the explicit cycles on X forward along f. -/
def Pictorial (D : Set (Square Y n)) (f : X → Y) : Prop :=
  ∃ (h : ∀ c : Cube X n, Continuous (f ∘ c.map))
    (e : Cycle X n → Dual ℚ ((Betti Y ℚ).slice n)),
    FactorsWith D integral e ∧
    ∀ s : Cycle X n,
      let z := (s.val.map fun (k,c) => k • Sing.cube (h c)).sum
      ∃ hz, ∀ x, e s x = bEval Y ℚ x ((Ch Y).cl z hz)

lemma Pictorial.factors {D : Set (Square Y n)} {f : X → Y} (h : Pictorial D f) :
    Factors D (integral (X := X) (n := n)) := by
  obtain ⟨_, _, h, _⟩ := h
  exact h.factors

lemma Pictorial.comp {D : Set (Square Y n)} {f : X → Y} (h : Pictorial D f)
    {Z : Type} [TopologicalSpace Z] {D' : Set (Square Z n)}
    {g : Y → Z} (hg : Continuous g)
    (p : (Betti Z ℚ).slice n →ₗ[ℚ] (Betti Y ℚ).slice n)
    (hp : ∀ x, (p x).val = bPull hg ℚ x)
    (hb : Function.Bijective p)
    (hd : p.baseChange ℂ '' D' = D) :
    Pictorial D' (g ∘ f) := by
  obtain ⟨hc, e, ha, he⟩ := h
  let t := LinearEquiv.ofBijective p hb
  have htd : t.symm.baseChange ℚ ℂ _ _ '' D = D' := by
    rw [← hd]
    exact (t.baseChange ℚ ℂ _ _).toEquiv.symm_image_image _
  refine ⟨fun c => hg.comp (hc c), fun s => e s ∘ₗ p, ha.transport t.symm htd, ?_⟩
  intro s
  obtain ⟨hz, hx⟩ := he s
  rw [show (s.val.map fun (k,c) => k • cube (c := (g ∘ f) ∘ c.map) (hg.comp (hc c))).sum =
      push hg (s.val.map fun (k,c) => k • cube (hc c)).sum by
      simp only [map_list_sum, List.map_map, Function.comp_def, map_zsmul, push_cube]]
  refine ⟨(push hg).cycle hz, fun x => ?_⟩
  rw [LinearMap.comp_apply, hx, hp, bEval_bPull, DG.Hom.H_cl]

lemma Cells.pictorial (p : Cells X (smShape M)) (D : Set (Square Y n))
    (h : FactorsWith D integral (fun cs : Cycle X n => row M n (p.chain cs.val))) :
    Pictorial D (p.points : X → Y) := by
  have hc (c : Cube X n) : Continuous (p.points ∘ c.map) :=
    SmoothCube.continuous (p.good c)
  refine ⟨hc, _, h, fun s => ?_⟩
  have hz := (p.isCycle_iff s.val).mp s.prop
  rw [show (s.val.map fun (k,c) => k • Sing.cube (hc c)).sum =
      forgetCh M (p.chain s.val) by
      simp only [Cells.chain, map_list_sum, List.map_map, Function.comp_def, map_zsmul,
        forgetCh, Shape.mapCh_gen]
      rfl]
  refine ⟨(forgetCh M).cycle hz, fun x => ?_⟩
  change bEval Y ℚ x (parcel M _) = _
  rw [parcel, _root_.dite_eq_left hz, DG.Hom.H_cl]

end

/-- Evaluating on closed expressions fills D, with agreement on smooth cubes. -/
def Filled (X : QP Ω) (r : Ω →+* ℂ) (n : ℕ)
    (D : Set (Square (X.space.pt r) n)) : Prop :=
  ∃ (L : Square (X.space.pt r) n →ₗ[ℂ] Betti (X.space.pt r) ℂ),
    Extend L ∧
    ∃ v : {e : X.space.DExpr n // e.Closed} → Square (X.space.pt r) n,
      Set.range v = D ∧
      ∀ e, WrittenOn (X.scene r).toStage n (L (v e)) (X.ink r e.val)

namespace Specimen

variable (t : Specimen A) (r : Ω →+* ℂ)

def closedToExpr (f : {w : Form A n // Closed w}) :
    {e : t.variety.space.DExpr n // e.Closed} :=
  ⟨t.expr f.val,(t.closed_expr _).mpr f.prop⟩

lemma surjective_expr : Function.Surjective (t.closedToExpr (n := n)) := by
  rintro ⟨e,he⟩
  obtain ⟨w,rfl⟩ := t.exists_expr e
  exact ⟨⟨w,(t.closed_expr _).mp he⟩,rfl⟩

lemma pictorial (D : Set (Square (t.variety.space.pt r) n))
    (qi : (forgetCh (t.stage r)).QI)
    (hD : Submodule.span ℂ D = ⊤) (h : Filled t.variety r n D) :
    Pictorial D (X := t.points r) id := by
  obtain ⟨L, hL, v, hv, hv'⟩ := h
  refine (t.palette r).cells.pictorial _ D ?_
  refine (t.palette r).cells.factorsWith D hD (row (t.stage r) n) (row_separates _ qi)
    (v ∘ t.closedToExpr) ?_ ?_
  · rw [Set.range_comp, Set.range_eq_univ.mpr t.surjective_expr, Set.image_univ, hv]
  · intro f
    obtain ⟨w,hw,hw'⟩ := hv' (t.closedToExpr f)
    refine ⟨w,?_,?_⟩
    · intro a _ ha
      rw [row_bc _ hL, parcel, _root_.dite_eq_left ha]
      exact hw' _ _
    · intro c
      exact (hw.near _ ((t.palette r).extension c)
        (fun _ => (t.palette r).extension_smooth c) (fun _ => rfl)).trans
        (t.integral_expr r c f.val)

end Specimen
end Perennial

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
