module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Relabel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.MatrixPi
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
## Table families on powers

Build the local PP system of standard subgroups. It is convenient
to evaluate relations concretely in the powers with their product
gauges, using the canonical tuple isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Support

open Probe Probe.RAb Vol

universe u
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}
  {X Y : P.RAb} {I J : Type} [Finite I] [Finite J]

abbrev Tuple (X : P.RAb) (I : Type) := pi (fun _ : I => X)

namespace Wiring

open Power

def tuple (w : Wiring I J) (X : P.RAb) : Tuple X I ⟶ Tuple X J :=
  (Power.tupleIso X I).inv ≫ w.run X ≫ (Power.tupleIso X J).hom

theorem tuple_proj (w : Wiring I J) (X : P.RAb) (j : J) :
    w.tuple X ≫ proj _ j =
      match w j with
      | none => 0
      | some (false,i) => proj _ i
      | some (true,i) => -proj _ i := by
  simp [tuple]
  match w j with
  | none => simp [read]
  | some (false,i) => simp [read]
  | some (true,i) => simp [read]

@[reassoc]
theorem tuple_nat (w : Wiring I J) (f : X ⟶ Y) :
    piMap (fun _ => f) ≫ w.tuple Y = w.tuple X ≫ piMap (fun _ => f) := by
  rw [← cancel_epi (tupleIso _ _).hom, ← tupleIso_natural_assoc]
  simp [tuple, ← Wiring.nat_assoc, ← tupleIso_natural]

theorem tuple_ball (w : Wiring I J) (W : Ban 𝕜 P) (r : ℝ) :
    ((W.pow I).ball r).image (w.tuple W.obj) ≤ (W.pow J).ball r := by
  rw [Part.image_le_iff_le_preimage]
  intro U x hx
  rw [Part.preimage_apply]
  apply (Ban.pi_ball ..).mpr
  intro j
  have h := (Ban.pi_ball ..).mp hx
  change W.ball r (proj _ j ((w.tuple W.obj) x))
  rw [← comp_apply, tuple_proj]
  match w j with
  | none => simp
  | some (false,i) => exact h i
  | some (true,i) =>
    rw [show W.ball r = -W.ball r from (W.gauge.neg_ball r).symm]
    simpa using h i

end Wiring

namespace Power

def tupleRel : Subobject (Power X I) ≃o Subobject (Tuple X I) :=
  Subobject.pushOrderIso (tupleIso X I).hom

def tupleMap (f : Power X I ⟶ Power Y J) : Tuple X I ⟶ Tuple Y J :=
  (tupleIso X I).inv ≫ f ≫ (tupleIso Y J).hom

theorem tupleRel_push (f : Power X I ⟶ Power Y J) (R : Subobject (Power X I)) :
    tupleRel (R.push f) = (tupleRel R).push (tupleMap f) := by
  simp [tupleRel, ← Subobject.push_comp, tupleMap]

theorem tupleRel_pull (f : Power X I ⟶ Power Y J) (R : Subobject (Power Y J)) :
    tupleRel (R.pull f) = (tupleRel R).pull (tupleMap f) := by
  simp [tupleRel, Subobject.push_iso, ← Subobject.pull_comp, tupleMap]

theorem tupleMap_powerMap (f : X ⟶ Y) :
    tupleMap (powerMap I f) = piMap (fun _ => f) := by simp [tupleMap, tupleIso_natural]

end Power

/-- A family of tables on all finite powers, stable under simple wiring. -/
structure Kit (W : Ban 𝕜 P) where
  atArity (I : Type) [Finite I] : Tables (W.pow I).gauge.toGauge
  wiring {I J : Type} [Finite I] [Finite J] (w : Wiring I J) (T) :
    (atArity I).Good T → (atArity J).Good (T.image (w.tuple W.obj))

open Power

namespace Kit

variable [P.Saturated] (k : Kit W)

def localPP : LocalPP W.obj where
  Good {I} _ R := (k.atArity I).Standard (tupleRel R).part
  Closed {I} _ R := (W.pow I).gauge.IsClosed (tupleRel R)
  closed_bot {_} _ := by rw [map_bot]; exact Balls.isClosed_bot _
  closed_pull f R h := by
    rw [tupleRel_pull]
    exact h.pull (Ban.continuous _)
  join := by
    intro I _ S h
    rw [sSup_eq_iSup', map_iSup]
    exact Tables.standard_subobject_iSup _ (fun i => h i.1 i.2)
  meet := by
    intro I _ S hc h
    rw [sInf_eq_iInf', map_iInf, Subobject.part_iInf]
    exact Tables.standard_iInf _ (fun _ => Subobject.isGroup_part _)
      (fun i => hc i.1 i.2) (fun i => h i.1 i.2)
  wire f hf R h := by
    obtain ⟨w,rfl⟩ := hf.exists_wiring
    rw [tupleRel_push, Subobject.part_push]
    exact h.image (Subobject.isGroup_part _) _ (k.wiring w)
      (fun _ hr => ⟨_,hr,le_rfl,w.tuple_ball ..⟩)

abbrev Operator (f : End W) : Prop := k.localPP.Admits f.coeHom.hom

theorem operator_iff (f : End W) :
    k.Operator f ↔ (k.atArity Bool).Standard
      (tupleRel (graphRel f.coeHom.hom)).part := .rfl

def operators : Subring (End W) :=
  k.localPP.maps.comap (Functor.mapEndRingHom (Ban.forget 𝕜 P) W)

theorem mem_operators (f : End W) : f ∈ k.operators ↔ k.Operator f := .rfl

open Ban

omit [P.Saturated] in
private theorem ι_tuple (i : I) :
    biproduct.ι (fun _ => W.obj) i ≫ (tupleIso W.obj I).hom =
      (ι (fun _ => W) i).hom := by
  classical
  refine RAb.pi_ext (fun j => ?_)
  rw [Category.assoc,tupleIso_hom_proj]
  change _ = (ι (fun _ => W) i ≫ π _ j).hom
  by_cases h : i = j <;> simp [h]

private theorem realize (f : W.pow I ⟶ W.pow J)
    (hf : ∀ i j, k.Operator (End.of (ι (fun _ => W) i ≫ f ≫ π _ j))) :
    ∃ m : Power W.obj I ⟶ Power W.obj J, tupleMap m = f.hom ∧
      ∀ i j, k.localPP.Admits (biproduct.components m i j) := by
  refine ⟨(tupleIso W.obj I).hom ≫ f.hom ≫ (tupleIso W.obj J).inv,
    by simp [tupleMap], ?_⟩
  intro i j
  rw [biproduct.components,Category.assoc,Category.assoc,tupleIso_inv_π,
    ← Category.assoc,ι_tuple]
  exact hf i j

theorem standard_push (f : W.pow I ⟶ W.pow J)
    (hf : ∀ i j, k.Operator (End.of (ι (fun _ => W) i ≫ f ≫ π _ j)))
    {R : Subobject (W.pow I).obj} (hc : (W.pow I).gauge.IsClosed R)
    (h : (k.atArity I).Standard R.part) :
    (k.atArity J).Standard (R.push f.hom).part := by
  obtain ⟨m,e,hm⟩ := k.realize f hf
  obtain ⟨R,rfl⟩ := tupleRel.surjective R
  rw [← e, ← tupleRel_push]
  exact k.localPP.good_push _ hm hc h

theorem standard_pull (f : W.pow I ⟶ W.pow J)
    (hf : ∀ i j, k.Operator (End.of (ι (fun _ => W) i ≫ f ≫ π _ j)))
    {R : Subobject (W.pow J).obj} (hc : (W.pow J).gauge.IsClosed R)
    (h : (k.atArity J).Standard R.part) :
    (k.atArity I).Standard (R.pull f.hom).part := by
  obtain ⟨m,e,hm⟩ := k.realize f hf
  obtain ⟨R,rfl⟩ := tupleRel.surjective R
  rw [← e, ← tupleRel_pull]
  exact k.localPP.good_pull _ hm hc h

theorem standard_image (f : W.pow I ⟶ W.pow J)
    (hf : ∀ i j, k.Operator (End.of (ι (fun _ => W) i ≫ f ≫ π _ j))) :
    (k.atArity J).Standard (imageSubobject f.hom).part := by
  rw [← Subobject.push_top]
  exact k.standard_push f hf (Balls.isClosed_top _) (by
    rw [Subobject.part_top]
    exact Tables.standard_top _)

end Kit

namespace Tuple

open Ban

/-- Graph inclusion for a matrix. -/
def graphIn (A : Matrix J I (End W)) : W.pow I ⟶ W.pow (I ⊕ J) :=
  liftPi (Sum.elim (fun i => π _ i) (fun j => matrixPi A ≫ π _ j))

@[reassoc]
theorem graphIn_left (A : Matrix J I (End W)) :
    graphIn A ≫ W.select Sum.inl = 𝟙 _ := by
  apply Ban.pi_ext; intro i
  simp [graphIn]

@[reassoc]
theorem graphIn_right (A : Matrix J I (End W)) :
    graphIn A ≫ W.select Sum.inr = matrixPi A := by
  apply Ban.pi_ext; intro i
  simp [graphIn]

end Tuple

open Tuple Ban

/-- Standardness of a matrix graph. -/
theorem Kit.standard_graphIn [P.Saturated] (k : Kit W)
    (A : Matrix J I (End W)) (h : ∀ j i, k.Operator (A j i)) :
    (k.atArity (I ⊕ J)).Standard (imageSubobject (graphIn A).hom).part := by
  classical
  refine k.standard_image _ ?_
  rintro i (i'|j)
  · rw [← Ban.select_π,graphIn_left_assoc]
    by_cases hi : i = i'
    · subst i'; simp; exact k.operators.one_mem
    · simp [hi]; exact k.operators.zero_mem
  · rw [← Ban.select_π,graphIn_right_assoc,ι_matrixPi_π]
    exact h j i

open scoped ENNReal

namespace Tuple

/-- Unary graph on paired power. -/
def graph (f : W ⟶ W) : Subobject (W.pow Bool).obj :=
  Power.tupleRel (graphRel f.hom)

def pair (f : W ⟶ W) : W ⟶ W.pow Bool :=
  liftPi (fun i => if i then f else 𝟙 _)

@[reassoc (attr := simp)] theorem pair_false (f : W ⟶ W) :
    pair f ≫ π _ false = 𝟙 _ := rfl

@[reassoc (attr := simp)] theorem pair_true (f : W ⟶ W) :
    pair f ≫ π _ true = f := rfl

theorem graph_eq (f : W ⟶ W) : graph f = imageSubobject (pair f).hom := by
  have : graphMap f.hom ≫ (tupleIso W.obj Bool).hom = (pair f).hom := by
    refine RAb.pi_ext ?_
    intro i
    rw [Category.assoc, tupleIso_hom_proj, graphMap_π]
    cases i <;> rfl
  simp [graph, tupleRel, graphRel, ← Subobject.image_comp, this]

def defect (f : W ⟶ W) : W.pow Bool ⟶ W :=
  π _ true - π _ false ≫ f

theorem pair_defect (f g : W ⟶ W) : pair f ≫ defect g = f - g := by
  simp [defect]

theorem defect_apply (f : W ⟶ W) {U} (x : (W.pow Bool).obj U) :
    (defect f).hom x = x true - f.hom (x false) := rfl

theorem graph_part (f : W ⟶ W) :
    (graph f).part = (0 : W.obj.Part).preimage (defect f).hom := by
  rw [graph_eq, Subobject.part_image]
  apply le_antisymm
  · rw [← Part.image_le_iff_le_preimage, ← Part.image_comp,
      ← Ban.comp_hom,pair_defect]
    simp
    rw [Part.image_le_iff_le_preimage]
    intro U x hx; simp
  · intro U x hx
    rw [Part.preimage_apply, Part.zero_apply, defect_apply, sub_eq_zero] at hx
    have : (pair f).hom (x false) = x := by funext i; cases i; rfl; exact hx.symm
    rw [← this]
    exact Part.mem_image _ trivial

def gap (f g : W ⟶ W) (R r : ℝ) : ℝ≥0∞ :=
  h ((graph f).part ⊓ (W.pow Bool).ball R) ((graph g).part + (W.pow Bool).ball r)

def body (g : W ⟶ W) (r : ℝ) : W.obj.Part :=
  ((W.pow Bool).ball r).image (defect g).hom

theorem ball_body (g : W ⟶ W) (r : ℝ) : W.ball r ≤ body g r := by
  intro U x hx
  let y : (W.pow Bool).obj U := fun b => if b then x else 0
  have e : (defect g).hom y = x := by simp [defect_apply,y]
  rw [← e]
  apply Part.mem_image _ ((pi_ball ..).mpr _)
  rintro (_|_); simp [y]; exact hx

theorem gap_le (f g : W ⟶ W) (R r : ℝ) :
    gap f g R r ≤ h (body g R ⊓ (W.ball R).image (f-g).hom) (body g r) := by
  rw [gap, graph_part g, add_comm, ← Part.preimage_image, ← h_image]
  refine h_mono_left (le_inf (Part.image_mono _ inf_le_right) ?_) _
  rw [Part.image_le_iff_le_preimage, graph_part]
  rintro U x ⟨hx,ball⟩
  rw [Part.preimage_apply, Part.zero_apply,defect_apply, sub_eq_zero] at hx
  rw [Part.preimage_apply, defect_apply,hx]
  exact Part.mem_image (f-g).hom ((pi_ball ..).mp ball false)

variable [P.Saturated] {R r : ℝ}

theorem gap_cost (f g : W ⟶ W) (hR : 0 < R) (hr : 0 < r) :
    gap f g R r ≤ ocost (f-g) (Real.log (r/R)) := by
  apply (gap_le ..).trans
  rw [ocost_scaled _ _ hR, Real.exp_log (by positivity), div_mul_cancel₀ _ hR.ne']
  exact h_mono inf_le_right (ball_body ..)

theorem gap_rank (f g : W ⟶ W) (hR : 0 < R) (hr : 0 < r) :
    gap f g R r ≤ rk (f-g) * ENNReal.ofReal (Real.log (1 + R/r)) := by
  let S := Ban.range (f-g)
  let V r := (body g r).preimage S.ι.hom
  have im (t : ℝ) : (V t).image S.ι.hom = S.part ⊓ body g t := by
    rw [Part.image_preimage, ← Subobject.part_image, Space.image_ι]
  have le (t : ℝ) : (V t).image S.ι.hom ≤ body g t := by rw [im]; exact inf_le_right
  have first : (W.ball R).image (f-g).hom ≤ S.part := by
    refine (Part.image_mono _ le_top).trans ?_
    rw [← Subobject.part_image]
    exact Subobject.part_le_iff.mpr (Ban.image_le_range _)
  apply (gap_le ..).trans
  calc
    _ ≤ h ((V R).image S.ι.hom) (body g r) := by
      rw [im]
      exact h_mono_left (le_inf (inf_le_right.trans first) inf_le_left) _
    _ = h (V R) (V r) := h_image ..
    _ ≤ _ := h_body_upper S.obj V ?_ ?_ ?_ ?_ hR hr
  · intro r hr
    exact ⟨r, hr, Part.preimage_mono _ (ball_body g r)⟩
  · intro r hr s hs
    apply Part.image_le_iff_le_preimage.mp
    rw [Part.image_add]
    refine (add_le_add (le r) (le s)).trans ?_
    rw [body,body,body, ← Part.image_add]
    exact Part.image_mono _ ((W.pow Bool).gauge.add_ball hr.le hs.le)
  · intro r _
    unfold V body
    rw [← Part.preimage_neg, ← Part.image_neg, Balls.neg_ball]
  · intro a ha r _
    apply Part.image_le_iff_le_preimage.mp
    change ((V r).image (S.obj.scalar (a:𝕜))).image _ ≤ _
    rw [← Part.image_comp, S.ι.comm, Part.image_comp]
    refine (Part.image_mono _ (le r)).trans ?_
    rw [body, body, ← Part.image_comp, ← Hom.comm, Part.image_comp]
    apply Part.image_mono
    simpa [RCLike.norm_ofReal, abs_of_pos ha] using
      Part.image_le_iff_le_preimage.mpr ((W.pow Bool).gauge.scalar_ball (a:𝕜) r)

end Tuple

namespace Kit

variable [P.Saturated] (k : Kit W)

private theorem operator_limit (f : End W)
    (h : ∀ R r : ℝ, 0 < R → 0 < r → ∃ g : End W, k.Operator g ∧
      gap f.coeHom g.coeHom R r ≤ ENNReal.ofReal r ∧
      gap g.coeHom f.coeHom R r ≤ ENNReal.ofReal r) : k.Operator f := by
  rw [operator_iff]
  apply Tables.standard_limit
  intro R r hR hr
  obtain ⟨g,hg,t,u⟩ := h R r hR hr
  exact ⟨_,(k.operator_iff g).mp hg,⟨hr.le,t⟩,⟨hr.le,u⟩⟩

theorem operator_cost (f : End W)
    (h : ∀ t : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : End W, k.Operator g ∧
      ocost (f.coeHom-g.coeHom) t ≤ ε) : k.Operator f := by
  refine k.operator_limit _ (fun R r hR hr => ?_)
  obtain ⟨g,hg,c⟩ := h (Real.log (r/R)) (ENNReal.ofReal r) (by positivity)
  refine ⟨g,hg,(gap_cost _ _ hR hr).trans c,(gap_cost _ _ hR hr).trans ?_⟩
  rwa [← neg_sub,ocost_neg]

theorem operator_rank (f : End W)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : End W, k.Operator g ∧
      rk (f.coeHom-g.coeHom) ≤ ε) : k.Operator f := by
  refine k.operator_limit _ (fun R r hR hr => ?_)
  let M := ENNReal.ofReal (Real.log (1+R/r))
  have hM : 0 < M :=
    ENNReal.ofReal_pos.mpr (Real.log_pos (by simpa using div_pos hR hr))
  obtain ⟨g,hg,c⟩ := h (ENNReal.ofReal r / M) (ENNReal.div_pos (by positivity) ENNReal.ofReal_ne_top)
  have b : rk (f.coeHom-g.coeHom) * M ≤ ENNReal.ofReal r :=
    (mul_le_mul_left c _).trans (by rw [ENNReal.div_mul_cancel hM.ne' ENNReal.ofReal_ne_top])
  refine ⟨g,hg,(gap_rank _ _ hR hr).trans b,(gap_rank _ _ hR hr).trans ?_⟩
  have e : Ban.range (g.coeHom-f.coeHom) = Ban.range (f.coeHom-g.coeHom) := by
    apply Space.ext
    rw [← neg_sub,sub_range,sub_range, ← Subobject.push_top, ← Subobject.push_top, neg_hom, Subobject.push_neg]
  rwa [rk,e]

end Kit
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
