module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.BoxInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.PushCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
Mixed external product: arbitrary integral score with a rational score on a bundle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BSD.SharedCat BSD.P2.H MeasureTheory

variable {A : Arith} {X Y Z : A.C}
local infixr:70 " ⊗ₛ " => Subobject.tensor

variable {f : SimpleScore (Cut X)} {g g' : SimpleScore (Cut Y)}
variable {a a' : SimpleScore (Subobject X)} {b : SimpleScore (Subobject Y)}

theorem generic_boxInt (a : SimpleScore (Subobject X)) (b : SimpleScore (Subobject Y)) :
    (a ⊠ᵢ b).generic = a.generic ⊠ₐ b.generic := by
  refine le_antisymm ?_ (tensor_le_iff.mpr fun s t => ?_)
  · intro t
    rw [level_generic]
    refine level_boxInt_induction
      (fun U => liftCut U ≤ (a.generic ⊠ₐ b.generic).level t) (by simp)
      (fun _ _ hv hw => by rw [liftCut_sup]; exact sup_le hv hw)
      (fun _ _ hab => ?_)
    rw [liftCut_tensor]
    exact le_level_tensor (f := a.generic) (g := b.generic) hab
  · rw [level_generic,level_generic,level_generic,← liftCut_tensor]
    exact liftCut_mono (le_level_boxInt le_rfl)

theorem Saturated.boxInt_add (hb : b.Saturated) (a : SimpleScore (Subobject X)) :
    a ⊠ᵢ b = a ⊠ᵢ 0 + 0 ⊠ᵢ b := by
  refine ext fun t => eq_of_forall_ge_iff fun W => ?_
  rw [level_boxInt_le_iff,level_add_le_iff]
  exact forall_congr' fun s => forall_congr' fun u => by
    rw [level_boxInt_zero,level_zero_boxInt,← (hb u).tensor_eq_inf']

variable [Bundle Y]

theorem sat_cylL [Bundle X] (hf : f.Rational) :
    (f.cylL Y).sat (hf.cylL _) = f.sat hf ⊠ᵢ 0 :=
  ext fun t => by rw [level_sat,level_cylL,(hf t).sat_tensor_top,level_boxInt_zero,level_sat]

theorem sat_cylR [Bundle X] (hg : g.Rational) :
    (g.cylR X).sat (hg.cylR _) = 0 ⊠ᵢ g.sat hg :=
  ext fun t => by rw [level_sat,level_cylR,(hg t).sat_top_tensor,level_zero_boxInt,level_sat]

theorem sat_tensor [Bundle X] (hf : f.Rational) (hg : g.Rational) :
    (f ⊠ₐ g).sat (hf.tensor hg) = f.sat hf ⊠ᵢ g.sat hg := by
  rw [sat_tensor_add hf hg,sat_cylL hf,sat_cylR hg]
  exact ((saturated_sat hg).boxInt_add _).symm

theorem sat_tensor_level_le_iff [Bundle X] (hf : f.Rational) (hg : g.Rational) {t W} :
    H.sat ((f ⊠ₐ g).level t) ≤ W ↔
      ∀ r s, t ≤ r+s → H.sat (f.level r) ⊗ₛ H.sat (g.level s) ≤ W := by
  rw [← level_sat (hf.tensor hg),sat_tensor hf hg,level_boxInt_le_iff]
  rfl

theorem Saturated.boxInt [Bundle X] (ha : a.Saturated) (hb : b.Saturated) :
    (a ⊠ᵢ b).Saturated := by
  rw [← ha.sat_generic,← hb.sat_generic,← sat_tensor]
  exact saturated_sat _

def box (a : SimpleScore (Subobject X)) (g : SimpleScore (Cut Y)) (hg : g.Rational) :=
  a ⊠ᵢ g.sat hg

variable {hg : g.Rational} {hg' : g'.Rational} {r s t : ℝ}

theorem level_box_le_iff {W} :
    (a.box g hg).level t ≤ W ↔
      ∀ r s, t ≤ r+s → a.level r ⊗ₛ H.sat (g.level s) ≤ W := level_boxInt_le_iff

theorem le_level_box (h : t ≤ r+s) :
    a.level r ⊗ₛ H.sat (g.level s) ≤ (a.box g hg).level t :=
  level_box_le_iff.mp le_rfl _ _ h

theorem box_add : a.box g hg = a ⊠ᵢ 0 + 0 ⊠ᵢ g.sat hg :=
  (saturated_sat hg).boxInt_add _

theorem le_box_iff {k} :
    k ≤ a.box g hg ↔
      ∀ r s, k.level (r+s) ≤ a.level r ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ H.sat (g.level s) := by
  rw [box_add,le_add_iff']
  simp only [level_boxInt_zero,level_zero_boxInt,level_sat]

theorem generic_box : (a.box g hg).generic = a.generic ⊠ₐ g := by
  rw [box,generic_boxInt,generic_sat]

theorem box_mono (ha : a ≤ a') (h : g ≤ g') :
    a.box g hg ≤ a'.box g' hg' := boxInt_mono ha (sat_mono hg hg' h)

open scoped Pointwise in
theorem Grid.box {s r} (ha : a.Grid s) (hr : g.Grid r) :
    (a.box g hg).Grid (s+r) := ha.boxInt (hr.sat hg)

theorem Maps.box {X' Y' : A.C} [Bundle Y'] {c : SimpleScore (Subobject X')}
    {j : SimpleScore (Cut Y')} {hj : j.Rational} {p : X ⟶ X'} {q : Y ⟶ Y'}
    (ha : a.Maps p c) (h : g.Maps (A.η.map q) j) :
    (a.box g hg).Maps (p ⊗ₘ q) (c.box j hj) := ha.boxInt (h.sat hg hj)

section
variable (a a') (hg : g.Rational)

theorem box_assoc [Bundle Z] {k : SimpleScore (Cut Z)} (hk : k.Rational) :
    ((a.box g hg).box k hk).move (α_ X Y Z) = a.box (g ⊠ₐ k) (hg.tensor hk) := by
  unfold box
  rw [boxInt_assoc,sat_tensor hg hk]

theorem move_box {X' Y' : A.C} [Bundle Y'] (e : X ≅ X') (d : Y ≅ Y') :
    (a.box g hg).move (e ⊗ᵢ d) = (a.move e).box (d ▶ₐ g) (hg.slideIso d) := by
  rw [box,move_boxInt,box,sat_slideIso d hg]

theorem shift_box (r) : (a.shift r).box g hg = (a.box g hg).shift r := shift_boxInt ..

theorem box_shift (r) : a.box (g.shift r) (hg.shift r) = (a.box g hg).shift r := by
  rw [box,box,sat_shift hg,boxInt_shift]

theorem scale_box (r) : (a.box g hg).scale r = (a.scale r).box (g.scale r) (hg.scale r) := by
  rw [box,scale_boxInt,box,sat_scale hg]

theorem sup_box : (a ⊔ a').box g hg = a.box g hg ⊔ a'.box g hg := sup_boxInt ..

theorem box_zero : a.box (0 : SimpleScore (Cut Y)) rational_zero = a ⊠ᵢ 0 := by
  rw [box,sat_zero]

@[simp] theorem box_zero_zero :
    (0 : SimpleScore (Subobject X)).box (0 : SimpleScore (Cut Y)) rational_zero = 0 := by
  rw [box_zero,boxInt_zero_zero]

@[simp] theorem box_const_const (r s) :
    (const r : SimpleScore (Subobject X)).box
      (const s : SimpleScore (Cut Y)) (rational_const _) = const (r+s) := by
  rw [box,sat_const,boxInt_const_const]

theorem push_box (p : X ⟶ Z) [Epi p] :
    (a.box g hg).push (p ▷ Y) = (a.push p).box g hg := by
  refine ext fun t => ?_
  rw [box,box,level_push,← tensorHom_id,← level_push,push_boxInt,push_id]

end

omit [Bundle Y] in
private theorem span_eq (U : Subobject X) (V : Subobject Y) :
    U ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ V = ((U.fmap (tensorRight V.quot))).pull (X ◁ V.proj) := by
  rw [top_tensor_kernel,sup_comm,← Subobject.pull_push,Subobject.push_tensor_whiskerLeft,
    Subobject.push_top,Subobject.image_eq_top_iff.mpr inferInstance,Subobject.tensor_top]

omit [Bundle Y] in
private theorem span_pull (p : Z ⟶ X) (U : Subobject X) {V : Subobject Y} (hv : H.Saturated V) :
    (U ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ V).pull (p ▷ Y) = U.pull p ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ V := by
  have := hv.bundle
  rw [span_eq,span_eq,← Subobject.pull_comp,← tensorHom_def,tensorHom_def',
    Subobject.pull_comp,Subobject.fmap_pull]
  rfl

omit [Bundle Y] in
private theorem span_inf (S T : Subobject X) {V : Subobject Y} (hv : H.Saturated V) :
    (S ⊓ T) ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ V = (S ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ V) ⊓ (T ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ V) := by
  have := hv.bundle
  rw [span_eq,span_eq,span_eq,Subobject.fmap_inf]
  exact Subobject.pull_inf ..

section
variable (a a') (hg : g.Rational)

theorem pull_box (p : Z ⟶ X) [Mono p] :
    (a.box g hg).pull (p ▷ Y) = (a.pull p).box g hg := by
  refine le_antisymm (le_box_iff.mpr fun r s => ?_) ((le_pull_iff _).mpr ?_)
  · rw [level_pull,level_pull,← span_pull p _ (hg s).saturated]
    exact Subobject.pull_mono _ (le_box_iff.mp le_rfl r s)
  · rw [← tensorHom_id]
    exact (maps_pull a p).box (by simp)

theorem inf_box : (a ⊓ a').box g hg = a.box g hg ⊓ a'.box g hg := by
  refine le_antisymm (le_inf (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl))
    (le_box_iff.mpr fun r s => ?_)
  rw [level_inf,level_inf,span_inf _ _ (hg s).saturated]
  exact inf_le_inf (le_box_iff.mp le_rfl r s) (le_box_iff.mp le_rfl r s)

end

theorem subdeg_top_tensor_saturated (X : A.C) {V : Subobject Y} (hv : H.Saturated V) :
    subdeg ((⊤ : Subobject X) ⊗ₛ V) = mass X * subdeg V + deg X * mass (V : A.C) := by
  have := hv.bundle
  rw [top_tensor_kernel,subdeg_kernelSubobject,deg_kernel,
    Subobject.image_eq_top_iff.mpr inferInstance,subdeg_top,
    deg_tensor_right,deg_tensor_right,deg_quot,mass_quot]
  ring

theorem trace_generic (a : SimpleScore (Subobject X)) :
    a.generic.trace = a.lovasz (fun S => mass (S : A.C)) :=
  lovasz_congr fun _ => size_liftCut _

theorem subdeg_box (a : SimpleScore (Subobject X)) (hg : g.Rational) :
    (a.box g hg).lovasz subdeg =
      mass Y * a.lovasz subdeg + deg Y * a.generic.trace +
      (mass X * g.lovasz cutDeg + deg X * g.trace) := by
  rw [box_add,lovasz_subdeg_add,trace_generic,trace]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    rw [← lovasz_mul_fn,← lovasz_mul_fn,← lovasz_add_fn] <;>
    refine lovasz_congr fun t => ?_
  · rw [level_boxInt_zero,subdeg_tensor_top]; ring
  · rw [level_zero_boxInt,level_sat,subdeg_top_tensor_saturated X (hg t).saturated,
      subdeg_sat,(hg t).mass_sat]

theorem lovasz_subdeg_mono (h : a ≤ a') (he : a.generic = a'.generic) :
    a.lovasz subdeg ≤ a'.lovasz subdeg :=
  lovasz_le rfl rfl fun t => subdeg_le (h t) (congrArg (·.level t) he)

theorem eq_of_lovasz_subdeg (h : a ≤ a') (he : a.generic = a'.generic)
    (hd : a'.lovasz subdeg ≤ a.lovasz subdeg) : a = a' := by
  have hall : ∀ t, subdeg (a.level t) ≤ subdeg (a'.level t) :=
    fun t => subdeg_le (h t) (congrArg (·.level t) he)
  refine ext fun t => eq_of_subdeg_le (h t) (congrArg (·.level t) he) ?_
  refine le_of_not_gt fun ht => hd.not_gt (sub_pos.mp ?_)
  have hpos := lovasz_pos (a := t) (a.prod a') (fun p => subdeg p.2 - subdeg p.1)
    (sub_self _) (sub_self _) (fun s => sub_nonneg.mpr (hall s)) (sub_pos.mpr ht)
  rw [lovasz_sub_fn] at hpos
  exact hpos.trans_eq (congrArg₂ (· - ·) (lovasz_congr fun _ => rfl) (lovasz_congr fun _ => rfl))

theorem box_add_box (a a' : SimpleScore (Subobject X)) (hg : g.Rational) (hg' : g'.Rational)
    (hs : (g + g').sat (hg.add hg') = g.sat hg + g'.sat hg') :
    a.box g hg + a'.box g' hg' = (a + a').box (g+g') (hg.add hg') := by
  symm
  refine eq_of_lovasz_subdeg ?_ ?_ ?_
  · rw [box,hs]
    exact boxInt_add_add_le _ _ _ _
  · rw [generic_add,generic_box,generic_box,generic_box,generic_add,tensor_add_tensor]
  · have hc : (g + g').lovasz cutDeg = g.lovasz cutDeg + g'.lovasz cutDeg := by
      have e := cost_add_of hg hg' hs
      rw [cost_trace,cost_trace,cost_trace,trace_add] at e
      linarith
    simp only [lovasz_subdeg_add,subdeg_box,generic_add,trace_add,hc]
    exact le_of_eq (by ring)

theorem box_add_cyl (a a' : SimpleScore (Subobject X)) (hg : g.Rational) :
    a.box g hg + a' ⊠ᵢ 0 = (a + a').box g hg := by
  simpa [box_zero] using box_add_box a a' hg rational_zero (by simp)

section Torsion
variable [Torsion X] (a a') (hg : g.Rational) (hg' : g'.Rational)

theorem trace_generic_zero : a.generic.trace = 0 := by
  rw [trace_generic,show (fun S : Subobject X => mass (S : A.C)) = fun _ => 0 from
    funext fun _ => mass_eq_zero.mpr inferInstance,lovasz_const_fn]

theorem trace_box : (a.box g hg).trace = mass Y * a.trace + deg X * g.trace := by
  change (a.box g hg).lovasz subdeg = _
  rw [subdeg_box,trace_generic_zero,mul_zero,add_zero,mass_eq_zero.mpr (inferInstance : Torsion X),zero_mul,zero_add]
  rfl

theorem d₁_box_right :
    (a.box g hg).d₁ (a'.box g hg) = mass Y * a.d₁ a' := by
  simp only [d₁_trace_sup,← sup_box,trace_box]
  ring

theorem d₁_box_left_le :
    (a.box g hg).d₁ (a.box g' hg') ≤ deg X * g.d₁ g' := by
  have h : a.box g hg ⊔ a.box g' hg' ≤ a.box (g ⊔ g') (hg.sup hg') :=
    sup_le (box_mono le_rfl le_sup_left) (box_mono le_rfl le_sup_right)
  have ht := trace_mono h
  rw [trace_box] at ht
  rw [d₁_trace_sup,d₁_trace_sup,trace_box,trace_box]
  linarith

theorem d₁_box_le :
    (a.box g hg).d₁ (a'.box g' hg') ≤ mass Y * a.d₁ a' + deg X * g.d₁ g' := by
  rw [← d₁_box_right (g := g) a a' hg]
  exact (d₁_triangle _ _ _).trans (add_le_add le_rfl (d₁_box_left_le a' hg hg'))

end Torsion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
