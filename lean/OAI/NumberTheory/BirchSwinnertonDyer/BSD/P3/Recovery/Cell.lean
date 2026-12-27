module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal

/-!
# Place cells over a rational place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

abbrev Cell (F : Level) (v : Place ℚ) := {w : Place F // w.below ℚ = v}

variable {F : Level} {v : Place ℚ}

def turn (γ : F.G) (w : Cell F v) : Cell F v :=
  ⟨γ • w.val, by rw [Place.below_smul,w.prop]⟩

lemma turn_one (w : Cell F v) : turn 1 w = w := Subtype.ext (one_smul _ _)
lemma turn_mul (γ η : F.G) (w : Cell F v) :
    turn (γ * η) w = turn γ (turn η w) := Subtype.ext (mul_smul ..)

/-- Cell of an absolute place. -/
def tile (F : Level) (x : PlaceOver v) : Cell F v :=
  ⟨x.val.res F, by simpa using x.property⟩

def cell (F : Level) (v : Place ℚ) (g : G) : Cell F v :=
  tile F (g • PlaceOver.origin v)

instance cellFinite (F : Level) (v : Place ℚ) : Finite (Cell F v) := (F.finite_base v).to_subtype

lemma tile_surjective (F : Level) (v : Place ℚ) : Function.Surjective (tile (v:=v) F) :=
  fun w => ⟨⟨F.above w.val,by simp [w.prop]⟩,Subtype.ext (F.res_above _)⟩

lemma tile_smul (F : Level) (g : G) (x : PlaceOver v) :
    tile F (g • x) = turn (F.res g) (tile F x) :=
  Subtype.ext (AbsPlace.res_smul ..)

lemma cell_mul (F : Level) (v : Place ℚ) (g h : G) :
    cell F v (g * h) = turn (F.res g) (cell F v h) := by
  rw [cell,mul_smul,tile_smul]; rfl

lemma cell_surjective (F : Level) (v : Place ℚ) : Function.Surjective (cell F v) :=
  (tile_surjective F v).comp (show Function.Surjective (· • PlaceOver.origin v)
    from MulAction.exists_smul_eq G _)

private lemma stabilizer (F : Level) (v : Place ℚ) :
    Subgroup.map F.res v.decomp = Place.decompOver ℚ (tile F (PlaceOver.origin v)).val := by
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := F.toIntermediateField.val
  have e : F.res = (GalAbs.quotient i).toMonoidHom := by
    refine MonoidHom.ext fun g => AlgEquiv.ext fun x => i.injective ?_
    exact (F.coe_res g x).trans (GalAbs.quotient_apply i g x).symm
  rw [e,Place.map_decomp]
  rfl

lemma cell_eq (F : Level) {g h : G} :
    cell F v g = cell F v h ↔ ∃ d ∈ v.decomp, F.res (g * d) = F.res h := by
  calc
    _ ↔ (F.res g)⁻¹ * F.res h ∈ Subgroup.map F.res v.decomp := by
      rw [stabilizer,Place.mem_decompOver,mul_smul,inv_smul_eq_iff,cell,cell,tile_smul,tile_smul]
      exact Subtype.ext_iff.trans eq_comm
    _ ↔ _ := by simp [Subgroup.mem_map,map_mul,eq_inv_mul_iff_mul_eq]

lemma label_cell (F : Level) (v : Place ℚ) {I} {i} (hi : i ∈ I) :
    (Node.laur v).Label I (fun p => cell F v (p i)) := by
  constructor
  · rw [show (fun p : Paint => cell F v (p i)) =
        (fun γ => turn γ (cell F v 1)) ∘ (fun p => F.res (p i)) by
      ext p
      simp only [Function.comp_apply, ←cell_mul,mul_one]]
    exact ((sees_local (F:=F) (v:=v)).lc.comp_continuous (continuous_paint i)).comp _
  · rintro _ _ ⟨d,hd,h⟩
    exact (cell_eq F).mpr ⟨d,hd,congrArg F.res (Node.Agree.laur_iff.mp (h i hi))⟩

variable {C : Context} {D : Sheet C} {M N : FAb}
variable {a : Wheel C (.laur v)} {w : Cell F v}

open Classical in
def visor (w : Cell F v) (i : ℝ) (p : Paint) : M ⟶ M :=
  if cell F v (p i) = w then 𝟙 M else 0

open Classical in
lemma visor_label {I} {i : ℝ} (w : Cell F v) (hi : i ∈ I) :
    (Node.laur v).Label I (visor (M:=M) w i) :=
  (label_cell F v hi).map (fun z => if z = w then 𝟙 _ else 0)

def spot (w : Cell F v) : Val D a M →ₗ[R (Book C)] Val D a M :=
  pap (D.act a (visor w a.val.root))

lemma step_spot {b} (h : a ≤ b) (rt : a.val.root = b.val.root)
    (w : Cell F v) (x : Val D a M) :
    step h (spot w x) = spot w (step h x) := by
  rw [spot, step, ← pap_comp, Sheet.act_move _ _ _ (visor_label w a.val.root_mem),
    pap_comp, rt, spot]

lemma sum_spot (F : Level) [Fintype (Cell F v)] (x : Val D a M) :
    ∑ w : Cell F v, spot w x = x := by
  classical
  let f (s : Finset (Cell F v)) (z : Cell F v) : M ⟶ M :=
    ∑ w ∈ s, if z = w then 𝟙 M else 0
  have aux (s) : ∑ w ∈ s, spot w x = pap (D.act a (fun p =>
      f s (cell F v (p a.val.root)))) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [f,Finset.sum_empty]
      rw [Sheet.act_const,Functor.map_zero,pap_zero]
    | insert w s h ih =>
      rw [Finset.sum_insert h,ih,spot,← pap_add,← D.act_add _
        (visor_label _ a.val.root_mem) ((label_cell _ _ a.val.root_mem).map (f s))]
      simp only [visor,f, Finset.sum_insert h]
  rw [aux]
  simp [f,Sheet.act_const]

lemma spot_ext (F : Level) {x y : Val D a M}
    (e : ∀ w : Cell F v, spot w x = spot w y) : x = y := by
  let := Fintype.ofFinite (Cell F v)
  rw [← sum_spot F x,← sum_spot F y]
  simp only [e]

lemma deep_of_spot (F : Level) {x : Val D a M} {s}
    (e : ∀ w : Cell F v, Deep s (spot w x)) : Deep s x := by
  let := Fintype.ofFinite (Cell F v)
  rw [← sum_spot F x]
  exact Submodule.sum_mem _ (fun w _ => e w)

lemma spot_emit {X : ModuleCat ℤ} {f : Paint → (X ⟶ M.obj)}
    (hf : ∀ x, (Node.laur v).Label a.val.face (fun p => (f p) x))
    (g : X ⟶ M.obj)
    (e : ∀ p, Good a.val p → cell F v (p a.val.root) = w → f p = g)
    (x : PEl (D.W.obj X)) :
    spot w (pap (D.emit a M f) x) = spot w (tap a (pap (D.W.map g) x)) := by
  rw [spot, tap, ← pap_comp (D.W.map g), ← Sheet.emit_const, ← pap_comp, ← pap_comp]
  have label := visor_label (M:=M) w a.val.root_mem
  rw [D.emit_act a hf label,D.emit_act a (fun _ => .const _) label]
  apply pap_congr
  refine D.emit_ext a ?_ ?_ ?_
  · intro y
    exact (hf y).zip label (fun z k => k.hom z)
  · intro y
    exact label.map fun k => k.hom (g y)
  · intro p hp
    by_cases hit : cell F v (p a.val.root) = w
    · rw [e p hp hit]
    · simp [visor,hit]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
