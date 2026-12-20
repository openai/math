module
public import OAI.NumberTheory.BSD.C10.DSL.Spectator
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
public import OAI.NumberTheory.BSD.Cat.TensorRightComm
import OAI.NumberTheory.BSD.C10.DSL.Decompose
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.IsoCut

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open Function

variable {C : Stage} [C.Tensor]
variable {X Y Z A B E F : C.Obj}

theorem Cut.incR_incR (A B : C.Obj) (U : (X ⊗ₒ E).Cut) :
    (X.id ⊗ₕ (E.assoc A B).hom).map ((U.incR A).incR B) =
      U.incR (A ⊗ₒ B) := by
  rw [incR, incR, ← Hom.id_map (⊤ : B.Cut), ← Hom.map_tens, ← Hom.comp_map,
    ← Hom.comp_map, Hom.assoc, pentagon, Hom.comp_map, map_assoc_tens, top_tens_top]
  rfl

/-- Swap last spectator pair. -/
def flipR (X E A B : C.Obj) :
    X ⊗ₒ (E ⊗ₒ A) ⊗ₒ B ≅ₒ X ⊗ₒ (E ⊗ₒ B) ⊗ₒ A :=
  (Iso.refl X).tens (E.rightComm A B)

theorem flipR_hom (X E A B : C.Obj) :
    (X.flipR E A B).hom = X.id ⊗ₕ (E.rightComm A B).hom := rfl

@[simp] theorem flipR_symm (X E A B : C.Obj) : (X.flipR E A B).symm = X.flipR E B A := by
  simp [flipR]

omit [C.Tensor] in
private theorem cancel (i : X ≅ₒ Y) (f : Z ⟶ₒ Y) :
    i.hom ∘ₒ i.symm.hom ∘ₒ f = f := by ext; simp

theorem Cut.map_incR_iso (i : A ≅ₒ B) (U : (X ⊗ₒ E).Cut) :
    (X.id ⊗ₕ E.id ⊗ₕ i.hom).map (U.incR A) = U.incR B := by
  rw [incR, ← (assoc_sq ..).w_map, Hom.map_tens, Iso.hom_map_top]
  simp [incR]

@[simp] theorem Cut.flipR_incR (A B : C.Obj) (U : (X ⊗ₒ E).Cut) :
    (X.flipR E A B).hom.map ((U.incR A).incR B) = (U.incR B).incR A := by
  apply ((Iso.refl X).tens (E.assoc B A)).hom_map_injective
  change (X.id ⊗ₕ (E.assoc B A).hom).map _ = (X.id ⊗ₕ (E.assoc B A).hom).map _
  rw [incR_incR, ← Hom.comp_map, flipR_hom, Hom.tens_comp_tens, rightComm_hom,
    cancel, Hom.tens_comp, Hom.comp_map, incR_incR, map_incR_iso]

namespace Hom

private theorem braid_pair (A E F : C.Obj) :
    (A.braid (E ⊗ₒ F)).hom ∘ₒ (A.assoc E F).hom =
      (E.rightComm A F).hom ∘ₒ (A.braid E).hom ⊗ₕ F.id := by
  rw [rightComm_hom, Hom.assoc, Hom.assoc, ← hexagon]
  ext; simp

theorem passR_ext (f : X ⟶ₒ Y ⊗ₒ A) (E F : C.Obj) :
    Sq (X.assoc E F).hom
      ((Y.assoc (E ⊗ₒ A) F).trans (Y.flipR E A F)).hom
      (f.passR E ⊗ₕ F.id) (f.passR (E ⊗ₒ F)) := by
  refine ⟨?_⟩
  change ((Y.id ⊗ₕ (E.rightComm A F).hom) ∘ₒ _) ∘ₒ _ = _
  unfold passR
  symm
  rw [Hom.assoc, Hom.assoc]
  have w := (assoc_sq f E.id F.id).w
  simp at w
  rw [← w, ← Hom.assoc (Y.assoc A (E ⊗ₒ F)).hom, ← pentagon]
  simp only [Hom.assoc]
  rw [tens_comp_tens_assoc, braid_pair, tens_comp, Hom.assoc,
    ← (assoc_sq Y.id (A.braid E).hom F.id).w_assoc]
  simp only [tens_comp_tens, id_comp]

variable (f : X ⟶ₒ Y ⊗ₒ A)

theorem passR_map_incR (F : C.Obj) (U : (X ⊗ₒ E).Cut) :
    (f.passR _).map (U.incR F) =
      (Y.flipR E A F).hom.map (((f.passR E).map U).incR F) := by
  rw [Cut.incR, ← (f.passR_ext E F).w_map, map_tens, id_map,
    Iso.trans_hom, Hom.comp_map, Cut.incR]

theorem passR_comap_incR [C.TensorFlat] (F : C.Obj) (V : (Y ⊗ₒ E ⊗ₒ A).Cut) :
    (f.passR _).comap ((Y.flipR E A F).hom.map (V.incR F)) =
      ((f.passR E).comap V).incR F := by
  rw [Cut.incR, ← Hom.comp_map, ← Iso.trans_hom,
    ← (f.passR_ext E F).w_map_comap, comap_tens_top_of_flat _ _ (TensorFlat.flat _), Cut.incR]

theorem pullR_incR [C.TensorFlat] (F : C.Obj) (U : (Y ⊗ₒ E).Cut) :
    f.pullR (U.incR F) = (f.pullR U).incR F := by
  rw [pullR, ← U.flipR_incR, passR_comap_incR]
  rfl

variable (g : Y ⟶ₒ Z ⊗ₒ B)

/-- Sequence detachments, in chronological order. -/
def seqR : X ⟶ₒ Z ⊗ₒ A ⊗ₒ B :=
  g.passR A ∘ₒ f

private theorem braid_pair' (A B E : C.Obj) :
    ((A ⊗ₒ B).braid E).hom =
      (E.assoc A B).hom ∘ₒ (A.braid E).hom ⊗ₕ B.id ∘ₒ (A.rightComm B E).hom := by
  let r := (A.rightComm B E).trans
    (((A.braid E).tens (.refl B)).trans (E.assoc A B))
  suffices h : r.symm = E.braid (A ⊗ₒ B) by
    rw [← braid_symm, ← h, Iso.symm_symm]
    rfl
  dsimp [r]
  simp
  ext x
  obtain ⟨x,rfl⟩ := (E.assoc A B).surjective x
  simpa using congrArg (fun k : _ ⟶ₒ _ => k x) (braid_pair E A B).symm

theorem seqR_passR (E : C.Obj) :
    (f.seqR g).passR E =
      Z.id ⊗ₕ (E.assoc A B).hom ∘ₒ g.passR (E ⊗ₒ A) ∘ₒ f.passR E := by
  rw [passR.eq_def (f.seqR g), passR.eq_def f, seqR, (g.passR_sq (A.braid E).hom).w_assoc,
    ← (g.passR_ext A E).w_assoc, Iso.trans_hom, flipR_hom]
  simp only [Hom.assoc, tens_comp_tens_assoc, tens_comp_tens, id_comp]
  rw [braid_pair']

theorem seqR_pullR [C.TensorFlat] (U : (Z ⊗ₒ E).Cut) :
    (f.seqR g).pullR U = f.pullR (g.pullR U) := by
  rw [pullR, seqR_passR, Hom.comp_comap, ← U.incR_incR,
    comap_map_of_injective (tens_injective injective_id (Iso.injective _)),
    Hom.comp_comap, pullR, ← g.pullR_incR]
  rfl

/-- Pullbacks compose when a sequential detachment is identified with
a single one, up to an iso of output packs. -/
theorem pullR_composite [C.TensorFlat] {D : C.Obj} {h : X ⟶ₒ Z ⊗ₒ D}
    (i : D ≅ₒ B ⊗ₒ A)
    (e : Z.id ⊗ₕ i.hom ∘ₒ h =
      (Z.assoc B A).hom ∘ₒ g ⊗ₕ A.id ∘ₒ f) (U : (Z ⊗ₒ E).Cut) :
    h.pullR U = f.pullR (g.pullR U) := by
  rw [← seqR_pullR]
  apply pullR_post_iso (i := i.trans (B.braid A))
  unfold seqR passR
  simp only [Hom.assoc, ← e, tens_comp_tens_assoc, id_comp]
  rfl

variable {f g} {W : C.Obj}
variable {f' : W ⟶ₒ Z ⊗ₒ A} {g' : X ⟶ₒ W ⊗ₒ B}

/-- Exits commute with the right-commuting convention on the two outputs.
`f, f'` detach A; `g, g'` detach B; `f, g'` have common source X. -/
def ExitSq (f : X ⟶ₒ Y ⊗ₒ A) (f' : W ⟶ₒ Z ⊗ₒ A)
    (g : Y ⟶ₒ Z ⊗ₒ B) (g' : X ⟶ₒ W ⊗ₒ B) : Prop :=
  f' ⊗ₕ B.id ∘ₒ g' = (Z.rightComm B A).hom ∘ₒ g ⊗ₕ A.id ∘ₒ f

namespace ExitSq

theorem flip (s : f.ExitSq f' g g') : g'.ExitSq g f' f := by
  unfold ExitSq at *
  rw [s, ← Hom.assoc, rightComm_rightComm, id_comp]

/-- Naturality after swapping the two detached factors. -/
theorem seqR_comm (s : f.ExitSq f' g g') :
    Z.id ⊗ₕ (A.braid B).hom ∘ₒ f.seqR g = g'.seqR f' := by
  unfold ExitSq at s
  unfold seqR passR
  simp only [Hom.assoc]
  rw [s, rightComm_hom, Hom.assoc, cancel]
  rfl

theorem pullR_comm [C.TensorFlat] (s : f.ExitSq f' g g') (U : (Z ⊗ₒ E).Cut) :
    f.pullR (g.pullR U) = g'.pullR (f'.pullR U) := by
  rw [← seqR_pullR, ← seqR_pullR]
  exact pullR_post_iso s.seqR_comm _

theorem passR_comm (s : f.ExitSq f' g g') (E : C.Obj) :
    f'.passR (E ⊗ₒ B) ∘ₒ g'.passR E =
      (Z.flipR E A B).hom ∘ₒ g.passR (E ⊗ₒ A) ∘ₒ f.passR E := by
  have h := congrArg (fun k => k.passR E) s.seqR_comm.symm
  rw [passR_post, seqR_passR, seqR_passR] at h
  let k := Z.id ⊗ₕ (E.assoc B A).hom
  have hk : Injective k := ((Iso.refl Z).tens (E.assoc B A)).injective
  suffices eq : k ∘ₒ (f'.passR _ ∘ₒ g'.passR E) =
      k ∘ₒ (Z.flipR E A B).hom ∘ₒ g.passR _ ∘ₒ f.passR E from
    Hom.ext fun x => hk (congrArg (fun t => t x) eq)
  unfold k
  rw [h, flipR_hom, rightComm_hom, tens_comp_tens_assoc, tens_comp_tens_assoc,
    cancel]

theorem passR_square (s : f.ExitSq f' g g') (E : C.Obj) :
    Sq (f.passR E) (f'.passR (E ⊗ₒ B)) (g'.passR E)
      ((Z.flipR E A B).hom ∘ₒ g.passR (E ⊗ₒ A)) :=
  ⟨s.passR_comm E⟩

theorem map_pullR_le (s : f.ExitSq f' g g') (U : (Y ⊗ₒ E).Cut) :
    (g'.passR E).map (f.pullR U) ≤ f'.pullR ((g.passR E).map U) := by
  unfold pullR
  apply ((s.passR_square E).map_comap_le _).trans
  apply le_of_eq
  rw [Hom.comp_map, g.passR_map_incR, ← flipR_symm,
    ← Iso.hom_comap_eq, Hom.comap_map_of_injective (Iso.injective _)]

theorem range_le_pullR (s : f.ExitSq f' g g') (E : C.Obj) :
    (g'.passR E).range ≤ f'.pullR (g.passR E).range := by
  simpa using s.map_pullR_le (E := E) ⊤

theorem comap_pullR [C.TensorFlat] (s : f.ExitSq f' g g') (V : (Z ⊗ₒ E ⊗ₒ B).Cut) :
    (g'.passR E).comap (f'.pullR V) = f.pullR ((g.passR E).comap V) := by
  rw [pullR, pullR, (s.passR_square E).w_comap, Hom.comp_comap,
    Iso.hom_comap_eq, flipR_symm, passR_comap_incR]

theorem injective [C.TensorFlat] (s : f.ExitSq f' g g') (hf : Injective f') (hg : Injective g') :
    Injective f := by
  have h : Injective (f' ⊗ₕ B.id ∘ₒ g') :=
    (tens_injective hf injective_id).comp hg
  unfold ExitSq at s
  rw [s] at h
  exact fun x y e => h (by simp [e])

theorem passR_inj [C.TensorFlat] (s : f.ExitSq f' g g')
    (hf : Injective (f'.passR E)) (hg : Injective (g'.passR E)) :
    Injective (f.passR E) := by
  have hs : Injective (f'.passR (E ⊗ₒ B)) :=
    (f'.passR_ext E B).flip.inj (tens_injective hf injective_id)
  have h : Injective (f'.passR _ ∘ₒ g'.passR E) := hs.comp hg
  rw [s.passR_comm] at h
  exact fun x y e => h (by simp [e])

end ExitSq
end Hom
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.C10.Engine

variable (e : Engine)
variable {a b c d : Cfg} {p q r : Pack palette}

section Limit

variable {E : e.L.Obj}

theorem pull_incR (f : Face a b p) (x : Exit p) (F : e.L.Obj)
    (U : ((e.sec a).lim ⊗ₒ E).Cut) :
    e.pull f x (U.incR F) = (e.pull f x U).incR F :=
  Obj.Hom.pullR_incR _ _ _

variable [e.Coherent]

section
variable {f : Face a b p} {f' : Face c d p} {g : Face a c q} {g' : Face b d q}

theorem exitSq_lim (s : f.Square f' g g') (x : Exit p) (y : Exit q) :
    Obj.Hom.ExitSq (e.exit f' x).lim (e.exit f x).lim
      (e.exit g y).lim (e.exit g' y).lim :=
  congrArg (fun t => Transport.External.Hom.lim t) (e.exit_square s x y)

theorem exitRLim_comm (s : f.Square f' g g') (x : Exit p) (y : Exit q) (E : e.L.Obj) :
    e.exitRLim f x _ ∘ₒ e.exitRLim g' y E =
      (Obj.flipR ..).hom ∘ₒ e.exitRLim g y _ ∘ₒ e.exitRLim f' x E :=
  (e.exitSq_lim s x y).passR_comm _

theorem pull_comm (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (U : ((e.sec a).lim ⊗ₒ E).Cut) :
    e.pull f' x (e.pull g y U) = e.pull g' y (e.pull f x U) :=
  (e.exitSq_lim s x y).pullR_comm _

theorem exitRLim_map_pull_le (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (U : ((e.sec c).lim ⊗ₒ E).Cut) :
    (e.exitRLim g' y E).map (e.pull f' x U) ≤
      e.pull f x ((e.exitRLim g y E).map U) :=
  (e.exitSq_lim s x y).map_pullR_le _

theorem range_exitRLim_le_pull (s : f.Square f' g g') (x : Exit p) (y : Exit q) (E : e.L.Obj) :
    (e.exitRLim g' y E).range ≤ e.pull f x (e.exitRLim g y E).range :=
  (e.exitSq_lim s x y).range_le_pullR _

theorem exitRLim_comap_pull (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (V : ((e.sec a).lim ⊗ₒ E ⊗ₒ (e.out y).lim).Cut) :
    (e.exitRLim g' y E).comap (e.pull f x V) =
      e.pull f' x ((e.exitRLim g y E).comap V) :=
  (e.exitSq_lim s x y).comap_pullR _

theorem exit_lim_inj_square (s : f.Square f' g g') {x : Exit p}
    (h : Injective (e.exit f x).lim) : Injective (e.exit f' x).lim :=
  (e.exitSq_lim s x (.full ..)).injective h (e.full_lim_inj g')

theorem exitRLim_inj_square (s : f.Square f' g g') {x : Exit p}
    (h : Injective (e.exitRLim f x E)) : Injective (e.exitRLim f' x E) :=
  (e.exitSq_lim s x (.full ..)).passR_inj h (e.exitRLim_injective _ _ (e.full_lim_inj _) _)

end

theorem pull_composite {f : Face a b p} {g : Face b c q} {h : Face a c r} {j k}
    (s : f.Composite g h j k) (z : Exit r) (U : ((e.sec a).lim ⊗ₒ E).Cut) :
    e.pull h z U = e.pull g (z.res k) (e.pull f (z.res j) U) := by
  obtain ⟨u,hu⟩ := e.out_split (z := z) s.partitioned rfl rfl
  exact Obj.Hom.pullR_composite _ _ u.lim
    (congrArg (fun t => Transport.External.Hom.lim t) (hu s)) U

end Limit

section Representative

variable (i : Ind)
variable {E : e.C.Obj}

theorem pullFin_incR (f : Face a b p) (x : Exit p) (F : e.C.Obj)
    (U : ((e.sec a).fin i ⊗ₒ E).Cut) :
    e.pullFin f x i (U.incR F) = (e.pullFin f x i U).incR F :=
  Obj.Hom.pullR_incR _ _ _

variable [e.Coherent]

section
variable {f : Face a b p} {f' : Face c d p} {g : Face a c q} {g' : Face b d q}

theorem exitSq_fin (s : f.Square f' g g') (x : Exit p) (y : Exit q) :
    Obj.Hom.ExitSq ((e.exit f' x).fin i) ((e.exit f x).fin i)
      ((e.exit g y).fin i) ((e.exit g' y).fin i) :=
  congrArg (fun t => Transport.External.Hom.fin t i) (e.exit_square s x y)

theorem exitRFin_comm (s : f.Square f' g g') (x : Exit p) (y : Exit q) (E : e.C.Obj) :
    e.exitRFin f x i _ ∘ₒ e.exitRFin g' y i E =
      (Obj.flipR ..).hom ∘ₒ e.exitRFin g y i _ ∘ₒ e.exitRFin f' x i E :=
  (e.exitSq_fin i s x y).passR_comm _

theorem pullFin_comm (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (U : ((e.sec a).fin i ⊗ₒ E).Cut) :
    e.pullFin f' x i (e.pullFin g y i U) = e.pullFin g' y i (e.pullFin f x i U) :=
  (e.exitSq_fin i s x y).pullR_comm _

theorem exitRFin_map_pullFin_le (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    (e.exitRFin g' y i E).map (e.pullFin f' x i U) ≤
      e.pullFin f x i ((e.exitRFin g y i E).map U) :=
  (e.exitSq_fin i s x y).map_pullR_le _

theorem range_exitRFin_le_pullFin (s : f.Square f' g g') (x : Exit p) (y : Exit q) (E : e.C.Obj) :
    (e.exitRFin g' y i E).range ≤ e.pullFin f x i (e.exitRFin g y i E).range :=
  (e.exitSq_fin i s x y).range_le_pullR _

theorem exitRFin_comap_pullFin (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (V : ((e.sec a).fin i ⊗ₒ E ⊗ₒ (e.out y).fin i).Cut) :
    (e.exitRFin g' y i E).comap (e.pullFin f x i V) =
      e.pullFin f' x i ((e.exitRFin g y i E).comap V) :=
  (e.exitSq_fin i s x y).comap_pullR _

theorem exit_fin_inj_square (s : f.Square f' g g') {x : Exit p}
    (h : Injective ((e.exit f x).fin i)) : Injective ((e.exit f' x).fin i) :=
  (e.exitSq_fin i s x (.full ..)).injective h (e.full_fin_inj g' i)

theorem exitRFin_inj_square (s : f.Square f' g g') {x : Exit p}
    (h : Injective (e.exitRFin f x i E)) : Injective (e.exitRFin f' x i E) :=
  (e.exitSq_fin i s x (.full ..)).passR_inj h (e.exitRFin_injective _ _ i (e.full_fin_inj _ i) _)

end

theorem pullFin_composite {f : Face a b p} {g : Face b c q} {h : Face a c r} {j k}
    (s : f.Composite g h j k) (z : Exit r) (U : ((e.sec a).fin i ⊗ₒ E).Cut) :
    e.pullFin h z i U = e.pullFin g (z.res k) i (e.pullFin f (z.res j) i U) := by
  obtain ⟨u,hu⟩ := e.out_split (z := z) s.partitioned rfl rfl
  exact Obj.Hom.pullR_composite _ _ (u.fin i)
    (congrArg (fun t => Transport.External.Hom.fin t i) (hu s)) U

end Representative

open Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {E : e.P.External}

theorem pullCut_incR (f : Face a b p) (x : Exit p) (F : e.P.External)
    (U : (e.sec a ⊗ₓ E).Cut) :
    e.pullCut f x (U.incR F) = (e.pullCut f x U).incR F :=
  External.Cut.ext fun i => e.pullFin_incR i f x (F.fin i) (U.fin i)

variable [e.Coherent]
variable {f : Face a b p} {f' : Face c d p} {g : Face a c q} {g' : Face b d q}

theorem pullCut_comm (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (U : (e.sec a ⊗ₓ E).Cut) :
    e.pullCut f' x (e.pullCut g y U) = e.pullCut g' y (e.pullCut f x U) :=
  External.Cut.ext fun i => e.pullFin_comm i s x y (U.fin i)

theorem exitR_map_pullCut_le (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (U : (e.sec c ⊗ₓ E).Cut) :
    (e.exitR g' y E).map (e.pullCut f' x U) ≤
      e.pullCut f x ((e.exitR g y E).map U) :=
  fun i => e.exitRFin_map_pullFin_le i s x y (U.fin i)

theorem exitR_comap_pullCut (s : f.Square f' g g') (x : Exit p) (y : Exit q)
    (V : (e.sec a ⊗ₓ E ⊗ₓ e.out y).Cut) :
    (e.exitR g' y E).comap (e.pullCut f x V) =
      e.pullCut f' x ((e.exitR g y E).comap V) :=
  External.Cut.ext fun i => e.exitRFin_comap_pullFin i s x y (V.fin i)

theorem pullCut_composite {k : Face b c q} {h : Face a c r} {m n}
    (s : f.Composite k h m n) (z : Exit r) (U : (e.sec a ⊗ₓ E).Cut) :
    e.pullCut h z U = e.pullCut k (z.res n) (e.pullCut f (z.res m) U) :=
  External.Cut.ext fun i => e.pullFin_composite i s z (U.fin i)

end OAI.NumberTheory.BSD.C10.Engine

open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
namespace OAI.NumberTheory.BSD.C10.Formula

variable [FormulaLaws] {e : Engine} [e.Coherent] {E : e.P.External}
variable {a b c d : Cfg} {p q r : Pack palette}
variable (f : Face a b p) (x : Exit p)

theorem exitPull_mono : Monotone (exitPull (e := e) (E := E) f x) := by
  intro _ _ h _ k
  obtain ⟨_,_,_,s⟩ := f.exists_pull k
  rw [eval_exitPull s, eval_exitPull s]
  exact e.pullCut_mono _ _ (h _)

@[simp] theorem exitPull_top : exitPull (e := e) (E := E) f x ⊤ = ⊤ := by
  refine ext fun k => ?_
  obtain ⟨_,_,_,s⟩ := f.exists_pull k
  simp only [eval_exitPull s, eval_top, Engine.pullCut_top]

@[simp] theorem exitPull_inf (t u : Formula e a E) :
    (t ⊓ u).exitPull f x = t.exitPull f x ⊓ u.exitPull f x := by
  refine ext fun k => ?_
  obtain ⟨_,_,_,s⟩ := f.exists_pull k
  simp only [eval_exitPull s, eval_inf, Engine.pullCut_inf]

theorem exitPull_le {x y : Exit p} (h : x ≤ y) (t : Formula e a E) :
    t.exitPull f y ≤ t.exitPull f x := by
  intro _ k
  obtain ⟨_,_,_,s⟩ := f.exists_pull k
  rw [eval_exitPull s, eval_exitPull s]
  exact e.pullCut_le _ h _

theorem exitPull_comap {F : e.P.External} (j : E ⟶ₓ F) (t : Formula e a F) :
    (t.comap j).exitPull f x = (t.exitPull f x).comap j := by
  refine ext fun k => ?_
  obtain ⟨_,_,_,s⟩ := f.exists_pull k
  rw [eval_exitPull s, eval_comap, eval_comap, eval_exitPull s]
  exact e.pullCut_comap _ _ _ _

theorem exitPull_cyl (F : e.P.External) (t : Formula e a E) :
    (t.cyl F).exitPull f x = (t.exitPull f x).cyl F := by
  refine ext fun k => ?_
  obtain ⟨_,_,_,s⟩ := f.exists_pull k
  rw [eval_exitPull s, eval_cyl, eval_cyl, eval_exitPull s]
  exact e.pullCut_incR _ _ _ _

variable {f}

theorem exitPull_composite {g : Face b c q} {h : Face a c r} {i j}
    (s : f.Composite g h i j) (z : Exit r) (t : Formula e a E) :
    t.exitPull h z = (t.exitPull f (z.res i)).exitPull g (z.res j) := by
  refine ext fun k => ?_
  obtain ⟨_,h',_,sq⟩ := h.exists_pull k
  obtain ⟨_,_,_,s'⟩ := h'.decompose s.partitioned
  obtain ⟨_,s₁,s₂⟩ := sq.decompose s s'
  rw [eval_exitPull sq, eval_exitPull s₂, eval_exitPull s₁, e.pullCut_composite s']

theorem exitPull_comm {f' : Face c d p} {g : Face a c q} {g' : Face b d q}
    (s : f.Square f' g g') (x : Exit p) (y : Exit q) (t : Formula e a E) :
    (t.exitPull g y).exitPull f' x = (t.exitPull f x).exitPull g' y := by
  refine ext fun k => ?_
  obtain ⟨_,h,_,sq⟩ := (f.trans g').exists_pull k
  have i := f.composite_trans g'
  have j := s.composite i
  obtain ⟨_,_,_,i'⟩ := h.decompose i.partitioned
  obtain ⟨_,_,_,j'⟩ := h.decompose j.partitioned
  obtain ⟨_,i₁,i₂⟩ := sq.decompose i i'
  obtain ⟨_,j₁,j₂⟩ := sq.decompose j j'
  rw [eval_exitPull j₂, eval_exitPull j₁, eval_exitPull i₂, eval_exitPull i₁,
    e.pullCut_comm (i'.square j')]

end OAI.NumberTheory.BSD.C10.Formula
