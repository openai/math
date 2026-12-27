module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexDR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Retract

/-!
# Dolbeault operators on smooth forms

Relations to L, Λ and the conjugation τ. Package definition for compact X.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Complex (I)
open Module (End)
open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace Scene
variable (C : Scene X) {a : C.dR} {k p q : ℤ}

lemma dR_deg_del (ha : C.dR.Deg k a) : C.dR.Deg (k+1) (C.dRDel a) := by
  change C.dR.part (k+1) _ = _
  rw [← C.dRDel_part, ha]

lemma dR_deg_delbar (ha : C.dR.Deg k a) : C.dR.Deg (k+1) (C.dRDelbar a) := by
  change C.dR.part (k+1) _ = _
  rw [← C.dRDelbar_part, ha]

lemma dR_both_iff : C.dRBi.Both p q a ↔ C.Both p q a.val := by
  constructor
  · exact fun h ↦ ⟨C.dRL_deg.mp h.left,C.dRR_deg.mp h.right⟩
  · exact fun h ↦ ⟨C.dRL_deg.mpr h.left,C.dRR_deg.mpr h.right⟩

lemma dR_both_del (ha : C.dRBi.Both p q a) :
    C.dRBi.Both (p+1) q (C.dRDel a) :=
  C.dR_both_iff.mpr (Both.del (C.dR_both_iff.mp ha))

lemma dR_both_delbar (ha : C.dRBi.Both p q a) :
    C.dRBi.Both p (q+1) (C.dRDelbar a) :=
  C.dR_both_iff.mpr (Both.delbar (C.dR_both_iff.mp ha))

lemma dR_both_bar (ha : C.dRBi.Both p q a) :
    C.dRBi.Both q p (C.dRBar a) :=
  ⟨(C.dRBar_dRR ..).symm.trans (congrArg _ ha.right),
    (C.dRBar_dRL ..).symm.trans (congrArg _ ha.left)⟩

lemma tau_both (ha : C.dRBi.Both p q a) :
    C.tau a = I^(p-q) • C.dRBar a := by
  apply C.dR_ext
  funext x
  rw [C.tau_apply]
  exact (C.J x).tau_both ((C.both_iff_forall.mp (C.dR_both_iff.mp ha)) x)

lemma tau_del (a) : C.tau (C.dRDel a) = I • C.dRDelbar (C.tau a) := by
  refine C.dRBi.induction ?_ ?_ a
  · intro p q x h
    rw [C.tau_both (C.dR_both_del h), C.tau_both h, map_smul, C.dRDelbar_bar,
      smul_smul, show p+1-q=1+(p-q) by omega, zpow_add₀ Complex.I_ne_zero, zpow_one]
  · intro x y i j
    rw [map_add, map_add, i, j, map_add, map_add, smul_add]

lemma tau_delbar (a) : C.tau (C.dRDelbar a) = (-I) • C.dRDel (C.tau a) := by
  refine C.dRBi.induction ?_ ?_ a
  · intro p q x h
    rw [C.tau_both (C.dR_both_delbar h), C.tau_both h, map_smul, C.dRDel_bar,
      smul_smul, show p-(q+1)=-1+(p-q) by omega, zpow_add₀ Complex.I_ne_zero]
    simp
  · intro x y i j
    rw [map_add, map_add, i, j, map_add, map_add, smul_add]

lemma short_del : VK.Short C.dRDel := fun _ ↦ C.supp_del _
lemma short_delbar : VK.Short C.dRDelbar := fun _ ↦ C.supp_delbar _

lemma dR_cycle_del (ha : C.dR.Cycle a) (h : C.dRL.Deg p a) :
    C.dRDel a = 0 ∧ C.dRDelbar a = 0 := by
  have e := C.dR_split a
  rw [ha.eq] at e
  have l : C.dRL.Deg (p+1) (C.dRDel a) :=
    (C.dRDel_dRL ..).symm.trans (congrArg _ h)
  have r : C.dRL.Deg p (C.dRDelbar a) :=
    (C.dRDelbar_dRL ..).symm.trans (congrArg _ h)
  have u := congrArg (C.dRL.part p) e
  rw [map_zero,map_add,l.zero_of_ne (by omega),r,zero_add] at u
  exact ⟨by rwa [← u, add_zero, eq_comm] at e,u.symm⟩

end Scene

namespace Kahler
variable {C : Scene X} {D : Scene Y} (g : Kahler C) (g' : Kahler D) {f : X → Y}
  {a : C.dR} {p q : ℤ}

lemma both_form : C.dRBi.Both 1 1 g.form :=
  C.dR_both_iff.mpr (C.both_iff_forall.mpr g.type)

lemma both_L (ha : C.dRBi.Both p q a) :
    C.dRBi.Both (p+1) (q+1) (g.L a) := by
  rw [g.L_def,g.form_comm]
  exact ha.mul g.both_form

lemma both_lam (ha : C.dRBi.Both p q a) :
    C.dRBi.Both (p-1) (q-1) (g.lam a) := by
  rw [C.dR_both_iff,C.both_iff_forall] at *
  intro x
  rw [g.lam_apply]
  exact (g.herm x).both_lam (ha x)

lemma lam_dRL (p a) :
    g.lam (C.dRL.part p a) = C.dRL.part (p-1) (g.lam a) :=
  C.dRBi.map_left_shift _ _ (-1) (fun _ _ _ h ↦ (g.both_lam h).left) ..

lemma lam_dRR (q a) :
    g.lam (C.dRR.part q a) = C.dRR.part (q-1) (g.lam a) :=
  C.dRBi.swap.map_left_shift _ _ (-1) (fun _ _ _ h ↦ (g.both_lam h.swap).right) ..

lemma cycle_form : C.dR.Cycle g.form := g.de_form
lemma del_form : C.dRDel g.form = 0 :=
  (C.dR_cycle_del g.cycle_form g.both_form.left).1
lemma delbar_form : C.dRDelbar g.form = 0 :=
  (C.dR_cycle_del g.cycle_form g.both_form.left).2

lemma d_L (a) : C.dR.d (g.L a) = g.L (C.dR.d a) := by
  rw [g.L_def,C.dR_d_mul,g.cycle_form.eq,g.odd_form,zero_mul,zero_add,g.L_def]

lemma del_L (a) : C.dRDel (g.L a) = g.L (C.dRDel a) := by
  rw [g.L_def,C.dRDel_mul,g.del_form,g.odd_form,zero_mul,zero_add,g.L_def]

lemma delbar_L (a) : C.dRDelbar (g.L a) = g.L (C.dRDelbar a) := by
  rw [g.L_def,C.dRDelbar_mul,g.delbar_form,g.odd_form,zero_mul,zero_add,g.L_def]

lemma L_del : g.L * C.dRDel = C.dRDel * g.L :=
  LinearMap.ext fun a ↦ (g.del_L a).symm

lemma L_delbar : g.L * C.dRDelbar = C.dRDelbar * g.L :=
  LinearMap.ext fun a ↦ (g.delbar_L a).symm

lemma bar_lam (a) : C.dRBar (g.lam a) = g.lam (C.dRBar a) := by
  apply C.dR_ext
  funext x
  simp only [g.lam_apply, Stage.dRBar_val, Stage.bar_apply]
  exact (g.herm x).bar_lam _

def LHom : C.dR.Hom C.dR 2 where
  toAddMonoidHom := g.L.toAddMonoidHom
  map_deg _ _ := g.deg_L
  d_map a := by rw [tw_two]; exact g.d_L a

lemma LHom_eq (a) : g.LHom a = g.L a := by rfl

lemma pull_L (hf : C.Smooth D f) (e : C.pull D f g'.ω = g.ω) (a) :
    C.dRPull D.toStage hf (g'.L a) = g.L (C.dRPull D.toStage hf a) := by
  have h : C.dRPull D.toStage hf g'.form = g.form := C.dR_ext e
  rw [g'.L_def,C.dRPull_mul,h,g.L_def]

lemma pull_lam (hf : C.Smooth D f) (hi : ∀ x, g.Iso g' f x) (a) :
    C.dRPull D.toStage hf (g'.lam a) = g.lam (C.dRPull D.toStage hf a) := by
  apply C.dR_ext
  funext x
  simp only [g.lam_apply, Stage.dRPull_val, Stage.pull_apply,g'.lam_apply]
  exact (hi x).isometry.pull_lam _

/-- Harmonic will mean killed by both ∂bar and its formal adjoint. -/
@[expose] def Harmonic (a : C.dR) : Prop :=
  C.dRDelbar a = 0 ∧ g.lam (C.dRDel a) = C.dRDel (g.lam a)

lemma harmonic_pull (hf : C.Hol D f) (hi : ∀ x, g.Iso g' f x) {a}
    (ha : g'.Harmonic a) : g.Harmonic (C.dRPull D.toStage hf.smooth a) := by
  rw [Harmonic,C.dRDelbar_pull D hf,C.dRDel_pull D hf,← g.pull_lam _ _ hi,
    ← g.pull_lam _ _ hi,C.dRDel_pull D hf,ha.1,ha.2,map_zero]
  exact ⟨rfl,rfl⟩

lemma harmonic_right_zero (ha : C.dRDelbar a = 0) (hr : C.dRR.Deg 0 a) :
    g.Harmonic a := by
  have h (x) (hx : C.dRR.Deg 0 x) : g.lam x = 0 := by
    rw [← hx,g.lam_dRR,C.dRR.high_of_nonpos le_rfl (g.lam x) _ (by decide)]
  refine ⟨ha, ?_⟩
  rw [h a hr, map_zero]
  apply h
  exact (C.dRDel_dRR ..).symm.trans (congrArg _ hr)

/-- Compact Kähler Hodge package: simultaneous homotopy retract of de Rham
and Dolbeault to the harmonic forms, with `h` (as in `Retract`) preserving left degree. -/
structure Package (g : Kahler C) where
  p : End ℂ C.dR
  h : End ℂ C.dR
  dR : C.dR.Retract p h
  dol : C.dol.Retract p h
  finite : FiniteDimensional ℂ (LinearMap.range p)
  harmonic (a : C.dR) : g.Harmonic a ↔ p a = a
  p_bar (a : C.dR) : p (C.dRBar a) = C.dRBar (p a)
  p_L (a : C.dR) : p (g.L a) = g.L (p a)
  h_left (i : ℤ) (a : C.dR) : h (C.dRL.part i a) = C.dRL.part i (h a)

namespace Package
variable {g} (s : g.Package)

lemma h_dRF (i a) (ha : a ∈ C.dRF i) : s.h a ∈ C.dRF i := by
  rw [C.mem_dRF'] at *
  intro j hj
  rw [← s.h_left,ha j hj,map_zero]

lemma h_dolLeft (i a) (ha : a ∈ C.dolLeft i) : s.h a ∈ C.dolLeft i :=
  (s.h_left ..).symm.trans (congrArg _ (C.mem_dolLeft.mp ha))

lemma p_dRF (i a) (ha : a ∈ C.dRF i) : s.p a ∈ C.dRF i :=
  s.dR.stable _ (s.h_dRF _) _ ha

lemma p_dRFbar (i a) (ha : a ∈ C.dRFbar i) : s.p a ∈ C.dRFbar i := by
  rw [← C.dRBar_mem_dRF] at *
  rw [← s.p_bar]
  exact s.p_dRF _ _ ha

end Package

end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
