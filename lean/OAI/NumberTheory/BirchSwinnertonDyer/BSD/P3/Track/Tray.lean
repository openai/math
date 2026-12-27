module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JumpProbe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf.FiniteMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Supported projectors

The screen at finite coefficients takes values in the finite-length part
of entropy. But its input data are defined before evaluation — in the
matrix category with a fixed palette of entries. Consequently the
resulting **limit** kernel projectors on ordinary sections, too, have
entries in this same palette.

We also prove compatibility of the supported projectors with suitable
functors (e.g., reduction in coefficients).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Filter
open scoped Cut Topology RankMetric ERankMetric
attribute [local instance] Abelian.hasFiniteBiproducts

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {X Y Z : C}

/-- Jointly give a biproduct decomposition. -/
def Duo (f : X ⟶ Z) (g : Y ⟶ Z) : Prop := IsIso (biprod.desc f g)

namespace Duo
variable {f : X ⟶ Z} {g : Y ⟶ Z}

private theorem iso_img (f : X ⟶ Z) [Mono f] : IsIso (factorThruImageSubobject f) := by
  rw [isIso_iff_mono_and_epi]
  exact ⟨mono_of_mono_fac (f := (imageSubobject f).arrow) (h := f) (by simp), inferInstance⟩

theorem of_image [Mono f] [Mono g] (h : IsCompl (imageSubobject f) (imageSubobject g)) :
    Duo f g := by
  have := Subobject.isCompl_iff_isIso_desc.mp h
  unfold Duo
  rw [show biprod.desc f g =
      biprod.map (factorThruImageSubobject f) (factorThruImageSubobject g) ≫
      biprod.desc (imageSubobject f).arrow (imageSubobject g).arrow by ext <;> simp]
  have := iso_img f; have := iso_img g
  rw [isIso_comp_right_iff]
  exact (biprod.mapIso (asIso (factorThruImageSubobject f))
    (asIso (factorThruImageSubobject g))).isIso_hom

theorem post (h : Duo f g) {U} {u v : Z ⟶ U} (h₁ : f ≫ u = f ≫ v) (h₂ : g ≫ u = g ≫ v) :
    u = v := by
  unfold Duo at h
  rw [← cancel_epi (biprod.desc f g)]
  ext <;> simp [h₁, h₂]

theorem iso_map_iff (F : C ⥤ D) [F.Additive] :
    IsIso (F.map (biprod.desc f g)) ↔ Duo (F.map f) (F.map g) := by
  have e : (F.mapBiprod X Y).inv ≫ F.map (biprod.desc f g) =
      biprod.desc (F.map f) (F.map g) := by
    ext
    · rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_desc, biprod.inl_desc]
    · rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_desc, biprod.inr_desc]
  unfold Duo
  rw [← e, isIso_comp_left_iff]

theorem map (h : Duo f g) (F : C ⥤ D) [F.Additive] : Duo (F.map f) (F.map g) := by
  unfold Duo at h
  rw [← iso_map_iff]
  infer_instance

def proj (h : Duo f g) : Z ⟶ Z :=
  have : IsIso (biprod.desc f g) := h
  inv (biprod.desc f g) ≫ biprod.desc f (0 : Y ⟶ _)

@[reassoc] theorem left (h : Duo f g) : f ≫ h.proj = f := by
  have : IsIso (biprod.desc f g) := h
  nth_rw 1 [← biprod.inl_desc f g]
  rw [Category.assoc, proj, IsIso.hom_inv_id_assoc, biprod.inl_desc]

@[reassoc] theorem right (h : Duo f g) : g ≫ h.proj = 0 := by
  have : IsIso (biprod.desc f g) := h
  nth_rw 1 [← biprod.inr_desc f g]
  rw [Category.assoc, proj, IsIso.hom_inv_id_assoc, biprod.inr_desc]

theorem map_proj (h : Duo f g) (F : C ⥤ D) [F.Additive] :
    F.map h.proj = (h.map F).proj := by
  apply (h.map F).post <;> simp [← F.map_comp, left, right]

theorem proj_eq (h : Duo f g) (k : IsCompl (imageSubobject f) (imageSubobject g)) :
    h.proj = Subobject.splitProj k := by
  apply h.post
  · rw [left]
    nth_rw 1 2 [show f = factorThruImageSubobject f ≫ (imageSubobject f).arrow by simp]
    rw [Category.assoc, Subobject.arrow_splitProj_left]
  · rw [right]
    nth_rw 1 [show g = factorThruImageSubobject g ≫ (imageSubobject g).arrow by simp]
    rw [Category.assoc, Subobject.arrow_splitProj_right, comp_zero]

end Duo
end

variable {C C' A : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
variable [Category* A] [Abelian A] [LengthInf A]

structure Tray (p : Nat.Primes) (I : Type) (P : Obj C ⥤ A) extends Screen p I (Obj C) where
  finite (D) : elen (P.obj (V.obj D)) ≠ ⊤

namespace Tray
variable {p : Nat.Primes} {I : Type} {P : Obj C ⥤ A} [P.Additive] (F : Tray p I P)

abbrev fold : LengthInf.Fin A ⥤ A := ObjectProperty.ι _

/-- The evaluated screen. -/
abbrev E : Screen p I (LengthInf.Fin A) where
  ref := F.ref
  b := F.b
  scale := F.scale
  V := ObjectProperty.lift _ (F.V ⋙ P) F.finite
  read D n := {
    e B := ObjectProperty.homMk (P.map ((F.read D n).e B))
    idem B := ObjectProperty.hom_ext _ ((P.map_comp ..).symm.trans
      (congrArg P.map ((F.read D n).idem B)))
    orth h := ObjectProperty.hom_ext _ ((P.map_comp ..).symm.trans <|
      (congrArg P.map ((F.read D n).orth h)).trans (P.map_zero ..))
    full := by
      apply fold.map_injective
      rw [Functor.map_sum, fold.map_id]
      change ∑ B, P.map ((F.read D n).e B) = 𝟙 _
      rw [← Functor.map_sum, Partition.full, P.map_id] }

variable [Finite I]

def Passive (D : Root I) := ∃ d, D = hang F.ref d

class Clean : Prop where
  valid : F.E.Valid
  probe : PMatProbe P
  rep {D} (hd : F.Passive D) (h : Fits (shapeZ D)) : (reps C).essImage (F.V.obj D)
  pair {D i} {f : Cut (Duration p)} {r x} (hd : F.Passive D) (h : Ticket (shapeZ D) i f r) (hr : 0 < r)
      (hx : Good p (mass f.val) x) : Duo (F.down D (stamp i x)) (F.down D (stamp i (aux r)))

attribute [instance] Clean.valid

variable {D : Root I} {i : I} {f : Cut (Duration p)} {r : ℝ}
variable {n : ℕ}

theorem duoE [F.E.Valid] (h : Ticket (shapeZ D) i f r)
    {x : Stamp} (hx : Good p (mass f.val) x) :
    Duo (F.E.down D (stamp i x)) (F.E.down D (stamp i (aux r))) := by
  have := Screen.Shuttle.mono_stamp (F := F.E) D i
  exact Duo.of_image (F.E.compl_aux hx h.left h.eq)

variable [F.Clean]

theorem pair_eval (hd : F.Passive D) (h : Ticket (shapeZ D) i f r) (hr : 0 < r)
    {x : Stamp} (hx : Good p (mass f.val) x) :
    P.map (Clean.pair hd h hr hx).proj =
      fold.map (Subobject.splitProj (F.E.compl_aux hx h.left h.eq)) := by
  erw [Duo.map_proj, ← (F.duoE h hx).proj_eq (F.E.compl_aux hx h.left h.eq), Duo.map_proj]

open Classical in
def step (hd : F.Passive D) (h : Ticket (shapeZ D) i f r)
    (X : PhaseBlock p n → Stamp) : F.V.obj D ⟶ F.V.obj D :=
  if h' : 0 < r ∧ ∀ B, Good p (mass f.val) (X B) then
    ∑ B, (Clean.pair hd h h'.1 (h'.2 B)).proj ≫ (F.read D n).e B
  else 0

theorem step_eval (hd : F.Passive D) (h : Ticket (shapeZ D) i f r)
    {X : PhaseBlock p n → Stamp} (hg : ∀ B, Good p (mass f.val) (X B)) :
    P.map (F.step hd h X) = fold.map (Subobject.splitProj (F.E.compl_oneAxis hg h.left h.eq)) := by
  unfold step
  let u := Subobject.splitProj (F.E.compl_oneAxis hg h.left h.eq)
  split
  · rename_i he
    rw [Functor.map_sum]
    change _ = fold.map u
    rw [← Category.id_comp u, ← (F.E.read D n).full, Preadditive.sum_comp]
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have e : Subobject.splitProj (F.E.compl_aux (hg B) h.left h.eq) ≫ (F.E.read D n).e B =
        (F.E.read D n).e B ≫ u := (Subobject.comm_splitProj_iff ..).mpr
      ⟨F.E.slice_le_mix D (fun B => stamp i (X B)) B, F.E.dec_stable ..⟩
    rw [P.map_comp, F.pair_eval hd h he.1 (hg B), ← e, fold.map_comp]
    rfl
  · next he =>
      rw [P.map_zero]
      have hk : kernelSubobject u = ⊤ := by
        have hr := h.nn.antisymm (le_of_not_gt fun gt => he ⟨gt, hg⟩)
        have hz : aux 0 = 0 := by ext <;> simp [aux, pin, dry, basePin]
        simp [u, Subobject.kernel_splitProj, ← hr, hz]
      have hz : u = 0 := Subobject.kernel_eq_top_iff.mp hk
      change _ = fold.map u
      rw [hz, fold.map_zero]

theorem step_limit (hd : F.Passive D) (h : Ticket (shapeZ D) i f r)
    {x} (hx : Follows F.b f.val x) :
    Tendsto (fun k => P.map (F.step hd h (x k))) mesh (𝓝 (fold.map (F.E.projector h))) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.mp (F.E.tendsto_window (D := D) i f hx)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hx.good] with k hk
  rw [F.step_eval hd h hk]
  erw [← LengthInf.edist_hom_fin (Subobject.splitProj (F.E.compl_oneAxis hk h.left h.eq)) (F.E.projector h), edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  erw [dist_eq_rk, Screen.projector, rk_sub_splitProj, dirDist_self, add_zero]
  exact dirDist_le_dist ..

theorem exists_flash (hd : F.Passive D) (h : Ticket (shapeZ D) i f r) :
    ∃ e : F.V.obj D ⟶ F.V.obj D, P.map e = fold.map (F.E.projector h) := by
  obtain ⟨x,hx⟩ := exists_follows F.b f.property
  have hr := Clean.rep hd h.fits
  have hc := RankProbe.closed_essImage (Clean.probe (F := F)) hr hr
  exact hc.mem_of_tendsto (F.step_limit hd h hx) (Eventually.of_forall fun _ => ⟨_,rfl⟩)

/-- Projector in the supported category. -/
def flash (hd : F.Passive D) (h : Ticket (shapeZ D) i f r) :
    End (F.V.obj D) := (F.exists_flash hd h).choose

theorem flash_eval (hd : F.Passive D) (h : Ticket (shapeZ D) i f r) :
    P.map (F.flash hd h) = fold.map (F.E.projector h) :=
  (F.exists_flash hd h).choose_spec

theorem flash_idem (hd : F.Passive D) (h : Ticket (shapeZ D) i f r) :
    IsIdempotentElem (F.flash hd h) := by
  have hr := Clean.rep hd h.fits
  unfold IsIdempotentElem; rw [End.mul_def]
  apply RankProbe.injective_essImage (Clean.probe (F := F)) hr hr
  rw [P.map_comp, F.flash_eval hd h]
  refine (fold.map_comp ..).symm.trans ?_
  exact congrArg fold.map (F.E.projector_idem h)

abbrev reset (rd : ∀ D n, Partition (F.V.obj D) (PhaseBlock p n)) : Tray p I P :=
  { F with read := rd }

theorem flash_commute {j : I} {g : Cut (Duration p)} {s : ℝ}
    (rd) [(F.reset rd).Clean] (hd : F.Passive D)
    (h : Ticket (shapeZ D) i f r) (k : Ticket (shapeZ D) j g s) (hne : i ≠ j)
    (cross : ∀ l m B B', (F.read D l).e B ≫ (rd D m).e B' = (rd D m).e B' ≫ (F.read D l).e B) :
    Commute (F.flash hd h) ((F.reset rd).flash hd k) := by
  have hr := Clean.rep hd h.fits
  unfold Commute SemiconjBy; rw [End.mul_def, End.mul_def]
  apply RankProbe.injective_essImage (Clean.probe (F := F)) hr hr
  rw [P.map_comp, P.map_comp, (F.reset rd).flash_eval hd k, F.flash_eval hd h]
  refine (fold.map_comp ..).symm.trans (Eq.trans ?_ (fold.map_comp ..))
  let r' := (F.reset rd).E.read
  let : (F.E.reset r').Valid := inferInstanceAs ((F.reset rd).E.Valid)
  refine congrArg fold.map (F.E.projector_commute r' h k hne fun l m B B' =>
    ObjectProperty.hom_ext _ ((P.map_comp ..).symm.trans ?_))
  rw [cross, P.map_comp]
  rfl

theorem step_limit' (hd : F.Passive D) (h : Ticket (shapeZ D) i f r)
    {x} (hx : Follows F.b f.val x) :
    Tendsto (fun k => P.map (F.step hd h (x k))) mesh (𝓝 (P.map (F.flash hd h))) := by
  rw [F.flash_eval]
  exact F.step_limit hd h hx

section
variable {J : Type} [Finite J] {Q : Obj C' ⥤ A} [Q.Additive] (G : Tray p J Q)
variable {D' : Root J} {j : J}
variable (L : Obj C ⥤ Obj C') (u : L.obj (F.V.obj D) ⟶ G.V.obj D')

structure Carries (i : I) (j : J) : Prop where
  event {n : ℕ} (B : PhaseBlock p n) : L.map ((F.read D n).e B) ≫ u = u ≫ (G.read D' n).e B
  decrease (t) : ∃ v, L.map (F.down D (stamp i t)) ≫ u = v ≫ G.down D' (stamp j t)

variable {F G L u} [G.Clean] [L.Additive]
    (hd : F.Passive D) (hd' : G.Passive D')
    (h : Ticket (shapeZ D) i f r) (h' : Ticket (shapeZ D') j f r)

theorem Carries.step (hc : F.Carries G L u i j) (X : PhaseBlock p n → Stamp) :
    L.map (F.step hd h X) ≫ u = u ≫ G.step hd' h' X := by
  unfold Tray.step
  split
  · next he =>
      rw [L.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [L.map_comp, Category.assoc, hc.event, ← Category.assoc, ← Category.assoc]
      congr 1
      apply ((Clean.pair hd h he.1 (he.2 B)).map L).post
      · obtain ⟨v,hv⟩ := hc.decrease (X B)
        rw [← L.map_comp_assoc, Duo.left, ← Category.assoc _ u, hv, Category.assoc, Duo.left]
      · obtain ⟨v,hv⟩ := hc.decrease (aux r)
        rw [← L.map_comp_assoc, Duo.right, L.map_zero, zero_comp, ← Category.assoc _ u, hv,
          Category.assoc, Duo.right, comp_zero]
  · simp

theorem Carries.flash (hc : F.Carries G L u i j)
    (hb : F.b = G.b) (hbnd : PMatProbe.Continues P Q L)
    (hr : (reps C').essImage (L.obj (F.V.obj D))) :
    L.map (F.flash hd h) ≫ u = u ≫ G.flash hd' h' := by
  apply RankProbe.injective_essImage (Clean.probe (F := G)) hr (Clean.rep hd' h'.fits)
  rw [Q.map_comp, Q.map_comp]
  obtain ⟨x,hx⟩ := exists_follows F.b f.property
  have r₀ := Clean.rep hd h.fits
  have hu : Tendsto (fun k => Q.map (L.map (F.step hd h (x k)))) mesh
      (𝓝 (Q.map (L.map (F.flash hd h)))) :=
    RankProbe.Bounds.tendsto_essImage hbnd r₀ r₀ (F.step_limit' hd h hx)
  have hu' := G.step_limit' hd' h' (x := x) (by rw [← hb]; exact hx)
  refine tendsto_nhds_unique_of_eventuallyEq
    (((show Continuous (fun a => a ≫ Q.map u) by fun_prop).tendsto _).comp hu)
    (((show Continuous (fun a => Q.map u ≫ a) by fun_prop).tendsto _).comp hu') (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply]
  rw [← Q.map_comp, ← Q.map_comp, hc.step hd hd' h h']

end

/-- Compatibility along a natural comparison of trays. -/
theorem flash_naturality
    {J : Type} [Finite J] {Q : Obj C' ⥤ A} [Q.Additive] (G : Tray p J Q) [G.Clean]
    (L : Obj C ⥤ Obj C') [L.Additive] (τ : Root I → Root J)
    (hm : Monotone τ) (u : ∀ d, L.obj (F.V.obj d) ⟶ G.V.obj (τ d))
    (hn : ∀ {d e} (k : d ≤ e), L.map (F.inc k) ≫ u e = u d ≫ G.inc (hm k))
    (hb : F.b = G.b) (hbnd : PMatProbe.Continues P Q L)
    {j : J} (hs : ∀ t, τ (D - (stamp i t).val) = τ D - (stamp j t).val)
    (hd : F.Passive D) (hd' : G.Passive (τ D))
    (h : Ticket (shapeZ D) i f r) (h' : Ticket (shapeZ (τ D)) j f r)
    (hr : (reps C').essImage (L.obj (F.V.obj D)))
    (he : ∀ n B, L.map ((F.read D n).e B) ≫ u D = u D ≫ (G.read (τ D) n).e B) :
    L.map (F.flash hd h) ≫ u D = u D ≫ G.flash hd' h' := by
  refine Carries.flash hd hd' h h' (u := u D) ⟨he _, fun t => ?_⟩ hb hbnd hr
  refine ⟨u _ ≫ G.inc (hs t).le, ?_⟩
  rw [Category.assoc, Screen.down, Screen.down, G.inc_comp, hn]

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
