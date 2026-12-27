module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Cat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology

/-!
# Operator cost, and lifting from unflagged maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.FlagBan

open Probe Probe.RAb

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} [P.Saturated]
  {X Y Z : FlagBan 𝕜 P}

open Ban

def Pres (X Y : FlagBan 𝕜 P) (f : X.obj ⟶ Y.obj) : Prop :=
  X.hi.push f ≤ Y.hi ∧ X.lo.push f ≤ Y.lo

theorem Hom.pres (f : X ⟶ Y) : X.Pres Y f.hom := by
  constructor
  · rw [← range_ι, ← range_comp, ← f.sqι]
    rw [range_comp]
    exact Space.push_le_range _ _
  · rw [lo, lo, ← Space.push_comp, ← f.sqι, Space.push_comp]
    apply Space.push_mono
    rw [Space.push_le_iff_le_pull, ← ker_comp, f.sqπ]
    rw [ker_comp]
    exact Space.ker_le_pull _ _

theorem pres_iff {f : X.obj ⟶ Y.obj} :
    X.Pres Y f ↔ ∃ F : X ⟶ Y, F.hom = f := by
  refine ⟨?_, by rintro ⟨F,rfl⟩; exact F.pres⟩
  rintro ⟨hi,lo⟩
  rw [← range_ι, ← range_comp] at hi
  obtain ⟨r,hr⟩ := Y.isometric.exists_lift _ hi
  rw [FlagBan.lo, ← Space.push_comp, ← hr, Space.push_comp, Space.push_le_iff_le_pull,
    pull_lo, Space.push_le_iff_le_pull, ← ker_comp, le_ker_iff] at lo
  let d := (ker X.π).desc _ lo
  refine ⟨⟨f, r, inv (coimageArrow X.π) ≫ d, hr, ?_⟩, rfl⟩
  nth_rw 1 [← π_coimageArrow X.π]
  rw [Category.assoc, IsIso.hom_inv_id_assoc, Space.π_desc]

variable {f f' : X.obj ⟶ Y.obj}

def Pres.lift (h : X.Pres Y f) : X ⟶ Y :=
  let g := (pres_iff.mp h).choose
  have e : g.hom = f := (pres_iff.mp h).choose_spec
  ⟨f, g.restr, g.minor, by rw [g.sqι, e], g.sqπ⟩

@[simp] theorem Pres.lift_hom (h : X.Pres Y f) : h.lift.hom = f := rfl

theorem pres_id : X.Pres X (𝟙 _) := Hom.pres (𝟙 X)

theorem Pres.comp {g : Y.obj ⟶ Z.obj} (hf : X.Pres Y f) (hg : Y.Pres Z g) :
    X.Pres Z (f ≫ g) :=
  (hf.lift ≫ hg.lift).pres

theorem pres_zero : X.Pres Y 0 := Hom.pres (0 : X ⟶ Y)

theorem Pres.add (h : X.Pres Y f) (h' : X.Pres Y f') : X.Pres Y (f + f') :=
  (h.lift + h'.lift).pres

theorem Pres.sub (h : X.Pres Y f) (h' : X.Pres Y f') : X.Pres Y (f - f') :=
  (h.lift - h'.lift).pres

theorem Pres.neg (h : X.Pres Y f) : X.Pres Y (-f) := (-h.lift).pres

theorem Pres.smul (c : 𝕜) (h : X.Pres Y f) : X.Pres Y (c • f) :=
  (c • h.lift).pres

theorem Pres.sum {ι : Type*} (s : Finset ι) {g : ι → (X.obj ⟶ Y.obj)}
    (h : ∀ i ∈ s, X.Pres Y (g i)) : X.Pres Y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pres_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

def isoOfPres (e : X.obj ≅ Y.obj) (h : X.Pres Y e.hom) (k : Y.Pres X e.inv) : X ≅ Y where
  hom := h.lift
  inv := k.lift
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

theorem pres_closed : IsClosed {f | X.Pres Y f} := by
  have h (S : X.obj.Space) (T : Y.obj.Space) :
      IsClosed {f | S.push f ≤ T} := by
    simp_rw [← Space.range_ι_comp, ← Space.comp_π_eq_zero_iff]
    exact isClosed_eq
      (continuous_cost_comp (continuous_cost_comp continuous_const continuous_id') continuous_const)
      continuous_const
  exact (h _ _).inter (h _ _)

instance : CostCat (FlagBan 𝕜 P) where
  ocost f := ocost f.hom
  ocost_zero := ocost_zero
  ocost_neg f := ocost_neg f.hom
  ocost_add f g := ocost_add f.hom g.hom
  ocost_comp f g := ocost_comp f.hom g.hom
  ocost_id W := ocost_id W.obj
  ocost_mono f := ocost_mono f.hom
  ocost_sep f h := hom_ext (ocost_sep _ h)
  ocost_tendsto f := ocost_tendsto f.hom
  ocost_series {S T} f h := by
    obtain ⟨g,hg⟩ := ocost_series (fun i => (f i).hom) h
    have : S.Pres T g :=
      pres_closed.mem_of_tendsto (tendsto_iff_ocost.mpr hg) (.of_forall fun i => (f i).pres)
    exact ⟨this.lift, hg⟩

instance : CostLinear 𝕜 (FlagBan 𝕜 P) where
  ocost_smul c f := ocost_smul c f.hom

instance : CostLinear ℝ (FlagBan 𝕜 P) where
  ocost_smul c f := ocost_smul c f.hom

theorem hom_isometry : Isometry (fun f : X ⟶ Y => f.hom) :=
  fun _ _ => rfl

theorem ocost_restr_le (f : X ⟶ Y) (t : ℝ) : ocost f.restr t ≤ ocost f t := by
  rw [← Y.isometric.ocost_comp, f.sqι]
  change _ ≤ ocost f.hom _
  simpa using ocost_comp X.ι f.hom 0 t

theorem ocost_minor_of_fills (f : X ⟶ Y) {c s t : ℝ} (h : Fills X.π c)
    (ht : c < Real.exp (t-s)) : ocost f.minor t ≤ ocost f s := by
  refine (h.ocost_le _ ht).trans ?_
  rw [← f.sqπ]
  simpa using (ocost_comp f.restr Y.π s 0).trans
    (add_le_add_left (ocost_restr_le f s) _)

theorem ocost_minor_le (f : X ⟶ Y) (t : ℝ) : ocost f.minor t ≤ ocost f (t-1) := by
  apply ocost_minor_of_fills _ X.fills
  rw [sub_sub_cancel]
  have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  rw [RCLike.norm_I]; split <;> linarith

theorem Tight.ocost_minor_le (h : X.Tight) (f : X ⟶ Y) {s t : ℝ} (hst : s < t) :
    ocost f.minor t ≤ ocost f s :=
  ocost_minor_of_fills _ h (Real.one_lt_exp_iff.mpr (sub_pos.mpr hst))

end BSD.P3.Vol.FlagBan

end OAI.NumberTheory.BirchSwinnertonDyer
