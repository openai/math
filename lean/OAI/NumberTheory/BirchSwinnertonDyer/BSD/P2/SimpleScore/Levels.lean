module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScoreCore
import Mathlib.Tactic.Linarith

/-!
Mapping simple scores; lattice operations. Closely parallels [Score.Levels](../Score/Levels.lean).
Also, constructions from weighted elements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open Set Filter Topology

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (f g : SimpleScore L) {a b : ℝ}
variable {K : Type*} [Lattice K] [BoundedOrder K]
variable {s : Finset ℝ}

def mapOn (φ : L → K) (hm : Antitone fun a => φ (f.level a)) (hb : φ ⊥ = ⊥)
    (ht : φ ⊤ = ⊤) : SimpleScore K where
  level a := φ (f.level a)
  antitone := hm
  exhaustive := f.exhaustive.imp fun _ h => (congrArg φ h).trans ht
  separates := f.separates.imp fun _ h => (congrArg φ h).trans hb
  exists_fit := ⟨f.grid, fun _ _ h h' => congrArg φ (f.grid_grid h h')⟩

@[simp] theorem level_mapOn (φ : L → K) (hm hb ht a) :
    (f.mapOn φ hm hb ht).level a = φ (f.level a) := rfl

@[simp] theorem strict_mapOn (φ : L → K) (hm hb ht a) :
    (f.mapOn φ hm hb ht).strict a = φ (f.strict a) :=
  strict_eq _ _ ((f.right a).mono fun _ => congrArg φ)

theorem Grid.mapOn {f : SimpleScore L} (hs : f.Grid s) (φ : L → K) (hm hb ht) :
    (f.mapOn φ hm hb ht).Grid s :=
  fun _ _ h h' => congrArg φ (hs h h')

structure IsMap (φ : L → K) : Prop where
  mono : Monotone φ
  bot : φ ⊥ = ⊥
  top : φ ⊤ = ⊤

def map (φ : L → K) (h : IsMap φ) : SimpleScore K :=
  f.mapOn φ (h.mono.comp_antitone f.antitone) h.bot h.top

theorem Grid.map {f : SimpleScore L} (hs : f.Grid s) (φ : L → K) (h) :
    (f.map φ h).Grid s := hs.mapOn ..

@[simp] theorem level_map (φ : L → K) (h : IsMap φ) (a) :
    (f.map φ h).level a = φ (f.level a) := rfl

@[simp] theorem strict_map (φ : L → K) (h : IsMap φ) (a) :
    (f.map φ h).strict a = φ (f.strict a) := strict_mapOn ..

theorem IsMap.of_orderIso (φ : L ≃o K) : IsMap φ :=
  ⟨φ.monotone, by simp, by simp⟩

section
variable (φ : L → K) (h : IsMap φ)

@[gcongr] theorem map_mono {f g : SimpleScore L} (hfg : f ≤ g) :
    f.map φ h ≤ g.map φ h := fun _ => h.mono (hfg _)

@[simp] theorem map_const (c) : (const c).map φ h = const c :=
  ext fun _ => by
    rw [level_map, level_const, level_const]
    split
    · exact h.top
    · exact h.bot

@[simp] theorem map_zero : (0 : SimpleScore L).map φ h = 0 := map_const ..

@[simp] theorem map_relabel (e) : (f.relabel e).map φ h = (f.map φ h).relabel e := rfl

@[simp] theorem map_shift (c) : (f.shift c).map φ h = (f.map φ h).shift c := rfl

@[simp] theorem map_scale (c) : (f.scale c).map φ h = (f.map φ h).scale c := by
  unfold scale
  split
  · rfl
  · exact map_zero ..

theorem IsMap.comp {J : Type*} [Lattice J] [BoundedOrder J] {ψ : K → J} {φ : L → K}
    (hψ : IsMap ψ) (hφ : IsMap φ) : IsMap (ψ ∘ φ) where
  mono := hψ.mono.comp hφ.mono
  bot := by simp [hφ.bot,hψ.bot]
  top := by simp [hφ.top,hψ.top]
end

def restrictMap (x u : L) : Iic x := ⟨u ⊓ x, inf_le_right⟩

omit [BoundedOrder L] in
@[simp] theorem coe_restrictMap (x u : L) : (restrictMap x u : L) = u ⊓ x := rfl

theorem isMap_restrict (x : L) : IsMap (restrictMap x) := by
  refine IsMap.mk ?_ (Subtype.ext ?_) (Subtype.ext ?_)
  · intro u v h; change u ⊓ x ≤ v ⊓ x; gcongr
  · exact bot_inf_eq _
  · exact top_inf_eq _

def restrict (x : L) : SimpleScore (Iic x) := f.map _ (isMap_restrict x)

@[simp] theorem level_restrict (x a) :
    (f.restrict x).level a = restrictMap x (f.level a) := rfl

@[simp] theorem strict_restrict (x a) :
    (f.restrict x).strict a = restrictMap x (f.strict a) := strict_map ..

section Grade
variable (x y : L) [Fact (x ≤ y)]

def gradeMap (u : L) : Icc x y :=
  ⟨(u ⊓ y) ⊔ x, le_sup_right, sup_le inf_le_right Fact.out⟩

omit [BoundedOrder L] in
@[simp] theorem coe_gradeMap (u) : (gradeMap x y u : L) = (u ⊓ y) ⊔ x := rfl

theorem isMap_grade : IsMap (gradeMap x y) := by
  have hxy : x ≤ y := Fact.out
  refine IsMap.mk ?_ (Subtype.ext ?_) (Subtype.ext ?_)
  · intro u v h; change u ⊓ y ⊔ x ≤ v ⊓ y ⊔ x; gcongr
  · simp
  · simp [hxy]

def grade : SimpleScore (Icc x y) := f.map _ (isMap_grade x y)

@[simp] theorem level_grade (a) : (f.grade x y).level a = gradeMap x y (f.level a) := rfl

@[simp] theorem strict_grade (a) : (f.grade x y).strict a = gradeMap x y (f.strict a) :=
  strict_map ..

end Grade

theorem prodFits (f : SimpleScore L) (g : SimpleScore K) (hf : f.Grid s) (hg : g.Grid s) :
    Fits (fun a => (f.level a, g.level a)) s :=
  fun _ _ h h' => Prod.ext (hf h h') (hg h h')

def prod (g : SimpleScore K) : SimpleScore (L × K) where
  level a := (f.level a, g.level a)
  antitone _ _ h := ⟨f.antitone h,g.antitone h⟩
  exhaustive :=
    ((f.eventually_level_top.and g.eventually_level_top).mono fun _ h => Prod.ext h.1 h.2).exists
  separates :=
    ((f.eventually_level_bot.and g.eventually_level_bot).mono fun _ h => Prod.ext h.1 h.2).exists
  exists_fit := ⟨_,prodFits _ _ (f.grid_grid.mono Finset.subset_union_left)
    (g.grid_grid.mono Finset.subset_union_right)⟩

@[simp] theorem level_prod (g : SimpleScore K) (a) : (f.prod g).level a = (f.level a,g.level a) :=
  rfl

theorem Grid.prod {f : SimpleScore L} {g : SimpleScore K} (hf : f.Grid s) (hg : g.Grid s) :
    (f.prod g).Grid s := prodFits _ _ hf hg

instance : Min (SimpleScore L) := ⟨fun f g => (f.prod g).map (fun x => x.1 ⊓ x.2)
  ⟨fun _ _ h => inf_le_inf h.1 h.2,inf_idem _,inf_idem _⟩⟩

instance : Max (SimpleScore L) := ⟨fun f g => (f.prod g).map (fun x => x.1 ⊔ x.2)
  ⟨fun _ _ h => sup_le_sup h.1 h.2,sup_idem _,sup_idem _⟩⟩

instance : Lattice (SimpleScore L) :=
  level_injective.lattice level Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem level_inf (a) : (f ⊓ g).level a = f.level a ⊓ g.level a := rfl
@[simp] theorem level_sup (a) : (f ⊔ g).level a = f.level a ⊔ g.level a := rfl

@[simp] theorem strict_inf (a) : (f ⊓ g).strict a = f.strict a ⊓ g.strict a := by
  apply strict_eq
  filter_upwards [f.right a, g.right a] with _ hf hg using by simp [hf,hg]

@[simp] theorem strict_sup (a) : (f ⊔ g).strict a = f.strict a ⊔ g.strict a := by
  apply strict_eq
  filter_upwards [f.right a, g.right a] with _ hf hg using by simp [hf,hg]

@[simp] theorem op_inf : (f ⊓ g).op = f.op ⊔ g.op :=
  ext fun _ => by rw [level_op, strict_inf]; rfl

@[simp] theorem op_sup : (f ⊔ g).op = f.op ⊓ g.op :=
  ext fun _ => by rw [level_op, strict_sup]; rfl

@[simp] theorem shift_inf (c) : (f ⊓ g).shift c = f.shift c ⊓ g.shift c := rfl
@[simp] theorem shift_sup (c) : (f ⊔ g).shift c = f.shift c ⊔ g.shift c := rfl

@[simp] theorem scale_inf (c) : (f ⊓ g).scale c = f.scale c ⊓ g.scale c := by
  unfold scale
  split
  · rfl
  · rw [inf_idem]

@[simp] theorem scale_sup (c) : (f ⊔ g).scale c = f.scale c ⊔ g.scale c := by
  unfold scale
  split
  · rfl
  · rw [sup_idem]

theorem Grid.inf {f g : SimpleScore L} (hf : f.Grid s) (hg : g.Grid s) :
    (f ⊓ g).Grid s := (hf.prod hg).map ..

theorem Grid.sup {f g : SimpleScore L} (hf : f.Grid s) (hg : g.Grid s) :
    (f ⊔ g).Grid s := (hf.prod hg).map ..

section Atoms

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → L)

theorem fits_atoms :
    Fits (fun a => (s.filter (a ≤ w ·)).sup x) (s.image w) := by
  intro a b hab h
  refine congrArg (fun t => Finset.sup t x) ?_
  exact Finset.filter_congr fun i hi => ⟨h _ (Finset.mem_image_of_mem _ hi),hab.trans⟩

/-- Score generated by elements with weights. -/
def atoms (h : s.sup x = ⊤) : SimpleScore L where
  level a := (s.filter (a ≤ w ·)).sup x
  antitone _ _ hab := Finset.sup_mono fun i hi =>
    let ⟨hi,h'⟩ := Finset.mem_filter.mp hi
    Finset.mem_filter.mpr ⟨hi,hab.trans h'⟩
  exhaustive := by
    obtain ⟨a,ha⟩ := ((eventually_all_finset s).mpr fun i _ => eventually_le_atBot (w i)).exists
    exact ⟨a, by rwa [Finset.filter_true_of_mem ha]⟩
  separates := by
    obtain ⟨a,ha⟩ := ((eventually_all_finset s).mpr fun i _ => eventually_gt_atTop (w i)).exists
    exact ⟨a, bot_unique (Finset.sup_le fun i hi =>
      let ⟨hi,h'⟩ := Finset.mem_filter.mp hi
      ((ha i hi).not_ge h').elim)⟩
  exists_fit := ⟨_,fits_atoms ..⟩

variable (h : s.sup x = ⊤)

theorem level_atoms (a) :
    (atoms s w x h).level a = (s.filter (a ≤ w ·)).sup x := rfl

theorem grid_atoms : (atoms s w x h).Grid (s.image w) := fits_atoms ..

variable {s w x h}

theorem level_atoms_le_iff {y} :
    (atoms s w x h).level a ≤ y ↔ ∀ i ∈ s, a ≤ w i → x i ≤ y := by simp [level_atoms]

theorem le_level_atoms {i} (hi : i ∈ s) (hw : a ≤ w i) :
    x i ≤ (atoms s w x h).level a :=
  level_atoms_le_iff.mp le_rfl _ hi hw

theorem atoms_le_iff {g : SimpleScore L} :
    atoms s w x h ≤ g ↔ ∀ i ∈ s, x i ≤ g.level (w i) :=
  ⟨fun h' _ hi => (le_level_atoms hi le_rfl).trans (h' _),
    fun h' _ => level_atoms_le_iff.mpr fun _ hi hw => (h' _ hi).trans (g.antitone hw)⟩

theorem strict_atoms (a) :
    (atoms s w x h).strict a = (s.filter (a < w ·)).sup x := by
  refine le_antisymm ((strict_le_iff ..).mpr fun _ hb =>
    level_atoms_le_iff.mpr fun _ hi hw =>
      Finset.le_sup (Finset.mem_filter.mpr ⟨hi,hb.trans_le hw⟩))
    (Finset.sup_le fun i hi => ?_)
  obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hi
  exact (le_level_atoms hi le_rfl).trans (level_le_strict _ hw)

end Atoms

-- API adapted from [Score.Indicator](../Score/Indicator.lean).
theorem fits_ind (U : L) :
    Fits (fun t => if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥) {0,1} :=
  fun _ _ hab h => if_congr ⟨h 0 (by simp),hab.trans⟩ rfl
    (if_congr ⟨h 1 (by simp),hab.trans⟩ rfl rfl)

def ind (U : L) : SimpleScore L where
  level t := if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥
  antitone a b h := by
    dsimp
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
  exhaustive := ⟨0,_root_.ite_eq_left le_rfl⟩
  separates := ⟨2,by norm_num⟩
  exists_fit := ⟨_,fits_ind _⟩

theorem grid_ind (U : L) : (ind U).Grid {0,1} := fits_ind _

@[simp] theorem level_ind (U : L) (t) :
    (ind U).level t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥ := rfl

@[simp] theorem strict_ind (U : L) (t) :
    (ind U).strict t = if t < 0 then ⊤ else if t < 1 then U else ⊥ := by
  apply le_antisymm
  · refine (strict_le_iff ..).mpr fun b hb => ?_
    rw [level_ind]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
  · split
    · exact le_trans (by simp) ((ind U).level_le_strict ‹t < 0›)
    · split
      · exact le_trans (by norm_num) ((ind U).level_le_strict ‹t < 1›)
      exact bot_le

@[simp] theorem ind_top : ind (⊤ : L) = const 1 := ext fun t => by
  rw [level_ind, level_const]; split_ifs <;> first | rfl | linarith

@[simp] theorem ind_bot : ind (⊥ : L) = 0 := ext fun _ => by simp

@[gcongr] theorem ind_mono : Monotone (ind (L := L)) := fun _ _ h _ => by
  rw [level_ind, level_ind]; split_ifs; exacts [le_rfl, h, le_rfl]

@[simp] theorem ind_nonneg (U : L) : 0 ≤ ind U := by
  rw [←ind_bot]; exact ind_mono bot_le

@[simp] theorem ind_le_one (U : L) : ind U ≤ const 1 := by
  rw [←ind_top]; exact ind_mono le_top


@[simp] theorem ind_le_ind {U V : L} : ind U ≤ ind V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => ind_mono h⟩
  have := h 1
  norm_num at this
  exact this

theorem ind_injective : Function.Injective (ind (L := L)) :=
  fun _ _ h => le_antisymm (ind_le_ind.mp h.le) (ind_le_ind.mp h.ge)

@[simp] theorem ind_inj {U V : L} : ind U = ind V ↔ U = V :=
  ind_injective.eq_iff

theorem ind_le_iff (U : L) (f : SimpleScore L) :
    ind U ≤ f ↔ 0 ≤ f ∧ U ≤ f.level 1 := by
  constructor
  · intro h
    exact ⟨(ind_nonneg U).trans h, le_trans (by norm_num) (h 1)⟩
  · rintro ⟨h,hU⟩ t
    rw [level_ind]
    split
    · exact le_trans (by simp [*]) (h t)
    split
    · exact hU.trans (f.antitone ‹_›)
    exact bot_le

theorem le_ind_iff (f : SimpleScore L) (U : L) :
    f ≤ ind U ↔ f ≤ const 1 ∧ f.strict 0 ≤ U := by
  constructor
  · intro h
    exact ⟨h.trans (ind_le_one U), le_trans (strict_mono h _) (by simp)⟩
  · rintro ⟨h,hU⟩ t
    rw [level_ind]
    split
    · exact le_top
    split
    · exact (f.level_le_strict (lt_of_not_ge ‹_›)).trans hU
    exact le_trans (h t) (by simp [*])

theorem ind_inf (U V : L) : ind (U ⊓ V) = ind U ⊓ ind V :=
  ext fun _ => by simp only [level_inf, level_ind]; split_ifs <;> simp

theorem ind_sup (U V : L) : ind (U ⊔ V) = ind U ⊔ ind V :=
  ext fun _ => by simp only [level_sup, level_ind]; split_ifs <;> simp

@[simp] theorem map_ind (φ : L → K) (h : IsMap φ) (U : L) :
    (ind U).map φ h = ind (φ U) :=
  ext fun _ => by simp only [level_map, level_ind]; split_ifs <;> simp [h.bot,h.top]

@[simp] theorem grade_ind (a b : L) [Fact (a ≤ b)] (U : L) :
    (ind U).grade a b = ind (gradeMap a b U) := map_ind _ _ _

@[simp] theorem restrict_ind (U x : L) :
    (ind U).restrict x = ind (restrictMap x U) := map_ind _ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
