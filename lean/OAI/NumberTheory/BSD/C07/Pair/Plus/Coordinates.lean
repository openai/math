module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coupled
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep

/-!
# Coupled widths

Convert between fitted Board coordinates `a,c` and positive diagonal
coordinates of the combined scope. `IsTail` for a region in paired
coordinates.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)


namespace Coupled

variable {a b : κ → ℚ} {c d : η → ℚ}

def join (a : κ → ℚ) (c : η → ℚ) (x : J) : ℚ :=
  if h : x.val ∈ Y then a (C.view.e ⟨_,h⟩)
  else if g : x.val ∈ Z then c (C.z.symm ⟨_,g⟩)
  else 0

theorem join_mono (ha : a ≤ b) (hc : c ≤ d) : C.join a c ≤ C.join b d := by
  intro x
  unfold join
  split
  · exact ha _
  split
  · exact hc _
  exact le_rfl

variable {C}

namespace Valid

variable (h : C.Valid)

def yin : Y ↪ J :=
  ⟨fun y => ⟨y,h.parts.left y.property⟩, fun _ _ g => Subtype.ext (congrArg (fun x : J => x.val) g)⟩

def zin : Z ↪ J :=
  ⟨fun z => ⟨z,h.parts.right z.property⟩, fun _ _ g => Subtype.ext (congrArg (fun x : J => x.val) g)⟩

/-- Horizontal marker index. -/
def jin : η ↪ J := C.z.toEmbedding.trans h.zin

def vert (f : J → ℚ) : κ → ℚ := C.view.fill (f ∘ h.yin)
def horiz (f : J → ℚ) : η → ℚ := f ∘ h.jin

include h

theorem allDiv : AllDiv J := by
  intro x hx
  exact ((h.parts.mem x).mp hx).elim (fun hy => h.view.uni.2 hy) (fun hz => h.uni.2 hz)

theorem axes (x : J) : (∃ y, h.yin y = x) ∨ (∃ j, h.jin j = x) := by
  obtain hy|hz := (h.parts.mem x).mp x.property
  · exact .inl ⟨⟨_,hy⟩,rfl⟩
  · refine .inr ⟨C.z.symm ⟨_,hz⟩, ?_⟩
    change h.zin (C.z _) = _
    rw [Equiv.apply_symm_apply]
    rfl

theorem yin_jin (y : Y) (j : η) : h.yin y ≠ h.jin j := by
  intro eq
  have : y.val = (C.z j).val := congrArg Subtype.val eq
  exact Finset.disjoint_left.mp h.parts.disj y.property (this.symm ▸ (C.z j).property)

theorem join_yin (y : Y) :
    C.join a c (h.yin y) = a (C.view.e y) :=
  dite_eq_left y.property

theorem join_jin (j : η) : C.join a c (h.jin j) = c j := by
  have g : (h.jin j).val ∈ Z := (C.z j).property
  rw [join, dite_eq_right (Finset.disjoint_right.mp h.parts.disj g), dite_eq_left g]
  exact congrArg c (C.z.symm_apply_apply j)

theorem wt_eq_diagW : C.wt a c = diagW (C.join a c) := by
  unfold wt View.wt
  refine eq_diagW (FMat.In.add (FMat.In.diagW.mono h.parts.left)
    (FMat.In.diagW.mono h.parts.right)) ?_ ?_
  · intro x y ne
    rw [FMat.add_apply, diagW_off _ ne, diagW_off _ ne, add_zero]
  intro x
  rw [FMat.add_apply]
  obtain ⟨y,rfl⟩ | ⟨j,rfl⟩ := h.axes x
  · rw [join_yin]
    have g : (h.yin y).val ∉ Z := Finset.disjoint_left.mp h.parts.disj y.property
    rw [FMat.In.diagW.1 g, add_zero]
    exact diagW_self _ y
  · rw [join_jin]
    have g : (h.jin j).val ∉ Y := Finset.disjoint_right.mp h.parts.disj (C.z j).property
    rw [FMat.In.diagW.1 g, zero_add]
    change diagW _ (C.z j) (C.z j) = _
    rw [diagW_self, Function.comp_apply, Equiv.symm_apply_apply]

theorem good_wt : GoodWidthIn J (C.wt a c) := h.wt_eq_diagW.symm ▸ .diagW h.allDiv

theorem join_pos (hfit : C.Fit a c) (x : J) : 0 < C.join a c x := by
  obtain ⟨y,rfl⟩ | ⟨j,rfl⟩ := h.axes x
  · rw [join_yin]; exact hfit.vert.pos _
  · rw [join_jin]; exact hfit.horiz _

theorem pd (hfit : C.Fit a c) : (C.wt a c).PD J :=
  h.wt_eq_diagW.symm ▸ diagW_pd.mpr (h.join_pos hfit)

theorem diagonal_wt (hfit : C.Fit a c) : DiagonalWidth (C.wt a c) :=
  h.wt_eq_diagW.symm ▸ .diagW h.allDiv (fun i => (h.join_pos hfit i).le)

theorem vert_e (f) (y : Y) : h.vert f (C.view.e y) = f (h.yin y) :=
  C.view.fill_e _ _

theorem vert_frozen (f) {i} (hi : i ∉ Set.range C.view.e) :
    h.vert f i = C.view.a i :=
  C.view.fill_out _ hi

theorem vert_join (hf : C.Fit a c) : h.vert (C.join a c) = a :=
  (C.view.eq_fill (fun y => (h.join_yin y).symm) hf.vert.frozen).symm

theorem horiz_join : h.horiz (C.join a c) = c :=
  funext h.join_jin

theorem join_vert_horiz (f) : C.join (h.vert f) (h.horiz f) = f := by
  funext x
  obtain ⟨y,rfl⟩ | ⟨j,rfl⟩ := h.axes x
  · rw [join_yin, vert_e]
  · exact h.join_jin j

theorem wt_diag (f) : C.wt (h.vert f) (h.horiz f) = diagW f := by
  rw [h.wt_eq_diagW, join_vert_horiz]

theorem fit_diag {f} (hf : ∀ i, 0 < f i) : C.Fit (h.vert f) (h.horiz f) :=
  ⟨h.view.fit_fill (fun _ => hf _), fun _ => hf _⟩

theorem fit_diag_iff (f) : C.Fit (h.vert f) (h.horiz f) ↔ ∀ i, 0 < f i :=
  ⟨fun hh => by rw [← h.join_vert_horiz f]; exact h.join_pos hh, h.fit_diag⟩

theorem vert_mono : Monotone h.vert := by
  intro f g le i
  by_cases hi : i ∈ Set.range C.view.e
  · obtain ⟨y,rfl⟩ := hi
    rw [vert_e, vert_e]
    exact le _
  rw [vert_frozen _ _ hi, vert_frozen _ _ hi]

theorem horiz_mono : Monotone h.horiz := fun _ _ le _ => le _

theorem join_le_iff (h₁ : C.Fit a c) (h₂ : C.Fit b d) :
    C.join a c ≤ C.join b d ↔ a ≤ b ∧ c ≤ d := by
  refine ⟨fun le => ⟨?_, ?_⟩, fun le => C.join_mono le.1 le.2⟩
  · rw [← h.vert_join h₁, ← h.vert_join h₂]
    exact h.vert_mono le
  · simpa only [horiz_join] using h.horiz_mono le

theorem wt_le_iff (h₁ : C.Fit a c) (h₂ : C.Fit b d) :
    C.wt a c ≤ C.wt b d ↔ a ≤ b ∧ c ≤ d := by
  rw [h.wt_eq_diagW, h.wt_eq_diagW, diagW_le, h.join_le_iff h₁ h₂]

theorem wt_inj (h₁ : C.Fit a c) (h₂ : C.Fit b d) (e : C.wt a c = C.wt b d) :
    a = b ∧ c = d := by
  obtain ⟨e₁,e₂⟩ := (h.wt_le_iff h₁ h₂).mp e.le
  obtain ⟨e₃,e₄⟩ := (h.wt_le_iff h₂ h₁).mp e.ge
  exact ⟨e₁.antisymm e₃,e₂.antisymm e₄⟩

theorem join_step_y {y : Y} (e : AxisStep (C.view.e y) a b) :
    AxisStep (h.yin y) (C.join a c) (C.join b c) := by
  intro x ne
  obtain ⟨y',rfl⟩ | ⟨j,rfl⟩ := h.axes x
  · rw [join_yin, join_yin]
    exact e _ (C.view.e.injective.ne (ne_of_apply_ne _ ne))
  rw [join_jin, join_jin]

theorem join_step_z {j : η} (e : AxisStep j c d) :
    AxisStep (h.jin j) (C.join a c) (C.join a d) := by
  intro x ne
  obtain ⟨y,rfl⟩ | ⟨j',rfl⟩ := h.axes x
  · rw [join_yin, join_yin]
  rw [join_jin, join_jin]
  exact e _ (ne_of_apply_ne _ ne)

variable {f g : J → ℚ}

theorem step_y {y : Y} (e : AxisStep (h.yin y) f g) :
    AxisStep (C.view.e y) (h.vert f) (h.vert g) ∧ h.horiz f = h.horiz g := by
  refine ⟨fun i ne => ?_, funext (fun j => e _ (h.yin_jin y j).symm)⟩
  by_cases hi : i ∈ Set.range C.view.e
  · obtain ⟨y',rfl⟩ := hi
    rw [vert_e, vert_e]
    exact e _ (h.yin.injective.ne (ne_of_apply_ne _ ne))
  rw [vert_frozen _ _ hi, vert_frozen _ _ hi]

theorem step_z {j : η} (e : AxisStep (h.jin j) f g) :
    AxisStep j (h.horiz f) (h.horiz g) ∧ h.vert f = h.vert g :=
  ⟨e.comp h.jin.injective, congrArg C.view.fill (funext (fun y => e _ (h.yin_jin y j)))⟩

end Valid

variable (C)

theorem wt_y {y : Y} (e : AxisStep (C.view.e y) a b) :
    C.wt b c - C.wt a c = y.val.w (b (C.view.e y) - a (C.view.e y)) := by
  rw [wt, wt, add_sub_add_right_eq_sub]
  exact (e.comp C.view.e.injective).diagW_sub

theorem wt_z {j : η} (e : AxisStep j c d) :
    C.wt a d - C.wt a c = (C.z j).val.w (d j - c j) := by
  rw [wt, wt, add_sub_add_left_eq_sub,
      (e.comp_symm C.z).diagW_sub, Function.comp_apply, Function.comp_apply,
      Equiv.symm_apply_apply]

/-- A nonempty upper region of the fitted diagonal. -/
structure IsTail (p : (κ → ℚ) → (η → ℚ) → Prop) : Prop where
  nonempty : ∃ a c, p a c
  fit {a : κ → ℚ} {c : η → ℚ} : p a c → C.Fit a c
  upper {a b : κ → ℚ} {c d : η → ℚ} : p a c → C.Fit b d → a ≤ b → c ≤ d → p b d

variable {C}

theorem Valid.fit_isTail (h : C.Valid) : C.IsTail C.Fit where
  nonempty := ⟨_,_, h.fit_diag (f := 1) (fun _ => zero_lt_one)⟩
  fit := id
  upper _ f _ _ := f

theorem Fit.sup (h : C.Fit a c) (g : C.Fit b d) : C.Fit (a ⊔ b) (c ⊔ d) := by
  refine ⟨⟨fun i => (h.vert.pos i).trans_le le_sup_left, ?_⟩,
    fun j => (h.horiz j).trans_le le_sup_left⟩
  intro i hi
  rw [Pi.sup_apply, h.vert.frozen i hi, g.vert.frozen i hi, sup_idem]

namespace IsTail

variable {p q : (κ → ℚ) → (η → ℚ) → Prop}

theorem inter (hp : C.IsTail p) (hq : C.IsTail q) :
    C.IsTail (fun a c => p a c ∧ q a c) where
  nonempty := by
    obtain ⟨a,c,h⟩ := hp.nonempty
    obtain ⟨b,d,g⟩ := hq.nonempty
    have f := (hp.fit h).sup (hq.fit g)
    exact ⟨_,_,hp.upper h f le_sup_left le_sup_left,hq.upper g f le_sup_right le_sup_right⟩
  fit h := hp.fit h.1
  upper h f i j := ⟨hp.upper h.1 f i j,hq.upper h.2 f i j⟩

theorem exists_ge (hp : C.IsTail p) (hf : C.Fit a c) :
    ∃ b d, p b d ∧ a ≤ b ∧ c ≤ d := by
  obtain ⟨b,d,h⟩ := hp.nonempty
  exact ⟨_,_,hp.upper h (hf.sup (hp.fit h)) le_sup_right le_sup_right,
    le_sup_left, le_sup_left⟩

end IsTail

theorem Fit.isTail (hf : C.Fit a c) :
    C.IsTail (fun b d => C.Fit b d ∧ a ≤ b ∧ c ≤ d) where
  nonempty := ⟨_,_, hf, le_rfl, le_rfl⟩
  fit h := h.1
  upper h f i j := ⟨f,h.2.1.trans i,h.2.2.trans j⟩

def Valid.region (h : C.Valid) (p : (κ → ℚ) → (η → ℚ) → Prop) : Set (J → ℚ) :=
  {f | p (h.vert f) (h.horiz f)}

namespace IsTail

variable {p : (κ → ℚ) → (η → ℚ) → Prop}

theorem join_mem (hp : C.IsTail p) (h : C.Valid) (ha : p a c) :
    C.join a c ∈ h.region p := by
  simpa only [Valid.region, Set.mem_ofPred, h.vert_join (hp.fit ha), h.horiz_join]

theorem region_nonempty (hp : C.IsTail p) (h : C.Valid) : (h.region p).Nonempty := by
  obtain ⟨a,c,ha⟩ := hp.nonempty
  exact ⟨_, hp.join_mem h ha⟩

theorem region_pos (hp : C.IsTail p) {h : C.Valid} {f} (hf : f ∈ h.region p) :
    ∀ i, 0 < f i :=
  (h.fit_diag_iff f).mp (hp.fit hf)

theorem region_upper (hp : C.IsTail p) (h : C.Valid) : IsUpperSet (h.region p) := by
  intro f g le hf
  exact hp.upper hf (h.fit_diag (fun i => (hp.region_pos hf i).trans_le (le i)))
    (h.vert_mono le) (h.horiz_mono le)

end IsTail

variable {r : ℚ}

theorem Fit.update_y [DecidableEq κ] (hf : C.Fit a c) (y : Y) (hr : 0 < r) :
    C.Fit (Function.update a (C.view.e y) r) c :=
  ⟨hf.vert.update y hr,hf.horiz⟩

theorem Fit.update_z [DecidableEq η] (hf : C.Fit a c) (j : η) (hr : 0 < r) :
    C.Fit a (Function.update c j r) := by
  refine ⟨hf.vert,fun i => ?_⟩
  rw [Function.update_apply]
  split
  · exact hr
  exact hf.horiz i

variable (C)

theorem wt_update_y [DecidableEq κ] (y : Y) :
    C.wt (Function.update a (C.view.e y) r) c =
      C.wt a c + y.val.w (r - a (C.view.e y)) := by
  rw [← sub_eq_iff_eq_add', C.wt_y (y := y) AxisStep.update, Function.update_self]

theorem wt_update_z [DecidableEq η] (j : η) :
    C.wt a (Function.update c j r) =
      C.wt a c + (C.z j).val.w (r - c j) := by
  rw [← sub_eq_iff_eq_add', C.wt_z (j := j) AxisStep.update, Function.update_self]

end Coupled
end OAI.NumberTheory.BSD.C07
