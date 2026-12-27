module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeIntervals


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

structure Score (L : Type*) [CompleteLattice L] where
  level : ℝ → L
  left (a : ℝ) : level a = ⨅ b < a, level b
  exhaustive : ⨆ a, level a = ⊤
  separates : ⨅ a, level a = ⊥

namespace Score

variable {L : Type*} [CompleteLattice L]
variable (f g : Score L) {a b : ℝ}

theorem level_injective : Function.Injective (@level L _) := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

@[ext] theorem ext {f g : Score L} (h : ∀ a, f.level a = g.level a) : f = g :=
  level_injective (funext h)

instance : PartialOrder (Score L) := PartialOrder.lift level level_injective

theorem le_def : f ≤ g ↔ ∀ a, f.level a ≤ g.level a := Iff.rfl

def strict (a : ℝ) := ⨆ b > a, f.level b

theorem antitone : Antitone f.level := by
  intro a b h
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  · rw [f.left b]
    exact iInf₂_le a hl


theorem antitone_strict : Antitone f.strict :=
  fun _ _ h => iSup₂_mono' fun b hb => ⟨b,h.trans_lt hb,le_rfl⟩

theorem level_le_strict (h : a < b) : f.level b ≤ f.strict a := by
  exact le_iSup₂ (f := fun c (_ : c > a) => f.level c) b h

theorem strict_le_level (a) : f.strict a ≤ f.level a :=
  iSup₂_le fun _ h => f.antitone (le_of_lt h)

theorem right (a) : f.strict a = ⨆ b > a, f.strict b :=
  le_antisymm
    (iSup₂_mono' fun _ h =>
      let ⟨c,h₁,h₂⟩ := exists_between h
      ⟨c,h₁,f.level_le_strict h₂⟩)
    (iSup₂_le fun _ h => f.antitone_strict (le_of_lt h))

theorem level_eq_iInf_strict (a) : f.level a = ⨅ b < a, f.strict b := by
  refine le_antisymm (le_iInf₂ fun _ => f.level_le_strict) ?_
  rw [f.left a]
  exact iInf₂_mono fun _ _ => f.strict_le_level _

theorem exhaustive_strict : ⨆ a, f.strict a = ⊤ := by
  apply top_unique
  rw [← f.exhaustive]
  exact iSup_mono' fun a =>
    let ⟨b,h⟩ := exists_lt a
    ⟨b,f.level_le_strict h⟩

theorem separates_strict : ⨅ a, f.strict a = ⊥ := by
  apply bot_unique
  rw [← f.separates]
  exact iInf_mono f.strict_le_level

@[gcongr] theorem level_mono' {f g : Score L} (h : f ≤ g) (hle : a ≤ b) :
    f.level b ≤ g.level a := (f.antitone hle).trans (h _)


theorem strict_mono {f g : Score L} (h : f ≤ g) (a) :
    f.strict a ≤ g.strict a := iSup₂_mono fun _ _ => h _

@[gcongr] theorem strict_mono' {f g : Score L} (h : f ≤ g) (hle : a ≤ b) :
    f.strict b ≤ g.strict a := (f.antitone_strict hle).trans (strict_mono h _)

theorem le_iff_strict : f ≤ g ↔ ∀ a, f.strict a ≤ g.strict a := by
  refine ⟨strict_mono, fun h a => ?_⟩
  rw [level_eq_iInf_strict, level_eq_iInf_strict]
  exact iInf₂_mono fun _ _ => h _

theorem ext_strict {f g : Score L} (h : ∀ a, f.strict a = g.strict a) : f = g := by
  ext a
  rw [level_eq_iInf_strict, level_eq_iInf_strict, funext h]

theorem le_iff_slack : f ≤ g ↔ ∀ a b, a < b → f.level b ≤ g.level a := by
  refine ⟨fun h _ _ h' => level_mono' h h'.le, fun h b => ?_⟩
  rw [g.left]
  exact le_iInf₂ fun a => h a b

/-- Left-regularization of an antitone family. -/
def ofAnti (u : ℝ → L) (hu : Antitone u)
    (h₁ : ⨆ a, u a = ⊤) (h₂ : ⨅ a, u a = ⊥) : Score L where
  level a := ⨅ b < a, u b
  left a := by
    apply le_antisymm
    · exact le_iInf₂ fun _ h => le_iInf₂ fun c hc => iInf₂_le (f := fun d (_ : d < a) => u d) c (hc.trans h)

    · refine iInf₂_mono' fun b hb => ?_
      obtain ⟨c,hc,hc'⟩ := exists_between hb
      exact ⟨c,hc',iInf₂_le b hc⟩
  exhaustive := by
    apply top_unique
    rw [← h₁]
    exact iSup_mono fun a => le_iInf₂ fun b h => hu h.le
  separates := by
    apply bot_unique
    rw [← h₂]
    exact iInf_mono' fun b =>
      let ⟨a,ha⟩ := exists_gt b
      ⟨a,iInf₂_le b ha⟩

theorem strict_ofAnti (u : ℝ → L) (hu h₁ h₂ a) :
    (ofAnti u hu h₁ h₂).strict a = ⨆ b > a, u b := by
  unfold strict ofAnti
  dsimp
  exact le_antisymm
    (iSup₂_mono' fun b hb =>
      let ⟨c,hc,hc'⟩ := exists_between hb
      ⟨c,hc,iInf₂_le c hc'⟩)
    (iSup₂_mono fun _ _ => le_iInf₂ fun _ h => hu h.le)

section Dual
open OrderDual

def op : Score Lᵒᵈ where
  level a := toDual (f.strict (-a))
  left a := by
    change f.strict (-a) = ⨆ b < a, f.strict (-b)
    rw [f.right]
    exact le_antisymm
      (iSup₂_mono' fun b hb => ⟨-b,neg_lt.mp hb,by rw [neg_neg]⟩)
      (iSup₂_mono' fun b hb => ⟨-b,neg_lt_neg hb,le_rfl⟩)
  exhaustive := by
    change ⨅ a, f.strict (-a) = ⊥
    rw [neg_surjective.iInf_comp, separates_strict]
  separates := by
    change ⨆ a, f.strict (-a) = ⊤
    rw [neg_surjective.iSup_comp, exhaustive_strict]


@[simp] theorem level_op (a) : f.op.level a = toDual (f.strict (-a)) := rfl

@[simp] theorem strict_op (a) : f.op.strict a = toDual (f.level (-a)) := by
  change (⨅ b > a, f.strict (-b)) = f.level (-a)
  rw [level_eq_iInf_strict]
  exact le_antisymm
    (iInf₂_mono' fun b hb => ⟨-b,lt_neg.mp hb,by rw [neg_neg]⟩)
    (iInf₂_mono' fun b hb => ⟨-b,neg_lt_neg hb,le_rfl⟩)

@[simp] theorem op_op : f.op.op = f := by
  apply ext
  intro a
  rw [level_op, strict_op, neg_neg]
  rfl

@[simp] theorem op_le_op : f.op ≤ g.op ↔ g ≤ f := by
  rw [le_iff_strict g]
  change (∀ a, g.strict (-a) ≤ f.strict (-a)) ↔ _
  symm
  exact neg_surjective.forall

end Dual

def const (c : ℝ) : Score L where
  level a := if a ≤ c then ⊤ else ⊥
  left a := by
    by_cases h : a ≤ c
    · rw [_root_.ite_eq_left h]
      exact top_unique (le_iInf₂ fun b hb => (_root_.ite_eq_left (hb.le.trans h)).ge) |>.symm
    rw [_root_.ite_eq_right h]
    obtain ⟨b,hb,hb'⟩ := exists_between (not_le.mp h)
    symm
    apply bot_unique
    exact iInf₂_le_of_le b hb' (_root_.ite_eq_right (not_le.mpr hb)).le
  exhaustive := top_unique (le_iSup_of_le c (_root_.ite_eq_left le_rfl).ge)
  separates := by
    obtain ⟨a,ha⟩ := exists_gt c
    exact bot_unique (iInf_le_of_le a (_root_.ite_eq_right (not_le.mpr ha)).le)

instance : Zero (Score L) := ⟨const 0⟩


@[simp] theorem level_const (c a) :
    (const c : Score L).level a = if a ≤ c then ⊤ else ⊥ := rfl

@[simp] theorem strict_const (c a) :
    (const c : Score L).strict a = if a < c then ⊤ else ⊥ := by
  by_cases h : a < c
  · rw [_root_.ite_eq_left h]
    exact top_unique (le_iSup₂_of_le c h (_root_.ite_eq_left le_rfl).ge)
  · rw [_root_.ite_eq_right h]
    exact bot_unique (iSup₂_le fun b hb => (_root_.ite_eq_right (not_le.mpr
      ((not_lt.mp h).trans_lt hb))).le)

@[simp] theorem op_const (c) : (const c : Score L).op = const (-c) := by
  ext a
  simp only [level_op, strict_const, level_const, show a ≤ -c ↔ ¬-a < c by
    rw [not_lt, ← neg_le_neg_iff, neg_neg], ite_not]
  split <;> rfl

theorem zero_eq : (0 : Score L) = const 0 := rfl
@[simp] theorem level_zero (a) : (0 : Score L).level a = if a ≤ 0 then ⊤ else ⊥ := rfl
@[simp] theorem strict_zero (a) : (0 : Score L).strict a = if a < 0 then ⊤ else ⊥ :=
  strict_const ..
@[simp] theorem op_zero : (0 : Score L).op = 0 := by rw [zero_eq, zero_eq, op_const, neg_zero]

theorem const_le_iff : const a ≤ f ↔ f.level a = ⊤ := by
  constructor
  · intro h
    exact top_unique (by simpa using h a)
  · intro h b
    rw [level_const]
    split
    · exact le_trans h.ge (f.antitone ‹_›)
    · exact bot_le


theorem le_const_iff : f ≤ const a ↔ f.strict a = ⊥ := by
  rw [← op_le_op, op_const, const_le_iff, level_op, neg_neg]; rfl

@[gcongr] theorem const_mono : Monotone (const (L := L)) :=
  fun _ _ h => (const_le_iff _).mpr (_root_.ite_eq_left h)

/-- Apply an increasing bijection to the score values. -/
def relabel (e : ℝ ≃o ℝ) : Score L where
  level a := f.level (e.symm a)
  left a := by
    rw [f.left]
    exact le_antisymm
      (iInf₂_mono' fun b hb => ⟨_,e.symm.lt_iff_lt.mpr hb,le_rfl⟩)
      (iInf₂_mono' fun b hb => ⟨e b,e.lt_symm_apply.mp hb,by rw [e.symm_apply_apply]⟩)
  exhaustive := (e.symm.surjective.iSup_comp _).trans f.exhaustive
  separates := (e.symm.surjective.iInf_comp _).trans f.separates

@[simp] theorem level_relabel (e : ℝ ≃o ℝ) (a) :
    (f.relabel e).level a = f.level (e.symm a) := rfl

@[simp] theorem strict_relabel (e : ℝ ≃o ℝ) (a) :
    (f.relabel e).strict a = f.strict (e.symm a) :=
  le_antisymm
    (iSup₂_mono' fun b hb => ⟨_,e.symm.lt_iff_lt.mpr hb,le_rfl⟩)
    (iSup₂_mono' fun b hb => ⟨e b,e.symm_apply_lt.mp hb,by simp⟩)


@[simp] theorem relabel_const (e : ℝ ≃o ℝ) (c) :
    (const c : Score L).relabel e = const (e c) :=
  ext fun _ => by simp only [level_relabel, level_const, e.symm_apply_le]

@[simp] theorem relabel_le_relabel (e : ℝ ≃o ℝ) : f.relabel e ≤ g.relabel e ↔ f ≤ g := by
  symm
  rw [le_def]
  exact e.symm.surjective.forall

def shift (c : ℝ) := f.relabel (OrderIso.addRight c)

/-- Nonnegative scaling, clamped to zero with nonpositive factor. -/
def scale (c : ℝ) : Score L := if h : 0 < c then f.relabel (OrderIso.mulRight₀ c h) else 0

@[simp] theorem level_shift (c a) : (f.shift c).level a = f.level (a-c) := rfl
@[simp] theorem strict_shift (c a) : (f.shift c).strict a = f.strict (a-c) :=
  strict_relabel f (OrderIso.addRight c) a

theorem scale_of_nonpos (h : a ≤ 0) : f.scale a = 0 := _root_.dite_eq_right (not_lt.mpr h)

theorem level_scale (h : 0 < a) (t) : (f.scale a).level t = f.level (t/a) := by
  rw [scale, _root_.dite_eq_left h, level_relabel, div_eq_mul_inv]
  rfl

theorem strict_scale (h : 0 < a) (t) : (f.scale a).strict t = f.strict (t/a) := by
  rw [scale, _root_.dite_eq_left h, strict_relabel, div_eq_mul_inv]
  rfl

def Bounded : Prop := ∃ a b, const a ≤ f ∧ f ≤ const b


@[simp] theorem shift_const (c d) : (const d : Score L).shift c = const (d+c) :=
  relabel_const (OrderIso.addRight c) d

@[simp] theorem zero_shift (c) : (0:Score L).shift c = const c := by simp [zero_eq]

@[simp] theorem shift_zero : f.shift 0 = f := ext fun _ => by rw [level_shift, sub_zero]

@[simp] theorem shift_le_shift (c) : f.shift c ≤ g.shift c ↔ f ≤ g := relabel_le_relabel ..

theorem scale_const (h : 0 ≤ a) (d) : (const d : Score L).scale a = const (a*d) := by
  rcases h.eq_or_lt with rfl | h'
  · rw [scale_of_nonpos _ le_rfl, zero_eq, zero_mul]
  · rw [scale, _root_.dite_eq_left h', relabel_const, mul_comm]
    rfl

theorem scale_le_scale (h : 0 < a) : f.scale a ≤ g.scale a ↔ f ≤ g := by
  simp only [scale, _root_.dite_eq_left h, relabel_le_relabel]

@[gcongr]
theorem scale_mono {f g : Score L} (c) (h : f ≤ g) : f.scale c ≤ g.scale c := by
  rcases le_or_gt c 0 with h'|h'
  · rw [scale_of_nonpos _ h', scale_of_nonpos _ h']
  · exact (scale_le_scale _ _ h').mpr h

@[gcongr]
theorem shift_mono {f g : Score L} (h : f ≤ g) (hab : a ≤ b) :
    f.shift a ≤ g.shift b :=
  fun _ => by rw [level_shift, level_shift]; exact level_mono' h (sub_le_sub_left hab _)


@[simp] theorem scale_zero : f.scale 0 = 0 := scale_of_nonpos _ le_rfl

@[simp] theorem scale_one : f.scale 1 = f :=
  ext fun _ => by rw [level_scale _ zero_lt_one, div_one]

@[simp] theorem zero_scale (a) : (0 : Score L).scale a = 0 := by
  rcases le_total a 0 with h|h
  · exact scale_of_nonpos _ h
  · rw [zero_eq, scale_const h, mul_zero]

@[simp] theorem op_shift (c) : (f.shift c).op = f.op.shift (-c) := by
  exact ext fun a => by simp [sub_eq_add_neg, add_comm]

@[simp] theorem op_scale (c) : (f.scale c).op = f.op.scale c := by
  rcases le_or_gt c 0 with h|h
  · rw [scale_of_nonpos _ h, op_zero, scale_of_nonpos _ h]
  · exact ext fun a => by rw [level_op, strict_scale _ h, level_scale _ h, level_op, neg_div]

namespace Bounded

variable {f g}

@[simp] theorem const (c) : Bounded (Score.const c : Score L) :=
  ⟨c,c,le_rfl,le_rfl⟩
@[simp] theorem zero : Bounded (0 : Score L) := const _

theorem relabel (hf : f.Bounded) (e : ℝ ≃o ℝ) : (f.relabel e).Bounded := by
  obtain ⟨a,b,h₁,h₂⟩ := hf
  exact ⟨e a, e b, by simp only [← relabel_const, relabel_le_relabel]; exact ⟨h₁,h₂⟩⟩


theorem shift (hf : f.Bounded) (c) : (f.shift c).Bounded := hf.relabel _

theorem scale (hf : f.Bounded) (c) : (f.scale c).Bounded := by
  unfold Score.scale
  split
  · exact hf.relabel _
  · exact zero

theorem op (hf : f.Bounded) : f.op.Bounded := by
  obtain ⟨a,b,h₁,h₂⟩ := hf
  refine ⟨-b,-a,?_,?_⟩
  · rwa [← op_const, op_le_op]
  · rwa [← op_const, op_le_op]

end Bounded

end Score
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
