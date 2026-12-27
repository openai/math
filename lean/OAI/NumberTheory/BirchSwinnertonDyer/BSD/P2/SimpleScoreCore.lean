module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore

/-!
Simple scores (finite-level flags), over arbitrary bounded lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Set Filter Topology



namespace SimpleScore

/-- A finite grid detects all jumps, with left-continuity. -/
def Fits {L : Type*} (u : ℝ → L) (s : Finset ℝ) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → (∀ c ∈ s, a ≤ c → b ≤ c) → u a = u b

end SimpleScore

structure SimpleScore (L : Type*) [Lattice L] [BoundedOrder L] where
  level : ℝ → L
  antitone : Antitone level
  exhaustive : ∃ a, level a = ⊤
  separates : ∃ a, level a = ⊥
  exists_fit : ∃ s, SimpleScore.Fits level s

namespace SimpleScore

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (f g : SimpleScore L) {a b : ℝ}
variable {s t : Finset ℝ}

theorem level_injective : Function.Injective (@level L _ _) := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

@[ext] theorem ext {f g : SimpleScore L} (h : ∀ a, f.level a = g.level a) : f = g :=
  level_injective (funext h)

instance : PartialOrder (SimpleScore L) := PartialOrder.lift level level_injective

theorem le_def : f ≤ g ↔ ∀ a, f.level a ≤ g.level a := Iff.rfl

@[gcongr] theorem level_mono' {f g : SimpleScore L} (h : f ≤ g) (hle : a ≤ b) :
    f.level b ≤ g.level a := (f.antitone hle).trans (h _)

/-- The same as `Fits f.level s`. -/
def Grid (s : Finset ℝ) : Prop := Fits f.level s

theorem exists_grid : ∃ s, f.Grid s := f.exists_fit

def grid : Finset ℝ := f.exists_fit.choose

theorem grid_grid : f.Grid f.grid := f.exists_fit.choose_spec

variable {f g} in
theorem Grid.mono (h : f.Grid s) (hst : s ⊆ t) : f.Grid t :=
  fun _ _ hab h' => h hab fun c hc => h' c (hst hc)

theorem eventually_level_top : ∀ᶠ a in atBot, f.level a = ⊤ := by
  obtain ⟨a, ha⟩ := f.exhaustive
  exact (eventually_le_atBot a).mono fun _ h => top_unique (ha.ge.trans (f.antitone h))

theorem eventually_level_bot : ∀ᶠ a in atTop, f.level a = ⊥ := by
  obtain ⟨a, ha⟩ := f.separates
  exact (eventually_ge_atTop a).mono fun _ h => bot_unique ((f.antitone h).trans ha.le)

theorem Grid.capture {f : SimpleScore L} (h : f.Grid s) (a) :
    f.level a = ⊥ ∨ ∃ b ∈ s, a ≤ b ∧ f.level a = f.level b := by
  by_cases ha : (s.filter (a ≤ ·)).Nonempty
  · obtain ⟨b, hb, hb'⟩ := Finset.exists_min_image _ id ha
    obtain ⟨hb, hab⟩ := Finset.mem_filter.mp hb
    exact Or.inr ⟨b, hb, hab, h hab fun c hc hac => hb' c (Finset.mem_filter.mpr ⟨hc,hac⟩)⟩
  · obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and f.eventually_level_bot).exists
    exact Or.inl ((h hb fun c hc hac =>
      (ha ⟨c, Finset.mem_filter.mpr ⟨hc,hac⟩⟩).elim).trans hb')

theorem finite_range : (range f.level).Finite := by
  apply ((f.grid.finite_toSet.image f.level).insert (⊥ : L)).subset
  rintro _ ⟨a,rfl⟩
  rcases f.grid_grid.capture a with h | ⟨b,hb,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨b,hb,h.symm⟩

theorem Grid.le_iff {f : SimpleScore L} (h : f.Grid s) {g : SimpleScore L} :
    f ≤ g ↔ ∀ a ∈ s, f.level a ≤ g.level a := by
  refine ⟨fun hfg _ _ => hfg _, fun hfg a => ?_⟩
  rcases h.capture a with ha | ⟨b,hb,hab,ha⟩
  · rw [ha]; exact bot_le
  · rw [ha]; exact (hfg b hb).trans (g.antitone hab)

theorem left (a) : ∀ᶠ b in 𝓝[<] a, f.level b = f.level a := by
  have h : ∀ᶠ b in 𝓝 a, ∀ c ∈ f.grid, b ≤ c → a ≤ c := (eventually_all_finset _).mpr fun c _ => by
    rcases le_or_gt a c with hac | hac
    · exact Eventually.of_forall fun _ _ => hac
    · exact (eventually_gt_nhds hac).mono fun _ h h' => (h.not_ge h').elim
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with b (hb : b < a) h
  exact f.grid_grid hb.le h

theorem eventually_right_of_grid (s : Finset ℝ) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, ∀ c ∈ s, a < c → b ≤ c :=
  (eventually_all_finset _).mpr fun c _ => by
    rcases le_or_gt c a with h | h
    · exact Eventually.of_forall fun _ h' => (h.not_gt h').elim
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h' _ => h'.le

theorem exists_right (a) : ∃ x, ∀ᶠ b in 𝓝[>] a, f.level b = x := by
  obtain ⟨c,h,hc : a < c⟩ :=
    ((eventually_right_of_grid f.grid a).and self_mem_nhdsWithin).exists
  refine ⟨f.level c, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hc] with b hb
  exact f.grid_grid hb.2 fun d hd hbd => h d hd (hb.1.trans_le hbd)

def strict (a : ℝ) := (f.exists_right a).choose

theorem right (a) : ∀ᶠ b in 𝓝[>] a, f.level b = f.strict a := (f.exists_right a).choose_spec

theorem strict_eq (a : ℝ) {x : L} (h : ∀ᶠ b in 𝓝[>] a, f.level b = x) : f.strict a = x := by
  obtain ⟨_,h₁,h₂⟩ := ((f.right a).and h).exists
  exact h₁.symm.trans h₂

theorem strict_le_iff (a) (x) : f.strict a ≤ x ↔ ∀ b, a < b → f.level b ≤ x := by
  constructor
  · intro h b hb
    obtain ⟨c,hc,hc'⟩ := ((f.right a).and (Ioc_mem_nhdsGT hb)).exists
    exact (f.antitone hc'.2).trans (hc.le.trans h)
  · intro h
    obtain ⟨b,hb,hb'⟩ := ((f.right a).and self_mem_nhdsWithin).exists
    exact hb.ge.trans (h b hb')

theorem level_le_strict (h : a < b) : f.level b ≤ f.strict a := (f.strict_le_iff ..).mp le_rfl b h

theorem strict_le_level (a) : f.strict a ≤ f.level a :=
  (f.strict_le_iff ..).mpr fun _ h => f.antitone h.le

theorem antitone_strict : Antitone f.strict :=
  fun _ _ h => (f.strict_le_iff ..).mpr fun _ h' => f.level_le_strict (h.trans_lt h')

theorem strict_mono {f g : SimpleScore L} (h : f ≤ g) (a) : f.strict a ≤ g.strict a :=
  (f.strict_le_iff ..).mpr fun _ h' => (h _).trans (g.level_le_strict h')

theorem le_iff_slack : f ≤ g ↔ ∀ a b, a < b → f.level b ≤ g.level a := by
  refine ⟨fun h _ _ h' => level_mono' h h'.le, fun h b => ?_⟩
  obtain ⟨a,ha,h'⟩ := ((g.left b).and self_mem_nhdsWithin).exists
  exact (h _ _ h').trans ha.le

theorem le_iff_strict : f ≤ g ↔ ∀ a, f.strict a ≤ g.strict a :=
  ⟨strict_mono, fun h => (le_iff_slack ..).mpr fun _ _ hab =>
    (f.level_le_strict hab).trans ((h _).trans (g.strict_le_level _))⟩

section Dual
open OrderDual

theorem Grid.strict {f : SimpleScore L} (hs : f.Grid s)
    (hab : a ≤ b) (h : ∀ c ∈ s, a < c → b < c) : f.strict a = f.strict b := by
  apply le_antisymm _ (f.antitone_strict hab)
  obtain ⟨d,hd,hbd,hds⟩ := ((f.right b).and
    ((eventually_mem_nhdsWithin).and (eventually_right_of_grid s b))).exists
  rw [← hd]
  apply (strict_le_iff ..).mpr
  intro e he
  rcases le_total d e with hde | hed
  · exact f.antitone hde
  · exact (hs hed fun c hc hec => hds c hc (h c hc (he.trans_le hec))).le

theorem Grid.opFits {f : SimpleScore L} (hs : f.Grid s) :
    Fits (fun a => toDual (f.strict (-a))) (s.image (-·)) :=
  fun _ _ hab h => congrArg toDual (hs.strict (neg_le_neg hab) fun c hc hbc =>
    neg_lt.mp <| not_le.mp fun hn => (neg_lt.mp hbc).not_ge
      (h (-c) (Finset.mem_image_of_mem _ hc) hn)).symm

def op : SimpleScore Lᵒᵈ where
  level a := toDual (f.strict (-a))
  antitone _ _ hab := f.antitone_strict (neg_le_neg hab)
  exhaustive := by
    obtain ⟨a,ha⟩ := f.separates
    use -a
    rw [neg_neg, bot_unique ((f.strict_le_level _).trans ha.le)]
    rfl
  separates := by
    obtain ⟨a,ha⟩ := f.exhaustive
    obtain ⟨b,hb⟩ := exists_lt a
    use -b
    rw [neg_neg, top_unique (ha.ge.trans (f.level_le_strict hb))]
    rfl
  exists_fit := ⟨_,f.grid_grid.opFits⟩

theorem Grid.op {f : SimpleScore L} (hs : f.Grid s) : f.op.Grid (s.image (-·)) := hs.opFits

@[simp] theorem level_op (a) : f.op.level a = toDual (f.strict (-a)) := rfl

@[simp] theorem strict_op (a) : f.op.strict a = toDual (f.level (-a)) := by
  obtain ⟨c,hc,hca⟩ := ((f.left (-a)).and self_mem_nhdsWithin).exists
  apply strict_eq
  filter_upwards [Ioc_mem_nhdsGT (lt_neg.mp (show c < -a from hca))] with b hb
  exact congrArg toDual (le_antisymm
    ((f.strict_le_level _).trans ((f.antitone (le_neg.mp hb.2)).trans hc.le))
    (f.level_le_strict (neg_lt_neg hb.1)))

-- Remaining operations closely parallel [FlagsCore](FlagsCore.lean).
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

theorem fits_const (c : ℝ) :
    Fits (fun a => if a ≤ c then (⊤ : L) else ⊥) {c} :=
  fun _ _ hab h => if_congr ⟨h c (by simp),hab.trans⟩ rfl rfl

def const (c : ℝ) : SimpleScore L where
  level a := if a ≤ c then ⊤ else ⊥
  antitone a b hab := by
    dsimp
    by_cases h : b ≤ c
    · rw [_root_.ite_eq_left h,_root_.ite_eq_left (hab.trans h)]
    · rw [_root_.ite_eq_right h]; exact bot_le
  exhaustive := ⟨c,_root_.ite_eq_left le_rfl⟩
  separates := (exists_gt c).imp fun _ h => _root_.ite_eq_right h.not_ge
  exists_fit := ⟨_,fits_const _⟩

theorem grid_const (c : ℝ) : (const c : SimpleScore L).Grid {c} := fits_const c

instance : Zero (SimpleScore L) := ⟨const 0⟩


@[simp] theorem level_const (c a) :
    (const c : SimpleScore L).level a = if a ≤ c then ⊤ else ⊥ := rfl

@[simp] theorem strict_const (c a) :
    (const c : SimpleScore L).strict a = if a < c then ⊤ else ⊥ := by
  by_cases h : a < c
  · rw [_root_.ite_eq_left h]
    apply top_unique
    simpa using level_le_strict (const c : SimpleScore L) h
  · rw [_root_.ite_eq_right h]
    exact bot_unique ((strict_le_iff ..).mpr fun _ hb =>
      (_root_.ite_eq_right ((not_lt.mp h).trans_lt hb).not_ge).le)

@[simp] theorem op_const (c) : (const c : SimpleScore L).op = const (-c) := by
  ext a
  simp only [level_op, strict_const, level_const, show a ≤ -c ↔ ¬-a < c by
    rw [not_lt, ← neg_le_neg_iff, neg_neg], ite_not]
  split <;> rfl

theorem zero_eq : (0 : SimpleScore L) = const 0 := rfl
@[simp] theorem level_zero (a) : (0 : SimpleScore L).level a = if a ≤ 0 then ⊤ else ⊥ := rfl
@[simp] theorem strict_zero (a) : (0 : SimpleScore L).strict a = if a < 0 then ⊤ else ⊥ :=
  strict_const ..
@[simp] theorem op_zero : (0 : SimpleScore L).op = 0 := by rw [zero_eq, zero_eq, op_const, neg_zero]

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

theorem Grid.relabelFits {f : SimpleScore L} (hs : f.Grid s) (e : ℝ ≃o ℝ) :
    Fits (fun a => f.level (e.symm a)) (s.image e) :=
  fun _ _ hab h => hs (e.symm.monotone hab) fun _ hc hac =>
    e.symm_apply_le.mpr (h _ (Finset.mem_image_of_mem _ hc) (e.symm_apply_le.mp hac))

/-- Apply an increasing bijection to the score values. -/
def relabel (e : ℝ ≃o ℝ) : SimpleScore L where
  level a := f.level (e.symm a)
  antitone := f.antitone.comp_monotone e.symm.monotone
  exhaustive := e.symm.surjective.exists.mp f.exhaustive
  separates := e.symm.surjective.exists.mp f.separates
  exists_fit := ⟨_,f.grid_grid.relabelFits _⟩

@[simp] theorem level_relabel (e : ℝ ≃o ℝ) (a) :
    (f.relabel e).level a = f.level (e.symm a) := rfl

@[simp] theorem strict_relabel (e : ℝ ≃o ℝ) (a) :
    (f.relabel e).strict a = f.strict (e.symm a) :=
  le_antisymm
    ((strict_le_iff ..).mpr fun _ hb => f.level_le_strict (e.symm.strictMono hb))
    ((strict_le_iff ..).mpr fun b hb => by
      simpa using (f.relabel e).level_le_strict (e.symm_apply_lt.mp hb))


@[simp] theorem relabel_const (e : ℝ ≃o ℝ) (c) :
    (const c : SimpleScore L).relabel e = const (e c) :=
  ext fun _ => by simp only [level_relabel, level_const, e.symm_apply_le]

@[simp] theorem relabel_le_relabel (e : ℝ ≃o ℝ) : f.relabel e ≤ g.relabel e ↔ f ≤ g := by
  symm
  rw [le_def]
  exact e.symm.surjective.forall

def shift (c : ℝ) := f.relabel (OrderIso.addRight c)

/-- Nonnegative scaling, clamped to zero with nonpositive factor. -/
def scale (c : ℝ) : SimpleScore L := if h : 0 < c then f.relabel (OrderIso.mulRight₀ c h) else 0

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

@[simp] theorem shift_const (c d) : (const d : SimpleScore L).shift c = const (d+c) :=
  relabel_const (OrderIso.addRight c) d

@[simp] theorem zero_shift (c) : (0:SimpleScore L).shift c = const c := by simp [zero_eq]

@[simp] theorem shift_zero : f.shift 0 = f := ext fun _ => by rw [level_shift, sub_zero]

@[simp] theorem shift_le_shift (c) : f.shift c ≤ g.shift c ↔ f ≤ g := relabel_le_relabel ..

theorem scale_const (h : 0 ≤ a) (d) : (const d : SimpleScore L).scale a = const (a*d) := by
  rcases h.eq_or_lt with rfl | h'
  · rw [scale_of_nonpos _ le_rfl, zero_eq, zero_mul]
  · rw [scale, _root_.dite_eq_left h', relabel_const, mul_comm]
    rfl

theorem scale_le_scale (h : 0 < a) : f.scale a ≤ g.scale a ↔ f ≤ g := by
  simp only [scale, _root_.dite_eq_left h, relabel_le_relabel]

@[gcongr]
theorem scale_mono {f g : SimpleScore L} (c) (h : f ≤ g) : f.scale c ≤ g.scale c := by
  rcases le_or_gt c 0 with h'|h'
  · rw [scale_of_nonpos _ h', scale_of_nonpos _ h']
  · exact (scale_le_scale _ _ h').mpr h

@[gcongr]
theorem shift_mono {f g : SimpleScore L} (h : f ≤ g) (hab : a ≤ b) :
    f.shift a ≤ g.shift b :=
  fun _ => by rw [level_shift, level_shift]; exact level_mono' h (sub_le_sub_left hab _)


@[simp] theorem scale_zero : f.scale 0 = 0 := scale_of_nonpos _ le_rfl

@[simp] theorem scale_one : f.scale 1 = f :=
  ext fun _ => by rw [level_scale _ zero_lt_one, div_one]

@[simp] theorem zero_scale (a) : (0 : SimpleScore L).scale a = 0 := by
  rcases le_total a 0 with h|h
  · exact scale_of_nonpos _ h
  · rw [zero_eq, scale_const h, mul_zero]

@[simp] theorem op_shift (c) : (f.shift c).op = f.op.shift (-c) := by
  exact ext fun a => by simp [sub_eq_add_neg, add_comm]

@[simp] theorem op_scale (c) : (f.scale c).op = f.op.scale c := by
  rcases le_or_gt c 0 with h|h
  · rw [scale_of_nonpos _ h, op_zero, scale_of_nonpos _ h]
  · exact ext fun a => by rw [level_op, strict_scale _ h, level_scale _ h, level_op, neg_div]

theorem bounded : ∃ a b, const a ≤ f ∧ f ≤ const b := by
  obtain ⟨a,ha⟩ := f.exhaustive
  obtain ⟨b,hb⟩ := f.separates
  exact ⟨a,b,(const_le_iff _).mpr ha,(le_const_iff _).mpr
    (bot_unique ((f.strict_le_level _).trans hb.le))⟩

variable {f}

theorem Grid.relabel (hs : f.Grid s) (e : ℝ ≃o ℝ) : (f.relabel e).Grid (s.image e) :=
  hs.relabelFits _

theorem Grid.shift (hs : f.Grid s) (c) : (f.shift c).Grid (s.image (· + c)) :=
  hs.relabel _

theorem Grid.scale (hs : f.Grid s) {c} (hc : 0 < c) : (f.scale c).Grid (s.image (· * c)) := by
  rw [SimpleScore.scale, _root_.dite_eq_left hc]
  exact hs.relabel _

end SimpleScore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
