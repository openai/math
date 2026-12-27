module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2

/-- All formal twists; a single group, nominal units, no families. -/
abbrev Form := Twist ℝ Pole Seam

variable {T : Theme} {s t : Finset ℝ} {x y z : ℝ}

/-- Edge active on these axes. -/
structure Live (s : Finset ℝ) (e : Edge ℝ) : Prop where
  tail : e.1 ∈ s
  head : e.2 ∈ s
  lt : e.1 < e.2

variable {e f : Edge ℝ}

lemma Live.mono (h : Live s e) (a : s ⊆ t) : Live t e :=
  ⟨a h.tail, a h.head, h.lt⟩

/-- Three axes. -/
structure Trine (s : Finset ℝ) (x y z : ℝ) : Prop where
  hx : x ∈ s
  hy : y ∈ s
  hz : z ∈ s
  xy : x < y
  yz : y < z

lemma Trine.left (h : Trine s x y z) : Live s (x,y) := ⟨h.hx,h.hy,h.xy⟩
lemma Trine.right (h : Trine s x y z) : Live s (y,z) := ⟨h.hy,h.hz,h.yz⟩
lemma Trine.long (h : Trine s x y z) : Live s (x,z) := ⟨h.hx,h.hz,h.xy.trans h.yz⟩
lemma Trine.mono (h : Trine s x y z) (a : s ⊆ t) : Trine t x y z :=
  ⟨a h.hx,a h.hy,a h.hz,h.xy,h.yz⟩

namespace Theme

variable (T)

/-- Window as Spoke. -/
def clock (e : Edge ℝ) : Spoke := fun _ => T.W e.1 e.2

lemma clock_valid (e : Edge ℝ) : (T.clock e).Valid := .const _

lemma clock_mass (e : Edge ℝ) : (T.clock e).mass = (T.W e.1 e.2).mass :=
  Spoke.mass_const _

lemma clock_seam (e : Edge ℝ) (z : TimeAxis) :
    (T.clock e).seam z = T.W e.1 e.2 z.t :=
  (T.clock_valid _).apply _

/-- Guard rule, ordered by edge. -/
inductive Guard (T : Theme) : Edge ℝ → Edge ℝ → Edge ℝ → Prop
  | horn {x y z : ℝ} (h : Trine T.all x y z) (g : T.Horn x y z) :
      Guard T (x,z) (y,z) (x,y)
  | span {x y z : ℝ} (h : Trine T.all x y z) (g : T.Span x y z) :
      Guard T (x,y) (y,z) (x,z)

open scoped Classical in
/-- Arithmetic scene. -/
def scene : Scene ℝ Form where
  cut e := if Live T.all e then
    seamCut e.1 e.2 ⟨(T.clock e).seam,(T.clock e).seam_nonneg⟩ else 0
  slice e n := if Live T.all e then
    seamCut e.1 e.2 ⟨(n:ℝ)⁻¹ • (T.clock e).seam,
      smul_nonneg (by positivity) (T.clock e).seam_nonneg⟩ else 0
  full e n hn := by
    split
    · apply Subtype.ext
      change n • Twist.pairHom e.1 e.2 ((n:ℝ)⁻¹ • (T.clock e).seam) =
        (Twist.pairHom e.1 e.2 (T.clock e).seam : Form)
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]
    · exact nsmul_zero _
  guard := T.Guard

variable {T}

lemma cut_live (h : Live T.all e) :
    (T.scene.cut e : Form) = Twist.pair e.1 e.2 (T.clock e).seam := by
  simp only [scene, _root_.ite_eq_left h]; rfl

lemma cut_dead (h : ¬ Live T.all e) : T.scene.cut e = 0 := _root_.ite_eq_right h

lemma slice_live (h : Live T.all e) (n) :
    (T.scene.slice e n : Form) = Twist.pair e.1 e.2 ((n:ℝ)⁻¹ • (T.clock e).seam) := by
  simp only [scene, _root_.ite_eq_left h]; rfl

lemma slice_dead (h : ¬ Live T.all e) (n) : T.scene.slice e n = 0 := _root_.ite_eq_right h

variable (T)

lemma pos_guard (hx : x ∈ T.posLists) (hy : y ∈ T.posLists) (hz : z ∈ T.posLists)
    (xy : x < y) (yz : y < z) :
    T.scene.guard (x,z) (y,z) (x,y) :=
  Guard.horn ⟨T.pos_all hx, T.pos_all hy, T.pos_all hz, xy,yz⟩ (T.good.pos hx hy hz xy yz)

lemma neg_guard (hx : x ∈ T.A) (hy : y ∈ T.A) (hz : z ∈ T.A)
    (xy : x < y) (yz : y < z) :
    T.scene.guard (x,z) (y,z) (x,y) :=
  Guard.horn ⟨T.A_all hx, T.A_all hy, T.A_all hz, xy,yz⟩ (T.good.neg hx hy hz xy yz)

lemma lla (hx : x ∈ T.L) (hy : y ∈ T.L) (xy : x < y) (hz : z ∈ T.A) :
    T.scene.guard (x,z) (y,z) (x,y) :=
  Guard.horn ⟨T.L_all hx, T.L_all hy, T.A_all hz, xy,T.trio.la hy hz⟩
    (T.good.left.left hx hy xy hz)

lemma laa (hy : y ∈ T.A) (hz : z ∈ T.A) (yz : y < z) (hx : x ∈ T.L) :
    T.scene.guard (x,y) (y,z) (x,z) :=
  Guard.span ⟨T.L_all hx, T.A_all hy, T.A_all hz, T.trio.la hx hy,yz⟩
    (T.good.left.right hx hy hz yz)

lemma aab (hx : x ∈ T.A) (hy : y ∈ T.A) (xy : x < y) (hz : z ∈ T.B) :
    T.scene.guard (x,z) (y,z) (x,y) :=
  Guard.horn ⟨T.A_all hx, T.A_all hy, T.B_all hz, xy,T.trio.ab hy hz⟩
    (T.good.right.left hx hy xy hz)

lemma abb (hy : y ∈ T.B) (hz : z ∈ T.B) (yz : y < z) (hx : x ∈ T.A) :
    T.scene.guard (x,y) (y,z) (x,z) :=
  Guard.span ⟨T.A_all hx, T.B_all hy, T.B_all hz, T.trio.ab hx hy,yz⟩
    (T.good.right.right hx hy hz yz)

lemma lab (hx : x ∈ T.L) (hy : y ∈ T.A) (hz : z ∈ T.B) :
    T.scene.guard (x,y) (y,z) (x,z) :=
  Guard.span ⟨T.L_all hx,T.A_all hy,T.B_all hz,T.trio.la hx hy,T.trio.ab hy hz⟩
    (T.good.joint hx hy hz)

end Theme

/-- Axis inclusion. -/
def enter (s : Finset ℝ) : s ↪ ℝ := .subtype _

lemma mem_range_enter : x ∈ Set.range (enter s) ↔ x ∈ s :=
  ⟨by rintro ⟨⟨_,h⟩,rfl⟩; exact h, fun h => ⟨⟨_,h⟩,rfl⟩⟩

/-- Crop, i.e. projection onto internal twists, then extending by zero. -/
def crop (s : Finset ℝ) : Form →+o Form :=
  (Twist.extendHom (enter s)).comp (Twist.restrictHom (enter s))

variable (d : Form)

lemma crop_def (s) : crop s d = (d.restrict (enter s)).extend (enter s) := rfl

lemma crop_restrict (s) :
    (crop s d).restrict (enter s) = d.restrict (enter s) :=
  Twist.restrict_extend ..

lemma crop_pole :
    (crop s d).pole x = if x ∈ s then d.pole x else 0 := by
  split
  · next h =>
    obtain ⟨i,rfl⟩ := mem_range_enter.mpr h
    simp [crop_def]
  · next h => exact Twist.pole_extend_outside _ _ (mt mem_range_enter.mp h)

lemma crop_seam :
    (crop s d).seam x y = if x ∈ s ∧ y ∈ s then d.seam x y else 0 := by
  split
  · next h =>
    obtain ⟨i,rfl⟩ := mem_range_enter.mpr h.1
    obtain ⟨j,rfl⟩ := mem_range_enter.mpr h.2
    simp [crop_def]
  · next h =>
    rcases not_and_or.mp h with hx|hy
    · exact SeamTuple.extend_eq_zero_left _ _ (mt mem_range_enter.mp hx) y
    · exact SeamTuple.extend_eq_zero_right _ _ x (mt mem_range_enter.mp hy)

lemma form_ext {a b : Form} (p : ∀ x, a.pole x = b.pole x)
    (h : ∀ x y, a.seam x y = b.seam x y) : a = b :=
  Twist.ext (funext p) (SeamTuple.ext (funext fun x => funext (h x)))

lemma crop_crop (s t) : crop s (crop t d) = crop (s ∩ t) d := by
  apply form_ext
  · intro; simp [crop_pole,ite_and]
  · intro x y
    simp only [crop_seam,Finset.mem_inter]
    simp only [ite_and]; by_cases h : y ∈ s <;> simp [h]

lemma crop_sub (a : s ⊆ t) : crop s (crop t d) = crop s d := by
  rw [crop_crop, Finset.inter_eq_left.mpr a]

lemma crop_super (a : s ⊆ t) : crop t (crop s d) = crop s d := by
  rw [crop_crop, Finset.inter_eq_right.mpr a]

lemma crop_empty : crop ∅ d = 0 := by
  apply form_ext <;> simp [crop_pole,crop_seam]

lemma crop_disjoint (q : Disjoint s t) : crop s (crop t d) = 0 := by
  rw [crop_crop, Finset.disjoint_iff_inter_eq_empty.mp q, crop_empty]

lemma crop_of_support (a : d.support ⊆ ↑s) : crop s d = d :=
  Twist.extend_restrict _ (fun _ h => mem_range_enter.mpr (a h))

lemma crop_unary (hx : x ∈ s) (p) : crop s (Twist.unary x p) = Twist.unary x p :=
  crop_of_support _ ((Twist.support_unary ..).trans (by simpa))

lemma crop_unary_zero (hx : x ∉ s) (p) : crop s (Twist.unary x p) = 0 := by
  rw [crop_def, Twist.restrict_unary_outside _ _ (mt mem_range_enter.mp hx), Twist.extend_zero]

lemma crop_pair (hx : x ∈ s) (hy : y ∈ s) (p) :
    crop s (Twist.pair x y p) = Twist.pair x y p :=
  crop_of_support _ ((Twist.support_pair ..).trans (by simp [Set.insert_subset_iff,hx,hy]))

lemma crop_pair_zero (h : x ∉ s ∨ y ∉ s) (p) : crop s (Twist.pair x y p) = 0 := by
  rw [crop_def, Twist.restrict_pair_outside, Twist.extend_zero]
  simpa only [mem_range_enter]

lemma crop_cut (T : Theme) (hx : x ∈ s) (hy : y ∈ s) :
    crop s (T.scene.cut (x,y)) = (T.scene.cut (x,y) : Form) := by
  by_cases h : Live T.all (x,y)
  · rw [Theme.cut_live h, crop_pair hx hy]
  · rw [Theme.cut_dead h]; exact map_zero _

lemma crop_cut_zero (T : Theme) (a : x ∉ s ∨ y ∉ s) :
    crop s (T.scene.cut (x,y)) = 0 := by
  by_cases h : Live T.all (x,y)
  · rw [Theme.cut_live h, crop_pair_zero a]
  · rw [Theme.cut_dead h]; exact map_zero _

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
