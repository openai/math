module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Wall
public import OAI.NumberTheory.BSD.C04.Face.Cap

/-!
# Two-color faces

A double face is one face (independent set of walls, with thickness functions)
in each color. As for single faces, a morphism `f ≤ g` means that g extends f
and/or **thins** its thicknesses. The capacity is the product of the two capacities.

Some proofs adapted from `OAI.NumberTheory.BSD.C04.Face.Basic` (same statements for single faces).
See also `Pair.FaceLift` for lifting along rational embeddings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

abbrev DFace (ι : Bool → Type) := ∀ b, Face (ι b) ℝ

namespace DFace

variable {ι : Bool → Type} {f g k : DFace ι} {w v : DWall ι}

def dim (f : DFace ι) : ℕ := (f false).dim + (f true).dim

/-- Faces of dimension 0. -/
abbrev Point (f : DFace ι) : Prop := f.dim = 0

/-- Faces of dimension 1. -/
abbrev Curve (f : DFace ι) : Prop := f.dim = 1

/-- Point and curve faces. -/
abbrev Tiny (f : DFace ι) : Prop := f.dim ≤ 1

theorem Point.tiny (h : f.Point) : f.Tiny := h.le.trans (Nat.zero_le _)

theorem Curve.tiny (h : f.Curve) : f.Tiny := h.le

theorem tiny_iff : f.Tiny ↔ f.Point ∨ f.Curve := by
  unfold Tiny Point Curve; omega

theorem point_iff : f.Point ↔ ∀ b, (f b).dim = 0 := by simp [Point, dim]

def pair (F : Face (ι false) ℝ) (G : Face (ι true) ℝ) : DFace ι := dpair F G

@[simp] theorem pair_false (F : Face (ι false) ℝ) (G : Face (ι true) ℝ) :
    pair (ι := ι) F G false = F := rfl

@[simp] theorem pair_true (F : Face (ι false) ℝ) (G : Face (ι true) ℝ) :
    pair (ι := ι) F G true = G := rfl

theorem dim_anti (h : f ≤ g) : g.dim ≤ f.dim :=
  add_le_add (Face.dim_anti (h false)) (Face.dim_anti (h true))

theorem Point.mono (hf : f.Point) (h : f ≤ g) : g.Point :=
  Nat.eq_zero_of_le_zero ((dim_anti h).trans hf.le)

theorem Tiny.mono (hf : f.Tiny) (h : f ≤ g) : g.Tiny :=
  (dim_anti h).trans hf

section Thick

def thick (f : DFace ι) (w : DWall ι) : ℝ := (f w.1).thick w.2

@[simp] theorem thick_mk (f : DFace ι) (b) (u : Wall (ι b)) :
    f.thick ⟨b, u⟩ = (f b).thick u := rfl

theorem nonneg (f : DFace ι) (w) : 0 ≤ f.thick w := (f _).nonneg _

theorem ext (h : ∀ w, f.thick w = g.thick w) : f = g :=
  funext fun b => Face.ext fun u => h ⟨b, u⟩

/-- Support as a finite set of walls. -/
def support (f : DFace ι) : Finset (DWall ι) :=
  (Finset.univ.sigma (fun b => (f b).support)).map
    ⟨fun w => ⟨w.1, w.2⟩, Function.LeftInverse.injective
      (g := fun w => ⟨w.1, w.2⟩) (fun _ => rfl)⟩

@[simp] theorem mk_mem_support {b} {u : Wall (ι b)} :
    DWall.mk b u ∈ f.support ↔ u ∈ (f b).support := by
  rw [support, Finset.mem_map]
  constructor
  · rintro ⟨⟨c, v⟩, hv, h⟩
    change DWall.mk c v = DWall.mk b u at h
    cases h
    exact (Finset.mem_sigma.mp hv).2
  · exact fun hu => ⟨⟨b, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

theorem mem_support' : w ∈ f.support ↔ w.2 ∈ (f w.1).support :=
  mk_mem_support

theorem mem_support : w ∈ f.support ↔ f.thick w ≠ 0 :=
  mem_support'.trans Face.mem_support

theorem thick_zero (hw : w ∉ f.support) : f.thick w = 0 :=
  not_not.mp (mt mem_support.mpr hw)

theorem thick_pos (hw : w ∈ f.support) : 0 < f.thick w :=
  (f.nonneg _).lt_of_ne (mem_support.mp hw).symm

theorem support_subset_iff :
    f.support ⊆ g.support ↔ ∀ b, (f b).support ⊆ (g b).support :=
  ⟨fun h _ _ hu => mk_mem_support.mp (h (mk_mem_support.mpr hu)),
    fun h _ hw => mem_support'.mpr (h _ (mem_support'.mp hw))⟩

theorem support_subset (h : f ≤ g) : f.support ⊆ g.support :=
  support_subset_iff.mpr fun b => Face.support_subset (h b)

theorem thick_le (h : f ≤ g) (hw : w ∈ f.support) : g.thick w ≤ f.thick w :=
  Face.thick_le (h _) (mem_support'.mp hw)

theorem le_def : f ≤ g ↔ f.support ⊆ g.support ∧ ∀ w ∈ f.support, g.thick w ≤ f.thick w :=
  ⟨fun h => ⟨support_subset h, fun _ => thick_le h⟩,
   fun h b => Face.le_def.mpr ⟨support_subset_iff.mp h.1 b,
     fun u hu => h.2 ⟨b, u⟩ (mk_mem_support.mpr hu)⟩⟩

/-- Exact extension, i.e. `f ≤ g` without thinning. -/
def Subset (f g : DFace ι) : Prop := ∀ w ∈ f.support, g.thick w = f.thick w

theorem subset_iff : f.Subset g ↔ ∀ b, (f b).Subset (g b) :=
  ⟨fun h b u hu => h ⟨b, u⟩ (mk_mem_support.mpr hu),
    fun h _ hw => h _ _ (mem_support'.mp hw)⟩

@[refl] theorem Subset.refl (f : DFace ι) : f.Subset f := fun _ _ => rfl

theorem Subset.le (h : f.Subset g) : f ≤ g := fun b => (subset_iff.mp h b).le

theorem Subset.support (h : f.Subset g) : f.support ⊆ g.support :=
  support_subset h.le

theorem Subset.trans (h : f.Subset g) (h' : g.Subset k) : f.Subset k :=
  fun w hw => (h' w (h.support hw)).trans (h w hw)

def Free (f : DFace ι) (w : DWall ι) : Prop := (f w.1).Free w.2

@[simp] theorem free_mk (f : DFace ι) (b) (u : Wall (ι b)) :
    f.Free ⟨b, u⟩ ↔ (f b).Free u := Iff.rfl

theorem free_mono (h : f.support ⊆ g.support) (hw : g.Free w) : f.Free w :=
  Face.free_mono (support_subset_iff.mp h _) hw

theorem Free.notMem (hw : f.Free w) : w ∉ f.support :=
  fun hn => Face.Free.notMem hw (mem_support'.mp hn)

theorem Free.thick_zero (hw : f.Free w) : f.thick w = 0 :=
  DFace.thick_zero hw.notMem

theorem Free.alt (hw : f.Free w) (h : w.Alt v) : f.Free v := by
  cases h with
  | mk h => exact Face.Free.alt hw h

theorem free_of_extension (h : f.support ⊆ g.support)
    (hw : w ∈ g.support) (hn : w ∉ f.support) : f.Free w :=
  Face.free_of_extension (support_subset_iff.mp h _)
    (mem_support'.mp hw) (mt mem_support'.mpr hn)

@[simp] theorem thick_bot (w : DWall ι) : (⊥ : DFace ι).thick w = 0 := rfl

@[simp] theorem support_bot : (⊥ : DFace ι).support = ∅ := by
  ext w
  simp [mem_support]

@[simp] theorem bottom_free (w : DWall ι) : (⊥ : DFace ι).Free w := Face.bottom_free _

@[simp] theorem dim_bot : (⊥ : DFace ι).dim = Nat.card (ι false) + Nat.card (ι true) := by
  simp [dim]

theorem eq_bottom (h : f.support = ∅) : f = ⊥ :=
  ext fun _ => thick_zero (by simp [h])

theorem bottom_subset (f : DFace ι) : Subset ⊥ f := by
  intro w hw
  simp at hw

theorem support_card (f : DFace ι) :
    f.support.card = (f false).support.card + (f true).support.card := by
  simp [support, add_comm]

theorem dim_add_card [∀ b, Finite (ι b)] (f : DFace ι) :
    f.dim + f.support.card = Nat.card (ι false) + Nat.card (ι true) := by
  rw [dim, support_card, add_add_add_comm, Face.dim_add_card, Face.dim_add_card]

end Thick

section Operations

def erase (f : DFace ι) (w : DWall ι) : DFace ι :=
  Function.update f w.1 ((f w.1).erase w.2)

theorem erase_fst (f : DFace ι) (w : DWall ι) :
    (f.erase w) w.1 = (f w.1).erase w.2 :=
  Function.update_self ..

theorem erase_ne (f : DFace ι) {b} (h : b ≠ w.1) :
    (f.erase w) b = f b :=
  Function.update_of_ne h ..

@[simp] theorem erase_mk (f : DFace ι) (b) (u : Wall (ι b)) :
    (f.erase ⟨b, u⟩) b = (f b).erase u := erase_fst ..

def add (f : DFace ι) (w : DWall ι) (s : ℝ) : DFace ι :=
  Function.update f w.1 ((f w.1).add w.2 s)

theorem add_fst (f : DFace ι) (w : DWall ι) (s : ℝ) :
    (f.add w s) w.1 = (f w.1).add w.2 s :=
  Function.update_self ..

theorem add_ne (f : DFace ι) {b} (h : b ≠ w.1) (s : ℝ) :
    (f.add w s) b = f b :=
  Function.update_of_ne h ..

@[simp] theorem add_mk (f : DFace ι) (b) (u : Wall (ι b)) (s : ℝ) :
    (f.add ⟨b, u⟩ s) b = (f b).add u s := add_fst ..

def rerate (f : DFace ι) (r : DWall ι → ℝ) : DFace ι :=
  fun b => (f b).rerate fun u => r ⟨b, u⟩

@[simp] theorem rerate_apply (f : DFace ι) (r : DWall ι → ℝ) (b : Bool) :
    rerate f r b = (f b).rerate fun u => r ⟨b, u⟩ := rfl

theorem erase_of_ne (f : DFace ι) (h : v ≠ w) :
    (f.erase w).thick v = f.thick v := by
  by_cases he : v.1 = w.1
  · rcases v with ⟨b, u⟩
    rcases w with ⟨c, x⟩
    change b = c at he
    subst c
    have hu : u ≠ x := fun e => h (e ▸ rfl)
    simp [Face.erase_of_ne _ hu]
  · rw [thick, erase_ne _ he]
    rfl

theorem add_of_ne (f : DFace ι) (h : v ≠ w) (s) :
    (f.add w s).thick v = f.thick v := by
  by_cases he : v.1 = w.1
  · rcases v with ⟨b, u⟩
    rcases w with ⟨c, x⟩
    change b = c at he
    subst c
    have hu : u ≠ x := fun e => h (e ▸ rfl)
    simp [Face.add_of_ne _ hu]
  · rw [thick, add_ne _ he]
    rfl

@[simp] theorem erase_self (f : DFace ι) (w) : (f.erase w).thick w = 0 := by
  rw [thick, erase_fst, Face.erase_self]

@[simp] theorem mem_support_erase :
    v ∈ (f.erase w).support ↔ v ≠ w ∧ v ∈ f.support := by
  by_cases h : v = w <;> simp [mem_support, h, erase_of_ne]

theorem support_erase [DecidableEq (DWall ι)] (f : DFace ι) (w) :
    (f.erase w).support = f.support.erase w := by
  ext
  simp

theorem add_of_not_free (h : ¬ f.Free w) (s) : f.add w s = f := by
  funext b
  by_cases e : b = w.1
  · subst b; rw [add_fst, Face.add_of_not_free h]
  · rw [add_ne _ e]

theorem add_of_nonpos (f : DFace ι) (w) {s} (h : s ≤ 0) : f.add w s = f := by
  funext b
  by_cases e : b = w.1
  · subst b; rw [add_fst, Face.add_of_nonpos _ _ h]
  · rw [add_ne _ e]

@[simp] theorem add_zero (f : DFace ι) (w) : f.add w 0 = f := f.add_of_nonpos w le_rfl

theorem Free.add_self (hw : f.Free w) {s} (hs : 0 ≤ s) : (f.add w s).thick w = s := by
  rw [thick, add_fst]
  exact Face.Free.add_self hw hs

theorem Free.support_add [DecidableEq (DWall ι)] (hw : f.Free w) {s} (hs : 0 < s) :
    (f.add w s).support = insert w f.support := by
  ext v
  by_cases h : v = w
  · simp [h, mem_support, hw.add_self hs.le, hs.ne']
  · simp [mem_support, h, add_of_ne _ h]

theorem rerate_of_mem (r) (hw : w ∈ f.support) :
    (f.rerate r).thick w = max 0 (r w) :=
  Face.rerate_of_mem (fun u => r ⟨_, u⟩) (mem_support'.mp hw)

theorem rerate_of_notMem (r) (hw : w ∉ f.support) :
    (f.rerate r).thick w = 0 :=
  Face.rerate_of_notMem (fun u => r ⟨_, u⟩) (mt mem_support'.mpr hw)

theorem erase_subset (F : DFace ι) (w : DWall ι) : (F.erase w).Subset F :=
  fun _ hv => (erase_of_ne _ (mem_support_erase.mp hv).1).symm

theorem erase_le (F : DFace ι) (w : DWall ι) : F.erase w ≤ F := (erase_subset F w).le

theorem free_erase {F : DFace ι} {w} (h : w ∈ F.support) : (F.erase w).Free w :=
  free_of_extension (F.erase_subset w).support h (by simp)

theorem dim_erase [∀ b, Finite (ι b)] {F : DFace ι} {w} (h : w ∈ F.support) :
    (F.erase w).dim = F.dim + 1 := by
  classical
  have hw : (F.erase w).support.card + 1 = F.support.card := by
    rw [support_erase, Finset.card_erase_add_one h]
  have := F.dim_add_card
  have := (F.erase w).dim_add_card
  omega

theorem Free.add_apply [DecidableEq (DWall ι)] {F : DFace ι} {w} (hw : F.Free w)
    {s} (hs : 0 ≤ s) (v) :
    (F.add w s).thick v = if v = w then s else F.thick v := by
  split
  · subst v; exact hw.add_self hs
  · exact add_of_ne _ ‹_› _

theorem subset_add (F : DFace ι) (w) (s) : F.Subset (F.add w s) := by
  by_cases hw : F.Free w
  · intro v hv
    exact add_of_ne F (by rintro rfl; exact hw.notMem hv) _
  rw [add_of_not_free hw]

theorem le_add (F : DFace ι) (w) (s) : F ≤ F.add w s := (subset_add F w s).le

theorem Free.mem_support_add {F : DFace ι} {w} (hw : F.Free w)
    {s} (hs : 0 < s) {v} :
    v ∈ (F.add w s).support ↔ v = w ∨ v ∈ F.support := by
  classical
  rw [hw.support_add hs, Finset.mem_insert]

theorem Free.erase_add {F : DFace ι} {w} (hw : F.Free w) (s) :
    (F.add w s).erase w = F := by
  refine DFace.ext fun v => ?_
  by_cases h : v = w
  · rw [h, erase_self, hw.thick_zero]
  · rw [erase_of_ne _ h, add_of_ne _ h]

@[simp] theorem add_erase (F : DFace ι) (w) :
    (F.erase w).add w (F.thick w) = F := by
  refine DFace.ext fun v => ?_
  by_cases h : v = w
  · subst v
    by_cases hw : w ∈ F.support
    · exact (free_erase hw).add_self (F.nonneg _)
    · rw [thick_zero hw, add_zero, erase_self]
  · rw [add_of_ne _ h, erase_of_ne _ h]

theorem Free.dim_add [∀ b, Finite (ι b)] {F : DFace ι} {w} (hw : F.Free w)
    {s} (hs : 0 < s) : (F.add w s).dim + 1 = F.dim := by
  rw [← dim_erase ((hw.mem_support_add hs).mpr (.inl rfl)), hw.erase_add]

/-- Induct by increasing support one wall at a time. -/
@[elab_as_elim]
theorem induction {motive : DFace ι → Prop} (F : DFace ι) (empty : motive ⊥)
    (append : ∀ (F : DFace ι) (w) (s), motive F → F.Free w → 0 < s → motive (F.add w s)) :
    motive F := by
  classical
  suffices h : ∀ n (G : DFace ι), G.support.card = n → motive G from h _ F rfl
  intro n
  induction n with
  | zero =>
    intro G h
    rw [eq_bottom (Finset.card_eq_zero.mp h)]
    exact empty
  | succ n ih =>
    intro G h
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (h ▸ Nat.succ_pos _ : 0 < G.support.card)
    rw [← add_erase G w]
    refine append _ _ _ (ih _ ?_) (free_erase hw) (thick_pos hw)
    rw [support_erase, Finset.card_erase_of_mem hw, h]
    rfl

@[simp] theorem mem_support_rerate {F : DFace ι} {r w} :
    w ∈ (F.rerate r).support ↔ w ∈ F.support ∧ 0 < r w := by
  rw [mem_support]
  by_cases hw : w ∈ F.support
  · rw [rerate_of_mem _ hw]; simp [hw]
  · rw [rerate_of_notMem _ hw]; simp [hw]

theorem support_rerate {F : DFace ι} {r} (h : ∀ w ∈ F.support, 0 < r w) :
    (F.rerate r).support = F.support := by
  ext w
  rw [mem_support_rerate]
  exact ⟨And.left, fun hw => ⟨hw, h w hw⟩⟩

theorem rerate_thick {F G : DFace ι} (h : G.support ⊆ F.support) :
    F.rerate G.thick = G := by
  refine DFace.ext fun w => ?_
  by_cases hw : w ∈ F.support
  · rw [rerate_of_mem _ hw, max_eq_right (G.nonneg _)]
  · rw [rerate_of_notMem _ hw, thick_zero (show w ∉ G.support from fun hn => hw (h hn))]

end Operations

/-- A single cut by a free wall. -/
structure Cuts (f g : DFace ι) (w : DWall ι) (t : ℝ) : Prop where
  free : f.Free w
  pos : 0 < t
  eq_add : g = f.add w t

namespace Cuts

variable {t : ℝ}

theorem subset (h : f.Cuts g w t) : f.Subset g :=
  h.eq_add ▸ f.subset_add w t

theorem le (h : f.Cuts g w t) : f ≤ g := h.subset.le

theorem thick (h : f.Cuts g w t) : g.thick w = t := by
  rw [h.eq_add, h.free.add_self h.pos.le]

theorem erase (h : f.Cuts g w t) : g.erase w = f := by
  rw [h.eq_add, h.free.erase_add]

theorem mem (h : f.Cuts g w t) : w ∈ g.support := by
  rw [mem_support, h.thick]
  exact h.pos.ne'

theorem support [DecidableEq (DWall ι)] (h : f.Cuts g w t) :
    g.support = insert w f.support := by rw [h.eq_add, h.free.support_add h.pos]

theorem dim [∀ b, Finite (ι b)] (h : f.Cuts g w t) : g.dim + 1 = f.dim := by
  rw [h.eq_add, h.free.dim_add h.pos]

theorem iff_erase : f.Cuts g w t ↔ w ∈ g.support ∧ g.erase w = f ∧ g.thick w = t :=
  ⟨fun h => ⟨h.mem, h.erase, h.thick⟩, by
    rintro ⟨hw, rfl, rfl⟩
    exact ⟨free_erase hw, thick_pos hw, (add_erase g w).symm⟩⟩

end Cuts

theorem cuts_erase (hw : w ∈ f.support) : (f.erase w).Cuts f w (f.thick w) :=
  Cuts.iff_erase.mpr ⟨hw, rfl, rfl⟩

theorem Free.cuts (hw : f.Free w) {t} (ht : 0 < t) : f.Cuts (f.add w t) w t := ⟨hw, ht, rfl⟩

section Cap

def cost (f : DFace ι) : DWidth ι :=
  fun b => (f b).cost

@[simp] theorem cost_apply (f : DFace ι) (b : Bool) :
    cost f b = (f b).cost := rfl

def prodThick (f : DFace ι) : ℝ := (f false).prodThick * (f true).prodThick

variable [∀ b, Finite (ι b)]

def PD (f : DFace ι) (W : DWidth ι) : Prop := ∀ b, (f b).PD (W b)

def b (f : DFace ι) : ℝ := (f false).b * (f true).b

def val (f : DFace ι) (W : DWidth ι) : ℝ :=
  (f false).val (W false) * (f true).val (W true)

/-- Capacity, product of the capacities on the two colors. -/
def cap (f : DFace ι) (W : DWidth ι) : ℝ :=
  (f false).cap (W false) * (f true).cap (W true)

theorem PD.cap_eq_val {W} (h : f.PD W) : f.cap W = f.val W := by
  rw [cap, (h false).cap_eq_val, (h true).cap_eq_val]; rfl

theorem cap_of_not {W} (h : ¬ f.PD W) : f.cap W = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  cases i <;> simp [cap, Face.cap_of_not hi]

end Cap
end DFace

/-- Point and curve faces. -/
abbrev PCFace (ι : Bool → Type) := {f : DFace ι // f.Tiny}

end OAI.NumberTheory.BSD.C05
