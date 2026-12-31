module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.View

/-!
# Holdings: records free in a view

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

variable {L M X Y : Type} {J : Type}

section Code

lemma info_map_le (x : L → X) (f : X → Y) : info (f ∘ x) ≤ info x :=
  fun _ _ e => congrArg f e

lemma Code.rel_iSup (x : J → Code L) (l l' : L) : (⨆ j, x j).rel l l' ↔
    ∀ j, (x j).rel l l' := by
  change sInf (Set.range fun j => (x j).rel) l l' ↔ _
  simp [Setoid.sInf_iff]

lemma info_pi {X : J → Type} (x : ∀ j, L → X j) :
    info (fun l j => x j l) = ⨆ j, info (x j) :=
  Setoid.ext (fun i j => funext_iff.trans (Code.rel_iSup (fun j => info (x j)) i j).symm)

lemma info_le_sup (x : L → X) (a b : Code L) :
    info x ≤ a ⊔ b ↔ ∀ i j, a.rel i j → b.rel i j → x i = x j :=
  forall₂_congr fun _ _ => and_imp

lemma info_le_iSup (x : L → X) (a : J → Code L) :
    info x ≤ ⨆ j, a j ↔ ∀ l l', (∀ j, (a j).rel l l') → x l = x l' := by
  simp only [Code.le_def,Code.rel_iSup]
  rfl

namespace Code

@[simp] lemma pull_bot (f : M → L) : (⊥ : Code L).pull f = ⊥ := rfl
@[simp] lemma pull_sup (x y : Code L) (f : M → L) : (x ⊔ y).pull f = x.pull f ⊔ y.pull f := rfl

@[simp] lemma pull_iSup (x : J → Code L) (f : M → L) :
    (⨆ j, x j).pull f = ⨆ j, (x j).pull f :=

  Setoid.ext (fun i j => (rel_iSup x (f i) (f j)).trans
    (rel_iSup (fun j => (x j).pull f) i j).symm)

end Code

/-- Finite join induction. -/
lemma join_all {α : Type*} [CompleteLattice α] [Finite J] {P : α → Prop}
    (bot : P ⊥) (sup : ∀ ⦃a b⦄, P a → P b → P (a ⊔ b)) {x : J → α} (h : ∀ j, P (x j)) :
    P (⨆ j, x j) := by
  let := Fintype.ofFinite J
  simpa [Finset.sup_eq_iSup] using
    Finset.sup_induction (s := Finset.univ) (f := x) bot (fun _ a _ b => sup a b) (fun i _ => h i)

end Code

variable [VerticalSystem] {V : Venue} [Finite L] [Finite M]

/-- Raster with a record. -/
def dot (v : Book V.N) (x : Code L) : Raster V L := still (record v x)

@[simp] lemma dot_bot (v : Book V.N) : dot (V := V) v (⊥ : Code L) = ⊥ := by
  simp [dot]; rfl

@[simp] lemma dot_sup (v : Book V.N) (x y : Code L) :
    dot (V := V) v (x ⊔ y) = dot v x ⊔ dot v y :=
  funext fun _ => record_sup ..

lemma dot_iSup [Finite J] (v : Book V.N) (x : J → Code L) :
    dot (V := V) v (⨆ j, x j) = ⨆ j, dot v (x j) := by
  let φ : SupBotHom (Code L) (Raster V L) := ⟨⟨dot v,dot_sup v⟩,dot_bot v⟩
  let := Fintype.ofFinite J
  change φ _ = ⨆ j, φ (x j)
  simpa [Finset.sup_eq_iSup] using map_finset_sup φ Finset.univ x


lemma dot_mono (v : Book V.N) {x y : Code L} (h : x ≤ y) :
    dot (V := V) v x ≤ dot v y := fun _ => record_mono _ h

@[simp] lemma dot_pull (v : Book V.N) (x : Code L) (f : M → L) :
    (dot (V := V) v x).pull f = dot v (x.pull f) :=
  funext fun _ => pull_record ..

namespace View

variable (w : View V) (s : Raster V L)

def Sees (v : Book V.N) (x : Code L) : Prop := w.Free s (dot v x)

abbrev Home (x : Code L) := w.Sees s (0,0) x

lemma dots [Finite X] (v : Book V.N) (x : L → X) :
    w.screen (dot v (info x)) = w.window.record v x := by
  simp only [dot,record_info]
  rfl


private lemma sees_fin [Finite X] (v : Book V.N) (x : L → X) :
    w.Sees s v (info x) ↔ w.window.Held (w.screen s) v x := by
  rw [Sees,w.free_iff,dots,w.window.held_iff]

lemma sees_iff (v : Book V.N) (x : L → X) :
    w.Sees s v (info x) ↔ w.window.Held (w.screen s) v x := by
  rw [show info x = info (Set.rangeFactorization x) from
    Setoid.ext fun _ _ => ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩,
    sees_fin]
  refine ⟨fun h => h.comp Subtype.val, fun h U => ?_⟩
  convert h (Subtype.val '' U)
  exact (Set.ext fun i => (Subtype.val_injective.mem_set_image).symm)

lemma sees_bot (v) : w.Sees s v ⊥ := w.free (by simp)

variable {w s} {t : Raster V L} {u : Raster V M} {v : Book V.N} {x y : Code L}

lemma Sees.held {x : L → X} (h : w.Sees s v (info x)) : w.window.Held (w.screen s) v x :=
  (w.sees_iff ..).mp h

lemma Sees.free (h : w.Sees s v x) : w.Free s (dot v x) := h

lemma Sees.more (h : w.Sees s v x) (k : w.Free t s) : w.Sees t v x := h.free.before k

lemma Sees.mono (h : w.Sees s v x) (le : y ≤ x) : w.Sees s v y :=
  h.free.mono le_rfl (dot_mono _ le)

lemma Sees.pull (h : w.Sees s v x) (f : M → L) : w.Sees (s.pull f) v (x.pull f) := by
  simpa [Sees] using h.free.pull f


/-- Pull and add, possibly changing alphabet. -/
lemma Sees.along (h : w.Sees s v x) (f : M → L) (k : w.Free u (s.pull f)) :
    w.Sees u v (x.pull f) := (h.pull f).more k

lemma Sees.sup (h : w.Sees s v x) (k : w.Sees s v y) : w.Sees s v (x ⊔ y) := by
  simpa [Sees,Free] using h.free.sup k.free

lemma Sees.iSup [Finite J] {x : J → Code L} (h : ∀ j, w.Sees s v (x j)) :
    w.Sees s v (⨆ j, x j) :=
  join_all (w.sees_bot s v) (fun _ _ => Sees.sup) h

lemma Sees.comp {x : L → X} (h : w.Sees s v (info x)) (f : X → Y) :
    w.Sees s v (info (f ∘ x)) := h.mono (info_map_le ..)

lemma Sees.read (h : w.Sees s v x) : w.Sees s v (info x.read) := by simpa

lemma Sees.vert (h : w.Sees s v x) (d : ℝ) :
    w.Sees (s.vert fun _ => d) (higher d v) x := by
  simp only [Sees,dot,← vert_record]
  exact h.free.vert _


lemma Sees.arc {a : Apt V.N} {p q r : Plane} {d : ℝ}
    (h : w.Sees s (a.site p) x) (k : w.Sees s (a.site q) x)
    (hd : d ∈ Set.Icc 0 1) (e : r = (1-d) • p + d • q) :
    w.Sees s (a.site r) x := by
  have f := (h.free.sup k.free).mono le_rfl (t' := dot (a.site r) x) fun _ =>
    (arc_record a x d e).le hd le_sup_left le_sup_right
  simpa [Sees, Free] using f

lemma Sees.zero (h : w.Home s x) (a : Apt V.N) :
    w.Sees s (a.site 0) x := by simp; exact h

variable (w s)

/-- A whole forward ray of free copies. -/
def Face (a : Apt V.N) (d : Plane) (x : Code L) : Prop :=
  ∀ r : ℝ, 0 ≤ r → w.Sees s (a.site (r • d)) x

/-- On the axial line. -/
abbrev On (b : Pole) (x : Code L) (r : ℝ) := w.Sees s (V.ap.site (r • b.axis)) x

/-- Short copies. -/
def Quiet (b : Pole) (x : Code L) : Prop :=
  ∀ᶠ r in 𝓝[≥] (0 : ℝ), w.On s b x r

abbrev Silent (b : Pole) (x : Code L) := w.Face s V.ap b.axis x

/-- Cone type. -/
def Typed (b : Pole) (C : Cone) (x : Code L) :=
  ∀ d, w.Face s V.ap ((C.edge d).vec b) x


lemma face_bot (a d) : w.Face s a d ⊥ := fun _ _ => w.sees_bot ..
lemma typed_bot (b C) : w.Typed s b C ⊥ := fun _ => w.face_bot _ _ _

variable {w s} {a : Apt V.N} {d : Plane} {b : Pole} {C : Cone}

lemma Face.home (h : w.Face s a d x) : w.Home s x := by
  have := h 0 le_rfl
  simp at this
  exact this

lemma Face.mono (h : w.Face s a d x) (k : y ≤ x) :
    w.Face s a d y := fun r hr => (h r hr).mono k

lemma Face.sup (h : w.Face s a d x) (k : w.Face s a d y) :
    w.Face s a d (x ⊔ y) := fun r hr => (h r hr).sup (k r hr)

lemma Face.iSup [Finite J] {x : J → Code L} (h : ∀ j, w.Face s a d (x j)) :
    w.Face s a d (⨆ j, x j) := fun r hr => .iSup (fun j => h j r hr)

lemma Face.more (h : w.Face s a d x) (k : w.Free t s) :
    w.Face t a d x := fun r hr => (h r hr).more k

lemma Face.along (h : w.Face s a d x) (f : M → L) (k : w.Free u (s.pull f)) :
    w.Face u a d (x.pull f) := fun r hr => (h r hr).along f k

lemma Face.quiet (h : w.Silent s b x) : w.Quiet s b x :=
  eventually_mem_nhdsWithin.mono h


lemma quiet_bot (w : View V) (s : Raster V L) (b) : w.Quiet s b ⊥ :=
  (w.face_bot _ _ _).quiet

lemma Quiet.home (h : w.Quiet s b x) : w.Home s x := by
  have := mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 from Set.self_mem_Ici) h
  simp [On] at this
  exact this

lemma Quiet.short (h : w.Quiet s b x) : ∃ r : ℝ, 0 < r ∧ w.On s b x r :=
  by
    have t : ∀ᶠ r in 𝓝[>] (0:ℝ), w.On s b x r := nhdsWithin_mono _ Set.Ioi_subset_Ici_self h
    exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and t).exists

lemma Sees.quiet (h : w.Home s x) {r} (hr : 0 < r) (k : w.On s b x r) : w.Quiet s b x := by
  filter_upwards [Icc_mem_nhdsGE hr] with d hd
  exact (h.zero _).arc k (d := d/r)
    ⟨div_nonneg hd.1 hr.le, (div_le_one hr).mpr hd.2⟩
    (by rw [smul_zero, zero_add, smul_smul,div_mul_cancel₀ _ hr.ne'])

lemma Quiet.mono (h : w.Quiet s b x) (k : y ≤ x) :
    w.Quiet s b y := Eventually.mono h fun _ hh => hh.mono k

lemma Quiet.sup (h : w.Quiet s b x) (k : w.Quiet s b y) :
    w.Quiet s b (x ⊔ y) := (h.and k).mono fun _ hh => hh.1.sup hh.2

lemma Quiet.iSup [Finite J] {x : J → Code L} (h : ∀ j, w.Quiet s b (x j)) :
    w.Quiet s b (⨆ j, x j) :=
  join_all (w.quiet_bot ..) (fun _ _ => Quiet.sup) h


lemma Typed.home (h : w.Typed s b C x) : w.Home s x := (h .plus).home

lemma Typed.mono (h : w.Typed s b C x) (k : y ≤ x) :
    w.Typed s b C y := fun i => (h i).mono k

lemma Typed.sup (h : w.Typed s b C x) (k : w.Typed s b C y) :
    w.Typed s b C (x ⊔ y) := fun i => (h i).sup (k i)

lemma Typed.iSup [Finite J] {x : J → Code L} (h : ∀ j, w.Typed s b C (x j)) :
    w.Typed s b C (⨆ j, x j) := fun i => .iSup (fun j => h j i)

lemma Typed.more (h : w.Typed s b C x) (k : w.Free t s) :
    w.Typed t b C x := fun i => (h i).more k

lemma Typed.along (h : w.Typed s b C x) (f : M → L) (k : w.Free u (s.pull f)) :
    w.Typed u b C (x.pull f) := fun i => (h i).along f k

end View

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
