module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Gate identifications

We now work in a common framework for ordinary and polarized tests. See
`Score`, `Voice`. For a full configuration at an allowed twist the box
identifies canonically with the reference value, by comparing through a
common upper twist with the passive rectangle. These identifications
are natural.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat
open QSlot RefinesPole
open scoped Cut

variable {I : Type} [Fintype I] [LinearOrder I]
variable {P : Type} [AddCommGroup P] [Lattice P]
  [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
  [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {D E : Twist I P Seam}

-- uniform frame and geometry assumptions

open Filter

/-- No component at v, phrased via domination since P can include
phase refinements. -/
def Bright (v : Place ℚ) (p : P) : Prop :=
  ∃ a : Pole, |p| ≤ ordinary P a ∧ ∀ x : AbsPlace, x.base = v → a (.inl x) = 0

namespace Bright

variable {v w : Place ℚ} {p q : P}

lemma cofinite
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    (p : P) : ∀ᶠ v in Filter.cofinite, Bright v p := by
  obtain ⟨b, -, h, -⟩ := envelope_const p
  filter_upwards [b.finite_baseSupport.compl_mem_cofinite] with v hv
  refine ⟨b, h, ?_⟩
  rintro x rfl
  exact not_ne_iff.mp (fun n => hv (Pole.mem_baseSupport n))

lemma add
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {v : Place ℚ} {p q : P}
    (a : Bright v p) (b : Bright v q) : Bright v (p + q) := by
  obtain ⟨s, l, f⟩ := a
  obtain ⟨t, m, g⟩ := b
  refine ⟨s + t, ?_, fun x e => by simp [f x e, g x e]⟩
  rw [map_add]
  exact (abs_add_le ..).trans (add_le_add l m)

lemma sub (a : Bright v p) (b : Bright v q) : Bright v (p - q) := by
  rw [sub_eq_add_neg]
  exact a.add (by simpa only [Bright, abs_neg] using b)

lemma sup
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {v : Place ℚ} {p q : P}
    (a : Bright v p) (b : Bright v q) : Bright v (p ⊔ q) := by
  obtain ⟨s, l, f⟩ := a
  obtain ⟨t, m, g⟩ := b
  refine ⟨s ⊔ t, ?_, fun x e => by simp [f x e, g x e]⟩
  replace l := l.trans ((ordinary P).monotone' (le_sup_left (b := t)))
  replace m := m.trans ((ordinary P).monotone' (le_sup_right (a := s)))
  exact sup_le (sup_le ((le_abs_self p).trans l) ((le_abs_self q).trans m))
    ((neg_le_neg le_sup_left).trans ((neg_le_abs p).trans l))

lemma fill
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {v w : Place ℚ}
    (n : v ≠ w) (t : ℝ) : Bright v (ordinary P (t • Pole.atBase w)) := by
  refine ⟨|t • Pole.atBase w|, sup_le ((ordinary P).monotone' le_sup_left)
    (by rw [← map_neg]; exact (ordinary P).monotone' le_sup_right), ?_⟩
  intro x e
  simp [Pole.atBase_inl, e, n]

lemma unit (A : Grid.Deck X) {r : Cut P} (a : Bright v r.val)
    {i : I} {b} {ps} (k : Killed (QSlot X ps) (unaryCut i (pinCut P v b))) :
    UnitCut (QSlot X ps) (unaryCut i r) := by
  obtain ⟨s, l, f⟩ := a
  have l' := (le_abs_self _).trans l
  let t : Cut P := ⟨ordinary P s, r.property.trans l'⟩
  have h : apart t.val (pinCut P v b).val := by
    apply RefinesPole.apart_ordinary
    rintro (x | x)
    · by_cases e : x.base = v
      · exact .inl (f x e)
      · right; simp [Pole.atBase_inl, e]
    · right; simp
  exact (A.unit_apart h k).of_slides (.nonneg _ (sub_nonneg.mpr
    ((Twist.unary_le_unary ..).mpr l')) _)

end Bright

abbrev arch : Place ℚ := .infinite ratInf

structure Concert (P : Type) [AddCommGroup P] [Lattice P] [Mass P ℝ] where
  r : P
  pos : 0 < mass r
  p : Place ℚ
  finite : p ≠ arch

/-- With no marked axis, this will encode ordinary tests.
With one marked axis, it will encode polarized tests. -/
structure Score (I P : Type) [AddCommGroup P] [Lattice P] [Mass P ℝ]
    [HasOrdinary P] extends Concert P where
  marks : List I
  single : ∀ i ∈ marks, ∀ j ∈ marks, i = j
  passive : ∀ i ∈ marks, Bright p r

@[no_expose] def peak (D E : T) : T :=
  ⟨D.pole ⊔ E.pole, (exists_ge_ge D E).choose.seam⟩

lemma below_l
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    (D E : Twist I P Seam) : D ≤ peak D E :=
  ⟨le_sup_left, (exists_ge_ge D E).choose_spec.1.2⟩

lemma below_r
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    (D E : Twist I P Seam) : E ≤ peak D E :=
  ⟨le_sup_right, (exists_ge_ge D E).choose_spec.2.2⟩

namespace Score

variable (s : Score I P)

def b : Cut ℝ := ⟨mass s.r, s.pos.le⟩
abbrev base : T := Twist.base s.r

/-- The allowed twists; in the polarized case, the p-part on the
distinguished axis has been absorbed into the window. -/
def Key (D : T) : Prop := ∀ i ∈ s.marks, Bright s.p (D.pole i)

lemma key_base
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    (s : Score I P)
    : s.Key s.base := s.passive

structure Prime (v : Place ℚ) : Prop where
  other : v ≠ s.p
  finite : v ≠ arch
  fresh : Bright v s.r

/-- Full gate configuration at a given twist. -/
structure Clear (D : T) (h : Hand I) : Prop where
  nd : (axes s.marks h).Nodup
  all : ∀ i, i ∈ axes s.marks h
  key : s.Key D
  prime : ∀ {i v}, (i, v) ∈ h → s.Prime v
  fresh : ∀ {i v}, (i, v) ∈ h → Bright v (D.pole i)
  separate : ∀ {i j v w}, (i, v) ∈ h → (j, w) ∈ h → i ≠ j → v ≠ w

def At (h : Hand I) (i : I) (v : Place ℚ) : Prop :=
  (i, v) ∈ h ∨ (i ∈ s.marks ∧ v = s.p)

variable {s} {h : Hand I}

namespace Clear
variable (f : s.Clear D h)

include f in
lemma base : s.Clear s.base h :=
  { f with key := s.key_base, fresh := fun a => (f.prime a).fresh }

lemma peak
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {D E : Twist I P Seam} {s : Score I P} {h : Hand I} (f : s.Clear D h)
    (g : s.Clear E h) : s.Clear (peak D E) h :=
  { f with
    key := fun _ m => (f.key _ m).sup (g.key _ m)
    fresh := fun a => (f.fresh a).sup (g.fresh a) }

lemma hit
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {D : Twist I P Seam} {s : Score I P} {h : Hand I} (f : s.Clear D h)
    (i : I) : ∃ v, s.At h i v := by
  rcases List.mem_append.mp (f.all i) with l | l
  · obtain ⟨⟨_, v⟩, m, rfl⟩ := List.mem_map.mp l
    exact ⟨v, .inl m⟩
  · exact ⟨s.p, .inr ⟨l, rfl⟩⟩

lemma bright
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {D : Twist I P Seam} {s : Score I P} {h : Hand I} (f : s.Clear D h)
    {i : I} {v : Place ℚ}
    : s.At h i v → Bright v (D.pole i) := by
  rintro (a | ⟨m, rfl⟩)
  · exact f.fresh a
  · exact f.key _ m

lemma apart
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {D : Twist I P Seam} {s : Score I P} {h : Hand I} (f : s.Clear D h)
    {i j : I} {v w : Place ℚ}
    (ne : i ≠ j) : s.At h i v → s.At h j w → v ≠ w := by
  rintro (a | ⟨m, rfl⟩) (b | ⟨n, rfl⟩)
  · exact f.separate a b ne
  · exact (f.prime a).other
  · exact Ne.symm (f.prime b).other
  · exact (ne (s.single _ m _ n)).elim

end Clear
end Score

/-- The window data on the marked axis, or trivial if none is marked.
The list of pins should then describe `[a, b′]` by a pin of duration
`b′ - a`, and `d` shifts degrees by the pole `-a` on that axis. -/
structure Voice (s : Score I P) where
  ps : List (Cut T)
  rack : Rack s.marks ps
  bounded : ∀ i ∈ s.marks, ∃ (q : Cut P) (b : Cut ℝ),
    unaryCut i q ∈ ps ∧ q ≤ pinCut P s.p b
  d : T → T
  diff : ∀ D E, d E - d D = E - D
  seam : (d s.base).seam = 0
  width : ∀ D i, i ∉ s.marks → (d D).width i = D.width i

variable {s : Score I P} {h k : Hand I}

namespace Voice

variable (r : Voice s)

lemma le
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {D E : Twist I P Seam} {s : Score I P} (r : Voice s)
    : r.d D ≤ r.d E ↔ D ≤ E := by
  rw [← sub_nonneg, r.diff, sub_nonneg]

abbrev page (h : Hand I) := pins s.b r.ps h

section
variable (X)

abbrev obj (D : T) := Sec X (r.d D) r.ps
abbrev box (D : T) (h) := Sec X (r.d D) (r.page h)
abbrev W := r.obj X s.base

abbrev record (D : T) (h) : r.obj X D ⟶ r.box X D h :=
  post X _ (pins_mono (List.nil_subset h))

abbrev shift (l : D ≤ E) : r.obj X D ⟶ r.obj X E :=
  turn X _ (r.le.mpr l)

abbrev move (h) (l : D ≤ E) : r.box X D h ⟶ r.box X E h :=
  turn X _ (r.le.mpr l)

end

lemma page_killed
    {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {s : Score I P} {h : Hand I} (r : Voice s)
    (X : Sh I (Twist I P Seam) C) {i v} (a : s.At h i v) :
    ∃ b, Killed (QSlot X (r.page h)) (unaryCut i (pinCut P v b)) := by
  rcases a with a | ⟨m, rfl⟩
  · exact ⟨s.b, killed X (List.mem_append.mpr (.inl (List.mem_map_of_mem a)))⟩
  · obtain ⟨q, b, x, l⟩ := r.bounded i m
    exact ⟨b, (killed X (List.mem_append.mpr (.inr x))).mono ((Twist.unary_le_unary ..).mpr l)⟩

lemma ready (n : (axes s.marks h).Nodup) :
    Rack (axes s.marks h) (r.page h) :=
  Fits.rack (S := fun _ => Set.univ) ⟨n, by simp⟩ r.rack s.b

variable (A : Grid.Deck X)
include A

lemma move_iso (f : s.Clear D h) (g : s.Clear E h) (l : D ≤ E) :
    IsIso (r.move X h l) := by
  have u : UnitCut (QSlot X (r.page h)) ⟨E - D, sub_nonneg.mpr l⟩ := by
    apply Twist.cut_of_components _ (.zero _) (fun _ _ => UnitCut.add)
    · intro i
      obtain ⟨v, a⟩ := f.hit i
      obtain ⟨_, k⟩ := r.page_killed X a
      exact Bright.unit A ((g.bright a).sub (f.bright a)) k
    · intro i j n
      obtain ⟨v, a⟩ := f.hit i
      obtain ⟨w, b⟩ := f.hit j
      obtain ⟨_, k⟩ := r.page_killed X a
      obtain ⟨_, k'⟩ := r.page_killed X b
      exact A.unit_isolated n (Isolated.places n (f.apart n a b) _ _) k k' _
  rw [move, turn_eq]
  exact (u.map (sections I C)).map_iso _ (by change _ + (E - D) = _; rw [← r.diff, add_sub_cancel])

lemma rec_iso (n : (axes s.marks h).Nodup) : IsIso (r.record X s.base h) := by
  induction h with
  | nil =>
    erw [record, post, still]
    exact inferInstanceAs (IsIso (𝟙 (r.W X)))
  | cons a h ih =>
    obtain ⟨i, v⟩ := a
    obtain ⟨hi, n⟩ := List.nodup_cons.mp n
    have R := r.ready n
    have w (j) (hj : j ∉ axes s.marks h) : (r.d s.base).width j = s.b.val :=
      (r.width _ j (fun m => hj (List.mem_append.mpr (.inr m)))).trans (Twist.width_base ..)
    let p := pinCut P v s.b
    let f : r.box X s.base h ⟶ r.box X s.base ((i, v) :: h) := pluck X (r.d s.base) (r.page h) i p
    have : Mono f := R.mono A hi (a := 0) (by simp [r.seam]) (by simp [w i hi, p])
    have : Epi f := by
      rw [show f = _ from pluck_eq ..]
      refine (((R.add hi p).regular A).head.ses_sections ?_).epi
      refine A.1.gates_concentrated A.2.choose_spec R.gates R.nodup
        (a := 0) (by simp [r.seam]) (fun j hj => ?_)
      simp [w j hj, Twist.width_unary, p]
      split; exact le_rfl; exact s.b.2
    have : IsIso f := isIso_of_mono_of_epi _
    have := ih n
    have e : r.record X s.base ((i, v) :: h) = r.record X s.base h ≫ f := by
      unfold f record pluck post
      symm
      exact flow ..
    erw [e]
    infer_instance

abbrev climb (X : Sh I T C) (h) (u : s.base ≤ D) :
    r.W X ⟶ r.box X D h :=
  Folio.restrict X (Folio.le_of_subset (r.le.mpr u) (pins_mono (List.nil_subset h)))

lemma climb_iso (f : s.Clear D h) (u : s.base ≤ D) :
    IsIso (r.climb X h u) := by
  rw [show r.climb X h u = r.record X s.base h ≫ r.move X h u by
    simp only [climb, record, post, move, turn, flow]]
  have := r.rec_iso A f.nd
  have := r.move_iso A f.base f u
  infer_instance

/-- The canonical identification. -/
def ear (f : s.Clear D h) : r.box X D h ≅ r.W X :=
  have := r.move_iso A f (f.peak f.base) (below_l ..)
  have := r.climb_iso A (f.peak f.base) (below_r ..)
  asIso (r.move X h (below_l D s.base)) ≪≫
    (asIso (r.climb X h (below_r D s.base))).symm

@[reassoc]
lemma ear_peak (f : s.Clear D h) :
    (r.ear A f).hom ≫ r.climb X h (below_r D s.base) =
    r.move X h (below_l D s.base) := by
  simp [ear]

@[reassoc]
lemma ear_climb (f : s.Clear D h) (g : s.Clear E h) (l : D ≤ E) (u : s.base ≤ E) :
    (r.ear A f).hom ≫ r.climb X h u = r.move X h l := by
  let e := peak D s.base
  have := r.move_iso A g (g.peak (f.peak f.base)) (below_l E e)
  rw [← cancel_mono (r.move X h (below_l E e))]
  simpa only [Category.assoc, climb, move, turn, flow] using
    (r.ear_peak A f) =≫ r.move X h (below_r E e)

@[reassoc]
lemma move_ear (f : s.Clear D h) (g : s.Clear E h) (l : D ≤ E) :
    r.move X h l ≫ (r.ear A g).hom = (r.ear A f).hom := by
  have := r.climb_iso A (g.peak g.base) (below_r ..)
  rw [← cancel_mono (r.climb X h (below_r E s.base)),
    Category.assoc, r.ear_peak, r.ear_climb A f (g.peak g.base) (l.trans (below_l ..))]
  simp only [move, turn, flow]

@[reassoc]
lemma post_ear (f : s.Clear D h) (g : s.Clear D k) (l : h ⊆ k) :
    post X _ (pins_mono l) ≫ (r.ear A g).hom = (r.ear A f).hom := by
  have := r.climb_iso A (g.peak g.base) (below_r ..)
  rw [← cancel_mono (r.climb X k (below_r D s.base)), Category.assoc, r.ear_peak]
  simpa only [Category.assoc, climb, post, move, turn, flow] using
    ((r.ear_peak A f) =≫ post X _ (pins_mono l)).symm

/-- Restrict and identify. -/
def recordTo (f : s.Clear D h) : r.obj X D ⟶ r.W X :=
  r.record X D h ≫ (r.ear A f).hom

lemma recordTo_base (f : s.Clear s.base h) : r.recordTo A f = 𝟙 _ := by
  have := r.climb_iso A (f.peak f) (below_r ..)
  rw [← cancel_mono (r.climb X h (below_r s.base s.base)), Category.id_comp,
    recordTo, Category.assoc, r.ear_peak]
  simp only [record, post, move, turn, climb, flow]

@[reassoc]
lemma shift_recordTo (f : s.Clear D h) (g : s.Clear E h) (l : D ≤ E) :
    r.shift X l ≫ r.recordTo A g = r.recordTo A f := by
  rw [recordTo, recordTo, ← r.move_ear A f g l]
  simp only [record, post, move, shift, turn, flow_assoc]

end Voice

/-- Transfer between two gates on the same axis. -/
structure Score.Test (s : Score I P) where
  h : Hand I
  i : I
  hole : Hole (axes s.marks h) i
  D : T
  width : D.width i = s.b.val
  v : Place ℚ
  w : Place ℚ
  left : s.Clear D ((i, v) :: h)
  right : s.Clear D ((i, w) :: h)

variable {i : I}

lemma Hole.live
    {I : Type} [Fintype I] [LinearOrder I] {h : Hand I} {i : I}
    {vs : List I} (a : Hole (axes vs h) i) : i ∉ vs :=
  fun x => a.free (List.mem_append.mpr (.inr x))

namespace Voice

variable (r : Voice s)

abbrev strike (X : Sh I T C) (D h i v) :
    r.box X D h ⟶ r.box X D ((i, v) :: h) :=
  post X _ (pins_mono (List.subset_cons_of_subset _ (.refl _)))

variable (A : Tuned X) {v : Place ℚ}

def ring (f : s.Clear D ((i, v) :: h)) : r.box X D h ⟶ r.W X :=
  r.strike X D h i v ≫ (r.ear A.deck f).hom

lemma ring_iso (f : s.Clear D ((i, v) :: h))
    (a : Hole (axes s.marks h) i) (b : D.width i = s.b.val) :
    IsIso (r.ring A f) := by
  have R := r.ready (List.nodup_cons.mp f.nd).2
  have : IsIso (r.strike X D h i v) :=
    A.critical R a ((r.width _ _ a.live).trans (b.trans (mass_pinCut P v s.b).symm))
  unfold ring
  infer_instance

/-- Transfer operator on the reference value. -/
def play (t : s.Test) : End (r.W X) :=
  have := r.ring_iso A t.left t.hole t.width
  inv (r.ring A t.left) ≫ r.ring A t.right

@[reassoc]
lemma ring_play (t : s.Test) :
    r.ring A t.left ≫ r.play A t = r.ring A t.right :=
  have := r.ring_iso A t.left t.hole t.width
  IsIso.hom_inv_id_assoc _ _

end Voice

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
