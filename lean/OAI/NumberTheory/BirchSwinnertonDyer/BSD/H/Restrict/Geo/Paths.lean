module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Trail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Match

/-!
# Placing the chords
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-!
The seed chooses, independently at each axis, a permutation
assigning labels to all tickets.
Given also a page of play information, we have a Match at
each axis and pixel-age assignment. This determines:

* A target trail for every pixel. Its active steps go through
  the winning labels at those axes.
* For each seat through winning, a probe trail on the pixels
  selected by the probe's mask. This follows the target until
  this axis, here takes the primary probe step, and goes on to
  necessary bypasses.

The chords are mutually disjoint (and together in one chain)
except when a probe faces the target with precisely the winning
ticket in play and the same pixel, in which case it's the same
trail. Pilot trails (target trails in pilot mask) and probe trails
are specified without forward knowledge.

We can especially track all the central target trails since these
only depend on the rosters and numbers of whole blocks.
-/

/-- Placement data at an axis. -/
abbrev Shuffle (r : Round ι) (i : WithBot ι) :=
  Equiv.Perm (Label r i)

/-- Seed for the placements. -/
abbrev Seed (r : Round ι) := ∀ i, Shuffle r i

abbrev Labels (r : Round ι) := ∀ i, Label r i

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) [M.Sharp] (s : Stage r) (P : M.Scheme s)
variable (e : Seed r) (p : Page (M.game s P))

/-- Labels assigned to a ticket tuple. -/
def labels (w : ∀ i, (M.game s P i).Candidate) : Labels r :=
  fun i ↦ (e i) (M.ticket s P i (Game.ticket (w i)))

def plan (y : M.Ages) (i) : M.Match s P i where
  seat := (M.ticket s P i).trans (e i).toEmbedding
  pick := P.pick i y
  earlyTime := P.small i y
  slip := p.slip i

def target (x : M.Pixel) : M.Trail :=
  ⟨x, fun i ↦ if M.Active p.bin x i then
    some ((M.plan s P e p x.1 i).target p.bin (M.site x i)) else none⟩

def test (i) (a : (M.game s P i).Seat) (x : M.Pixel) : M.Trail :=
  ⟨x,Function.update (M.target s P e p x).cmd i
    (some ((M.plan s P e p x.1 i).probe a (M.site x i)))⟩

/-- Mask for the probe at a seat. -/
def Mask (i) (a : (M.game s P i).Seat) (x : M.Pixel) : Prop :=
  a ≤ (p.wins i).1 ∧ M.Probe s P p.bin i a x

/-- Trail passes through used sites in the plan for this page. -/
def Used (t : M.Trail) : Prop :=
  ∀ i, if M.Active p.bin t.pixel i then
    (M.plan s P e p t.pixel.1 i).Used p.bin (t.site i) (t.cmd i) else t.cmd i = none

lemma target_active {x i} (h : M.Active p.bin x i) :
    (M.target s P e p x).cmd i = some ((M.plan s P e p x.1 i).target p.bin (M.site x i)) :=
  _root_.ite_eq_left h

lemma target_inactive {x i} (h : ¬ M.Active p.bin x i) :
    (M.target s P e p x).cmd i = none :=
  _root_.ite_eq_right h

lemma test_cmd (i a x) :
    (M.test s P e p i a x).cmd i = some ((M.plan s P e p x.1 i).probe a (M.site x i)) :=
  Function.update_self ..

lemma test_other (i a x) {j} (h : j ≠ i) :
    (M.test s P e p i a x).cmd j = (M.target s P e p x).cmd j :=
  Function.update_of_ne h _ _

lemma used_target (x) : M.Used s P e p (M.target s P e p x) := by
  intro i
  split
  · rename_i h
    change M.Active p.bin x i at h
    rw [M.target_active s P e p h]; exact Match.used_target ..
  · rename_i h; exact M.target_inactive s P e p h

lemma targets (x) : (M.target s P e p x).Targets (M.labels s P e p.wins) := by
  intro i k h
  by_cases a : M.Active p.bin x i
  · rw [M.target_active s P e p a] at h; cases h
    exact (M.plan s P e p x.1 i).target_label ..
  rw [M.target_inactive s P e p a] at h; cases h

variable {M s P e p}

lemma Mask.used (e : Seed r) {i a x} (h : M.Mask s P p i a x) :
    M.Used s P e p (M.test s P e p i a x) := by
  intro j
  obtain rfl|ne := eq_or_ne j i
  · rw [_root_.ite_eq_left (by exact h.2.1)]
    exact Or.inl ⟨a,h.1,h.2.2,M.test_cmd ..⟩
  rw [M.test_other s P e p i a x ne]
  exact M.used_target s P e p x j

lemma Used.ok {t} (h : M.Used s P e p t) : t.OK s := by
  intro i; specialize h i
  split at h
  · exact h.ok
  · rw [h]
    rename_i n
    exact fun eq ↦ n (eq.symm ▸ M.active_bot _ _)

lemma Used.pair {t t'} (h : M.Used s P e p t) (k : M.Used s P e p t') : t.Pair t' := by
  intro i eq ne
  specialize h i; specialize k i
  rw [M.active_congr _ (fun l hl ↦ (eq l hl).1)] at h
  split_ifs at h k
  · have hp : M.plan s P e p t.pixel.1 i = M.plan s P e p t'.pixel.1 i := by
      refine Match.ext rfl (P.predict i ?_) rfl
      exact fun l hl ↦ congrArg Prod.snd (eq l hl).1
    rw [← hp] at k
    exact h.apart k ne
  · rw [h,k]; exact fun e ↦ ne ⟨e,h.trans k.symm⟩

lemma Mask.target (e : Seed r) {i a x} (h : M.Mask s P p i a x) :
    M.test s P e p i a x = M.target s P e p x ↔ (p.slip i).active a := by
  have iff : (M.test s P e p i a x).cmd i = (M.target s P e p x).cmd i ↔
      (p.slip i).active a := by
    rw [M.test_cmd,M.target_active s P e p h.2.1,Option.some.injEq]
    exact (M.plan s P e p x.1 i).probe_target p.bin h.2.2
  refine Iff.trans ⟨fun e ↦ by rw [e],fun e ↦ Trail.ext rfl (funext fun j ↦ ?_)⟩ iff
  obtain rfl|ne := eq_or_ne j i
  · exact e
  exact M.test_other _ _ _ _ _ _ _ ne

lemma Mask.separate (e : Seed r) {i j a b x} (ha : M.Mask s P p i a x) (hb : M.Mask s P p j b x)
    (hne : (⟨i,a⟩ : Σ l, (M.game s P l).Seat) ≠ ⟨j,b⟩) :
    M.test s P e p i a x ≠ M.test s P e p j b x := by
  rcases lt_trichotomy i j with l|rfl|g
  · exact (ha.2.higher l hb.2.1).elim
  · intro eq; have h := congrArg (fun t : M.Trail ↦ t.cmd i) eq
    rw [M.test_cmd,M.test_cmd,Option.some.injEq] at h
    obtain rfl : a = b := (M.plan s P e p x.1 i).play_injective (congrArg Key.label h)
    exact hne rfl
  · exact (hb.2.higher g ha.2.1).elim

/-! ## Causality -/

variable (M s P e) {q : Page (M.game s P)}

lemma plan_congr {y : M.Ages} {i} (h : p.slip i = q.slip i) :
    M.plan s P e p y i = M.plan s P e q y i := by rw [plan,plan,h]

lemma target_pilot (h : p.slip ⊥ = q.slip ⊥) {x} (hx : M.Pilot x) :
    M.target s P e p x = M.target s P e q x := by
  refine Trail.ext rfl (funext fun i ↦ ?_)
  obtain rfl|lt := (bot_le (a:=i)).eq_or_lt
  · rw [M.target_active _ _ _ _ (M.active_bot _ _),M.target_active _ _ _ _ (M.active_bot _ _),
      M.plan_congr s P e h,
      (M.plan s P e q x.1 ⊥).target_initial p.bin q.bin (M.pilot_initial hx)]
  · rw [M.target_inactive _ _ _ _ (hx.higher _ lt),M.target_inactive _ _ _ _ (hx.higher _ lt)]

omit [M.Sharp] in
lemma mask_congr (i a) (hp : a ≤ (p.wins i).1) (hq : a ≤ (q.wins i).1)
    (hb : i ≠ ⊥ → p.bin = q.bin) :
    M.Mask s P p i a = M.Mask s P q i a := by
  ext x
  rw [Mask,Mask,and_iff_right hp,and_iff_right hq]
  obtain rfl|ne := eq_or_ne i ⊥
  · rw [M.probe_bot,M.probe_bot]
  rw [hb ne]

lemma test_congr {i a x}
    (hp : M.Mask s P p i a x) (hq : M.Mask s P q i a x)
    (hb : i ≠ ⊥ → p.bin = q.bin)
    (past : ∀ j < i, p.slip j = q.slip j)
    (play : ∀ l ≤ a, (p.slip i).play l = (q.slip i).play l) :
    M.test s P e p i a x = M.test s P e q i a x := by
  refine Trail.ext rfl (funext fun j ↦ ?_)
  obtain rfl|ne := eq_or_ne j i
  · rw [M.test_cmd,M.test_cmd,Option.some.injEq]
    exact Match.probe_eq _ _ _ rfl rfl play
  rw [M.test_other _ _ _ _ _ _ _ ne,M.test_other _ _ _ _ _ _ _ ne]
  rcases lt_or_gt_of_ne ne with l|g
  · simp only [target,M.plan_congr s P e (past j l),hb (bot_le.trans_lt l).ne']
  · rw [M.target_inactive _ _ _ _ (hp.2.higher g),M.target_inactive _ _ _ _ (hq.2.higher g)]

/-! ## Finite chain of cuts -/

instance (i : WithBot ι) : Finite (M.Key i) :=
  .of_surjective (Function.uncurry Key.mk) (by rintro ⟨l,b⟩; exact ⟨(l,b),rfl⟩)

instance : Finite M.Trail :=
  .of_surjective (Function.uncurry Trail.mk) (by rintro ⟨x,c⟩; exact ⟨(x,c),rfl⟩)

instance : Fintype M.Trail := Fintype.ofFinite _

open P2 SharedCat Primary
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (V : Venue r I X)

def cuts (p : Page (M.game s P)) : Finset X :=
  (univ.filter (M.Used s P e p)).biUnion fun t ↦ {(t.chord V s).base, (t.chord V s).tip}

lemma mem_cuts {a} :
    a ∈ M.cuts s P e V p ↔ ∃ t, M.Used s P e p t ∧
      (a = (t.chord V s).base ∨ a = (t.chord V s).tip) := by simp [cuts]

lemma chain [CompleteSpace X] (p : Page (M.game s P)) :
    IsChain (· ≤ ·) (M.cuts s P e V p : Set X) := by
  intro a ha b hb _
  obtain ⟨t,ht,h⟩ := (M.mem_cuts s P e V).mp ha
  obtain ⟨u,hu,k⟩ := (M.mem_cuts s P e V).mp hb
  have lt := ht.ok.le V
  have lu := hu.ok.le V
  obtain rfl|ne := eq_or_ne t u
  · rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact Or.inl le_rfl
    · exact Or.inl lt
    · exact Or.inr lt
    · exact Or.inl le_rfl
  have bt : a ∈ Set.Icc (t.chord V s).base (t.chord V s).tip := by
    rcases h with rfl|rfl
    · exact ⟨le_rfl,lt⟩
    · exact ⟨lt,le_rfl⟩
  have bu : b ∈ Set.Icc (u.chord V s).base (u.chord V s).tip := by
    rcases k with rfl|rfl
    · exact ⟨le_rfl,lu⟩
    · exact ⟨lu,le_rfl⟩
  exact Or.imp (fun l ↦ bt.2.trans (l.trans bu.1)) (fun l ↦ bu.2.trans (l.trans bt.1))
    ((ht.pair hu).apart V ht.ok hu.ok ne)

end Mesh
end BSD.H.Restrict.Geo

/-!
# Intrinsic meaning of a rectangular take
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary Mesh

variable [LinearOrder ι] [Fintype ι]

namespace Mesh
variable (M : Mesh r) (s : Stage r)

lemma tag_fit (i) (l) (T : Finset (M.Site i)) :
    (tag l T).mass s ≤ 1 := by
  rw [Pile.mass_tag]
  calc
    _ ≤ M.area s i * Fintype.card (M.Site i) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ T) (M.area_pos s i).le
    _ ≤ 2 * s.v i := (M.area_mul s i).le.trans (M.areaAll_upper s i)
    _ ≤ 1 := by nlinarith [M.ok.v_le s i,r.ε_pos,r.ε_le]

lemma rectangleOK (i l) (C : Finset (M.Col i)) (y) :
    (tag l (C ×ˢ M.young y)).OK s :=
  ⟨Pile.down_tag l (M.early_product C y), M.tag_fit ..⟩

end Mesh

namespace Slab
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (S : Slab I X) (V : Venue r I X) (M : Mesh r) (s : Stage r)

/-- Intrinsic column of actual depth d and the window for bin b
in an actual width w (positive axes only use depth). -/
def intrinsic {i} : Label r i → ℝ → ℝ → r.Bin → X :=
  WithBot.recBotCoe
    (fun l d w b ↦ V.g.pad V.tint (tube r l (window r b) d w))
    (fun i l d _ _ ↦ S.frame.cut V i (some l) d) i

lemma intrinsic_coe (i : ι) (l : Label r i) (d w b) :
    S.intrinsic V l d w b = S.frame.cut V i (some l) d := rfl

lemma intrinsic_bot (l : Label r ⊥) (d w b) :
    S.intrinsic V l d w b = V.g.pad V.tint (tube r l (window r b) d w) := rfl

variable [CompleteSpace X]

namespace Start
variable {S V}

lemma rectangle_bot (h : S.Start V ⊥) (l)
    {T} (ht : M.Valid T) (htp : 0 < T.len)
    {y} (hy : M.Point y) (yp : 0 < y) :
    S.take V s (tag l (M.cols ⊥ T ×ˢ M.young y)) =
      S.base ⊔ V.g.pad V.tint (region s l T y) := by
  have p := M.region_placed s l (ht.fits htp) ⟨yp,hy.le⟩
  apply eq_of_le_of_size_eq
  · rw [take]
    refine sup_le_sup le_rfl (iSup₂_le ?_)
    rintro ⟨l',c,a⟩ h
    obtain ⟨rfl,m⟩ := mem_tag.mp h
    obtain ⟨hc,ha⟩ := mem_product.mp m
    rw [mark_bot]
    change V.ray (M.column s l' c) (M.upper a) ≤ _
    have q := M.column_placed s l' c
    rw [V.ray_of_pos q.usable (M.upper_pos _) (M.upper_le _)]
    apply V.good.pad_le (by rfl) _ p.usable
    rw [FreqBox.le_iff,FreqBox.band_subset]
    simp only [FreqBox.resize_x,FreqBox.resize_y,FreqBox.resize_h,
      q.x,q.y,q.h,p.x,p.y,p.h,mul_one]
    have le := M.mem_cols.mp hc
    exact ⟨⟨by gcongr; exact s.ℓ_pos.le; exact le.1, by gcongr; exact s.ℓ_pos.le; exact le.2⟩,
      mul_le_mul_of_nonneg_left (M.mem_young.mp ha) s.h_pos.le⟩
  · have x := h.take_size (M.rectangleOK s _ l (M.cols ⊥ T) y)
    rw [Pile.mass_tag,card_product, Nat.cast_mul,M.cols_card ht,M.young_card hy,M.area_bot] at x
    change S = root V at h; subst S
    simp only [root,Chord.len,size_bot,sub_zero] at x ⊢
    rw [x]
    simp only [bot_sup_eq, V.good.pad_size _ p.usable, ← V.tint_eq]
    rw [show M.step * M.step * s.v ⊥ * (T.len * M.n * (y * M.n)) =
      s.v ⊥ * T.len * y by
        linear_combination (s.v ⊥ * T.len * y) * (M.step * M.n + 1) * M.step_mul]
    rw [← p.μ]
    ring

lemma rectangle_coe {i : ι} (h : S.Start V i) (l T) {y} (hy : M.Point y) :
    S.take V s (tag l (M.cols i T ×ˢ M.young y)) =
      S.base ⊔ S.frame.cut V i (some l) (y * s.v i) := by
  apply eq_of_le_of_size_eq
  · rw [take]
    refine sup_le_sup le_rfl (iSup₂_le ?_)
    rintro ⟨l',c,a⟩ m
    obtain ⟨rfl,m'⟩ := mem_tag.mp m
    exact h.mark_mono s (l',c) (M.upper_pos _).le
      (M.mem_young.mp (mem_product.mp m').2) hy.le
  · rw [← sub_left_inj (a:=size S.base), h.take_size (M.rectangleOK ..),
      h.1.single h.2 (some l) ⟨mul_nonneg hy.nonneg (M.ok.v_pos s i).le,
        (mul_le_of_le_one_left (M.ok.v_pos s i).le hy.le).trans (M.extent_le s i)⟩,
      Pile.mass_tag, card_product, M.cols_coe,card_univ,Fintype.card_unique,
      one_mul,M.young_card hy, M.area_coe]
    linear_combination (S.len * y * s.v i) * M.step_mul

lemma take_probe {i} (h : S.Start V i) (l) {a : Entry r} (ha : a.time ≤ s.turn i) (d) :
    S.take V s (tag l (M.probe s i a d)) =
      S.base ⊔ S.intrinsic V l (a.depth i d) a.width a.bin := by
  rw [probe]
  cases i with
  | bot =>
    rw [h.rectangle_bot M s l (M.mini_valid s ha) (mini_len_pos ..)
      (M.probe_point s ha d) (M.probeDepth_pos ..),mini_region,intrinsic_bot]
  | coe i =>
    rw [h.rectangle_coe M s l _ (M.probe_point s ha d), intrinsic_coe,probeDepth,s.v_coe,
      div_mul_cancel₀ _ (s.depth_pos ..).ne']

end Start
end Slab
end BSD.H.Restrict.Geo

/-!
# Canonical placement, locality and exchange
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-!
We choose the canonical roster from a fixed stock of names.
Apply a uniform permutation (part of a shuffle) to obtain a
random injection. For any given page, one can permute the seed
to realize the page's rosters exactly as canonical ones.

Canonical placement has good locality properties under change
of stage:

* On an axis where the stage face doesn't change, standard keys
  don't change if also plan choices fixed.
* On an axis where the face may change but through some blocks
  the probe scales are unchanged, the projected pad endpoint
  through those blocks in a fixed slab is unchanged.

We also record an exchange of a winning label with a pad label.
-/

def Shuffle.relabel {i : WithBot ι} (e : Equiv.Perm (Label r i)) : Equiv.Perm (Shuffle r i) where
  toFun h := e.trans h
  invFun h := e.symm.trans h
  left_inv _ := Equiv.ext fun _ ↦ by simp
  right_inv _ := Equiv.ext fun _ ↦ by simp

/-- Schedules on one axis. -/
abbrev ListPad (r : Round ι) := r.Bin → Entry r

def ByTime (A : ListPad r) (n : ℕ) := ∀ j, (A j).time ≤ n

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r)
variable {i : WithBot ι}

variable {A B : ListPad r}

def ref (h : ByTime A (s.turn i)) (e : Shuffle r i) : M.Roster s i :=
  ⟨(M.stock i).trans e.toEmbedding,A,h⟩

lemma Scheme.byTime {M : Mesh r} {s} (P : M.Scheme s) (i y) :
    ByTime (P.pick i y) (s.turn i) :=
  fun _ ↦ (P.small ..).le

lemma realize [M.Sharp] (P : M.Scheme s) (p : Page (M.game s P)) :
    ∃ σ : Equiv.Perm (Seed r),
      ∀ u i y, (M.plan s P u p y i).roster = M.ref s (P.byTime i y) ((σ u) i) := by
  choose π h using fun i ↦ Equiv.Perm.exists_extending_pair _ _
    (M.stock i).injective ((p.slip i).names.trans (M.ticket s P i)).injective
  exact ⟨Equiv.piCongrRight (fun i ↦ Shuffle.relabel (π i)), fun u i y ↦
    Roster.ext (by ext x : 1; exact congrArg (u i) (h i x).symm) rfl⟩

lemma exchange (h : ByTime A (s.turn i)) (c : Chair r) :
    ∃ σ : Equiv.Perm (Shuffle r i), ∀ e,
      (M.ref s h (σ e)).pads (past c.1) = (M.ref s h e).pads (past c.1) ∧
      (M.ref s h (σ e)).win = (M.ref s h e).pad c := by
  let f := M.stock i
  let x := f none
  let y := f (some c)
  let σ := Shuffle.relabel (Equiv.swap x y)
  refine ⟨σ, fun e ↦ ⟨?_,congrArg e (Equiv.swap_apply_left x y)⟩⟩
  apply biUnion_congr rfl
  intro k hk
  have ne := (mem_past.mp hk).ne
  apply biUnion_congr rfl
  intro t _
  have pd : (M.ref s h (σ e)).pad ⟨k,t⟩ = (M.ref s h e).pad ⟨k,t⟩ := by
    change e (Equiv.swap x y (f _)) = _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · rfl
    · exact f.injective.ne (by simp)
    · exact f.injective.ne (fun hh ↦ ne (congrArg (fun c : Chair r ↦ c.1) (Option.some.inj hh)))
  rw [pd]
  rfl

variable {s} {t : Stage r}

lemma probe_congr (h : s.face i = t.face i) (j d) :
    M.probe s i j d = M.probe t i j d := by
  cases i with
  | bot => simp only [probe,mini,probeDepth,Stage.ℓ,Stage.depth,Stage.turn,h]
  | coe i => simp only [probe,M.cols_coe,probeDepth,Stage.depth,Stage.turn,h]


lemma pads_congr (ha : ByTime A (s.turn i)) (hb : ByTime B (t.turn i))
    (e : Shuffle r i) (h : s.face i = t.face i) {F}
    (eq : ∀ j ∈ F, A j = B j) :
    (M.ref s ha e).pads F = (M.ref t hb e).pads F := by
  refine biUnion_congr rfl (fun j hj ↦ biUnion_congr rfl (fun c _ ↦ ?_))
  exact congrArg (tag ((M.ref s ha e).pad ⟨j,c⟩)) (show M.probe s i (A j) c = M.probe t i (B j) c
    by rw [M.probe_congr h,eq j hj])

lemma key_congr (ha : ByTime A (s.turn i)) (hb : ByTime B (t.turn i))
    (e : Shuffle r i) (h : s.face i = t.face i) (eq : A = B) (F b z) :
    (M.ref s ha e).key F b z = (M.ref t hb e).key F b z := by
  rw [Roster.key_eq, Roster.key_eq, Roster.plus, Roster.plus,
    M.pads_congr ha hb e h (fun j _ ↦ congrFun eq j)]
  rfl

variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (S : Slab I X) (V : Venue r I X)

/-- Pad endpoint by intrinsic rectangles, defined even for invalid schedules. -/
def vault (e : Shuffle r i) (A : ListPad r) (F : Finset r.Bin) :=
  S.base ⊔ ⨆ (c : Chair r) (_ : c.1 ∈ F),
    S.intrinsic V (e (M.stock i (some c))) ((A c.1).depth i c.2) (A c.1).width (A c.1).bin

lemma endpoint [CompleteSpace X] (h : S.Start V i) (ha : ByTime A (s.turn i))
    (e : Shuffle r i) (F) :
    S.take V s ((M.ref s ha e).pads F) = M.vault S V e A F := by
  apply le_antisymm
  · refine sup_le le_sup_left (iSup₂_le ?_)
    rintro ⟨l,z⟩ m
    obtain ⟨c,hc,rfl,mc⟩ := (M.ref s ha e).mem_pads.mp m
    refine (S.mark_take V s (P:=tag _ (M.probe s i (A c.1) c.2))
      (mem_tag.mpr ⟨rfl,mc⟩)).trans ?_
    rw [h.take_probe M s _ (ha c.1)]
    exact sup_le_sup le_rfl (le_iSup₂_of_le c hc le_rfl)
  · refine sup_le (S.base_take ..) (iSup₂_le fun c hc ↦ ?_)
    refine le_trans (le_sup_right (a:=S.base)) ?_
    rw [← h.take_probe M s _ (ha c.1)]
    refine S.take_mono V s ?_
    rintro ⟨l,z⟩ m
    exact (M.ref s ha e).mem_pads.mpr ⟨c,hc,mem_tag.mp m⟩

end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
