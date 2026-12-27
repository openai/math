module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Arena.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Tray

/-!
Grid extension lemma and patching corollary.
-/

@[expose] public noncomputable section

/-!
Extending to any downset.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

open scoped Classical
variable {Y : Yard} {A : Pack Y} {s : Finset ℝ} {z w : Tile Y}
variable {D G : Set (Tile Y)} {i : ℝ} {f : ℝ}

variable {P Q : Box Y} {c : Dyes Y}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}

variable {u v : a.E s}

/-- For the short chain grid at one tuple: strict predecessor sum,
full principal sum. -/
def step (z : Tile Y) (i : ℝ) : ℕ → Finset (Stamp Y)
  | 0 => (z i).before
  | _+1 => (z i).down

lemma step_mono : Monotone (step z i) := by
  apply monotone_nat_of_le_succ
  rintro (_|_)
  · exact Stamp.before_sub _
  · exact Finset.Subset.rfl

def corner (z : Tile Y) (d : ℝ → ℕ) : Box Y := fun i => step z i (d i)
variable {d e : ℝ → ℕ}
lemma corner_mono (h : d ≤ e) : corner z d ≤ corner z e :=
  fun i => step_mono (h i)

lemma corner_closed : ClosedBox (corner z d) := by
  intro i
  simp only [corner]
  match d i with
  | 0 => simp only [step, Stamp.mem_before]; exact fun _ h _ l => l.trans_lt h
  | _+1 => simp only [step, Stamp.mem_down]; exact fun _ h _ l => l.trans h

def ceiling (s : Finset ℝ) (A : Pack Y) (i : ℝ) : ℕ :=
  if i ∈ s.erase A.r then 1 else 0

lemma points_corner (hz : Here s A z) (lt : d < ceiling s A) :
    points s A (corner z d) ⊆ {w | Prev s A w z ∧ w ≠ z} := by
  intro w hw
  constructor
  · refine hw.1.toPrev hz (fun i hi => Stamp.mem_down.mp ?_)
    simpa [corner, ceiling, hi, step] using corner_mono lt.le i (hw.2 i hi)
  · rintro rfl
    apply lt.not_ge
    intro i
    unfold ceiling
    split
    · rename_i hi
      apply le_of_not_gt
      intro n
      have bad : w i ∈ (w i).before := step_mono (show d i ≤ 0 from Nat.le_of_lt_succ n) (hw.2 i hi)
      simp at bad
    · exact Nat.zero_le _

lemma exists_corner (hz : Here s A z) (p : Prev s A w z) (ne : w ≠ z) :
    ∃ d, d < ceiling s A ∧ w ∈ points s A (corner z d) := by
  obtain ⟨i, h⟩ : ∃ i, w i ≠ z i := by
    by_contra! all
    exact ne (Tile.ext (funext all))
  have hi : i ∈ s.erase A.r := by
    by_contra n; exact h (p.off i n)
  refine ⟨Function.update (ceiling s A) i 0, ?_, hz.prev p, fun j hj => ?_⟩
  · refine lt_of_le_not_ge (fun j => ?_) (fun h => ?_)
    · obtain rfl | ne := eq_or_ne j i
      · simp [ceiling, hi]
      · simp [ne]
    · simpa [ceiling, hi] using h i
  · obtain rfl | ne := eq_or_ne j i
    · simpa [corner, step] using lt_of_le_of_ne (p.le j) h
    · simpa [corner, ne, ceiling, hj, step, Stamp.mem_down] using p.le j

def tray (s : Finset ℝ) (A : Pack Y) (c : Dyes Y) (z : Tile Y) :
    Tray s A.r where
  top := ceiling s A
  parked _ hi := _root_.ite_eq_right hi
  w i j := ∑ x ∈ step z i j, c i x

namespace Silk

variable (g : Silk Y f s A c) {p : Tile Y → a.E s}
include g

lemma fine : (tray s A c z).Fine (Y.fielding f) ⊤ where
  sub := g.face
  root := g.root
  fee := le_top
  pool h := (h rfl).elim
  zero h := (h rfl).elim
  mono i _ _ _ h _ :=
    Finset.sum_le_sum_of_subset_of_nonneg (step_mono h) (fun _ _ _ => Window.zero_le _)
  short i hi := by
    change i ∈ s.erase A.r at hi
    simpa only [tray, Tray.test, ceiling, _root_.ite_eq_left hi, step, Shape.Narrow] using g.short i hi (z i)

/-- Represent the data on the union of predecessor boxes below z:
product calculation on each box, then short chain-grid extension. -/
lemma boundary (hz : Here s A z)
    (q : Coherent a A c {w | Prev s A w z ∧ w ≠ z} p) :
    ∃ u, Matches a A c {w | Prev s A w z ∧ w ≠ z} u p := by
  choose! x hx using (fun d (lt : d < ceiling s A) =>
    g.product corner_closed (q.mono (points_corner hz lt)))
  have compat (d) (lt : d < ceiling s A) (e) (le : e ≤ d) :
      matchBox a A c (corner z e) (x d) (x e) :=
    g.detect corner_closed fun w hw =>
      (hx d lt w (points_mono (corner_mono le) hw)).trans (hx e (le.trans_lt lt) w hw).symm
  obtain ⟨u, r⟩ := g.fine.fill_boundary a x compat
  refine ⟨u, fun w hw => ?_⟩
  obtain ⟨d, lt, h⟩ := exists_corner hz hw.1 hw.2
  have j : matchBox a A c (corner z d) u (x d) := r d lt
  exact (j.point g corner_closed h).trans (hx d lt w h)

lemma lift_aux (lo : Low s A D) (cl : ClosedBox P) (sub : D ⊆ points s A P)
    (q : Coherent a A c D p) : ∃ u, Matches a A c D u p := by
  induction e : (points s A P \ D).ncard using Nat.strong_induction_on generalizing D p with
  | h n ih =>
    by_cases rev : points s A P ⊆ D
    · obtain ⟨u, h⟩ := g.product cl (q.mono rev)
      exact ⟨u, h.mono sub⟩
    obtain ⟨z, m⟩ := (points_fin.sdiff (t := D)).exists_minimal
      (sdiff_nonempty.mpr rev)
    obtain ⟨hz, nz⟩ := m.1
    have down : {w | Prev s A w z ∧ w ≠ z} ⊆ D := by
      rintro w ⟨r, ne⟩
      by_contra wn
      exact ne (le_antisymm r.order (m.2 ⟨cl.low.down _ hz _ r, wn⟩ r.order))
    obtain ⟨u, h⟩ := g.boundary hz.1 (q.mono down)
    have sub' : insert z D ⊆ points s A P := insert_subset hz sub
    have lt : (points s A P \ insert z D).ncard < n := by
      rw [← e]
      exact ncard_lt_ncard ⟨sdiff_subset_sdiff Subset.rfl (subset_insert z D),
        fun r => (r m.1).2 (mem_insert ..)⟩ (points_fin.sdiff)
    have lo' : Low s A (insert z D) :=
      ⟨fun _ hw => (sub' hw).1, by
        rintro v (rfl | hv) w r
        · exact (em (w = v)).imp_right (fun ne => down ⟨r, ne⟩)
        · exact .inr (lo.down v hv w r), lo.fin.insert z⟩
    let p' := Function.update p z u
    have eq w (hw : w ∈ D) : p' w = p w :=
      Function.update_of_ne (ne_of_mem_of_not_mem hw nz) ..
    have q' : Coherent a A c (insert z D) p' := by
      rintro v (hv | hv) w r
      · subst v
        obtain rfl | ne := eq_or_ne w z
        · exact rfl
        rw [eq w (down ⟨r, ne⟩)]
        simpa [p'] using h w ⟨r, ne⟩
      · rw [eq v hv, eq w (lo.down v hv w r)]
        exact q v hv w r
    obtain ⟨x, hx⟩ := ih _ lt lo' sub' q' rfl
    exact ⟨x, fun w hw => eq w hw ▸ hx w (.inr hw)⟩

/-- Lift a compatible assignment on any downset. Add one tuple at a time,
filling from its boundary, until reaching an enclosing product. -/
lemma lift (lo : Low s A D) (q : Coherent a A c D p) :
    ∃ u, Matches a A c D u p := by
  obtain ⟨P, cl, sub⟩ := points_bound lo.fin lo.here
  exact g.lift_aux lo cl sub q

end Silk
end Echo
end BSD.P3.Pocket

/-!
Consequences of full grid extension.
-/

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {x y : a.E s}

def cloth (A : Pack Y) : Dyes Y :=
  fun _ u => u.leaf A.d

lemma On.silk (h : On k s o A z) : Silk Y f s A (cloth A) where
  face := h.face
  root := h.root
  sep _ _ _ _ u v := Stamp.apart u v _
  short _ _ u := u.window_short _

lemma leaf_pred (A : Pack Y) {u v : Stamp Y} (lt : u < v) :
    u.window A.d ≤ v.offset A.d :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ h => Stamp.mem_before.mpr ((Stamp.mem_down.mp h).trans_lt lt))
    (fun _ _ _ => Window.zero_le _)

lemma On.here (h : On k s o A z) : Here s A z :=
  fun _ => h.off_leaf

variable {F : Finset ℝ} {G : Set (Tile Y)}

lemma sub_mem_match :
    x - y ∈ whole a s A z ↔ matchBox a A (cloth A) (pointBox z) x y :=
  sub_mem_whole

lemma Avoid.prev (h : Avoid s A z F w) {v} (r : Prev s A v w) : Avoid s A z F v := by
  obtain ⟨i, hi, n, u⟩ := h
  exact ⟨i, hi, n, fun g => u (g.trans (r.le i))⟩

lemma avoid_irrefl : ¬ Avoid s A z F z := by simp [Avoid]

lemma On.intersection_zero (h : On k s o A z)
    (sd : a.Clear (z.slot A s) (z.offsets A F) ⊤ x)
    (r : Prev s A w z) (av : Avoid s A z F w) :
    matchBox a A (cloth A) (pointBox w) x 0 := by
  obtain ⟨i, hi, n, u⟩ := av
  let T := (z.slot A s).set i (z.offsets A F i)
  have live : (Y.fielding f).Live T := h.live.set ..
  rw [← sub_mem_match, sub_mem_whole]
  refine Arena.read_over (v := (w.slot A s).w) live ?_ ((sd i hi).trans (map_zero _).symm)
  intro j hj
  obtain rfl | ne := eq_or_ne j i
  · simpa [T, Tile.slot, Shape.set, Tile.offsets, n] using leaf_pred A (lt_of_le_not_ge (r.le j) u)
  · simpa [T, Shape.set, ne] using r.over j hj

/-- On a union of downsets, glue a value below one tuple to zero
on a downset of preceding readings, then lift by grid extension. -/
lemma On.patch (h : On k s o A z) (fin : G.Finite)
    (here : ∀ w ∈ G, Here s A w) (av : ∀ w ∈ G, Avoid s A z F w)
    (sd : a.Clear (z.slot A s) (z.offsets A F) ⊤ x) :
    ∃ y : a.E s, x - y ∈ whole a s A z ∧ ∀ w ∈ G, y ∈ whole a s A w := by
  classical
  obtain ⟨P, cl, sub⟩ := points_bound (fin.insert z) (s := s) (A := A) (by
    rintro w (rfl | hw)
    · exact h.here
    · exact here _ hw)
  let D := points s A P ∩ {w | Prev s A w z ∨ Avoid s A z F w}
  have lo : Low s A D :=
    ⟨fun _ hw => hw.1.1, fun _ hw _ r =>
      ⟨cl.low.down _ hw.1 _ r, hw.2.imp (r.trans ·) (·.prev r)⟩,
      points_fin.inter_of_left _⟩
  let p w := if Avoid s A z F w then 0 else x
  have q : Coherent a A (cloth A) D p := by
    intro w hw v r
    unfold p
    by_cases av : Avoid s A z F w
    · rw [_root_.ite_eq_left av, _root_.ite_eq_left (av.prev r)]
      rfl
    · rw [_root_.ite_eq_right av]
      split
      · exact h.intersection_zero sd (r.trans (hw.2.resolve_right av)) ‹_›
      · rfl
  obtain ⟨y, m⟩ := h.silk.lift lo q
  refine ⟨y, sub_mem_match.mpr ?_, fun w hw => ?_⟩
  · simpa [p, avoid_irrefl] using (m z ⟨sub (mem_insert ..), .inl (.refl ..)⟩).symm
  · rw [← sub_zero y, sub_mem_match]
    simpa [p, av w hw] using m w ⟨sub (.inr hw), .inr (av w hw)⟩

end Echo
end BSD.P3.Pocket

/-!
Time sheaf for a grid slot.
-/

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

open scoped Classical
variable {Y : Yard} {A : Pack Y} {s : Finset ℝ} {z w : Tile Y}
variable {D G : Set (Tile Y)} {i : ℝ} {f : ℝ}

variable {P Q : Box Y} {c : Dyes Y}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}

variable {u v : a.E s}

def screen (q : ℝ → Window) (c : Dyes Y) : Dyes Y :=
  fun i x => c i x * q i

lemma paint_screen (q : ℝ → Window) :
    (paint A s (screen q c) P).w = (paint A s c P).w * q := by
  funext i
  simp only [paint, screen, ← Finset.sum_mul, Pi.mul_apply]

lemma Silk.screen (g : Silk Y f s A c) (q : ℝ → Window) :
    Silk Y f s A (screen q c) where
  face := g.face
  root := g.root
  sep i hi x y n m := (g.sep i hi x y n m).mono
    tsupport_mul_subset_left tsupport_mul_subset_left
  short i hi x := by
    obtain ⟨l, r, wid, h⟩ := g.short i hi x
    simp only [Echo.screen, ← Finset.sum_mul]
    exact ⟨l, r, wid, fun _ ht =>
      h _ (pos_of_mul_pos_left ht ((q i).nonneg _))⟩

/-- Grid slot as panel. -/
def panel (s : Finset ℝ) (A : Pack Y) (c : Dyes Y) (D : Set (Tile Y)) :
    Arena.Panel ⟨s, A.r, 0⟩ where
  ι := D
  cap z := (paint A s c (pointBox z)).w
  edge z w := Prev s A z w
  refl _ := .refl ..
  le _ _ p := paint_over fun i _ _ h => Stamp.mem_down.mpr ((Stamp.mem_down.mp h).trans (p.le i))

lemma match_screen (q : ℝ → Window) :
    matchBox a A (screen q c) P u v ↔
      a.read ⟨s, A.r, (paint A s c P).w * q⟩ ⊤ u =
      a.read ⟨s, A.r, (paint A s c P).w * q⟩ ⊤ v := by
  rw [← paint_screen]
  rfl

/-- Fullness for the time-sheaf argument. With any common cutoffs,
we still have a grid; thus lift compatible data. -/
lemma panel_full (g : Silk Y f s A c) (lo : Low s A D) :
    (panel s A c D).Full a := by
  intro q _ p h
  let F (z : Tile Y) : a.E s := if hz : z ∈ D then p ⟨z, hz⟩ else 0
  have eq z (hz : z ∈ D) : F z = p ⟨z, hz⟩ := _root_.dite_eq_left hz
  obtain ⟨x, hx⟩ := (g.screen q).lift lo (p := F) (by
    intro z hz w e
    rw [match_screen, eq z hz, eq w (lo.down z hz w e)]
    exact (h ⟨w, _⟩ ⟨z, _⟩ e).symm)
  refine ⟨x, ?_⟩
  rintro ⟨z, hz⟩
  have m := (match_screen q).mp (hx z hz)
  rw [eq z hz] at m
  exact m.symm

/-- Product calculation on germs too: the principal-slot germs on a product
together detect the germ on the window sums. -/
lemma Silk.detect_germ (g : Silk Y f s A c) (cl : ClosedBox P) {t}
    (h : ∀ z ∈ points s A P, a.Mute (paint A s c (pointBox z)) t u v) :
    a.Mute (paint A s c P) t u v := by
  let M := panel s A c (points s A P)
  have : Finite M.ι := points_fin
  obtain ⟨ε, r, same⟩ := (Arena.Panel.same_pure_iff (P := M) ⟨g.face, g.root⟩).mpr
    (fun ⟨z, hz⟩ => h z hz)
  obtain ⟨q, k⟩ := Shape.aperture g.root t (half_pos r)
  have m : matchBox a A (Echo.screen q c) P u v := by
    apply (g.screen q).detect cl
    intro z hz
    let T := paint A s c (pointBox z)
    exact (match_screen q).mpr (same ⟨z, hz⟩ _ ⟨k.over (T := T),
      fun _ => (k.tighten (T := T)).mono_foot (half_lt_self r)⟩)
  let T := paint A s c P
  let U := T.atW (T.w * q)
  have l : (Y.fielding f).Live U := ⟨g.face, g.root⟩
  exact Arena.Mute.resize (T := U) (v := T.w) l (k.route (T := T))
    (Arena.Mute.of_read l ((match_screen q).mp m))

end Echo
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
