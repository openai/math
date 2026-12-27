module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Patch

/-!
Measurement lifting and associated gradeds.
-/

@[expose] public noncomputable section

/-!
Extension and measurement lifting by patching final kernels.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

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

section
variable (g : k.Good f) {F : Finset ℝ}
include g

lemma On.whole_le_cut (h : On k s o A z) :
    whole a s A z ≤ cut a k s A z :=
  fun _ hx => LinearMap.mem_ker.mpr (a.cut_zero (h.ok g) le_top (LinearMap.mem_ker.mp hx))

lemma cut_via (g' : k'.Good f)
    (h : On k s o A z) {o'} (r : On k' s' o' A w) (e : s ⊆ s')
    (over : (z.slot A s).Over (w.slot A s').w)
    (d : w.depth A (k' A) f ≤ z.depth A (k A) f)
    (hx : x ∈ cut a k s A z) :
    a.via e x ∈ cut a k' s' A w :=
  LinearMap.mem_ker.mpr
    ((a.narrow (h.ok g) (r.ok g') e rfl over d).zero (LinearMap.mem_ker.mp hx))

lemma On.dies_of_pred (h : On k s o A z)
    (p : ∀ i ∈ s.erase A.r, i ∉ F → ∀ u < z i, x ∈ cut a k s A (z.set i u)) :
    Dies a k s A z F x := by
  intro i hi
  by_cases fi : i ∈ F
  · exact a.dead_leaf ((h.layer' g).drop hi) hi (by simp [Tile.offsets, fi]) _
  · unfold Tile.offsets
    rw [_root_.ite_eq_right fi]
    exact a.offset_zero h.play g h.face h.root hi x
      (fun u lt => LinearMap.mem_ker.mp (p i hi fi u lt))

lemma On.lift_dies (h : On k s o A z) (p : Dies a k s A z F x) :
    ∃ y : a.E s, a.Clear (z.slot A s) (z.offsets A F) ⊤ y ∧ x - y ∈ cut a k s A z := by
  obtain ⟨y, eq, e⟩ := a.lift_full (h.layer' g) x p
  exact ⟨y, e, LinearMap.mem_ker.mpr (by rw [map_sub, eq, sub_self])⟩

end

variable {F : Finset ℝ} {G : Set (Tile Y)}

/-- Measured discrepancy correction. A tuple reading in the simultaneous
kernel can be realized with zeros at the indicated readings. -/
lemma On.patch_cut (g : k.Good f) (h : On k s o A z) (fin : G.Finite)
    (here : ∀ w ∈ G, Here s A w)
    (av : ∀ w ∈ G, Avoid s A z F w) (dx : Dies a k s A z F x) :
    ∃ y : a.E s, x - y ∈ cut a k s A z ∧ ∀ w ∈ G, y ∈ whole a s A w := by
  obtain ⟨u, su, xu⟩ := h.lift_dies g dx
  obtain ⟨y, uy, p⟩ := h.patch fin here av su
  refine ⟨y, ?_, p⟩
  rw [← sub_add_sub_cancel x u y]
  exact add_mem xu (h.whole_le_cut g uy)

/-- Downset on the face, contained in the cell. -/
structure Grid (k : Dial Y) (s : Finset ℝ) (A : Pack Y) (G : Set (Tile Y)) : Prop where
  ok : ∀ z ∈ G, On k s false A z
  down : ∀ z ∈ G, ∀ w, Prev s A w z → w ∈ G
  fin : G.Finite

lemma grid (g : k.Good f) : Grid k s A {z | On k s o A z} where
  ok _ hz := (show On .. from hz).loosen
  down _ hz _ := (show On .. from hz).prev g
  fin := (keys_finite g).subset (fun _ hz => (show On .. from hz).toKey)

/-- Induction through a finite ordered list of constraints. -/
lemma through {α : Type*} [LinearOrder α] {S : Set α} (fin : S.Finite)
    (P : Set α → Prop)
    (empty : P ∅)
    (step : ∀ z ∈ S, P (S ∩ Iio z) → P (S ∩ Iic z)) : P S := by
  suffices all : ∀ T : Finset α, (↑T : Set α) ⊆ S →
      (∀ z ∈ T, ∀ w ∈ S, w < z → w ∈ T) → P T by
    have ST := fin.coe_toFinset
    rw [← ST]
    apply all _ (by rw [ST])
    intro _ _ w hw _
    exact fin.mem_toFinset.mpr hw
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ _
    rw [Finset.coe_empty]
    exact empty
  | insert z T h ih =>
    intro sub down
    have hz := Finset.mem_insert_self z T
    have lo (w : α) (hw : w ∈ S) (lt : w < z) : w ∈ T :=
      (Finset.mem_insert.mp (down z hz w hw lt)).resolve_left lt.ne
    have sub' : (↑T : Set α) ⊆ S := fun _ hw => sub (Finset.mem_insert_of_mem hw)
    have eq : S ∩ Iio z = ↑T :=
      Set.ext fun w => ⟨fun m => lo _ m.1 m.2, fun m => ⟨sub' m, h w m⟩⟩
    have p := step z (sub hz) (by
      rw [eq]
      exact ih sub' (fun x hx w hw lt => lo _ hw (lt.trans (h x hx))))
    have ii : Iic z = insert z (Iio z) := Set.ext fun _ => le_iff_eq_or_lt
    rw [ii, inter_insert_of_mem (sub hz), eq] at p
    rw [Finset.coe_insert]
    exact p

lemma Grid.change_mem (H : Grid k s A G) (hz : z ∈ G)
    (hi : i ∈ s.erase A.r) {u} (lt : u < z i) :
    z.set i u ∈ G ∩ Iio z :=
  ⟨H.down z hz _ (prev_change hi lt),
   lt_of_le_of_ne (prev_change hi lt).order (change_ne lt)⟩

lemma Grid.avoid (H : Grid k s A G) (hz : z ∈ G) (hw : w ∈ G ∩ Iio z) :
    Avoid s A z ∅ w :=
  avoid_raw (H.ok _ hz) (H.ok _ hw.1) fun p => (mem_Iio.mp hw.2).not_ge p.order

variable (g : k.Good f)
include g

/-- A measured representative vanishing on the intersection with a second
grid can be lifted to give full zeros on that second grid. -/
lemma Grid.improve {S} (H : Grid k s A G) (K : Grid k' s A S)
    (mt : ∀ z ∈ G ∩ S, x ∈ cut a k s A z) :
    ∃ y, (∀ z ∈ S, y ∈ whole a s A z) ∧ ∀ z ∈ G, x - y ∈ cut a k s A z := by
  apply through H.fin (fun T =>
    ∃ y, (∀ z ∈ S, y ∈ whole a s A z) ∧ ∀ z ∈ T, x - y ∈ cut a k s A z)
  · exact ⟨0, fun _ _ => zero_mem _, by simp⟩
  rintro z hz ⟨y, zs, p⟩
  have h := H.ok z hz
  by_cases ins : z ∈ S
  · refine ⟨y, zs, fun w hw => ?_⟩
    rcases (mem_Iic.mp hw.2).eq_or_lt with rfl | lt
    · exact sub_mem (mt _ ⟨hz, ins⟩) (h.whole_le_cut g (zs _ ins))
    · exact p _ ⟨hw.1, lt⟩
  have dx := h.dies_of_pred g (x := x - y) (F := ∅)
    (fun _ hi _ _ lt => p _ (H.change_mem hz hi lt))
  have av : ∀ w ∈ (G ∩ Iio z) ∪ S, Avoid s A z ∅ w := by
    rintro w (hw | hw)
    · exact H.avoid hz hw
    · exact avoid_raw h (K.ok w hw) fun q => ins (K.down w hw z q)
  obtain ⟨v, vz, zv⟩ := h.patch_cut g ((H.fin.inter_of_left _).union K.fin)
    (by
      rintro w (hw | hw)
      · exact (H.ok w hw.1).here
      · exact (K.ok w hw).here) av dx
  refine ⟨y + v, fun w hw => add_mem (zs _ hw) (zv w (.inr hw)), fun w hw => ?_⟩
  rw [← sub_sub]
  rcases (mem_Iic.mp hw.2).eq_or_lt with rfl | lt
  · exact vz
  · exact sub_mem (p _ ⟨hw.1, lt⟩)
      ((H.ok _ hw.1).whole_le_cut g (zv w (.inl ⟨hw.1, lt⟩)))

open CategoryTheory.Limits
variable [limits : HasLimitsOfSize.{0,0} C] [exactLim : AB5StarOfSize.{0,0} C]
  [pres : PreservesLimitsOfSize.{0,0} (FM.embedding C)]
omit limits exactLim pres

include limits exactLim pres in
/-- Local gluing on a cell or its overlap. -/
lemma paste {ι : Type*} (D : ι → (ℝ → ℝ) → Prop) (v : ι → a.E s)
    (op : ∀ i, Open s (D i))
    (cov : ∀ z, On k s o A z → ∀ t, (z.slot A s).Foot t → ∃ i, D i t)
    (agree : ∀ i j t, D i t → D j t → Heard a k s o A t (v i) (v j)) :
    ∃ x, ∀ i t, D i t → Heard a k s o A t x (v i) := by
  by_cases h : ∃ z, On k s o A z
  swap
  · exact ⟨0, fun _ _ _ z hz => (h ⟨z, hz⟩).elim⟩
  obtain ⟨z, hz⟩ := h
  have H := grid g (s := s) (o := o) (A := A)
  have lo : Low s A {z | On k s o A z} :=
    ⟨fun _ hw => (H.ok _ hw).here, H.down, H.fin⟩
  obtain ⟨x, m⟩ := Arena.Panel.drivers
    ⟨hz.face, hz.packed A.mem⟩ D (panel_full hz.silk lo) v op
    (fun ⟨w, hw⟩ t ft => cov w hw t ft)
    (fun ⟨w, hw⟩ t _ i j hi hj => agree i j t hi hj w hw)
  exact ⟨x, fun i t hi w hw => (m i t hi).top ⟨w, hw⟩⟩

/-- Lift vanishing through a test change that keeps the overlap threshold. -/
lemma lift_blank_full (g' : k'.Good f) (eq : (k' A).h = (k A).h)
    (hx : x ∈ blank a k s true A) :
    ∃ y, x - y ∈ blank a k s false A ∧
      ∀ z, On k' s true A z → y ∈ whole a s A z := by
  have H := grid g (s := s) (o := false) (A := A)
  have K := grid g' (s := s) (o := true) (A := A)
  have mt (z) (h : On k s false A z ∧ On k' s true A z) :
      x ∈ cut a k s A z :=
    mem_blank.mp hx z
      ⟨⟨h.1.play, fun _ => (h.2.shade rfl).up eq.ge⟩, h.1.face, h.1.packed, h.1.off⟩
  obtain ⟨y, p, q⟩ := H.improve g K mt
  exact ⟨y, mem_blank.mpr q, p⟩

lemma lift_blank (g' : k'.Good f) (eq : (k' A).h = (k A).h)
    (hx : x ∈ blank a k s true A) :
    ∃ y, y ∈ blank a k' s true A ∧ x - y ∈ blank a k s false A := by
  obtain ⟨y, p, q⟩ := lift_blank_full g g' eq hx
  exact ⟨y, mem_blank.mpr (fun z h => h.whole_le_cut g' (q z h)), p⟩

lemma blank_mono (g' : k'.Good f) (le : k ≤ k') :
    blank a k' s o A ≤ blank a k s o A := by
  intro x hx
  apply mem_blank.mpr; intro z hz
  have h' : On k' s o A z := hz.mono le
  rw [← a.via_refl x]
  exact cut_via g' g h' hz _ (fun _ _ => le_rfl)
    (Tile.depth_mono (Dial.wider le A).Z le_rfl) (mem_blank.mp hx z h')

lemma blank_via (q : k.Show s) (e : s ⊆ s') (p : A.U ⊆ s)
    (hx : x ∈ blank a k s o A) : a.via e x ∈ blank a k s' o A := by
  apply mem_blank.mpr; intro z hz
  have h := hz.toKey.trim_on g q p
  exact cut_via g g h hz e trim_over (z.resize_trim p).depth_ge
    (mem_blank.mp hx _ h)

end Echo
end BSD.P3.Pocket

/-!
Group filtration: optional free leaves use the last zero-layer representative.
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

/-- Readings for groups earlier than z are all zero. -/
def EarlierZero (a : Arena C (Y.fielding f)) (k : Dial Y) (m s : Finset ℝ)
    (o : Bool) (A : Pack Y) (z : Tile Y) (x : a.E s) : Prop :=
  ∀ w, On k s o A w → Basic m A w → w < z → x ∈ cut a k s A w

variable (g : k.Good f)
include g

lemma On.cut_promote (h : On k s o A z) (mk : k.Carries m) (ms : m ⊆ s) :
    cut a k s A (promote m A z) ≤ cut a k s A z := by
  intro x hx
  rw [← a.via_refl x]
  exact cut_via g g (h.promoted g mk ms) h _ (promote_over h.face) promote_depth hx

/-- For joint detection, group representatives suffice. -/
lemma blank_basic (mk : k.Carries m) (ms : m ⊆ s) :
    x ∈ blank a k s o A ↔
      ∀ z, On k s o A z → Basic m A z → x ∈ cut a k s A z := by
  rw [mem_blank]
  exact ⟨fun h z j _ => h z j, fun h _ j =>
    j.cut_promote g mk ms (h _ (j.promoted g mk ms) basic_promote)⟩

/-- With earlier readings zero, the next one lands in
the desired simultaneous kernel. -/
lemma earlier_dies (mk : k.Carries m) (ms : m ⊆ s) (h : On k s o A z)
    (b : Basic m A z) (e : EarlierZero a k m s o A z x) :
    Dies a k s A z (holes m A z) x := by
  refine h.dies_of_pred g (fun _ hi nh _ lt => ?_)
  have j := h.prev g (prev_change hi lt)
  exact j.cut_promote g mk ms (e _ (j.promoted g mk ms) basic_promote
    (h.promote_change_lt b hi nh lt))

/-- All such kernel elements occur, with earlier readings zero. -/
lemma dies_represented (h : On k s o A z) (b : Basic m A z)
    (dx : Dies a k s A z (holes m A z) x) :
    ∃ y, x - y ∈ cut a k s A z ∧ EarlierZero a k m s o A z y := by
  let G := {w | On k s o A w ∧ Basic m A w ∧ w < z}
  have fin : G.Finite := (grid g (o := o)).fin.subset fun _ hw => hw.1
  obtain ⟨y, p, q⟩ := h.patch_cut g fin (fun _ hw => hw.1.here) (fun _ hw =>
    avoid_group h hw.1 b hw.2.1 hw.2.2) dx
  exact ⟨y, p, fun w hw bw lt => hw.whole_le_cut g (q w ⟨hw, bw, lt⟩)⟩

/-- Vanishing through a group is preserved under outside addition. -/
lemma basic_zero_via (mk : k.Carries m) (ms : m ⊆ s) (p : A.U ⊆ s) (e : s ⊆ s')
    (h : On k s' o A z) (b : Basic m A z)
    (hx : ∀ w, On k s o A w → Basic m A w → w ≤ z → x ∈ cut a k s A w) :
    a.via e x ∈ cut a k s' A z := by
  have q : k.Show s := ⟨e.trans h.face, ⟨_, p A.mem⟩, mk.mono ms⟩
  have j := h.toKey.trim_on g q p
  exact cut_via g g j h e trim_over (z.resize_trim p).depth_ge
    (hx _ j (b.trim s) (b.trim_le p ms))

end Echo
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
