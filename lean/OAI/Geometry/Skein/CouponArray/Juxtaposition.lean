import OAI.Geometry.Skein.CouponArray.VerticalDiagrams

/-!
Disjoint little disks place diagrams side by side in the cylinder.
-/

/-! Horizontal action on pictures, summing over contributors. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

open TangleCategory

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {p : P.X}

def diskPlacement (d : LittleDisk Plane) : BoxPlacement := ⟨d, 1⟩

namespace diskPlacement

variable (d : LittleDisk Plane)

lemma pull (x : BoxCoordinates) :
    (diskPlacement d).productScale⁻¹.f x = (d.toHomothety⁻¹.f x.1, x.2) :=
  Prod.ext rfl (by
    change (1 : Homothety ℝ)⁻¹.f _ = _
    rw [inv_one, Homothety.one_f])

lemma push_straight (c : DiskConfig) :
    (diskPlacement d).productScale.push (straight c.frame) = straight
      (DiskConfig.place d c).frame :=
  (diskPlacement d).productScale.push_straight _

lemma isSmoothFamily {d : P.X → LittleDisk Plane} (m : Homothety.SmoothFamilyAt P
      (fun q => (d q).toHomothety) s p) :
    ProductScale.IsSmoothFamily P (fun q => (diskPlacement (d q)).productScale) s p :=
  ⟨m, Homothety.smoothFamilyAt_const _⟩

end diskPlacement

namespace DiagramData

def place (d : LittleDisk Plane) (w : DiagramData) : DiagramData :=
  ⟨DiskConfig.place d w.bot, DiskConfig.place d w.top,
   (diskPlacement d).productScale.push w.wire, Slot.put (diskPlacement d) '' w.slots⟩

lemma slot_place {d : LittleDisk Plane} {w : DiagramData} {g : Slot} (hg : g ∈ (place d w).slots)
    {x : BoxCoordinates} (hx : x ∈ g.block) :
    x.1 ∈ d.closedBall :=
  let ⟨b, _, e⟩ := hg
  (Slot.nest_put b (diskPlacement d) (show x ∈ _ from e.symm ▸ hx)).1

variable {w : P.X → DiagramData} {d : P.X → LittleDisk Plane}

lemma IsRegularFamily.place_side (h : IsRegularFamily P s w)
    (m : Homothety.SmoothFamilyAt P (fun q => (d q).toHomothety) s p)
    (hp : p ∈ s) (x : BoxCoordinates) (hx : x.1 ∉ (d p).openBall) :
    ∀ᶠ z in fiberNhds s (p, x), (DiagramData.place (d z.1) (w z.1)).wire z.2 = 0 := by
  have he : 1 ≤ ‖((diskPlacement (d p)).productScale⁻¹.f x).1‖ :=
    le_of_not_gt hx
  filter_upwards [(((diskPlacement.isSmoothFamily m).inv hp).fiber hp
        x).tendsto_fiberNhds.eventually
    (h.side _ hp _ he)]
  exact fun z hz => (ProductScale.push_eq_zero_iff _).mpr hz

lemma IsRegularFamily.place (h : IsRegularFamily P s w)
    (m : ∀ p ∈ s, Homothety.SmoothFamilyAt P (fun q => (d q).toHomothety) s p) :
    IsRegularFamily P s (fun q => DiagramData.place (d q) (w q)) := by
  have tip (p : P.X) (hp : p ∈ s) (x : BoxCoordinates) (c : P.X → DiskConfig)
      (e : ∀ᶠ z in fiberNhds s (p, (diskPlacement (d p)).productScale⁻¹.f x),
        (w z.1).wire z.2 = straight (c z.1).frame z.2) :
      ∀ᶠ z in fiberNhds s (p, x), (DiagramData.place (d z.1) (w z.1)).wire z.2 =
        straight (DiskConfig.place (d z.1) (c z.1)).frame z.2 := by
    filter_upwards [(((diskPlacement.isSmoothFamily (m p hp)).inv hp).fiber hp
          x).tendsto_fiberNhds.eventually e] with z ez
    rw [← diskPlacement.push_straight]
    exact (ProductScale.cancel _).mpr ez
  exact
    ⟨h.bot.place m, h.top.place m, h.slotFamily.put _ (fun p hp => diskPlacement.isSmoothFamily (m p hp)),
     fun _ hp _ => RegularAt.put _ (diskPlacement.isSmoothFamily (m _ hp)) hp (h.regularAt _ hp _),
     fun p hp x hx => h.place_side (m _ hp) hp x
       (fun h => not_lt.mpr hx ((d p).fits_openBall h)),
     fun p hp x hx => tip p hp x (fun q => (w q).bot)
       (h.low _ hp _ (by rw [diskPlacement.pull]; exact hx)),
     fun p hp x hx => tip p hp x (fun q => (w q).top)
       (h.high _ hp _ (by rw [diskPlacement.pull]; exact hx))⟩

end DiagramData

variable {I J : Type}

lemma SlotFamily.batch [Finite I] (r : I → Prop) {g : I → P.X → Set Slot}
    (h : ∀ i, r i → SlotFamily P s (g i))
    (sep : ∀ p ∈ s, ∀ i j, r i → r j → ∀ a b, a ∈ g i p → b ∈ g j p →
      ∀ x, x ∈ a.block → x ∈ b.block → i = j) :
    SlotFamily P s (fun p => ⋃ i, ⋃ (_ : r i), g i p) :=
  (SlotFamily.iUnion (fun i : Subtype r => h i.val i.prop)
    (fun p hp i j a b ha hb x hx kx => Subtype.ext
      (sep p hp _ _ i.prop j.prop a b ha hb x hx kx))).congr
        (fun p _ => iUnion_subtype r (fun i => g i.val p) |>.symm)

lemma RegularAt.batch [Finite I] (r : I → Prop) (hp : p ∈ s) (x : BoxCoordinates)
    (t : I → P.X → WireFrame)
    (g : I → P.X → Set Slot)
    (h : ∀ i, r i → RegularAt P s (t i) (g i) p x)
    (can : I → Prop)
    (uniq : ∀ i j, r i → r j → can i → can j → i = j)
    (off : ∀ i, r i → ¬ can i →
      ∀ᶠ z in fiberNhds s (p, x), t i z.1 z.2 = 0 ∧ SlotFamily.Clear (g i z.1) z.2) :
    RegularAt P s (fun q => total r (fun i => t i q)) (fun q => ⋃ i, ⋃ (_ : r i), g i q) p x := by
  have u : ∀ᶠ z in fiberNhds s (p, x), ∀ i, r i → ¬ can i →
      t i z.1 z.2 = 0 ∧ SlotFamily.Clear (g i z.1) z.2 :=
    eventually_all.mpr fun i => eventually_all.mpr fun ri =>
      eventually_all.mpr fun nc => off i ri nc
  by_cases ex : ∃ i, r i ∧ can i
  · obtain ⟨i, ri, ci⟩ := ex
    have nc j (rj : r j) (ne : j ≠ i) : ¬ can j := fun cj => ne (uniq j i rj ri cj ci)
    refine (h i ri).copy hp ?_ ?_
    · exact u.mono fun _ k => (total_apply _ _ _).trans
        (total_single ri fun j rj ne => (k j rj (nc j rj ne)).1)
    · refine u.mono fun z k a hz => ⟨fun hg => ?_,
        fun ha => mem_iUnion₂.mpr ⟨i, ri, ha⟩⟩
      obtain ⟨j, rj, hj⟩ := mem_iUnion₂.mp hg
      by_cases e : j = i
      · exact e ▸ hj
      · exact ((k j rj (nc j rj e)).2 a hj hz).elim
  · have nc i (ri : r i) : ¬ can i := fun ci => ex ⟨i, ri, ci⟩
    refine RegularAt.clear ?_ (regularFamilyAt_zero.congr ?_)
    · exact u.mono fun _ k a ha =>
        let ⟨i, ri, hi⟩ := mem_iUnion₂.mp ha
        (k i ri (nc i ri)).2 a hi
    · exact u.mono fun _ k => ((total_apply _ _ _).trans
        (total_zero fun i ri => (k i ri (nc i ri)).1)).symm

variable [Finite I]

def HorizontalPlacement.juxtapose (a : HorizontalPlacement I J) (w : I → DiagramData) (j : J) :
    DiagramData where
  bot := a.mark (fun i => (w i).bot) j
  top := a.mark (fun i => (w i).top) j
  wire := total (fun i => a.uses i j) (fun i => (DiagramData.place (a.zone i) (w i)).wire)
  slots := ⋃ i, ⋃ (_ : a.uses i j), (DiagramData.place (a.zone i) (w i)).slots

structure HorizontalPlacement.IsFamily (P : OpenManifold k) (s : Set P.X)
    (a : P.X → HorizontalPlacement I J) :
    Prop where
  eq : ∀ p ∈ s, ∀ q ∈ s, (a p).uses = (a q).uses
  isSmoothFamily : ∀ i, ∀ p ∈ s,
    Homothety.SmoothFamilyAt P (fun q => ((a q).zone i).toHomothety) s p

variable {a : P.X → HorizontalPlacement I J} {w : I → P.X → DiagramData}

lemma HorizontalPlacement.IsFamily.mark (ha : IsFamily P s a) {c : I → P.X → DiskConfig}
    (hc : ∀ i, DiskConfig.IsFamily P s (c i)) (j : J) :
    DiskConfig.IsFamily P s (fun q => (a q).mark (fun i => c i q) j) := by
  let w i q := (DiskConfig.place ((a q).zone i) (c i q)).frame
  rintro ⟨p, x⟩ hp
  have n (i) : RegularFamily P smoothPlane s (w i) :=
    DiskConfig.IsFamily.place (hc i) (ha.isSmoothFamily i)
  refine (DiskConfig.regularAt_sum (fun i => (a p).uses i j) w hp x (fun i _ => n i _ hp) ?_).congr
    ?_
  · exact fun _ _ u v h g => (a p).sep u v
      (openBall_subset_closedBall (DiskConfig.place_core _ _ h)) (openBall_subset_closedBall (DiskConfig.place_core _ _ g))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [ha.eq p hp z.1 hz]
    rfl

lemma DiagramData.isRegularFamily_vacuous (v : P.X → DiagramData) (h : ¬ s.Nonempty) :
    DiagramData.IsRegularFamily P s v :=
  DiagramData.IsRegularFamily.congr (w := fun _ => WiredDiagram.vac.toDiagramData)
    WiredDiagram.vac.isRegularFamily (fun _ hx => (h ⟨_, hx⟩).elim)

lemma HorizontalPlacement.IsFamily.juxtapose (ha : IsFamily P s a)
    (h : ∀ i, DiagramData.IsRegularFamily P s (w i))
    (j : J) :
    DiagramData.IsRegularFamily P s (fun p => (a p).juxtapose (fun i => w i p) j) := by
  by_cases hs : s.Nonempty
  swap; · exact DiagramData.isRegularFamily_vacuous _ hs
  obtain ⟨p, hp⟩ := hs
  have e := ha.eq
  have m := ha.isSmoothFamily
  let r i := (a p).uses i j
  let f i q := DiagramData.place ((a q).zone i) (w i q)
  let v q := (a q).juxtapose (fun i => w i q) j
  have k (i) : DiagramData.IsRegularFamily P s (f i) := (h i).place (m i)
  have rt q (hq : q ∈ s) : r = fun i => (a q).uses i j :=
    congrArg (fun u : I → J → Prop => fun i => u i j) (e p hp q hq)
  have thread q (hq : q ∈ s) : (v q).wire = total r (fun i => (f i q).wire) := by rw [rt q hq]; rfl
  have gates q (hq : q ∈ s) : (v q).slots = ⋃ i, ⋃ (_ : r i), (f i q).slots := by rw [rt q hq]; rfl

  change DiagramData.IsRegularFamily P s v
  refine ⟨ha.mark (fun i => (h i).bot) j, ha.mark (fun i => (h i).top) j,
    (SlotFamily.batch r (fun i _ => (k i).slotFamily) ?_).congr (fun q hq => gates q hq), ?_, ?_, ?_, ?_⟩
  · intro q hq i l ri rl b c hb hc x bx cx
    rw [rt q hq] at ri rl
    exact (a q).sep ri rl (DiagramData.slot_place hb bx) (DiagramData.slot_place hc cx)
  · intro q hq x
    refine (RegularAt.batch r hq x (fun i q => (f i q).wire) (fun i q => (f i q).slots)
      (fun i _ => (k i).regularAt q hq x)
      (fun i => x.1 ∈ ((a q).zone i).closedBall) ?_ ?_).copy hq ?_ ?_
    · intro i l ri rl
      rw [rt q hq] at ri rl
      exact (a q).sep ri rl
    · exact fun i _ nc =>
        ((h i).place_side (m i _ hq) hq x (fun hx => nc (openBall_subset_closedBall hx))).and
          ((k i).slotFamily.vanishesOutside hq fun _ hg hx => nc (DiagramData.slot_place hg hx))
    · filter_upwards [self_mem_nhdsWithin]
      exact fun z hz => congrFun (thread _ hz) z.2
    · filter_upwards [self_mem_nhdsWithin] with z hz b _
      rw [gates _ hz]
  · intro q hq x hx
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr fun i => (k i).side _ hq x hx]
    intro z hz k
    rw [thread _ hz, total_apply]
    exact total_zero fun i _ => k i
  · intro q hq x hx
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr fun i => (k i).low _ hq x hx]
    intro z hz edge
    have eb : (v z.1).bot.frame = total r (fun i => (f i z.1).bot.frame) := by rw [rt _ hz]; rfl
    rw [thread _ hz, eb, total_map, total_apply, total_apply]
    exact total_congr fun i _ => edge i
  · intro q hq x hx
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr fun i => (k i).high _ hq x hx]
    intro z hz edge
    have eb : (v z.1).top.frame = total r (fun i => (f i z.1).top.frame) := by rw [rt _ hz]; rfl
    rw [thread _ hz, eb, total_map, total_apply, total_apply]
    exact total_congr fun i _ => edge i

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s₀ : Set E} {hs : Topology.AffinePlot.Cell s₀} {b : E → HorizontalPlacement I J}

omit [Finite I] in
lemma HorizontalPlacement.isFamily_ok (hb : (plot I J).Admissible hs b) : IsFamily (vec E) s₀ b :=
  ⟨(ok_iff.mp hb).1, (ok_iff.mp hb).2⟩

lemma HorizontalPlacement.juxtapose_ok {a : E → HorizontalPlacement I J}
    (ha : (plot I J).Admissible hs a) {w : I → E → DiagramData}
    (h : ∀ i, DiagramData.IsRegularFamily (vec E) s₀ (w i))
    (j : J) :
    DiagramData.IsRegularFamily (vec E) s₀ (fun p => (a p).juxtapose (fun i => w i p) j) :=
  (isFamily_ok ha).juxtapose h j

def HorizontalPlacement.juxtaposeDiagrams (a : HorizontalPlacement I J) (w : I → WiredDiagram)
    (j : J) :
    WiredDiagram where
  toDiagramData := a.juxtapose (fun i => (w i).toDiagramData) j
  regularData :=
    (juxtapose_ok ((plot I J).const Topology.AffinePlot.intervalCell a) (fun i => (w i).isRegularFamily) j).good
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)

end

variable (a : HorizontalPlacement I J) (w : I → WiredDiagram) (j : J)

lemma HorizontalPlacement.juxtaposeDiagrams_bot :
    (a.juxtaposeDiagrams w j).bot = a.mark (fun i => (w i).bot) j := rfl

lemma HorizontalPlacement.juxtaposeDiagrams_top :
    (a.juxtaposeDiagrams w j).top = a.mark (fun i => (w i).top) j := rfl

lemma HorizontalPlacement.juxtaposeDiagrams_t :
    (a.juxtaposeDiagrams w j).wire = total (fun i => a.uses i j) (fun i =>
      (diskPlacement (a.zone i)).productScale.push (w i).wire) := rfl

lemma HorizontalPlacement.juxtaposeDiagrams_slot (g : Slot) :
    g ∈ (a.juxtaposeDiagrams w j).slots ↔
      ∃ i, a.uses i j ∧ ∃ b ∈ (w i).slots, Slot.put (diskPlacement (a.zone i)) b = g :=
  ⟨fun hg => let ⟨i, u, h⟩ := mem_iUnion₂.mp hg; ⟨i, u, h⟩,
    fun ⟨i, u, h⟩ => mem_iUnion₂.mpr ⟨i, u, h⟩⟩

lemma HorizontalPlacement.juxtaposeDiagrams_pick (e : J ↪ I) :
    (pick e).juxtaposeDiagrams w j = w (e j) := by
  refine WiredDiagram.ext (DiagramData.ext ?_ ?_ ?_ ?_)
  · rw [juxtaposeDiagrams_bot, mark_pick]
  · rw [juxtaposeDiagrams_top, mark_pick]
  · rw [juxtaposeDiagrams_t, total_single (p := fun i => (pick e).uses i j)
      (x := e j) rfl (fun _ h ne => (ne h).elim)]
    exact ProductScale.push_one _
  · ext g
    rw [juxtaposeDiagrams_slot]
    refine ⟨?_, fun hg => ⟨_, rfl, _, hg, Slot.put_one _⟩⟩
    rintro ⟨i, (rfl : i = e j), b, hb, rfl⟩
    change Slot.put 1 b ∈ _
    rwa [Slot.put_one]

lemma HorizontalPlacement.juxtaposeDiagrams_one (i : I) : one.juxtaposeDiagrams w i = w i :=
  juxtaposeDiagrams_pick w i (Embedding.refl _)

lemma HorizontalPlacement.diskPlacement_eq_zero (d : LittleDisk Plane) (w : WiredDiagram)
    {x : BoxCoordinates} (hx : x.1 ∉ d.openBall) :
    (diskPlacement d).productScale.push w.wire x = 0 :=
  (w.isRegularFamily.place_side (P := R) (s := univ)
    (p := (0 : ℝ)) (d := fun _ => d) (Homothety.smoothFamilyAt_const _) trivial x hx).self_of_nhdsWithin trivial

lemma HorizontalPlacement.juxtaposeDiagrams_inside {i : I} (u : a.uses i j) {x : BoxCoordinates}
    (hx : x.1 ∈ (a.zone i).closedBall) :
    (a.juxtaposeDiagrams w j).wire x = (diskPlacement (a.zone i)).productScale.push
      (w i).wire x := by
  rw [juxtaposeDiagrams_t, total_apply]
  exact total_single u fun k v ne =>
    diskPlacement_eq_zero _ _ (fun h => ne (a.sep v u (openBall_subset_closedBall h) hx))

lemma HorizontalPlacement.juxtaposeDiagrams_out {x : BoxCoordinates}
    (hx : ∀ i, a.uses i j → x.1 ∉ (a.zone i).openBall) :
    (a.juxtaposeDiagrams w j).wire x = 0 := by
  rw [juxtaposeDiagrams_t, total_apply]
  exact total_zero fun i u => diskPlacement_eq_zero _ _ (hx i u)

end

end OAI.Geometry.Skein.CouponArray.Diagram
