module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Corner


/-!
## Step and Plate scaling
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit
open P2 Rect SharedCat LegTwist _root_.CategoryTheory CategoryTheory

variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    (e : Exhibit B Ω d J) (Y : Primary)

omit [LinearOrder d] in
lemma slide {x} (hx : x ∈ e.focus) (I j) :
    (e.D j).slab x I = ((nom B).slab x I).plus (e.jump j) :=
  Slab.ext ((e.zoom j).cut hx _) ((e.zoom j).cut hx _)

abbrev pin (x : d) (I : Slab) : Cut (TT d) :=
  legCut x ⟨Y.height • I.leg, nsmul_nonneg I.leg_nonneg _⟩

lemma pin_notch {x} (hx : x ∈ e.A) (I) : e.z.l.Notch (pin Y x I) :=
  .inr ⟨x, hx, _, nsmul_nonneg I.leg_nonneg _, rfl⟩

lemma pin_cut (x I j) :
    (e.z.l.posn j).cut (pin Y x I) =
      WX.legBand (W := e.z.W) Y.height (Log.Budget.light_finite budget) x (I.plus (e.jump j)) := by
  apply Subtype.ext
  change (e.z.l.posn j).lin (oneLeg x (Y.height • I.leg)) = _
  have h : Leg.shift (Real.log (e.r j).s) I.leg = (I.plus (e.jump j)).leg := by
    simp [Slab.leg, jump]
  rw [lin, Desk.Scale.oneLeg_dil, map_nsmul, h]
  generalize (I.plus (e.jump j)) = K
  change _ = oneLeg x (ClosedLeg.const (Log.Budget.light_finite budget) (Y.height • K.leg))
  refine LegTwist.ext ?_ (funext fun y => ClosedLeg.ext (funext fun _ => ?_))
  · change Twist.const _ _ = 0
    simp
  · change (oneLeg x (Y.height • K.leg) : TT d).leg y = _
    simp
    split <;> rfl

abbrev stepPack (s : Rect.Scene) (I : Slab) {C} (D : Backdrop C) : Packet :=
  .step (D.star s) (D.slab s.root I)

@[instance_reducible] def stepRack {s : Rect.Scene} (h : e.Sight s) (I : Slab) :
    e.Rack Y where
  q := stepPack s I (nom B)
  p j := stepPack s I (e.D j)
  view _ := h
  slab j := e.slide (e.r_focus h) I j
  x := e.root h
  active := e.r_active h
  root := e.k_root h
  ps := pin Y (e.root h) ((nom B).slab s.root I) :: e.spurs h
  notches c g := by
    rcases List.mem_cons.mp g with rfl | g
    · exact e.pin_notch Y (e.r_active h) _
    exact (e.spurs_tooth h c g).notch
  anchor j := by
    change e.z.W.Anchor () _ Y.height _ ((e.z.l.posn j).cut _ :: e.z.l.cuts j (e.spurs h)) _
    rw [e.spur_cuts h j 1, pin_cut, ← e.slide (e.r_focus h)]
    let : Subsingleton e.z.W.α := inferInstanceAs (Subsingleton Unit)
    exact (e.lay h j 1).legging () Y.height _

variable {A : Plate}

abbrev Field (A : Plate) := (A.face : Set ℝ) ⊆ e.focus

abbrev wires (A : Plate) := A.face.preimage e.k (e.k.injective.injOn)

omit [Fintype d] [LinearOrder d] in
lemma wires_map (h : e.Field A) : (e.wires A).val.map e.k = A.face.val := by
  suffices (e.wires A).map e.k = A.face from congrArg Finset.val this
  ext x
  simp only [wires, Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨_, k, rfl⟩
    exact k
  intro k
  obtain ⟨i, _, rfl⟩ := h k
  exact ⟨i, k, rfl⟩

abbrev button (A : Plate) (x : d) : Cut (TT d) :=
  pin Y x (((nom B).plate A).slab (e.k x))
abbrev keys (A : Plate) :=
  (e.wires A).toList.map (e.button Y A)

lemma buttons (h : e.Field A) (j) :
    (↑((e.z.l.cuts j (e.keys Y A)).map (e.z.W.stamp ()).cut) : Multiset _) =
      ((e.D j).plate A).cuts Y.height := by
  unfold Line.cuts keys Plate.cuts
  rw [List.map_map, List.map_map, ← Multiset.map_coe, Finset.coe_toList, Lens.face_plate,
    ← e.wires_map h, Multiset.map_map]
  refine Multiset.map_congr rfl (fun x hx => ?_)
  unfold Function.comp button
  dsimp only
  rw [pin_cut, WX.stamp_legBand, Lens.slab_plate, Lens.slab_plate, e.slide
    (h (Finset.mem_preimage.mp hx)) _ j]

  rfl

omit [Fintype d] [LinearOrder d] in
lemma plug (h : e.Field A) : ∃ x ∈ e.A, e.k x = A.root := h A.root_mem

@[instance_reducible] def cellRack (h : e.Field A) : e.Rack Y where
  q := .cell ((nom B).plate A)
  p j := .cell ((e.D j).plate A)
  view _ := h
  slab j := e.slide (h A.root_mem) _ j
  x := (e.plug h).choose
  active := (e.plug h).choose_spec.1
  root := (e.plug h).choose_spec.2
  ps := e.keys Y A
  notches c g := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp g
    exact e.pin_notch Y ((e.k_focus _).mp (h
      (Finset.mem_preimage.mp (Finset.mem_toList.mp hx)))) _
  anchor j :=
    { covers := ⟨e.z.singleton, Set.union_subset (h.trans e.focus_all) (e.live_all j)⟩
      cuts := e.buttons Y h j
      root := (e.plug h).choose_spec.2 }

lemma mates {s : Rect.Scene} (hs : e.Sight s) (h : e.Field A)
    (k : Rect.Thick Y.height s A) :
    (e.stepRack Y hs (A.slab s.root)).Meets (e.cellRack Y h) :=
  fun j => .showCell ((e.D j).thick k)

variable (P : Pen e.z)

theorem stage_open {s : Rect.Scene} (hs : e.Sight s) (I : Slab)
    (a) (g : (e.stepRack Y hs I).Past a) :
    (e.stepRack Y hs I).Opens P a :=
  Rack.solo_opens _ P (fun _ => ⟨_, _, rfl⟩) g

theorem field_open (h : e.Field A) : (e.cellRack Y h).OpensLate P := by
  obtain ⟨k⟩ := Corner.nonempty Y A
  have sight (i) : e.Sight (k.s i) := by
    rw [Sight, (k.roof i).face]
    exact h
  apply Rack.opens_late _ (fun i => e.mates Y (sight i) h (k.roof i))
    (fun _ _ => ⟨_, _, rfl⟩) _ P
  intro j c b late f hf
  exact (k.place (e.D j)).vent (e.D j)
    ((e.cellRack Y h).anchor j).here f (fun _ => le_rfl) (late j) hf

abbrev shade {s : Rect.Scene} (hs : e.Sight s) (c : ℝ) : e.Bias :=
  ⟨(nom B).cut s.root c, fun j => (e.D j).cut s.root c,
    fun j => (e.zoom j).cut (e.r_focus hs) c⟩

lemma past {s : Rect.Scene} (hs : e.Sight s) {c I} (lit : I.hi ≤ c) :
    (e.stepRack Y hs I).Past (e.shade hs c) :=
  fun j => ((e.D j).cut_le_cut _).mpr lit

variable {p : Site} {s : p.cfg.Plays} {a : PVec p.cfg} {c : ℝ}

abbrev skirt (hs : e.Has s) (a : PVec p.cfg) : e.Coil :=
  ⟨_, _, e.moves_pole (e.r_focus hs) a⟩

variable {Y} (y : p.Admits Y) (hs : e.Has s) (ha : (bill B p).High s c a) (I : Slab)

abbrev lip (Y : Primary) (c : ℝ) (a : PVec p.cfg) :
    e.sec Y s c a ⟶
      (e.stepRack Y hs I).casefile (e.shade hs c) (e.skirt hs a) :=
  fun j => (payQ _).map ((e.D j).legRes Y _ _ _ _)

lemma ok_lip :
    (e.light P y hs ha).OK
      ((e.stepRack Y hs I).light P (e.shade hs c) (e.skirt hs a))
      (e.lip hs I Y c a) :=
  (e.car y hs ha).ok_res ((e.stepRack Y hs I).ticket (e.shade hs c) (e.skirt hs a)) P
    (fun j => (e.D j).refines_legging Y _ _ _ _)

lemma step_lip :
    e.lip hs I Y c a ≫ (e.stepRack Y hs I).exit _ _ = e.glimpse y hs ha I :=
  funext fun j => (e.D j).legRes_stepMap Y _ _ _ ((e.D j).wideHigh y (e.high j hs ha))

theorem ok_step (lit : I.hi ≤ c) :
    ∃ t, (e.light P y hs ha).OK t (e.glimpse y hs ha I) := by
  rw [← step_lip]
  obtain ⟨t, k⟩ := e.stage_open Y P hs I _ (e.past Y hs lit)
  exact ⟨t, (e.ok_lip P y hs ha I).comp (k _)⟩

theorem ok_cell (th : Rect.Thick p.cfg.height s A) (lit : (A.slab s.val.root).hi ≤ c) :
    ∃ t, (e.light P y hs ha).OK t (e.flash y hs ha th) := by
  have h : e.Field A := by rw [Field, ← th.face]; exact hs
  obtain ⟨t, k⟩ := Rack.carry (e.field_open Y P h) (e.mates Y hs h (th.weaken y.height_le))
    (e.past Y hs lit) (e.skirt hs a)
  refine ⟨t, Touch.OK.of_eq ((e.ok_lip P y hs ha _).comp k) ?_⟩
  rw [← Category.assoc, e.step_lip y hs ha]
  exact fun _ => rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit
