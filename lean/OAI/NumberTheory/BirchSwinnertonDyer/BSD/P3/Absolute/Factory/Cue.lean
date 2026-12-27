module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Sponsor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Finish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Cues for local slots

Choose a cabin with a sponsor. We will play finite levels of the full row to jet prefixes.
Here we set up folios: the full row, at high enough stage, restricts to the slice
(and zoom). Supply the geometry to compute the kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {a a' : Spokes} {M : FAb}


abbrev v (p : Nat.Primes) := Place.finite (ratPlace p)

abbrev tick (b : Cabin C) (p : Nat.Primes) (D : Sheet C) : T b.I p :=
  embed p (b.rect D)

lemma tick_mono (b : Cabin C) (p : Nat.Primes) : Monotone (tick b p) :=
  (embed p).monotone.comp b.rect_mono
lemma tick_pole (b : Cabin C) (p : Nat.Primes) (D : Sheet C) (i) :
    (tick b p D).pole i = ordinary _ (D (b.k i)) := rfl

lemma tick_pos (b : Cabin C) (p : Nat.Primes) (D : Sheet C) (i) :
    0 < wid (tick b p D) i := by
  rw [wid,tick_pole,RefinesPole.mass_ordinary]; exact D.pos _

lemma tick_good (b : Cabin C) (p : Nat.Primes) (D : Sheet C) (R) :
    Good R (tick b p D) :=
  ⟨fun _ => (tick_pos ..).le,fun _ _ => rfl⟩

/-- Use the classical equality test as in the absolute diagram. -/
abbrev board (b : Cabin C) (a : Spokes) : Finset b.I :=
  @Finset.image _ _ (Classical.typeDecidableEq _) b.axis a.face

lemma mem_board {i} :
    i ∈ board b a ↔ ∃ j ∈ a.face, b.axis j = i := @Finset.mem_image ..

lemma on {i} (hi : i ∈ a.face) : b.axis i ∈ board b a := mem_board.mpr ⟨_,hi,rfl⟩

abbrev floor (b : Cabin C) (p : Nat.Primes) (a : Spokes) : Runs b.I p :=
  ⟨board b a,fun _ => ⊤⟩

lemma floor_le (b : Cabin C) (p : Nat.Primes) (s : a ≤ a') :
    floor b p a ≤ floor b p a' :=
  ⟨by
    rintro i hi
    obtain ⟨j,hj,rfl⟩ := mem_board.mp hi
    exact on (s.1 hj),fun _ => le_rfl⟩

abbrev step (b : Cabin C) (p : Nat.Primes) (a : Spokes) (n : ℕ) : Box b.I p :=
  (floor b p a).stage n

abbrev ink (a : Spokes) (i : ℝ) : Cut Seam :=
  ⟨(a.spoke i).seam,(a.spoke i).seam_nonneg⟩

abbrev wire (b : Cabin C) (p : Nat.Primes) (a : Spokes) (i : ℝ) : Cut (T b.I p) :=
  seamCut (b.axis i) (b.axis a.root) (ink a i)

def leaves (a : Spokes) := (a.face.erase a.root).toList

@[simp] lemma mem_leaves {i} : i ∈ leaves a ↔ a.Leaf i := by
  simp [leaves,Stars.Aster.Leaf,and_comm]

def harp (b : Cabin C) (p : Nat.Primes) (a : Spokes) : List (Cut (T b.I p)) :=
  (leaves a).map (wire b p a)

lemma mem_harp {e} : e ∈ harp b p a ↔ ∃ i, a.Leaf i ∧ wire b p a i = e := by
  simp [harp]

lemma internal {e} (he : e ∈ harp b p a) : Internal (board b a) e := by
  obtain ⟨i,hi,rfl⟩ := mem_harp.mp he
  exact .edge (on hi.1) (on a.root_mem)

lemma leaf_ne (h : b.Covers D a) {i} (hi : a.Leaf i) :
    b.axis i ≠ b.axis a.root := mt (b.axis_inj (h.face hi.1) h.root) hi.2

lemma forest (h : b.Covers D a) (f : Stop p) :
    MarkedForest (pin (b.axis a.root) f :: harp b p a) := by
  apply Oriented.forest
  refine Oriented.cons (i := b.axis a.root) (vs := (leaves a).map b.axis)
    (rank := fun i => if i=b.axis a.root then 0 else 1)
    (.mark ⟨stamp f,rfl⟩) ?_ ⟨.map_on ?_ (Finset.nodup_toList _),?_⟩
  · simp; exact fun i hi => leaf_ne h hi
  · simpa only [mem_leaves] using
      fun i (hi : a.Leaf i) j (hj : a.Leaf j) => b.axis_inj (h.face hi.1) (h.face hj.1)
  · simp [harp]
    intro i hi
    exact .edge (b.axis a.root) (by simp [leaf_ne h hi])
      ⟨_,.of_edge (a.spoke i).compact,rfl⟩

abbrev ZoneAt (p : Nat.Primes) := Zones (v p)

variable (b p D a)
open Cabin

lemma image_wire (i) :
    (embed p).cut (b.seam a i) = wire b p a i := Subtype.ext (ordTw_pair ..)

def tone (U : ZoneAt p) (l : ℝ) : Stop p :=
  ⟨RefinedPole.duration p (part _ U l),map_nonneg _ (part _ U l).property⟩

def score (U : ZoneAt p) (l : ℝ) :=
  pin (b.axis a.root) (tone p U l) :: harp b p a

lemma image_part (U : ZoneAt p) (l : ℝ) :
    (embed p).cut (b.stamp a (part _ U l)) = pin (b.axis a.root) (tone p U l) := by
  apply Subtype.ext
  refine (ordTw_unary ..).trans (congrArg _ ?_)
  apply RefinedPole.ext
  · have k : ordinary (RefinedPole p) (part _ U l) ≤ ordinary _ (mark (v p) l) :=
      (ordinary _).monotone' (part_le _ U l)
    change _ ≤ ordinary _ (_ • Pole.atBase _) at k
    rw [RefinedPole.ordinary_uniform] at k
    exact le_antisymm k.1 (map_nonneg (ordinary (RefinedPole p)) (part _ U l).property |>.1)
  · exact RefinedPole.here_ordinary ..

lemma image_zoom (U : ZoneAt p) (l : ℝ) :
    (b.zoom D a (v p) U 0 l).image (embed p) = ⟨score b p a U l,tick b p D⟩ := by
  simp [Folio.image,Cabin.zoom,marked,score,image_part,Cabin.spokes,
    harp,leaves,List.map_map,Function.comp_def,image_wire,tick]

lemma image_slice (l : ℝ) :
    (b.slice D a (v p) 0 l).image (embed p) = ⟨score b p a ⊤ l,tick b p D⟩ := by
  simpa only [zoom_top] using image_zoom b p D a ⊤ l

variable {b p D a}

/-- All phases in the event lie over this zone of places. -/
def Over (K : Event p) (U : ZoneAt p) : Prop :=
  ∀ q ∈ K.1, (q.place : PlaceOver (v p)) ∈ U

lemma over_top (K : Event p) : Over K ⊤ := fun _ _ => trivial

lemma Over.le {K : Event p} {U : ZoneAt p} (g : Over K U) (n : ℕ) :
    portion (tide p n) K.1 ≤ tone p U n := by
  change Duration.cut _ (Duration.const p n) ≤ RefinedPole.duration _ _
  rw [Duration.le_iff]
  filter_upwards [Duration.cut_ae K.2 (Duration.const p n),
    RefinedPole.duration_ae p (part _ U n)] with q h k
  rw [h,k]
  by_cases e : q ∈ K.1
  · rw [indicator_of_mem e,Duration.const_apply]
    change _ ≤ (_ • Pole.sector (v p) U : Pole) (PlaceOver.lab q.place)
    rw [Pole.smul_apply,Pole.sector_lab,ite_eq_left (g q e),mul_one]
    exact le_max_left ..
  · rw [indicator_of_notMem e]; exact (part _ U n).property _

structure Band (b : Cabin C) (p : Nat.Primes) (M : FAb)
    extends Sponsor C.R p b.phys M.obj

namespace Band
variable (S : Band b p M)

abbrev B := book S.X

lemma sound : Sound S.B S.c := S.eco.sound

/-- The chosen full box stage plays this score. -/
def Cue (a : Spokes) (U : ZoneAt p) (l : ℝ) (n : ℕ) : Prop :=
  Eco.Sends S.X (step b p a n) (score b p a U l)

lemma eventually_cue (h : b.Covers D a) (U : ZoneAt p) (l : ℝ) :
    ∀ᶠ n in atTop, S.Cue a U l n := by
  have one (i) (hi : i ∈ board b a) :
      ∀ᶠ n in atTop, QSlot.Killed (QSlot S.X (score b p a U l))
        (pin i ((step b p a n).d i)) := by
    have k : QSlot.Killed (QSlot S.X (score b p a U l)) (pin (b.axis a.root) (tone p U l)) :=
      QSlot.killed _ List.mem_cons_self
    obtain ⟨g,hg⟩ : ∃ g, QSlot.Killed (QSlot S.X (score b p a U l)) (pin i g) := by
      obtain ⟨j,hj,rfl⟩ := mem_board.mp hi
      rcases eq_or_ne j a.root with rfl | n
      · exact ⟨_,k⟩
      have hc : (ink a j).1.Compact := (a.spoke j).compact
      obtain ⟨g,w⟩ := exists_side p hc (tone p U l)
      exact ⟨_,S.eco.propagate (leaf_ne h ⟨hj,n⟩) hc w
        (List.mem_cons_of_mem _ (mem_harp.mpr ⟨_,⟨hj,n⟩,rfl⟩)) k⟩
    obtain ⟨m,t⟩ := exists_tide g
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hg.mono (pin_mono (by change g ≤ portion _ univ; rw [portion_univ]; exact t.trans (tide_mono hn)))
  filter_upwards [(eventually_all_finite (board b a).finite_toSet).mpr one] with n k
  intro e he
  obtain ⟨i,hi,rfl⟩ := (step b p a n).mem_pins.mp he
  exact k i hi

variable {S} {U : ZoneAt p} {l : ℝ} {n : ℕ}

abbrev beat (b : Cabin C) (p : Nat.Primes) (D : Sheet C) (a : Spokes) (n : ℕ) :=
  (step b p a n).page (tick b p D)

lemma Cue.slice (k : S.Cue a ⊤ l n) (D : Sheet C) :
    Folio.Sends S.X (beat b p D a n) ((b.slice D a (v p) 0 l).image (embed p)) := by
  rw [image_slice]; exact Eco.Sends.folio k _

lemma Cue.zoom (k : S.Cue a U l n) (D : Sheet C) :
    Folio.Sends S.X (beat b p D a n) ((b.zoom D a (v p) U 0 l).image (embed p)) := by
  rw [image_zoom]; exact Eco.Sends.folio k _

lemma Cue.reads (k : S.Cue a U l n) (h : b.Covers D a) :
    Epi (k.zoom D).res ∧ kernelSubobject (k.zoom D).res =
      ⨆ e ∈ score b p a U l, S.B.ideal (step b p a n) (tick b p D) e := by
  generalize (k.zoom D) = g
  revert g; rw [image_zoom]; intro g
  exact S.eco.reads (tick_good ..) (S.eco.regular (forest h _))
    (List.forall_mem_cons.mpr ⟨.pin (on a.root_mem), fun _ he => internal he⟩) k

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
