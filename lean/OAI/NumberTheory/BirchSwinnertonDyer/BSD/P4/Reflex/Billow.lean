module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Spatter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Spray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crimson
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft

/-!
# Loading a probe

Depth estimates on the change edge columns and a scalar period trace
give the desired load capacity on our probe. This capacity at high
grid cutoff q means recovery approximants on every raft, tracking
the test column from any kernel logarithm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Reflex
open _root_.CategoryTheory CategoryTheory Limits Opposite Filter
open Preadditive _root_.CochainComplex CochainComplex
open Common Hodge P3.Raw P3.Paired Local Splice Shore Filling
open Soundings (Raft)
open scoped _root_.Matrix

variable (B : Basin) (Y : Primary) (p : Nat.Primes)
variable {r : Cabin B.toContext}

/-! ## Load capacity -/

/-- Probe test on a column. -/
def sight (e : r.Seats (shoreTip B)) (q : ℕ) (b : DR (base p) (Y.obj.localRep p).V)
    (n : ℕ) (z : Torch B.toContext p ⟶ (airInf B Y p).X 1) : Prop :=
  ∃ v, (Y.obj.localRep p).Crimson Y.height q b n v ∧ pour e Y p q v ≫ tipInf B Y p = z

/-- Shift compatibility through first give. -/
def Moored (e : r.Seats (shoreTip B)) (x : Raft (B.pair Y) p) : Prop :=
  ∀ k, (e.roll Y p).x k ≫ (float B Y).mapWave p (.finite p) =
    (float B Y).mapWave p (.finite p) ≫ (x.m 1).roll.x k

variable {p}

/-- Ready to use the probe at cutoff q, providing a recovery
for the column test. -/
def Loadable (s : Springlet (Y.obj.localRep p)) (e : r.Seats (shoreTip B)) (q : ℕ) : Prop :=
  ∀ b, s.Rays b → ∀ x, Moored B Y p e x →
    ∀ u, Sprinkled B Y s u →
      ∀ δ, (∀ (N : ℕ) z, (down.obj (airInf B Y p)).IsRep (𝟭 _) 1
        (N • u + z ≫ (airInf B Y p).d 1 2) (N • δ)) →
        Pitch (airInf B Y p) x.slot.term ⟨q⟩ (sight B Y p e q b) δ

/-! ## Edge estimate input -/

variable (s : Springlet (Y.obj.localRep p)) (e : r.Seats (shoreTip B))

/-- Edge estimate with freedom of correction at the second vertex only. -/
def Surfaced (c d : ℝ) (q P : ℕ) (v : PoleCol Y p) : Prop :=
  ∀ n : ℕ, ∃ b, ∀ i, ((Boat Y (shoreEdge B i)).shingle p (.finite p) c d (op n)).Factors
    (changeEdge B Y s n P (sleet e Y s q P v ≫ scat p n _) b i)

/-- Input estimates; for low cutoff, and for arbitrarily deep hits. -/
structure Billow : Prop where
  rolls : ∃ c d, ∀ P v, Surfaced B Y s e c d 0 P v
  falls (q : ℕ) (d : ℝ) : ∃ c N, ∀ P v, s.Hit (band q) N P v → Surfaced B Y s e c d q P v

/-! ## Boarding -/

variable (p)

/-- Absolute depth target for a term slot. -/
def waterline (x : Raft (B.pair Y) p) (i : ℤ) (t : ℝ) : ℝ :=
  max (depth p (x.l (i-1)) t) (depth p (x.l i) t)

lemma depth_short (β d : ℝ) : ∃ t, depth p β t ≤ d := by
  refine ⟨(d-β) / Real.log (p : ℕ), ?_⟩
  rw [depth, div_mul_cancel₀ _ (log_pos p).ne', add_sub_cancel]

lemma waterline_short (x : Raft (B.pair Y) p) (i : ℤ) (d : ℝ) :
    ∃ t, waterline B Y p x i t ≤ d := by
  obtain ⟨a, h⟩ := depth_short p (x.l (i-1)) d
  obtain ⟨b, k⟩ := depth_short p (x.l i) d
  exact ⟨min a b, max_le ((depth_mono _ _ (min_le_left ..)).trans h)
    ((depth_mono _ _ (min_le_right ..)).trans k)⟩

variable {B Y p}
open Subobject

lemma factors_subobj {C : Type*} [Category* C] [Abelian C] {A B Z : C}
    (s : BinSum A B) {U : Subobject A} {V : Subobject B} {f : Z ⟶ s.pt} :
    (s.subobj U V).Factors f ↔ U.Factors (f ≫ s.fst) ∧ V.Factors (f ≫ s.snd) := by
  simpa only [MapsTo, push_top, image_le_iff] using
    (s.mapsTo_subobj_right (U := U) (V := V) (f := f) (W := ⊤))

private lemma board_lane (x : Raft (B.pair Y) p) (i : ℤ)
    {c d t : ℝ} (hd : depth p (x.l i) t ≤ d)
    {A : B.R.sat.RAb} (z : A ⟶ (gustInf B Y p).R i)
    (h : ∀ n : ℕ, ((B.lane Y i).shingle p (.finite p) c d (op n)).Factors
      (z ≫ scat p n (B.lane Y i))) :
    (x.slot.U c t i).Factors z := by
  rw [← image_le_iff]
  refine le_trans ?_ ((B.lane Y i).beach_anti p p c hd)
  erw [image_le_iff, factors_beach]
  exact fun n => h n.unop

lemma Ice.board {i : ℤ} {c d t : ℝ} {A : B.R.sat.RAb}
    {z : A ⟶ (airInf B Y p).X i} (h : Ice B Y p i c d z)
    (x : Raft (B.pair Y) p) (hd : waterline B Y p x i t ≤ d) :
    ((x.slot.term i).U c t).Factors z :=
  (factors_subobj (std (gustInf B Y p).R i)).mpr
    ⟨board_lane x _ (max_le_iff.mp hd).1 _ h.1,
      board_lane x _ (max_le_iff.mp hd).2 _ h.2⟩

variable (B Y p)

lemma move_float (c : ℝ) {d d' : ℝ} (h : d' ≤ d) :
    MapsTo ((gale B.R p).map (float B Y))
      ((Boat Y (shoreTip B)).beach p p c d) ((B.lane Y 1).beach p p c d') :=
  ((B.give D₀ Y Rope.first).reaches c).beach p p
    ((B.fits_give D₀ Y Rope.first).carry_allows (by simpa using h))

lemma move_tip (x : Raft (B.pair Y) p) (c : ℝ)
    {d t : ℝ} (h : depth p (x.l 1) t ≤ d) :
    MapsTo (tipInf B Y p)
      ((Boat Y (shoreTip B)).beach p p c d) ((x.slot.term 1).U c t) :=
  (move_float B Y p c h).comp
    ((std (gustInf B Y p).R 1).mapsTo_inr (x.slot.U c t (1-1)) (x.slot.U c t 1))

variable {B Y p e}

lemma Moored.roll_float {x} (h : Moored B Y p e x) (k : ℕ) :
    limMap ((e.roll Y p).x k) ≫ (gale B.R p).map (float B Y) =
      (gale B.R p).map (float B Y) ≫ (x.slot.lane 1).x k := by
  simpa only [Functor.map_comp] using! congrArg lim.map (h k)

private lemma roll_term {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    {H : Pair C ℤ} (A : PairedSlot p H) (i : ℤ) (k : ℕ)
    {T : C} {z : T ⟶ T} {f : T ⟶ H.R i}
    (h : z ≫ f = f ≫ (A.lane i).x k) :
    z ≫ f ≫ (std H.R i).inr =
      (f ≫ (std H.R i).inr) ≫ (A.term i).x k := by
  let s := std H.R i
  change _ = (f ≫ s.inr) ≫
    s.map s ((A.lane (i-1)).x k) ((A.lane i).x k)
  rw [Category.assoc, s.inr_map, ← Category.assoc, h, Category.assoc]

lemma Moored.roll_tip {x} (h : Moored B Y p e x) (k : ℕ) :
    limMap ((e.roll Y p).x k) ≫ tipInf B Y p =
      tipInf B Y p ≫ (x.slot.term 1).x k := by
  exact roll_term x.slot 1 k (h.roll_float k)

/-! ## Loading -/

variable (B Y p e)

/-- Loading a column aboard. -/
def aboard (q : ℕ) :
    PoleCol Y p →+ (Torch B.toContext p ⟶ (airInf B Y p).X 1) :=
  .mk' (fun v => pour e Y p q v ≫ tipInf B Y p)
    (by intros; rw [map_add, add_comp])

lemma aboard_apply (q v) :
    aboard B Y p e q v = pour e Y p q v ≫ tipInf B Y p := rfl

lemma aboard_depth (x : Raft (B.pair Y) p) (q : ℕ) :
    ∃ t : ℝ, ∀ v, ((x.slot.term 1).U (grid p q) t).Factors (aboard B Y p e q v) := by
  obtain ⟨t, h⟩ := depth_short p (x.l 1) 0
  refine ⟨t, fun v => factors_out ?_ (move_tip B Y p x _ h)⟩
  exact (factors_beach ..).mpr fun n => pour_depth e Y p q v n.unop

variable {B Y p e}

lemma Moored.roll_aboard {x} (h : Moored B Y p e x) (q k v) :
    aboard B Y p e q (roll p k v) = aboard B Y p e q v ≫ (x.slot.term 1).x k := by
  rw [aboard_apply, aboard_apply, Category.assoc, ← h.roll_tip]
  exact ((reassoc_of% pour_roll e Y p q v k) (tipInf B Y p)).symm

variable (B Y e) (u : Torch B.toContext p ⟶ (airInf B Y p).X 2)

/-- Corrected probe column. -/
def drifted : Torch B.toContext p ⟶ (airInf B Y p).X 2 :=
  u + (cloud e Y s ≫ tipInf B Y p) ≫ (airInf B Y p).d 1 2

lemma storm (q P v) :
    p.val^P • drifted B Y s e u + aboard B Y p e q v ≫ (airInf B Y p).d 1 2 =
      p.val^P • u + sleet e Y s q P v ≫ tipInf B Y p ≫ (airInf B Y p).d 1 2 := by
  rw [drifted, aboard_apply, Category.assoc, Category.assoc, smul_add, add_assoc,
    sleet, add_comp, nsmul_comp]

variable {B Y s e u}

lemma high_grid (p : Nat.Primes) : Tendsto (grid p) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos p)

lemma Billow.sprays (f : Billow B Y s e) :
    ∀ᶠ q in atTop, ∀ x, Moored B Y p e x → ∀ u, Sprinkled B Y s u →
      Spray (x.slot.term 2) (x.slot.term 1) ⟨q⟩ ((airInf B Y p).d 1 2)
        (drifted B Y s e u) (aboard B Y p e q)
        ((Y.obj.localRep p).tau (band 0) (band q)).mulVec
        (roll p) (s.Hit (band q)) := by
  obtain ⟨c, d, h⟩ := f.rolls
  filter_upwards [(high_grid p).eventually (eventually_swept B Y c)]
    with q swept x hx u hu
  refine ⟨?_, ?_, aboard_depth B Y p e x q, hx.roll_aboard q, ?_⟩
  · intro P v
    obtain ⟨d', hd⟩ := frost_low B Y p d
    obtain ⟨t, ht⟩ := waterline_short B Y p x 2 d'
    refine ⟨t, ?_⟩
    erw [storm, sleet_tau _ _ _ (Nat.zero_le q)]
    exact (hu.change_ice P _ swept hd (h P v)).board x ht
  · intro t
    obtain ⟨d, hd⟩ := frost_high B Y p (waterline B Y p x 2 t)
    obtain ⟨c, N, k⟩ := f.falls q d
    obtain ⟨c', hc⟩ := (eventually_swept B Y c).exists
    refine ⟨N, fun P v hv => ⟨c', ?_⟩⟩
    erw [storm]
    exact (hu.change_ice P _ hc hd (k P v hv)).board x le_rfl
  · obtain ⟨t, ht⟩ := aboard_depth B Y p e x 0
    rw [grid_zero] at ht
    refine ⟨t, fun v => ?_⟩
    erw [aboard_apply, pour_tau _ _ _ (Nat.zero_le q)]
    exact ht _

theorem Billow.load (f : Billow B Y s e)
    (tr : ∀ q b, s.Rays b → s.Traces Y.height q b) :
    ∀ᶠ q in atTop, Loadable B Y s e q := by
  filter_upwards [f.sprays] with q h
  intro b hb x hx u hu δ hd
  apply (h x hx u hu).pitch (tr q b hb) (fun _ v hv => ⟨v, hv, rfl⟩)
  intro n y
  erw [storm, ← Category.assoc]
  exact hd _ _

end BSD.P4.Reflex

namespace BSD.P4.Reflex

open _root_.CategoryTheory CategoryTheory Opposite Limits
open Common P2 P3 Raw Local
attribute [local instance_reducible] Sheet.base Box.base

variable {C : Context} (Y : Primary) (p : Nat.Primes) {r : Cabin C}
variable {L R A : C.Coast} {x y : ℝ}

/-! ## Coordinates -/

lemma seat_single (h : A.val.face = {x}) : r.Seats A ↔ x ∈ r.range := by
  rw [Cabin.Seats, h, Finset.coe_singleton, Set.singleton_subset_iff]

lemma root_single (h : A.val.face = {x}) : A.val.root = x :=
  Finset.mem_singleton.mp (h ▸ A.val.root_mem)

/-- Canonical representative of a leaf vertex. -/
abbrev leafVertex (h : y ∈ A.val.face) : C.Coast :=
  ⟨.single y, by
    have hy := A.property.1 h
    exact ⟨fun _ hm => (Finset.mem_singleton.mp hm).symm ▸ hy, fun _ => ⟨_, rfl⟩⟩⟩

@[reassoc] lemma send_trans (i : L ≤ R) (j : R ≤ A) (n : ℕ) :
    send i Y p n ≫ send j Y p n = send (i.trans j) Y p n := by
  have e := (C.pond_laws Y).arr_trans i j
  exact (Functor.map_comp (squall C.R p n) _ _).symm.trans (congrArg _ e.symm)

lemma drop_send (i : L ≤ A) (j : L.val.root = A.val.root)
    (a : r.Seats L) (b : r.Seats A) (c n u) :
    drop a Y p c n u ≫ send i Y p n = drop b Y p c n u := by
  rw [drop_apply, rain_send i (Stars.Aster.canSwitch_same j le_rfl), drift, transfer,
    a.covers.col_res Y c p n b.covers (C.rock_star i) j, drop_apply]

@[reassoc] lemma pour_send (i : L ≤ A) (j : L.val.root = A.val.root)
    (a : r.Seats L) (b : r.Seats A) (q u) :
    pour a Y p q u ≫ (gale C.R p).map ((C.pond Y).arr i) =
      pour b Y p q u := by
  apply limit.hom_ext (F := Rain Y p A)
  rintro ⟨n⟩
  erw [Category.assoc, map_scat, ← Category.assoc, pour_π, pour_π]
  exact drop_send Y p i j a b _ _ _

end BSD.P4.Reflex

end OAI.NumberTheory.BirchSwinnertonDyer
