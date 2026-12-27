module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout

/-!
# Integral pinned objects

Defines:
* Desks: pin durations.
* Venue seats: `coat` from Ribbon.
* Depth requirement `deep`: a pin of this duration at any leaf
  is already redundant on the venue.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Log P3.Stars P4 SharedCat
variable {s : Setting}

namespace Setting
variable (s)

/-- Placed plus-primary. -/
abbrev ink {I : Type} (i : I) (c : ℝ) : Wrd I :=
  .ins (.plus s.Y) i c

/-- Reference twist. -/
def nominal : TT ℝ := LegTwist.rectangle (fun _ => s.R.ref)

/-- A pin. -/
def pin (i t : ℝ) : Cut (TT ℝ) :=
  LegTwist.pinCut i
    ⟨max t 0 • P2.Pole.atBase s.v, smul_nonneg le_sup_right (P2.Pole.atBase_nonneg _)⟩

lemma pin_val (i t) :
    (s.pin i t).val = LegTwist.unary i (max t 0 • P2.Pole.atBase s.v) :=
  rfl

end Setting

namespace Desk

variable (B D : Desk s.k)

lemma block : s.C.Block B.face := ⟨B.face.finite_toSet,B.live⟩

/-- Duration on a desk: reference width plus additional depth. -/
def time (i : ℝ) : ℝ := s.R.b + B.d i

lemma basic (i) : s.R.b ≤ B.time i := by simp [time]

lemma depth (i) : (B.d i : ℝ) ≤ B.time i :=
  le_add_of_nonneg_left s.R.b_pos.le

lemma positive (i) : 0 < B.time i := s.R.b_pos.trans_le (B.basic i)

@[simp] lemma time_ref (i) : (Desk.reference s.k).time i = s.R.b := by
  simp [time, Desk.reference]

variable {B D}

lemma time_le (u : B ≤ D) {i} (hi : i ∈ B.face) : D.time i ≤ B.time i :=
  add_le_add le_rfl (Nat.cast_le.mpr (u.le hi))

lemma Critical.time (u : B.Critical D) {i} (hi : i ∈ B.face) :
    D.time i = B.time i := by rw [Desk.time, Desk.time, u.eq hi]

lemma Critical.time_new (u : B.Critical D) {i} (hi : i ∈ D.face)
    (h : i ∉ B.face) : D.time i = s.R.b := by simp [Desk.time,u.zero hi h]

end Desk

namespace Venue

variable (S : Venue s.k)

/-- Venue axes, with spare activated. -/
abbrev whole := s.k.active S.face

lemma sub_whole : S.face ⊆ S.whole := s.k.active_sub

lemma spare_mem : s.k.o ∈ S.whole := s.k.active_o

lemma block : s.C.Block S.face := ⟨S.face.finite_toSet,S.live⟩

lemma active : s.C.Block S.whole := by
  simpa [whole,Calendar.active,← Set.singleton_union] using
    (Context.Block.singleton (C := s.C) s.k.has).union S.block

/-- Venue seat at cutoff c (the pin band). -/
abbrev coat (c) :=
  ((S.prim c).wire s.C).dressB s.v (0 : ℤ) S.rim

lemma valid_coat (c) : (S.coat c).Valid :=
  (S.valid_prim c).dressB ..

lemma axes (c) : (S.prim c).axes s.C = S.face := s.C.live_nominal _

lemma support (c) : (S.coat c).support = S.face := S.axes c

open Filter

/-- Can pay through every leaf. -/
structure Enough (t : ℝ) : Prop where
  basic : s.R.b ≤ t
  rim : (S.rim : ℝ) ≤ t
  buys (i) : i ∈ S.face → (S.base.star.spoke i).Buys s.v (-t) (-(S.rim : ℝ))

lemma enough_exists : ∃ n : ℕ, S.Enough n := by
  suffices ∀ᶠ t in atTop, S.Enough t from
    (tendsto_natCast_atTop_atTop.eventually this).exists
  have h (i : ℝ) : ∀ᶠ t in atTop,
      (S.base.star.spoke i).Buys s.v (-t) (-(S.rim : ℝ)) := by
    obtain ⟨x,h⟩ := ((S.base.star.spoke i).shiftFee s.v).low (-(S.rim : ℝ))
    filter_upwards [eventually_ge_atTop (-x)] with t ht
    exact (Spoke.Buys.shift h).mono (by linarith) le_rfl
  filter_upwards [eventually_ge_atTop s.R.b,eventually_ge_atTop (S.rim : ℝ),
      (eventually_all_finset S.face).mpr (fun i _ => h i)] with t b r f
  exact ⟨b,r,f⟩

/-- Depth requirement. -/
def deep := S.enough_exists.choose

lemma enough : S.Enough S.deep := S.enough_exists.choose_spec

lemma deep_pos : 0 < (S.deep : ℝ) := s.R.b_pos.trans_le S.enough.basic

variable {S} {B : Desk s.k}

lemma Ready.deep (p : Ready B S S.deep) {i} (hi : i ∈ S.face) :
    (S.deep : ℝ) ≤ B.time i :=
  (Nat.cast_le.mpr (p.high hi)).trans (B.depth i)

end Venue

end
end BSD.P5.Delta

/-!
# Positions in a singleton window

Explicit layouts of pin objects. Fix a single nominal rectangular
twist on the window, independent of desk/venue and coefficient.
The `rails` are literally the cut list of the band box, formed at
our pose with root given by a fixed positioning function.
This facilitates simultaneous calculations.
-/

namespace BSD.P5.Delta
noncomputable section

open P2 P4 SharedCat
variable {s : Setting}

structure Platform (s : Setting) where
  W : WX s.C
  i : W.α
  one : Subsingleton W.α
  a : ℝ → W.I
  left : Function.LeftInverse a (W.k i)

namespace Platform

variable (P : Platform s) {J K : Finset ℝ}

attribute [instance] one

instance : Nonempty P.W.α := ⟨P.i⟩

abbrev k := P.W.k P.i

lemma eq (j) : P.W.k j = P.k := congrArg _ (Subsingleton.elim _ _)

@[simp] lemma ak (j x) : P.a (P.W.k j x) = x := by rw [P.eq j,P.left]

def Has (J : Finset ℝ) : Prop := (J : Set ℝ) ⊆ Set.range P.k

def Tight (J : Finset ℝ) : Prop := (J : Set ℝ) = Set.range P.k

section
variable {P}

lemma Tight.has (h : P.Tight J) : P.Has J := h.le

lemma Tight.mem (h : P.Tight J) (x) : P.k x ∈ J := h.ge (Set.mem_range_self _)

lemma Has.mono (h : P.Has J) (l : K ⊆ J) : P.Has K := fun _ x => h (l x)

lemma Has.ka (h : P.Has J) {x} (hx : x ∈ J) : P.k (P.a x) = x := by
  obtain ⟨y,rfl⟩ := h hx
  rw [P.left]

lemma Has.inj (h : P.Has J) : Set.InjOn P.a J :=
  Set.LeftInvOn.injOn (f₁' := P.k) (fun _ x => h.ka x)

lemma Has.covers (h : P.Has J) : P.W.Covers J P.i := ⟨P.one,h⟩

@[instance_reducible] def ofCover
    {W : WX s.C} {i} (h : W.Covers J i) (e : J.Nonempty) : Platform s :=
  have : Nonempty W.I :=
    let ⟨_,hx⟩ := e
    let ⟨x,_⟩ := h.subset hx
    ⟨x⟩
  { W := W
    i := i
    one := h.one
    a := Function.invFun (W.k i)
    left := Function.leftInverse_invFun (W.k i).injective }

@[instance_reducible] def basis (h : s.C.Block J) (e : J.Nonempty) :=
  ofCover (WX.covers_basis h) e

lemma tight_basis (h : s.C.Block J) (e : J.Nonempty) : (basis h e).Tight J :=
  (WX.range_basis h).symm

end

def d : P.W.T := LegTwist.rectangle (fun _ => P.W.ref)

lemma stamp_d : P.W.stamp P.i P.d = s.nominal := by
  rw [WX.stamp_eq_iff,d,LegTwist.eval_rectangle]
  exact ⟨rfl, by simp [Setting.nominal]⟩

abbrev v : P.W.Plc := Places.const _ s.v

abbrev num : ℝ →+ P.W.Depth := Ctrl.const _

/-- Cut for duration t. -/
abbrev pin (x t) := P.W.pin (P.a x) P.v (P.num t)

lemma pin_mono (x) : Monotone (P.pin x) :=
  fun _ _ e => P.W.pin_mono _ _ (fun _ => e)

lemma stamp_pin {x} (hx : x ∈ Set.range P.k) (t) :
    (P.W.stamp P.i).cut (P.pin x t) = s.pin x t := by
  obtain ⟨x,rfl⟩ := hx
  rw [pin,P.left]
  apply Subtype.ext
  simp [Setting.pin_val,v,num,k]

abbrev Cuts := List (Cut P.W.T)
abbrev Word := Wrd P.W.I

/-- Primary at physical axis. -/
abbrev ink (x c) := s.ink (P.a x) c

/-- Cell on a word and cuts, at the nominal twist. -/
abbrev cell (w : P.Word) (ps : P.Cuts) : P.W.Box := ⟨⟨fun _ => w,ps⟩,P.d⟩

variable (S : Venue s.k)

open Classical in
/-- Positions. -/
@[instance_reducible] def pose : P.W.Pose where
  root := P.a S.root
  nodes := if P.Has S.face then (S.face.erase S.root).toList.reverse.map P.a
    else (Finset.univ.filter fun x => x ≠ P.a S.root ∧ P.k x ∈ S.face).toList
  nodup := by
    split
    next h =>
      rw [← List.map_cons]
      apply List.Nodup.map_on _ (List.nodup_cons.mpr ⟨by simp,
        by simp [Finset.nodup_toList]⟩)
      have m {i} (hi : i ∈ S.root :: (S.face.erase S.root).toList.reverse) : i ∈ S.face :=
        (List.mem_cons.mp hi).elim (fun e => e.symm ▸ S.root_mem)
          (fun g => (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_reverse.mp g))).2)
      exact fun _ hx _ hy => h.inj (m hx) (m hy)
    · exact List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩

lemma pose_nodes (h : P.Has S.face) :
    (P.pose S).nodes = (S.face.erase S.root).toList.reverse.map P.a :=
  ite_eq_left h

lemma mem_pose (x) :
    x ∈ (P.pose S).leaves ↔ x ≠ P.a S.root ∧ P.k x ∈ S.face := by
  rw [NodePose.mem_leaves]
  by_cases h : P.Has S.face
  · rw [P.pose_nodes S h, List.mem_map]
    simp only [List.mem_reverse, Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro ⟨i,⟨n,m⟩,rfl⟩
      rw [h.ka m]
      exact ⟨fun e => n (h.inj m S.root_mem e),m⟩
    · rintro ⟨n,m⟩
      exact ⟨_,⟨fun e => n (by rw [← e,P.left]),m⟩,P.left _⟩
  simp [pose,h]

lemma lays (h : P.Has S.face) (c) :
    (P.pose S).Lays (fun _ => S.prim c) := by
  refine ⟨.of_cover (S.valid_prim c) (i := P.i) (by rw [S.axes]; exact h.covers),
    fun j => ?_,fun j => ?_⟩
  · rw [P.eq j]
    exact h.ka S.root_mem
  · rw [P.eq j]
    change _ = S.face.erase S.root
    ext x
    rw [Finset.mem_map,Finset.mem_erase]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨n,m⟩ := (P.mem_pose ..).mp hy
      exact ⟨fun e => n (by rw [← e,P.left]),m⟩
    · rintro ⟨n,m⟩
      exact ⟨_,(P.mem_pose ..).mpr ⟨fun e => n (h.inj m S.root_mem e),
        by rw [h.ka m]; exact m⟩,h.ka m⟩

def seam (x : P.W.I) : P.W.S :=
  ⟨_, ((Ribbon.Ctrl.const _ S.valid).edge (fun j => P.W.k j x)).seam⟩

def spoke (x : P.W.I) : Cut P.W.T :=
  LegTwist.edgeCut x (P.a S.root) ⟨P.seam S x, fun _ => Spoke.seam_nonneg _⟩

def leaves : P.Cuts := (P.pose S).nodes.map (P.spoke S)

abbrev lo := P.num ((0 : ℤ) : ℝ)

lemma lo_zero : P.lo = 0 := by simp [lo]

abbrev hi := P.num S.rim

/-- Band cut list. -/
def rails : P.Cuts :=
  P.W.pin (P.a S.root) P.v (P.hi S - P.lo) :: P.leaves S

abbrev stage (c) := P.cell (P.ink S.root c) (P.rails S)

lemma rails_eq :
    P.rails S = P.pin S.root S.rim :: P.leaves S := by
  rw [rails,P.lo_zero,sub_zero]

section Compare

variable (h : P.Has S.face) (c : ℝ)

/-- Nominal raw wire box. -/
abbrev band := (P.lays S h c).wireBox.boxB P.v P.lo (P.hi S)

lemma lays_ps : (P.lays S h c).box.ps = P.leaves S := rfl

lemma lays_cut (x) : (P.lays S h c).cut x = P.spoke S x := rfl

lemma lays_box : (P.lays S h c).box =
    P.cell (P.ink S.root c) (P.leaves S) := rfl

lemma band_ps : (band P S h c).ps = P.rails S := rfl

lemma band_d : (band P S h c).d = P.d := by
  unfold band
  rw [WX.WireBox.boxB_d,P.lo_zero]
  simp
  rfl

lemma band_eq : band P S h c = P.stage S c :=
  WX.Box.ext rfl (P.band_ps S h c) (P.band_d S h c)

end Compare

lemma addr_stage (h : P.Has S.face) (c) :
    (P.stage S c).addr P.i = (S.coat c).cell := by
  rw [← P.band_eq S h c]
  exact (P.lays S h c).shows.addrB P.i P.v P.lo (P.hi S)

end Platform

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
