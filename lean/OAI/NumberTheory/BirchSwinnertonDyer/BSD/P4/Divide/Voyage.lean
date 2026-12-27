module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# The transfer setting

Voyage: move a Tate factor from x at cutoff a to y at cutoff b,
on slots marked on one of x or y. Tests (and prescriptions) on
the joint slots of this marker with short edges between x and y.
-/

section
variable {α : Type} {u : α → ℝ}

/-- Controlled family of log cutoffs (times). -/
@[ext] structure Tide (u : α → ℝ) where
  val : α → ℝ
  lin : Lin u val

namespace Tide

instance : CoeFun (Tide u) (fun _ => α → ℝ) := ⟨val⟩
instance : Preorder (Tide u) := .lift val

abbrev const (u : α → ℝ) (r : ℝ) : Tide u := ⟨_,.const _ r⟩
abbrev sup (a b : Tide u) : Tide u := ⟨_,a.lin.max b.lin⟩

instance : Zero (Tide u) := ⟨const u 0⟩
instance : Nonempty (Tide u) := ⟨0⟩
instance : IsDirectedOrder (Tide u) :=
  ⟨fun a b => ⟨a.sup b, fun _ => le_max_left ..,fun _ => le_max_right ..⟩⟩

abbrev exp (a : Tide u) : Ctrl u ℝ := ⟨_,a.lin.exp⟩

end Tide

def White (p : Cut (Ctrl u Pole)) : Prop :=
  ∀ i, (p.val i).IsPin

end

section
variable {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D]
    {X : Deck T D} {p q : Cut T} {ps qs : List (Cut T)}

def Deck.chart (X : Deck T D) (ps) : X.slot ps ≅ QSlot (X.slot []) ps :=
  (X.quot Press.nil).iso (π_isQuotient _ _)

lemma pass_unit (h : UnitCut (X.slot ps) q)
    (k : ∀ p ∈ ps, Killed (X.slot qs) p) :
    UnitCut (X.slot qs) q :=
  ((h.of_iso (X.chart ps)).res
    (fun p hp => (k p hp).of_iso (X.chart qs))).of_iso (X.chart qs).symm

end

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I} {ps : List (Cut W.T)}

abbrev Clean (W : WX C) (w) (ps) :=
  (⟨w,ps⟩ : W.Tray).BlankG (.rat _)

section
variable {z : Cut W.P} {x : W.I}

lemma apart_unit (hw : W.Valid w) (g : Glass C.R) {y : Cut W.P}
    (k : apart y.val z.val) :
    UnitCut (QSlot (W.XG g w) [pinCut x y]) (pinCut x z) := by
  have f : W.Rooted false [pinCut x y] [x] := .mark (.pin _)
  exact UnitCut.iff_inc.mpr (((W.loose_ord g).regular hw f.forest).iso_of_mem
    (W.isPMatG g hw).toIsSheaf List.mem_cons_self ((W.frameG g hw).sliced.cr x k))

lemma unit_sky {p} (h : UnitCut ((earth W w).slot ps) p) :
    UnitCut ((sky W w).slot ps) p :=
  h.map ((Functor.whiskeringRight ..).obj W.changeArch)

lemma unit_sea (N) {p} (h : UnitCut ((sky W w).slot ps) p) :
    UnitCut ((sea W N w).slot ps) p :=
  h.map ((Functor.whiskeringRight ..).obj (W.changeMist N))

lemma unit_mark (hw : W.Valid w) (k : White z)
    (m : Marked ((sky W w).slot ps) x) :
    UnitCut ((sky W w).slot ps) (pinCut x z) := by
  obtain ⟨a,h⟩ := m
  refine pass_unit (ps:=[a.atCut x]) (unit_sky (apart_unit hw _ ?_)) (by simpa)
  rintro i (p|p)
  · exact .inl (a.anchor i p)
  · exact .inr (k i p)
end

lemma Clean.radiant (h : Clean W w ps) (light : W.b.Light) :
    Sunlit ((sky W w).slot ps) :=
  h.sunlit light

namespace Lane
variable (m : Lane W) {p : Edge W.b.u} (hp : Seam.Short W.b.u p.val.val)

abbrev route : Crossing W :=
  ⟨m.y,m.x,m.ne,p.val,p.property,hp⟩

include hp
lemma watches (h : Clean W w ps) (k : Killed ((sky W w).slot ps) (m.e p))
    (mark : Marked ((sky W w).slot ps) m.y) :
    Watches ((sky W w).slot ps) m.y m.x :=
  (h.radiant m.light).watches (m.route hp) k mark

lemma rooted : W.Rooted false [m.e p] [m.x] := by
  let e := m.route hp
  rw [show m.e p = e.rev.cut from e.rev_cut.symm]
  exact .edge m.ne.symm (.seam _ (Ctrl.Capped.of_edge e.rev.short))

lemma clean (hw : W.Valid w) : Clean W w [m.e p] :=
  (W.loose_ord _).blankG hw (m.rooted hp).forest

end Lane

structure Voyage (W : WX C) extends Lane W where
  root : W.I
  endpt : root = x ∨ root = y
  w : W.α → Wrd W.I
  valid : W.Valid w
  mark : Marker W.b.u

namespace Voyage
variable (v : Voyage W)

abbrev flip : Voyage W :=
  ⟨v.toLane.flip, v.root, v.endpt.symm, v.w, v.valid, v.mark⟩

abbrev Out : Prop := v.root = v.x

abbrev I : Cut W.T := v.mark.atCut v.root
abbrev rim : List (Cut W.T) := [v.I]
abbrev joint (z : Cut W.T) := z :: v.rim

abbrev word (x : W.I) (a : Tide W.b.u) := pack x a v.w

abbrev X := v.word v.x
abbrev Y := v.word v.y

lemma ok (x a) : W.Valid (v.word x a) :=
  valid_pack v.light _ a.lin v.valid
lemma okX (a) : W.Valid (v.X a) := v.ok _ _
lemma okY (a) : W.Valid (v.Y a) := v.ok _ _

lemma rooted : W.Rooted false v.rim [v.root] := .mark (.pin _)

lemma clean (hw : W.Valid w) : Clean W w v.rim :=
  (W.loose_ord _).blankG hw v.rooted.forest

lemma marked (h : v.I ∈ ps) : Marked ((sky W w).slot ps) v.root :=
  ⟨_,(sky W w).killed h⟩

lemma unit (hw : W.Valid w) {p} (k : White p) :
    UnitCut ((sky W w).slot v.rim) (pinCut v.root p) :=
  unit_mark hw k (v.marked List.mem_cons_self)

/-- A short edge, at a specified cut (so passing between its
two orientations uses no casts on quotient slots). -/
@[ext] structure Focus (z : Cut W.T) where
  p : Edge W.b.u
  short : Seam.Short W.b.u p.val.val
  cut : v.e p = z

variable {v} {z : Cut W.T} {a b : Tide W.b.u}

namespace Focus
variable (F : v.Focus z)

abbrev flip : v.flip.Focus z :=
  ⟨revCut F.p,(v.route F.short).rev.short,(v.route F.short).rev_cut.trans F.cut⟩

lemma flip_flip : F.flip.flip = F :=
  Focus.ext (revCut_revCut _)

include F

lemma edge (hw : W.Valid w) : Clean W w [z] :=
  F.cut ▸ v.toLane.clean F.short hw

private lemma anchored (e : v.root = v.y) : W.Forest false (v.joint z) :=
  (((F.cut ▸ v.toLane.rooted F.short : W.Rooted false [z] [v.x]).cons_mark
    (.pin (i:=v.root) _) (by simpa [e] using v.ne)).forest.perm (List.Perm.swap ..))

lemma forest : W.Forest false (v.joint z) :=
  v.endpt.elim F.flip.anchored F.anchored

lemma clean (hw : W.Valid w) : Clean W w (v.joint z) :=
  (W.loose_ord _).blankG hw F.forest

lemma lit (hw : W.Valid w) : Sunlit ((sky W w).slot (v.joint z)) :=
  (F.clean hw).radiant v.light

private lemma watches' (e : v.root = v.y) (hw : W.Valid w) :
    Watches ((sky W w).slot (v.joint z)) v.y v.x := by
  refine v.watches F.short (F.clean hw) ?_ ?_
  · rw [F.cut]
    exact (sky W w).killed List.mem_cons_self
  · exact e ▸ v.marked (List.mem_cons_of_mem _ List.mem_cons_self)

lemma watches (hw : W.Valid w) : Watches ((sky W w).slot (v.joint z)) v.y v.x :=
  v.endpt.elim (fun e => (F.flip.watches' e hw).flip) (F.watches' · hw)

lemma unit (hw : W.Valid w) {p} (k : White p) :
    UnitCut ((sky W w).slot (v.joint z)) (pinCut v.y p) :=
  unit_mark hw k (F.watches hw).xmark

lemma steam_nat (hw : W.Valid w) {w'} (hw' : W.Valid w') (c)
    (f : (sky W w).slot (v.joint z) ⟶ (sky W w').slot (v.joint z)) :
    v.steam c _ ≫ f = f ≫ v.steam c _ :=
  v.toLane.steam_nat c (F.lit hw) (F.watches hw) (F.lit hw') (F.watches hw') f

lemma steam_inverse (hw : W.Valid w) (c) :
    v.steam c ((sky W w).slot (v.joint z)) ≫ v.flip.steam c _ = 𝟙 _ := by
  change _ ≫ (xp _ v.y (-c) ≫ xp _ v.x c) = _
  rw [← v.steam_flip (F.lit hw) (F.watches hw)]
  exact v.steam_neg (F.lit hw) (F.watches hw) c

/-- Admissible for transport. -/
abbrev Good (F : v.Focus z) (a b : Tide W.b.u) : Prop := Piece a b F.p

variable {F}

lemma Good.turn (h : F.Good a b) :
    ∃ c, a ≤ c ∧ F.flip.Good b c := by
  obtain ⟨s,l,k⟩ := h.little
  have sup i (t : TimeAxis) (e : 0 < F.flip.p.val i t) :
      s i ≤ -t.t ∧ -t.t ≤ s i + 0.6 := by
    rw [← t.inv_t]
    exact k i (Seam.mem_times (pos_of_mul_pos_right e (exp_nonneg _)))
  let t : Tide W.b.u := ⟨_,b.lin.add (l.add (.const _ 0.6))⟩
  refine ⟨a.sup t,fun _ => le_max_left ..,?_,_,(l.add (.const _ 0.6)).neg,?_⟩
  · intro i z e
    have u := sup i z e
    have r : b i + (s i+0.6) ≤ a.sup t i := le_max_right ..
    refine ⟨?_,by linarith⟩
    change exp (-z.t) * F.p.val i z⁻¹ ≤ _
    refine (mul_le_mul_of_nonneg_left (h.height i z⁻¹) (exp_nonneg _)).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  · rintro i x ⟨c,e⟩
    obtain ⟨u,d⟩ := sup _ _ e
    dsimp at u d
    constructor <;> linarith

lemma Good.widen (h : F.Good a b) {a' b'} (l : a' ≤ a) (k : b ≤ b') :
    F.Good a' b' := h.mono l k

end Focus

abbrev focus (v : Voyage W) {p : Edge W.b.u} (h : Seam.Short W.b.u p.val.val) :
    v.Focus (v.e p) := ⟨p,h,rfl⟩

end Voyage

/-! ### Arch fees -/

section

open scoped NNReal

variable {α : Type} {u : α → ℝ}

abbrev Tide.cost (a : Tide u) : Cut (Ctrl u ℝ) :=
  ⟨a.exp,fun _ => exp_nonneg _⟩

abbrev flatCost (u : α → ℝ) (h : ℝ≥0) : Cut (Ctrl u ℝ) :=
  ⟨Ctrl.const _ h.val,fun _ => h.prop⟩

variable (h : Cut (Ctrl u ℝ))

abbrev sunpin : Cut (Ctrl u Pole) :=
  ⟨h.val • Ctrl.const _ Pole.H,fun i x => mul_nonneg (h.2 i) (Pole.H_nonneg x)⟩

lemma white_sunpin : White (sunpin h) :=
  fun _ => Pole.isPin_H.smul _

lemma sunpin_mass : mass (sunpin h).val = h.val := by
  ext i
  change (h.val i • Pole.H).width = _
  rw [Pole.width_smul,Pole.width_H,mul_one]

end

abbrev sunray (x : W.I) (h : Cut (Ctrl W.b.u ℝ)) : Cut W.T :=
  pinCut x (sunpin h)

lemma sunray_mono (x : W.I) : Monotone (sunray x) :=
  fun _ _ l => (OrderHomClass.mono (Lane.pinHom x))
    (fun i z => mul_le_mul_of_nonneg_right (l i) (Pole.H_nonneg z))

lemma Voyage.Focus.Good.ticket {v : Voyage W} {a b} {z} {F : v.Focus z}
    (h : F.Good a b) :
    v.Ticket a b F.p true (sunpin b.cost) (sunray v.y b.cost).val :=
  ⟨a.lin,b.lin,F.short,h.forward,h.pays,le_rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
