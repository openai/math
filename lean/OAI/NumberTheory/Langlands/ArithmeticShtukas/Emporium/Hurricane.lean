module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Turns
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Latch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Clasp

/-!
# Vacant pivot is an iso on live plates

View a pivot as a contextual launch (translating source nonce over to
context). Its fee-year increment is the width of its inserted word,
so tending to zero. Launch competency via motion-orders containing
Blank, then Verified, then one-cube exactness. `Mantle` and `Clasp`
for switching between presentations.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT _root_.CategoryTheory Supply Cart

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

public structure Hurricane (e : Edict M D ι) (o : Office M D) : Prop where
  any : e.guard = .any M
  motion {n fee} {q : Motion M n} : Blank e.st o fee q → e.motion fee q

namespace Cyclone

variable {X : I → Tokens} (g : Coins M X)

abbrev pul : Pulse M X := fun i _ => g i

def fee (D : Type) [Zero D] (X : I → Tokens) : Entry I D :=
  ⟨0,fun i => (X i).width,0⟩

variable (D)

abbrev launch : Launch M D :=
  ⟨1,fee D X,Pulse.motion (pul g)⟩

-- Pulse check as in ../../LatticeModifications/PIT/Upper/Pulse
lemma sound (i : I) :
    let h := Pulse.motion (pul g) i
    h.Sound ∧ h.HasWidth (X i).width := by
  intro h
  have idt (j v) : h.walk j (le_refl v) = Ent.id _ _ _ := by
    rcases Once.either v with rfl|rfl <;> rfl
  refine ⟨⟨?_,rfl,idt,?_⟩,?_⟩
  · change (M.bench i).rank (tUnit _) = 1
    simp
  · intro j v w t a b
    rcases Once.either w with rfl|rfl
    · obtain rfl := le_bot_iff.mp a; rw [idt, Ent.id_seq]
    · obtain rfl := top_le_iff.mp b; rw [idt, Ent.seq_id]
  · intro v
    rcases Once.either v with rfl|rfl
    · rw [show h.gain ⊥ = 0 from rfl, Once.low, zero_smul, undeg_zero]
      exact ⟨deg_empty,Tokens.width_empty⟩
    · rw [show h.gain ⊤ = deg (X i) from rfl, Once.high, one_smul, undeg_deg]
      exact ⟨rfl,rfl⟩

lemma all : (launch D g).all = X := by
  funext i
  ext t
  rw [Launch.all,Finset.mem_biUnion]
  constructor
  · rintro ⟨v,-,h⟩
    rcases Once.either v with rfl|rfl
    · change t ∈ undeg 0 at h
      simp [undeg_zero] at h
    · change t ∈ undeg (deg (X i)) at h; rwa [undeg_deg] at h
  · intro h
    refine ⟨⊤,Finset.mem_univ _,?_⟩
    change t ∈ undeg (deg (X i))
    rwa [undeg_deg]

variable {D} {g}

lemma approved {e : Edict M D ι} {o : Office M D} (H : Hurricane e o)
    {r} (u : Usage e.st.U e.st.K e.st.F r X)
    (w : HasWidth e.st.U e.st.F X 0) (v : Vacant e.st o.lamp g) :
    ∃ r b, (launch D g).OK e r b := by
  have z : FreePulse e.st (fee D X) X :=
    ⟨⟨w,.of_forall fun _ => rfl⟩,⟨rfl,rfl⟩,
      {u with roles := .of_forall fun _ _ _ => trivial}⟩
  refine ⟨r,fun _ => ⊤, .mk (.of_forall (sound g)) w (by rwa [all]) ?_ ?_ ?_⟩
  · exact fun _ => .of_forall fun i _ _ _ => (M.bench i).s.supports_top _
  · intro _ _ h
    rw [H.any]; exact Guard.ok_any _
  · intro q h
    exact H.motion (.pulse (pul g) q z v h)

variable {B : Playbill M D ι} {x y : Aglet I}

abbrev page (_B : Playbill M D ι) (x : Aglet I) (d : D) := (x.root M).sheet d

lemma stamp_use {s : Station I} {v : Stamp M} (h : v.Final s)
    {r} (u : Usage s.U s.K s.F r X) : s.Before X v.text :=
  h.2 _ u.toAllowed u.spare

lemma packet (p : B.edict.Packet) : Parcel M B.edict.st B.edict.roles p.val := by
  have h : B.edict.loom.OK p.val := p.ok
  exact h.toParcel

omit [AddCommGroup D] in
lemma free {s : Station I} {p : Sheet M.N D} {r} (u : Parcel M s r p) : FreeParcel s p :=
  ⟨u.toClear,{u.usage with roles := .of_forall fun _ _ _ => trivial},u.bound⟩

lemma fresh (S : B.Setup)
    (u : Usage B.edict.st.U B.edict.st.K B.edict.st.F B.grove.hedge.roles X)
    (p : B.edict.Packet) :
    ∀ᶠ i in B.edict.st.U.f, Disjoint (X i) (p.val.box.use i) := by
  filter_upwards [S.roles,u.roles,(packet p).usage.roles] with i h r q
  exact Finset.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp h (r _ a) (q _ b)

omit [AddCommGroup D] in
lemma page_use (B : Playbill M D ι) (x : Aglet I) (d : D) :
    (page B x d).box.use = x.w :=
  Grain.box_use _

omit [AddCommGroup D] in
lemma parcel (S : B.Setup) (ri : Grown B.grove.hedge x) (d : D) :
    Parcel M B.edict.st B.grove.hedge.roles (page B x d) := by
  rw [← S.station]
  exact ri.parcel d

lemma board_lit (S : B.Setup) (ri : Grown B.grove.hedge x)
    (p : B.edict.Packet) {d} (v : B.edict.head.Live (board B x d p.val).tag) :
    Lit B.edict.st B.edict.head (board B x d p.val) := by
  have a := parcel S ri d
  let c : Context M D := ⟨B.stamp,page B x d⟩
  have ok : c.OK B.edict.st := ⟨S.stamp.1,free a,stamp_use S.stamp a.usage⟩
  have up : c.Use B.edict.st p.val.box.use :=
    ⟨fresh S a.usage p,stamp_use S.stamp (packet p).usage⟩
  exact ok.lit (packet p) up v

/-- Input data of the pivot argument, without needing Grove membership. -/
structure Blow (f : Edge B.grove.hedge x y) (g : Coins M X)
    (d : D) (p : B.edict.Packet) : Prop where
  setup : B.Setup
  rx : Grown B.grove.hedge x
  ry : Grown B.grove.hedge y
  lx : B.edict.head.Live (board B x d p.val).tag
  ly : B.edict.head.Live (board B y d p.val).tag
  usage : Usage B.edict.st.U B.edict.st.K B.edict.st.F B.grove.hedge.roles X
  width : HasWidth B.edict.st.U B.edict.st.F X 0
  inserted : ∀ᶠ i in B.edict.st.U.f, Inserted (x.w i) (y.w i) (X i) (g i) (f.shoot.val i)

namespace Blow

variable {f : Edge B.grove.hedge x y} {d : D} {p : B.edict.Packet}

abbrev ctx (_b : Blow f g d p) : Context M D := ⟨B.stamp,page B x d * p.val⟩

abbrev cube (b : Blow f g d p) : Board M D 1 :=
  (launch D g).board.wl b.ctx.sheet

variable (b : Blow f g d p)

lemma ok : b.ctx.OK B.edict.st := by
  have a := parcel b.setup b.rx d
  have c := (free a).mul (free (packet p)) (fresh b.setup a.usage p)
  exact ⟨b.setup.stamp.1,c,stamp_use b.setup.stamp c.usage⟩

lemma uses : b.ctx.Use B.edict.st X := by
  constructor
  · have sub := (parcel b.setup b.rx d).clean.use_mul (packet p).clean
    rw [page_use] at sub
    filter_upwards [sub,fresh b.setup b.usage p,b.inserted] with i s h a
    exact (Finset.disjoint_union_left.mpr ⟨a.disj,h.symm⟩).mono_left s
  · exact stamp_use b.setup.stamp b.usage

lemma base : b.cube.obj ⊥ = b.ctx.sheet * 1 := by
  have h : (launch D g).obj ⊥ = 1 := by
    refine Sheet.ext rfl ?_
    change Cube.level (⊥ : Cube.Vtx 1) • fee D X = 0
    rw [Once.low,zero_smul]
  change b.ctx.sheet * (launch D g).obj ⊥ = _
  rw [h]

lemma peak : b.cube.obj ⊤ = b.ctx.sheet * page B ⟨X,0⟩ 0 := by
  have h : (launch D g).obj ⊤ = page B ⟨X,0⟩ 0 := by
    refine Sheet.ext rfl ?_
    change Cube.level (⊤ : Cube.Vtx 1) • fee D X = fee D X
    rw [Once.high,one_smul]
  change b.ctx.sheet * (launch D g).obj ⊤ = _
  rw [h]

lemma ctx_tag : b.ctx.sheet.tag = (board B x d p.val).tag :=
  (add_assoc _ _ _).symm

lemma base_tag : (b.ctx.sheet * 1).tag = (board B x d p.val).tag :=
  (add_zero _).trans b.ctx_tag

lemma base_clasp : Clasp B.edict (b.cube.obj ⊥) (board B x d p.val) := by
  rw [b.base]
  refine ⟨?_,board_lit b.setup b.rx p b.lx,
    .of_forall fun _ => by rw [b.base_tag],by rw [b.base_tag]⟩
  have a : FreeParcel B.edict.st (M := M) (D := D) 1 := Parcel.one
  refine b.ok.lit a ?_ (b.base_tag.symm ▸ b.lx)
  change b.ctx.Use _ (Batch.unit _).use
  rw [Batch.use_unit]
  exact Context.use_empty _

lemma peak_clasp : Clasp B.edict (b.cube.obj ⊤) (board B y d p.val) := by
  rw [b.peak]
  have r : Grown B.grove.hedge ⟨X,0⟩ := by
    refine ⟨?_,?_,1,.of_forall fun i => ?_⟩
    · rw [b.setup.station]
      exact b.usage
    · rw [b.setup.station]
      exact b.width
    · change (M.bench i).rank (tUnit _) ≤ _
      simp
  have ya : (b.ctx.sheet * page B ⟨X,0⟩ 0).tag.yaw = (board B x d p.val).tag.yaw := by
    rw [Sheet.mul_tag,b.ctx_tag,Entry.yaw_add]
    exact add_zero _
  refine ⟨b.ok.lit (parcel b.setup r 0) ?_ ?_,board_lit b.setup b.ry p b.ly,?_,ya⟩
  · rw [page_use]; exact b.uses
  · rw [Heading.Live, ya, Sheet.mul_tag,b.ctx_tag,Entry.width_add]
    change B.edict.head.live (_ + 0) _
    rw [add_zero]
    exact b.lx
  · filter_upwards [b.inserted] with i a
    rw [Sheet.mul_tag,b.ctx_tag]
    change 0 + (x.w i).width + p.val.tag.year i + (X i).width =
      0 + (y.w i).width + p.val.tag.year i
    rw [← a.union,Tokens.width_union a.disj,zero_add,zero_add,add_right_comm]

lemma live : b.cube.Live B.edict.head := by
  intro v
  rcases Once.either v with rfl|rfl
  · exact b.base_clasp.left.2
  · exact b.peak_clasp.left.2

include b in
lemma turns {o} (H : Hurricane B.edict o)
    (basic : B.edict.Basic)
    (verified : B.reader.Verified B.edict)
    (v : Vacant B.edict.st o.lamp g) :
    IsIso (thru B f d p.val) := by
  obtain ⟨P,V,R⟩ := verified.via
  have l := approved H b.usage b.width v
  have u : b.ctx.Use B.edict.st (launch D g).all := by rw [all]; exact b.uses
  have a : B.reader.Exact b.cube := verified.launch _ _ l b.ok u b.live
  have t : P.Cube b.cube := V.launch _ _ l b.ok u b.live
  apply b.base_clasp.iso H.any basic.heading.zero V R b.peak_clasp
    (t ⊥ ⊤ bot_le) (unlatch a)
  filter_upwards [b.inserted] with i s j
  let w := ((launch D g).board.map (bot_le (a := ⊤))).val i j
  exact (Clad.translate s.degree (f.shoot.mx.val i j) w
    (insertCar (g i)) s.car rfl).nest_right (B.stamp.batch i) (p.val.box i)

end Blow
end Cyclone

/-- Pivot iso criterion. -/
public lemma Hurricane.turns {B : Playbill M D ι} {o} (H : Hurricane B.edict o)
    {n} (S : B.Stocked n) : Turns B o.lamp := by
  rintro x y rx ry f ⟨X,g,u,w,v,h⟩ d p lx ly
  rw [S.station] at u w v h
  exact Cyclone.Blow.turns ⟨S.toSetup,rx,ry,lx,ly,u,w,h⟩ H S.basic S.verified v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
