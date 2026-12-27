module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Tail

/-!
# Pair representatives and pair deficiency

Calculate by comparing ordinary strip representatives at width a+b
with the union of two strips in opposite orientations. This uses
the strict filtered embedding and the index calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j z : I} {a b s t : ℝ}
variable {A B : Band}

variable {S T : Finset I} {P : I → Band} {w w' : I → ℝ}
open FM
variable {U V : Subobject L} {u : El L}

lemma W_box (l : q.Lit e) (lo : q.lo e.i = A.lo) :
    Keeps (M.W e A) (M.box q) :=
  fun _ hu => mem_of_le (M.mono (front_le l.1 _)) (M.W_front l lo hu)

lemma W_push (k : Keeps (M.W e A) U) :
    U.push (M.W e A) = U ⊓ M.paint (A.cut (ax e.i)) := by
  rw [FM.ext_iff]
  intro u
  rw [mem_inf, mem_push]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨k hv,M.W_mem ..⟩
  · exact fun h => ⟨_,h.1,M.W_fixed.mpr h.2⟩

lemma W_high_pull (e A b) :
    (M.highPart b).pull (M.W e A) = M.K e A.width ⊔ M.highPart b := by
  rw [← M.steps_K, FM.ext_iff]
  intro u
  rw [M.steps.remove M.W_keeps_high,mem_pull]
  rfl

lemma W_cost (k : Keeps (M.W e A) U) (s t) :
    M.win (U ⊓ M.paint (A.cut (ax e.i))) s t =
      edefect (U ⊓ M.highPart s) (M.K e A.width ⊔ M.highPart t) := by
  rw [win, inf_right_comm, ← W_push, edefect_push, W_high_pull]
  intro u hu
  exact mem_inf.mpr ⟨k (mem_inf.mp hu).1, M.W_keeps_high (mem_inf.mp hu).2⟩

def fullBand (A B : Band) : Band :=
  ⟨A.lo, A.width + B.width,add_pos A.pos B.pos⟩

omit [Fintype I] in
lemma full_split (f : Form I) (A B : Band) :
    Parts ((fullBand A B).cut f) (A.cut f) ((B.move A.hi).cut f) := by
  constructor
  · ext x
    simp only [Zone.mem_sup,Band.mem_cut,Band.mem,fullBand,Band.move,Band.hi]
    constructor
    · rintro (⟨_,_⟩|⟨_,_⟩) <;> constructor <;> linarith [A.pos,B.pos]
    · rintro ⟨l,r⟩
      rcases lt_or_ge (f x) (A.lo+A.width) with h|h
      · exact .inl ⟨l,h⟩
      · exact .inr ⟨h,by linarith⟩
  · exact disjoint_zone.mpr fun _ h k =>
      (Band.mem_cut.mp h).2.not_ge (Band.mem_cut.mp k).1

/-- The two-strip tail domain in Z. -/
def cross (Z : Zone I) (e : Edge I) (A B : Band) :=
  Z ⊓ (A.cut (ax e.i) ⊔ B.cut (ax e.j))

/-- The overlap. -/
def overlap (Z : Zone I) (e : Edge I) (A B : Band) :=
  Z ⊓ A.cut (ax e.i) ⊓ B.cut (ax e.j)

lemma cross_cost
    (l : Z' ≤ Z) (cover : Z ≤ A.cut (ax e.i) ⊔ Z')
    (ki : Keeps (M.W e (B.move A.hi)) (M.paint Z'))
    (kj : Keeps (M.W e.rev B) (M.paint Z'))
    (s t) :
    M.win (M.paint Z ⊓ M.paint ((fullBand A B).cut (ax e.i))) s t =
      M.win (M.paint (cross Z e A B)) s t +
      M.win (M.paint (overlap Z' e A B)) s t := by
  let i := A.cut (ax e.i)
  let X := Z ⊓ i
  let split (Y : Zone I) : Z ⊓ (i ⊔ Y) = X ⊔ Z' ⊓ Y := by
    rw [inf_sup_left]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup le_rfl (inf_le_inf l le_rfl))
    exact fun _ h => (cover h.1).imp (fun g => ⟨h.1,g⟩) (fun g => ⟨g,h.2⟩)
  have p := full_split (ax e.i) A B
  have d := p.disjoint.mono (show X ≤ i from inf_le_right)
    (show Z' ⊓ _ ≤ _ from inf_le_right)
  have o : overlap Z' e A B = X ⊓ (Z' ⊓ B.cut (ax e.j)) :=
    le_antisymm (fun _ h => ⟨⟨l h.1.1,h.1.2⟩,h.1.1,h.2⟩)
      (fun _ h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩)
  rw [cross, ← paint_inf,← p.sup_eq,split,split,win_union _ d,o,win_pair]
  apply congrArg (_ + ·)
  rw [paint_inf,paint_inf,M.W_cost ki, ← Edge.rev_i, M.W_cost kj, M.rev]
  rfl

lemma cross_corner (lit : q.Lit e) (hi : q.lo e.i = A.lo) (hj : q.lo e.j = B.lo)
    (s t) :
    M.win (M.box q ⊓ M.paint ((fullBand A B).cut (ax e.i))) s t =
      M.win (M.paint (cross q.zone e A B)) s t := by
  let p := q.back e.i A.width
  have lp : p.Lit e := by unfold p; rw [Lit,active_back lit.1]; exact lit
  have pz : p.zone = q.zone ⊓ high (ax e.i) A.hi := by
    unfold p; rw [zone_back lit.1 A.pos.le,hi]; rfl
  have none : overlap p.zone e A B = ⊥ := by
    rw [pz]
    exact bot_unique fun x hx =>
      ((Band.mem_cut.mp hx.1.2).2.not_ge hx.1.1.2).elim
  rw [← paint_zone, M.cross_cost (Z' := p.zone),none,win_bot,add_zero]
  · rw [pz]; exact inf_le_left
  · rw [pz]
    intro x hx
    rcases lt_or_ge (x e.i) A.hi with k|k
    · exact .inl (Band.mem_cut.mpr ⟨hi ▸ Shape.lo_le hx e.i,k⟩)
    · exact .inr ⟨hx,k⟩
  · rw [paint_zone]; exact M.W_box lp (by simp [p,lo,Band.move,Band.hi,←hi])
  · rw [paint_zone]; exact M.W_box (lit_rev.mpr lp) (by simpa [p,lo,e.ne.symm] using hj)

/-- In a quadrant with starts as indicated, any input modulo
the pair kernel has tail representatives inside the quadrant. -/
theorem cross_box
    (h : M.steps.Injects) (hz : e.Away z) (lit : q.Lit e)
    (hi : q.lo e.i = A.lo) (hj : q.lo e.j = B.lo) :
    M.box q ≤ M.paint (cross q.zone e A B) ⊔ M.box q ⊓ M.K e (A.width + B.width) := by
  have v : M.paint (cross q.zone e A B) ≤ M.box q :=
    (M.paint_mono inf_le_left).trans M.paint_zone.le
  have str : M.Strict (M.paint (cross q.zone e A B)) (M.W e (fullBand A B)) :=
    (M.strict_pair (A := A) (B := B) h hz le_rfl).mono (M.paint_mono inf_le_right)
  have bill := M.cross_corner lit hi hj
  rw [← M.W_push (M.W_box lit (A := fullBand A B) hi)] at bill
  have eq := M.index ((Retained.box q).mono inf_le_left) str (Subobject.push_mono _ v) bill
  have k := congrArg (Subobject.pull (M.W e (fullBand A B))) eq
  rw [Subobject.pull_push, Subobject.pull_push, W_kernel] at k
  rw [inf_comm, ← sup_inf_assoc_of_le _ v,sup_comm]
  exact le_inf (le_sup_right.trans k.ge) le_rfl

/-- Slot zone: spectators in the basic bands; all exponents bounded
below by those starts in disc mode. -/
def slot (t : Prop) (P : I → Band) (S : Finset I) : Zone I :=
  (if t then ⊤ else (rays fun i => (P i).lo).zone) ⊓
  Sᶜ.inf (stripe P)

variable {τ : Prop}

lemma mem_slot : x ∈ slot τ P S ↔
    (¬ τ → ∀ i, (P i).lo ≤ x i) ∧ ∀ i ∉ S, x i ∈ P i := by
  unfold slot
  split
  · simp [*]
  · simp_all

lemma slot_mono (l : S ⊆ T) : slot τ P S ≤ slot τ P T :=
  fun _ h =>
    let k := mem_slot.mp h
    mem_slot.mpr ⟨k.1,fun i n => k.2 i (mt (@l i) n)⟩

lemma slot_inf :
    slot τ P S ⊓ slot τ P T = slot τ P (S ∩ T) :=
  le_antisymm (fun x h =>
    let k := mem_slot.mp h.1
    mem_slot.mpr ⟨k.1, fun i n => by
      by_cases hi : i ∈ S
      · exact (mem_slot.mp h.2).2 i (fun g => n (Finset.mem_inter.mpr ⟨hi,g⟩))
      · exact k.2 i hi⟩)
    (le_inf (slot_mono Finset.inter_subset_left) (slot_mono Finset.inter_subset_right))

lemma slot_remove (n : i ∉ S) :
    slot τ P (insert i S) ⊓ stripe P i = slot τ P S := by
  ext x
  rw [Zone.mem_inf,mem_slot,mem_stripe,mem_slot]
  constructor
  · rintro ⟨⟨l,k⟩,xi⟩
    refine ⟨l,fun j nj => ?_⟩
    by_cases h : j = i
    · exact h ▸ xi
    · exact k j (by simp [h,nj])
  · exact fun h =>
      ⟨mem_slot.mp (slot_mono (Finset.subset_insert ..) (mem_slot.mpr h)), h.2 i n⟩

lemma mem_panel {U : Set I} :
    y ∈ (panel P U x).zone ↔
      (∀ i ∈ U, x i ≤ y i) ∧ (∀ i ∉ U, y i ∈ P i) := by
  constructor
  · intro h
    constructor <;> intro i hi <;> simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ U
    · simpa [hi] using h.1 i hi
    · simpa [hi] using h.2 i hi

def baseRay (P : I → Band) (S : Finset I) := panel P S (fun i => (P i).lo)

lemma slot_disc (h : ¬ τ) : slot τ P S = (baseRay P S).zone := by
  ext x
  rw [mem_slot,baseRay,mem_panel]
  constructor
  · exact fun k => ⟨fun i _ => k.1 h i,k.2⟩
  · exact fun k => ⟨fun _ i => if l : i ∈ S then k.1 i l else (k.2 i l).1,k.2⟩

omit [Fintype I] in
lemma active_baseRay : (baseRay P S).active = S := active_panel

omit [Fintype I] in
lemma lo_baseRay (P : I → Band) (S : Finset I) (i : I) :
    (baseRay P S).lo i = (P i).lo := by
  simp only [lo,baseRay,panel]; split <;> rfl

lemma bounded_empty : (slot τ P ∅).Bdd :=
  fun i => ⟨_,_, fun _ k => (mem_slot.mp k).2 i (Finset.notMem_empty _)⟩

lemma retained_single : Retained (slot τ P {i}) :=
  Retained.single i fun j n => ⟨_,_,fun _ k => (mem_slot.mp k).2 j (by simpa using n)⟩

def room (τ : Prop) (P : I → Band) (S : Finset I) := M.paint (slot τ P S)

lemma room_fin : esize (M.room τ P ∅) < ⊤ := M.paint_finite bounded_empty

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma room_mono (l : S ⊆ T) : M.room τ P S ≤ M.room τ P T := M.paint_mono (slot_mono l)

lemma room_inf : M.room τ P S ⊓ M.room τ P T = M.room τ P (S ∩ T) := by
  simp only [room,← paint_inf,slot_inf]

lemma W_band (g : e.Away i) : Keeps (M.W e A) (M.paint (B.cut (ax i))) :=
  fun u hu => M.supp_band.mp ((M.W_spec g u).band (M.supp_band.mpr hu))

lemma W_room (t : τ) (hi : e.i ∈ S) (hj : e.j ∈ S) :
    Keeps (M.W e A) (M.room τ P S) := by
  intro u hu
  apply M.supp.mp
  simp only [mem_slot,Filter.eventually_and,Filter.eventually_all]
  constructor
  · exact fun n => (n t).elim
  · intro i n
    have g : e.Away i := ⟨(ne_of_mem_of_not_mem hi n).symm,(ne_of_mem_of_not_mem hj n).symm⟩
    exact (M.W_spec g u).band ((M.supp.mpr hu).mono fun _ k => (mem_slot.mp k).2 i n)

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma rel_single : M.rel w {i} U = ⊥ :=
  bot_unique (Finset.sup_le fun e he => by
    simp at he
    exact (e.ne (he.1.trans he.2.symm)).elim)

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma rel_pair :
    M.rel w {e.i,e.j} U = U ⊓ M.K e (thick w e) := by
  refine le_antisymm (Finset.sup_le fun f k => ?_) (M.to_rel e (by simp) (by simp))
  simp at k
  rcases k with ⟨h|h,j|j⟩
  · exact (f.ne (h.trans j.symm)).elim
  · rw [Edge.ext h j]
  · rw [show f = e.rev from Edge.ext h j,M.rev]
    exact le_of_eq (by simp [thick,add_comm])
  · exact (f.ne (h.trans j.symm)).elim

lemma slot_cross :
    cross (slot τ P {e.i,e.j}) e (P e.i) (P e.j) =
      slot τ P {e.i} ⊔ slot τ P {e.j} := by
  change _ ⊓ (stripe _ _ ⊔ stripe _ _) = _
  rw [inf_sup_left, slot_remove (by simpa using e.ne),Finset.pair_comm e.i,
    slot_remove (by simpa using e.ne.symm),sup_comm]

lemma slot_overlap :
    overlap (slot τ P {e.i,e.j}) e (P e.i) (P e.j) = slot τ P ∅ := by
  change _ ⊓ stripe _ _ ⊓ stripe _ _ = _
  rw [slot_remove (by simpa using e.ne), show ({e.j} : Finset I) = insert e.j ∅ by simp,
    slot_remove (Finset.notMem_empty _)]


/-! ## Finite total bands -/

/-- Inputs in a band. -/
def pane (τ : Prop) (P : I → Band) (a b : ℝ) (S : Finset I) :=
  M.paint (slab total a b ⊓ slot τ P S)

/-- Denominator tests. -/
def deep (τ : Prop) (P : I → Band) (w : I → ℝ) (b : ℝ) (S : Finset I) :=
  M.rel w S (M.room τ P S) ⊔ M.highPart b

section
omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma pane_mono (l : S ⊆ T) : M.pane τ P a b S ≤ M.pane τ P a b T :=
  M.paint_mono (inf_le_inf le_rfl (slot_mono l))

lemma pane_hi : M.pane τ P a b S ≤ M.highPart a :=
  M.paint_mono fun _ h => h.1.1

lemma pane_room : M.pane τ P a b S ≤ M.room τ P S :=
  M.paint_mono inf_le_right

lemma deep_single : M.deep τ P w b {i} = M.highPart b := by rw [deep,rel_single,bot_sup_eq]

end

lemma pane_inf :
    M.pane τ P a b S ⊓ M.pane τ P a b T = M.pane τ P a b (S ∩ T) := by
  simp only [pane,← paint_inf,inf_assoc]
  rw [inf_left_comm (slot ..), inf_left_idem, slot_inf]

lemma pane_disjoint : Disjoint (M.pane τ P a b S) (M.highPart b) :=
  (M.pair_disjoint _).symm.mono_left (M.paint_mono fun _ h => h.1.2)

lemma pane_cover :
    M.room τ P S ⊓ M.highPart a ≤ M.pane τ P a b S ⊔ M.highPart b := by
  rw [room,pane,highPart,highPart,← paint_inf,← paint_sup]
  refine M.paint_mono fun x k => ?_
  by_cases h : b ≤ total x
  · exact .inr h
  · exact .inl ⟨⟨k.2,h⟩,k.1⟩

lemma pane_fin : esize (M.pane τ P a b ∅) < ⊤ :=
  M.paint_finite (bounded_empty.mono inf_le_right)

lemma pane_single : esize (M.pane τ P a b {i}) < ⊤ := by
  rw [pane,inf_comm]
  exact M.paint_finite (retained_single.bdd)

lemma local_W (k : Keeps (M.W e A) U) (b) {V : Subobject L} (l : V ≤ U) :
    V ⊓ (U ⊓ M.K e A.width ⊔ M.highPart b) =
      V ⊓ (M.K e A.width ⊔ M.highPart b) := by
  refine le_antisymm (inf_le_inf le_rfl (sup_le_sup inf_le_right le_rfl))
    (le_inf inf_le_left ?_)
  rw [← W_high_pull]
  apply FM.le_iff.mpr
  intro u hu
  obtain ⟨v,p⟩ := mem_inf.mp hu
  have m := mem_of_le l v
  exact mem_sup.mpr ⟨_,mem_inf.mpr ⟨U.sub_mem m (k m),M.W_diff ..⟩,
    _,(mem_pull ..).mp p,sub_add_cancel ..⟩

lemma pair_W_cost :
    edefect (M.pane τ P a b {e.i,e.j}) (M.deep τ P (widths P) b {e.i,e.j}) =
      M.win (M.room τ P {e.i,e.j} ⊓
        M.paint ((fullBand (P e.i) (P e.j)).cut (ax e.i))) a b := by
  have k : Keeps (M.W e (fullBand (P e.i) (P e.j))) (M.room τ P {e.i,e.j}) := by
    by_cases t : τ
    · exact M.W_room t (by simp) (by simp)
    rw [room,slot_disc t, paint_zone]
    exact M.W_box (by simp [Lit,active_baseRay]) (lo_baseRay ..)
  rw [deep,M.rel_pair (e := e),M.W_cost k,
    ← edefect_inf_of_le _ le_rfl,
    show thick (widths P) e = (fullBand (P e.i) (P e.j)).width by rfl,
    M.local_W k b M.pane_room, edefect_inf_of_le _ le_rfl]
  exact le_antisymm (edefect_mono_left (le_inf M.pane_room M.pane_hi) _)
    ((edefect_mono_left M.pane_cover _).trans (edefect_sup_of_le _ le_sup_right).le)

/-- Critical pair edge length. -/
lemma pair_window :
    edefect (M.pane τ P a b {e.i,e.j}) (M.deep τ P (widths P) b {e.i,e.j}) =
      esize (M.pane τ P a b {e.i} ⊔ M.pane τ P a b {e.j}) +
      (if τ then esize (M.pane τ P a b ∅) else 0) := by
  rw [pair_W_cost, room, pane,pane,pane, ← paint_sup, ← inf_sup_left,
    inf_comm (slab ..), ← slot_cross (e := e)]
  split
  · rw [M.cross_cost le_rfl le_sup_right, win_paint, win_paint,
      slot_overlap, inf_comm (slot ..) (slab ..)]
    · exact M.W_room ‹τ› (by simp) (by simp)
    · exact M.W_room ‹τ› (by simp) (by simp)
  · rw [slot_disc ‹¬τ›, paint_zone, add_zero, ← win_paint]
    exact M.cross_corner (by simp [Lit, active_baseRay]) (lo_baseRay ..) (lo_baseRay ..) a b

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma pair_le :
    M.pane τ P a b {e.i} ⊔ M.pane τ P a b {e.j} ≤ M.pane τ P a b {e.i,e.j} :=
  sup_le (M.pane_mono (by simp)) (M.pane_mono (by simp))

lemma pair_injects (h : M.steps.Injects) (card : 7 ≤ Fintype.card I) :
    Disjoint (M.pane τ P a b {e.i} ⊔ M.pane τ P a b {e.j})
      (M.deep τ P (widths P) b {e.i,e.j}) := by
  obtain ⟨z,hz⟩ : ∃ z, z ∉ ({e.i,e.j} : Finset I) := by
    by_contra! k
    have := Finset.card_le_card
      (show Finset.univ ⊆ ({e.i,e.j} : Finset I) from fun i _ => k i)
    simp [e.ne] at this
    omega
  have g := M.tail_injects h hz P b
  intro V l r
  refine M.pane_disjoint (l.trans (M.pair_le (e := e))) ((le_inf (l.trans ?_)
    (r.trans (sup_le_sup M.rel_clique le_rfl))).trans g)
  rw [pane,pane, ← paint_sup, ← inf_sup_left, ← slot_cross (e := e),
    tail_pair (e := e)]
  exact M.paint_mono (inf_le_right.trans inf_le_right)

/-- The leftover defect on the edge. -/
theorem pair_index (h : M.steps.Injects) (card : 7 ≤ Fintype.card I) :
    edefect (M.pane τ P a b {e.i,e.j})
      (M.pane τ P a b {e.i} ⊔ M.pane τ P a b {e.j} ⊔
        M.pane τ P a b {e.i,e.j} ⊓ M.deep τ P (widths P) b {e.i,e.j}) =
          if τ then esize (M.pane τ P a b ∅) else 0 := by
  let U := M.pane τ P a b {e.i} ⊔ M.pane τ P a b {e.j}
  have fin : esize U < ⊤ :=
    (esize_sup_le ..).trans_lt (ENNReal.add_lt_top.mpr ⟨M.pane_single,M.pane_single⟩)
  have d := esize_inf_add_edefect U (M.deep τ P (widths P) b {e.i,e.j})
  rw [(M.pair_injects (e := e) h card).eq_bot, esize_bot, zero_add] at d
  rw [inf_comm, ← sup_inf_assoc_of_le _ (M.pair_le (e := e)), inf_comm,
    edefect_inf_of_le _ le_rfl, sup_comm _ (M.deep ..), ← ENNReal.add_right_inj fin.ne,
    ← M.pair_window (e := e), ← d, ← edefect_sup, sup_eq_left.mpr (M.pair_le (e := e))]

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
