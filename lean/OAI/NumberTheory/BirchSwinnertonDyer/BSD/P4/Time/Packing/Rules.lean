module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Bunk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCalc


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Time.Packing
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist QSlot
open scoped Cut

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

abbrev ship (W : WX C) (w : W.α → Wrd W.I) :=
  W.XG (.clear _) w

def Big (hw : W.Valid w) (d : W.T) : Prop :=
  d.twist.WideWith (W.margins hw d.leg)

structure Room (hw : W.Valid w) (e : Crossing W) (d : W.T) : Prop where
  big : Big hw d
  side : (d - e.cut).twist.BigOn {e.x}ᶜ (W.margins hw (d - e.cut).leg)

variable {hw : W.Valid w} {e : Crossing W} {d : W.T}

lemma room_of_wide (h : Big hw d) (h' : Big hw (d - e.cut)) : Room hw e d :=
  ⟨h, Twist.WideWith.bigOn h' _⟩

lemma Big.conc (h : Big hw d) : Concentrated (ship W w) d := by
  rw [concentrated_iff]
  simpa using (W.flex_ord (.clear _) hw).upper (Twist.WideWith.big h)

private lemma cone {I T D : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* D] [Abelian D] {X : Sh I T D} {q d}
    (hq : Reg X q)
    (h : ((RΓ X).obj d).IsLE 0) (k : ((RΓ X).obj (d - q)).IsLE 1) :
    Concentrated (QSlot X [q]) d := by
  rw [concentrated_iff, Kle_iff]
  intro i hi
  rw [Kle_iff] at h k
  exact ((hq.ses.mapRΓ.app d).exact₃ i).isZero (h _ hi)
    (k _ (by omega))

abbrev deck (e : Crossing W) (w : W.α → Wrd W.I) :=
  QSlot (ship W w) [e.cut]

lemma Room.conc (h : Room hw e d) : Concentrated (deck e w) d := by
  apply cone (W.reg_edge _ hw _ _ _) (concentrated_iff.mp h.big.conc)
  have a : Nat.card W.I - (({e.x}ᶜ : Set W.I).ncard : ℤ) = 1 := by
    have := Set.ncard_add_ncard_compl ({e.x} : Set W.I)
    rw [Set.ncard_singleton] at this; omega
  rw [← a]
  exact (W.flex_ord (.clear _) hw).upper h.side

lemma cut_eq (e : Crossing W) : e.cut.val = pair e.x e.y e.p := rfl

lemma Room.sub (h : Room hw e d) {p} (hp : p ≤ e.line) :
    Room hw (e.sub hp) d := by
  refine ⟨h.big, h.side.mono_width ?_ (fun i _ => Twist.width_mono
    (sub_le_sub_left (show (e.sub hp).cut.val ≤ e.cut.val from e.seamCut_mono hp) d).1 i)⟩
  intro i hi j hj
  change i ≠ e.x at hi
  change j ≠ e.x at hj
  simp [cut_eq, Crossing.sub, SeamTuple.pair_apply, hi, hj]

def peg (x : W.I) : Pole →+o W.T := (unary x).comp (Ctrl.constOrderHom _)

def tie (x : W.I) : Cut Pole →+ Cut W.T where
  toFun p := ⟨peg x p.val, map_nonneg _ p.2⟩
  map_zero' := Subtype.ext (map_zero (peg x))
  map_add' _ _ := Subtype.ext (map_add (peg x) ..)

def ride (e : Crossing W) (d : W.T) (a b : Pole) : W.T :=
  d + (peg e.x a + peg e.y b)

section
variable (e : Crossing W) (d : W.T) (a b : Pole)
lemma ride₀ : ride e d 0 0 = d := by simp [ride]

lemma ride_sub (s) : ride e d a b - s = ride e (d - s) a b :=
  add_sub_right_comm ..

lemma ride_x (p) : ride e d a b - tie e.x p = ride e d (a - p) b := by
  change ride e d a b - peg e.x p.val = _
  rw [ride, ride, map_sub]; abel

lemma ride_y (p) : ride e d a b - tie e.y p = ride e d a (b - p) := by
  change ride e d a b - peg e.y p.val = _
  rw [ride, ride, map_sub]; abel

lemma ride_leg : (ride e d a b).leg = d.leg := by simp [ride, peg]

lemma ride_seam : (ride e d a b).twist.seam = d.twist.seam := by simp [ride, peg]

lemma ride_width (i k) : (ride e d a b).twist.width i k =
    d.twist.width i k + (if i = e.x then mass a else if i = e.y then mass b else 0) := by
  simp [ride, peg, Twist.width_unary]
  split_ifs with hx hy
  · exact (e.ne (hx.symm.trans hy)).elim
  all_goals simp

end
variable {a b : Pole}

private lemma ride_big (e : Crossing W) {U : Set W.I} {m}
    (h : d.twist.BigOn U m) (ha : 0 ≤ mass a) (hb : 0 ≤ mass b) :
    (ride e d a b).twist.BigOn U m :=
  h.mono_width (by simp [ride_seam]) (fun i _ k => by
    rw [ride_width]
    exact le_add_of_nonneg_right (ite_nonneg ha (ite_nonneg hb le_rfl)))

lemma Big.ride (h : Big hw d) (e : Crossing W) (ha : 0 ≤ mass a) (hb : 0 ≤ mass b) :
    Big hw (ride e d a b) := by
  rw [Big, ride_leg]
  exact ride_big e h ha hb

lemma Room.ride (h : Room hw e d) (ha : 0 ≤ mass a) (hb : 0 ≤ mass b) :
    Room hw e (ride e d a b) := by
  refine ⟨h.big.ride e ha hb, ?_⟩
  rw [ride_sub, ride_leg]
  exact ride_big e h.side ha hb

open SeamTuple

private lemma bill_change {s t : SeamTuple W.I W.S} {c : W.I → W.I → Ctrl W.b.u ℝ}
    (h : s.Bill Set.univ c) (U : Set W.I)
    (hst : ∀ i ∉ U, ∀ j, t i j = s i j) :
    ∃ f, t.Bill Set.univ f ∧ ∀ i ∉ U, due Set.univ f i = due Set.univ c i := by
  classical
  obtain ⟨g, k⟩ := t.exists_bill
  refine ⟨fun i j => if i ∈ U ∧ j ∈ U then g i j else c i j,
    ⟨fun i hi j hj => ?_, fun _ _ => Set.toFinite _⟩, fun i hi => due_congr (by simp [hi])⟩
  simp only [and_comm (a := j ∈ U)]
  split_ifs with yes
  · exact k.applies i hi j hj
  have eq : t i j = s i j := by
    obtain h'|h' := not_and_or.mp yes
    · exact hst i h' j
    · rw [← t.symm, hst _ h', s.symm]
  rw [eq]; exact h.applies i hi j hj

/-- Can widen just in x,y to get full room. -/
lemma full_room [Finite W.α] (h : Big hw d) (e : Crossing W) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b, L ≤ mass a → L ≤ mass b →
      Big hw (ride e d a b - e.cut) := by
  obtain ⟨c, hc, h⟩ := Twist.wideWith_iff.mp h
  set t := d - e.cut
  obtain ⟨f, k, r⟩ := bill_change (t := t.twist.seam) hc {e.x, e.y} (by
    intro i hi j; simp at hi
    simp [t, cut_eq, SeamTuple.pair_apply, hi])
  obtain ⟨L, l⟩ := ((Set.finite_range (fun ik : W.I × W.α =>
    (due Set.univ f ik.1 + W.margins hw t.leg ik.1) ik.2 -
      t.twist.width ik.1 ik.2)).insert 0).bddAbove
  refine ⟨L, l (Set.mem_insert ..), fun a b ha hb => ?_⟩
  rw [ride_sub, Big, ride_leg, Twist.wideWith_iff, ride_seam]
  refine ⟨f, k, fun i j => ?_⟩
  rw [ride_width, Pi.add_apply]
  have bound : (due Set.univ f i + W.margins hw t.leg i) j ≤ t.twist.width i j + L :=
    sub_le_iff_le_add'.mp (l (Set.mem_insert_of_mem 0 ⟨(i, j), rfl⟩))
  split_ifs with hx hy
  · exact bound.trans (by gcongr)
  · exact bound.trans (by gcongr)
  rw [add_zero, r i (by simp [hx, hy]), show t.twist.width i = d.twist.width i by
    simp [t, cut_eq, Twist.width_pair e.ne, hx, hy],
    show t.leg = d.leg by simp [t, cut_eq]]
  exact h i j

variable (e)
private lemma pin_forest (i : W.I) (p : Cut W.P) :
    W.Forest false [pinCut i p, e.cut] := by
  by_cases h : i = e.x
  · subst i
    rw [← e.rev_cut]
    exact ((P2.Rooted.edge e.rev.ne (.seam _ (Ctrl.Capped.of_edge e.rev.short))).cons_mark
      (.pin _) (by simpa using! e.ne)).forest
  · exact ((P2.Rooted.edge e.ne (.seam _ (Ctrl.Capped.of_edge e.short))).cons_mark
      (.pin _) (by simpa using h)).forest

section
variable {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D]

-- Encoding regularity also for a twist.
private def Dry (X : T ⥤ D) (a : T) : Prop :=
  ∃ h : 0 ≤ a, Reg X ⟨a, h⟩

private lemma Dry.add {X : T ⥤ D} {a b} (ha : Dry X a) (hb : Dry X b) :
    Dry X (a + b) :=
  let ⟨h, ha⟩ := ha
  let ⟨k, hb⟩ := hb
  ⟨add_nonneg h k, ha.add hb⟩

end

lemma regular (hw : W.Valid w) (i : W.I) (p : Cut W.P) :
    Regular (ship W w) [pinCut i p, e.cut] :=
  (W.loose_ord _).regular hw (pin_forest e i p)

private lemma dry (hw : W.Valid w) {p} (hp : 0 ≤ p) :
    Dry (deck e w) (rectangle p) := by
  rw [← Finset.univ_sum_single p]
  generalize (Finset.univ : Finset W.I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, _root_.map_zero]
    exact ⟨le_rfl, reg_zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, map_add]
    refine Dry.add ?_ ih
    rw [show (rectangle (Pi.single i (p i)) : W.T) = unary i (p i) from
      LegTwist.ext (Twist.ext (by funext j; simp [Pi.single_apply, Twist.unary]) rfl) rfl]
    exact ⟨map_nonneg _ (hp i), (regular e hw i ⟨_, hp i⟩).head⟩

private lemma embed {I T D : Type*} [Finite I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Preadditive D] {X : Sh I T (Obj D)}
    {d a b : T} (h : Dry X a) (he : d + a = b)
    {Z : D} (k : RepBy ((Γ X).obj b) Z) :
    Floats X d Z := by
  obtain ⟨ha, r⟩ := h
  exact .of_mono (homOfLE ((le_add_of_nonneg_right ha).trans he.le)) (r.sections.mono_map _ he.ge)
    k

lemma floats (hw : W.Valid w) (d : W.T) {p} (hp : 0 ≤ p)
    {Z : W.vp} (k : RepBy ((Γ (deck e w)).obj (d + rectangle p)) Z) :
    Floats (deck e w) d Z :=
  embed (dry e hw hp) rfl k

private lemma pad (hw : W.Valid w) (d : W.T) :
    ∃ p, 0 ≤ p ∧ Big hw (d + rectangle p) := by
  simpa [Big] using d.twist.exists_rectangle_wideWith (W.margins hw d.leg)

lemma widen (hw : W.Valid w) (d : W.T) :
    ∃ p, 0 ≤ p ∧ Big hw (d + rectangle p) ∧ Big hw (d + rectangle p - e.cut.val) := by
  obtain ⟨p, hp, h⟩ := pad hw d
  obtain ⟨q, hq, k⟩ := pad hw (d + rectangle p - e.cut.val)
  refine ⟨p + q, add_nonneg hp hq, ?_⟩
  rw [map_add, ← add_assoc, add_sub_right_comm]
  refine ⟨?_, k⟩
  rw [Big, twist_add, twist_rectangle, leg_add, leg_rectangle, add_zero]
  exact Twist.WideWith.add_rectangle h hq

end BSD.P4.Time.Packing


namespace BSD.P4.Time.Packing
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist QSlot
open scoped Cut

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

abbrev frozen (W : WX C) (p : Cut Pole) : Cut W.P :=
  ⟨Ctrl.const W.b.u p.val, fun _ => p.2⟩

abbrev cabin (W : WX C) (w : W.α → Wrd W.I) (ps : List (Cut W.T)) :=
  QSlot (ship W w) ps

lemma pm (hw : W.Valid w) : IsPMat W.rays (ship W w) := W.isPMatG _ hw

lemma reg (hw : W.Valid w) (x) (p : Cut Pole) :
    Reg (ship W w) (tie x p) := W.reg_pin _ hw x (frozen W p)

lemma reg_deck (hw : W.Valid w) (e : Crossing W) : Reg (ship W w) e.cut :=
  W.reg_edge _ hw e.x e.y e.line

lemma edge_against (hw : W.Valid w) (e : Crossing W) (x) (p : Cut Pole) :
    Regular (ship W w) [tie x p, e.cut] := regular e hw x (frozen W p)

lemma unary_against (hw : W.Valid w) (e : Crossing W) (p q : Cut Pole) :
    Regular (ship W w) [tie e.y q, tie e.x p] := by
  refine (W.loose_ord _).regular hw ?_
  exact ((P2.Rooted.nil.cons_mark (.pin (frozen W p)) (by simp)).cons_mark
    (.pin (frozen W q)) (by simp [e.ne.symm])).forest

lemma rule (hw : W.Valid w) {p q f : Cut (Twist W.I W.P W.S)}
    (h : FrameRule p q f) :
    Regular (ship W w) [plainCut p, plainCut q] ∧
    Killed (cabin W w [plainCut p, plainCut q]) (plainCut f) := by
  let s := (W.frameG (.clear _) hw).sliced
  let t := (pm hw).toIsSheaf
  have r := t.regular (s.clean_guard h)
  exact ⟨r, t.killed_qslot r (s.guarded h).guard⟩

variable {e : Crossing W} {p q : Cut Pole}

/-- On this seam, restriction by p on x makes q on y redundant. -/
def Covers (e : Crossing W) (w : W.α → Wrd W.I) (p q : Cut Pole) : Prop :=
  Killed (cabin W w [e.cut, tie e.x p]) (tie e.y q)

lemma covers_cost (hw : W.Valid w)
    (h : ∀ i, costPin (e.p i) p.val q.val) : Covers e w p q :=
  (rule hw (.costPin e.ne (s := e.line) (p := frozen W p) (q := frozen W q) h)).2

lemma covers_side (hw : W.Valid w)
    (h : ∀ i, (e.p i).Side p.val q.val) : Covers e w p q :=
  (rule hw (.side e.ne (s := e.line) (p := frozen W p) (q := frozen W q) e.short
    (fun i => (Seam.side_pole ..).mpr ⟨p.2, q.2, h i⟩))).2

lemma Covers.swapped (h : Covers e w p q) :
    Killed (cabin W w [tie e.x p, e.cut]) (tie e.y q) :=
  Killed.of_iso h (perm _ (.swap ..))

variable {ps : List (Cut W.T)} (hw : W.Valid w) (hp : Regular (ship W w) ps)
include hw hp

private lemma back {x} (h : Killed (cabin W w ps) (tie x p))
    (a : apart p.val q.val) (d : W.T) :
    berth (cabin W w ps) (d - peg x q.val) = berth (cabin W w ps) d := by
  have k : CartSq (cabin W w ps) (tie x p) (tie x q) :=
    (hp.crt (pm hw).toIsSheaf ((W.frameG _ hw).sliced.cr x
      (show apart (frozen W p).val (frozen W q).val from fun _ => a))).1
  have := k.iso_of_killed_left h d
  let j := asIso (inc (cabin W w ps) (tie x q) d)
  let j := (sections W.I _).mapIso j
  exact Bunk.iso j

private lemma coincide {x} (h : Killed (cabin W w ps) (tie x p))
    (d : W.T) {a b : Pole} (hab : ∀ z, p.val z ≠ 0 → a z = b z) :
    berth (cabin W w ps) (d + peg x a) = berth (cabin W w ps) (d + peg x b) := by
  let c := a ⊔ b
  have aux (r : Pole) (hr : r ≤ c) (eq : ∀ z, p.val z ≠ 0 → c z = r z) :
      berth (cabin W w ps) (d + peg x r) = berth (cabin W w ps) (d + peg x c) := by
    have h' : apart p.val (c - r) :=
      fun z => or_iff_not_imp_left.mpr (fun hz => sub_eq_zero.mpr (eq z hz))
    simpa [add_sub_assoc] using back hw hp h (q := ⟨_, sub_nonneg.mpr hr⟩) h' (d + peg x c)
  exact (aux _ le_sup_left (fun z hz => by simp [c, hab z hz])).trans
    (aux _ le_sup_right (fun z hz => by simp [c, hab z hz])).symm

lemma local_ride
    (h : Killed (cabin W w ps) (tie e.x p)) (k : Killed (cabin W w ps) (tie e.y q))
    (d : W.T) {a a' b b' : Pole}
    (ha : ∀ z, p.val z ≠ 0 → a z = a' z)
    (hb : ∀ z, q.val z ≠ 0 → b z = b' z) :
    berth (cabin W w ps) (ride e d a b) = berth (cabin W w ps) (ride e d a' b') := by
  rw [ride, ride, ← add_assoc, coincide hw hp k _ hb, ← add_assoc,
    add_right_comm, coincide hw hp h _ ha, add_right_comm]

omit hw hp

section
variable {I T A : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* A] [Abelian A]

def EmptyAt (X : Sh I T A) (d : T) : Prop := IsZero ((Γ X).obj d)

variable {X : Sh I T A} {l f g : Cut T} {d : T}

lemma empty_transfer (r : Reg X l) (s : Reg X f)
    (k : Killed (QSlot X [l]) f) (h : EmptyAt X (d + f.val - l.val)) :
    EmptyAt X d := by
  have := r.mono_sections (d := d + f.val) h
  let u : d ⟶ d + f.val := homOfLE (le_add_of_nonneg_right f.2)
  have := s.sections.mono_map u le_rfl
  refine IsZero.of_mono_eq_zero ((Γ X).map u ≫ (Γmap (π X [l])).app _) ?_
  rw [NatTrans.naturality]
  have hk : Killed (Γ (QSlot X [l])) f :=
    fun i => (congrArg (sections I A).map (k i)).trans (Functor.map_zero ..)
  rw [hk.eq_zero u le_rfl, comp_zero]

omit [LinearOrder I] in
lemma EmptyAt.pre (s : Reg X f) (h : EmptyAt X (d + f.val)) : EmptyAt X d := by
  let u : d ⟶ d + f.val := homOfLE (le_add_of_nonneg_right f.2)
  have := s.sections.mono_map u le_rfl
  exact IsZero.of_mono_eq_zero ((Γ X).map u) (IsZero.eq_of_tgt h ..)

lemma empty_add (r : Regular X [l, g])
    (hl : EmptyAt (QSlot X [g]) d)
    (hg : EmptyAt (QSlot X [l]) d) :
    EmptyAt (QSlot X [g + l]) d := by
  have h := r.head
  have k : Reg X l := regular_singleton.mp
    (r.subperm ((List.Perm.swap _ _ []).subperm) |>.tail)
  have h' : EmptyAt (QSlot X [g]) (d - l) := EmptyAt.pre h (by rwa [sub_add_cancel])
  exact ((k.ses_tail_shrink g).exact_Γ d).isZero h' hg

omit [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma left_empty {Y Z : Sh I T A} {a : X ⟶ Y} {b : Y ⟶ Z} (ses : IsSES a b)
    (h : EmptyAt Y d) : EmptyAt X d := by
  have := (ses.app d).mono
  let u := (sections I A).map (a.app d)
  have z := IsZero.of_mono_eq_zero u (IsZero.eq_of_tgt h ..)
  exact z

lemma empty_join (r : Regular X [l, g]) (s : Reg (QSlot X [g]) f)
    (k : Killed (QSlot X [l, g]) f) (h : EmptyAt (QSlot X [g + l]) (d + f.val)) :
    EmptyAt (QSlot X [g]) d := by
  have t : Reg X l := regular_singleton.mp
    (r.subperm ((List.Perm.swap _ _ []).subperm) |>.tail)
  have v := left_empty (t.ses_tail_shrink g) h
  exact empty_transfer r.head s k v

end

/-- Detection threshold. This says sections vanish at negative
x widths if y hasn't changed width. Thus restriction is mono upon a
sufficiently deep cut at x (`detect_cut`). -/
def Pilot (e : Crossing W) (w : W.α → Wrd W.I) (d : W.T) (L : ℝ) : Prop :=
  ∀ a b, mass a ≤ -L → mass b = 0 → EmptyAt (deck e w) (ride e d a b)

lemma pilot_of_transfer (hw : W.Valid w) {d : W.T} {L : ℝ}
    (sink : ∀ a b, mass a ≤ -L → mass b ≤ -L → EmptyAt (deck e w) (ride e d a b))
    (c : Covers e.rev w p q) (hl : L ≤ mass p.val) :
    Pilot e w d (L + mass q.val) := by
  have k := c.swapped
  rw [Crossing.rev_cut] at k
  intro a b ha hb
  apply empty_transfer (edge_against hw e e.y p).head (edge_against hw e e.x q).head k
  rw [show ride e d a b + (tie e.x q).val - (tie e.y p).val =
      ride e d (a + q.val) (b - p.val) by
    change ride e d a b + peg e.x q.val - peg e.y p.val = _
    rw [ride, ride, map_add, map_sub]; abel]
  exact sink _ _ (by rw [map_add]; linarith) (by rw [map_sub, hb]; linarith)

end BSD.P4.Time.Packing

end OAI.NumberTheory.BirchSwinnertonDyer
