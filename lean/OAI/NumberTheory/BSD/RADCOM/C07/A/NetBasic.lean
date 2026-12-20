module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.RectBasic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Regular
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Bounds

/-!
# Event cut API

Elementary consequences of definitions, including the passage to
the single-pair cone.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Set

variable {Λ L : Type*} {n : Net Λ L} {p p' : Pairing Λ}
  {B A : Box} {s : Finset ℕ} {t : Test} {e : Event}
  {r : Grant Λ} {i : ℕ} {P : Price}

theorem Test.allows_singleton (hp : P.Valid B.band) :
    r.Valid B {i} ∧ (Test.mk {i} P).Allows r ↔
      r.b ≤ B ∧ Single.Paid P (r.y i) (r.z i) r.b := by
  simp only [Allows, Grant.cost_singleton]
  constructor
  · rintro ⟨hr, ha⟩
    exact ⟨hr.sub, hr.y _ (by simp), hr.z _ (by simp),
      fun v hv => ha (v,r.b.h) ⟨hv, r.b.h_nonneg, le_rfl⟩⟩
  · rintro ⟨hb, ha⟩
    exact ⟨⟨hb, by simpa using ha.y_nonneg, by simpa using ha.z_nonneg⟩,
      fun x hx => (ha.le x.1 hx.1).trans (hp.anti (Band.cc_mono hb.1 hx.1) hx.2.2)⟩

namespace Net

@[simp] theorem grid_frame : (n.frame p i).toGrid = n.toGrid := rfl
@[simp] theorem y_frame : (n.frame p i).y = n.y i := rfl
@[simp] theorem z_frame : (n.frame p i).z = fun g => n.z (p.j i) (p.tag i g) := rfl

variable [Lattice L]

theorem rect_frame : n.rect p {i} r =
    (n.frame p i).rect (r.g i) (r.y i) (r.z i) r.b :=
  rect_singleton

variable [InfSet L]

@[simp] theorem atom_cone : n.atom B p (.cone t) = n.cone B p t := rfl
@[simp] theorem atom_box : n.atom B p (.box A) = n.box A := rfl
@[simp] theorem event_cone : n.event B p (.cone t) = n.cone B p t := rfl
@[simp] theorem event_box : n.event B p (.box A) = n.box A := rfl
@[simp] theorem event_coneConst {a b : ℝ} :
    n.event B p (.coneConst s a b) = n.cone B p (.const s a b) := rfl

/-- Bridge from net cone on a singleton to single-pair cone. -/
theorem cone_singleton (n : Net Λ L) (p : Pairing Λ) (i : ℕ)
    (hp : P.Valid B.band) :
    n.cone B p ⟨{i}, P⟩ = (n.frame p i).cone P B := by
  unfold cone span Single.Frame.cone Single.Frame.span
  rw [grid_frame]
  congr 2
  ext x
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨hb, hpaid⟩ := (Test.allows_singleton hp).mp h
    exact ⟨r.g i, r.y i, r.z i, trivial, r.b, hb, hpaid, rect_frame⟩
  · rintro ⟨g,y,z,_,b,hb,hpaid,rfl⟩
    exact ⟨⟨b, fun _ => g, fun _ => y, fun _ => z⟩,
      (Test.allows_singleton hp).mpr ⟨hb,hpaid⟩, rect_frame⟩

theorem cone_congr
    (hj : ∀ i ∈ t.s, p.j i = p'.j i) (hg : ∀ i ∈ t.s, p.tag i = p'.tag i) :
    n.cone B p t = n.cone B p' t := by
  have hr : n.rect p t.s = n.rect p' t.s := by
    funext r
    exact fjoin_congr fun i hi => by rw [hj i hi, hg i hi]
  simp only [cone, span, hr]

theorem event_congr (he : e.Valid B s)
    (hj : ∀ i ∈ s, p.j i = p'.j i) (hg : ∀ i ∈ s, p.tag i = p'.tag i) :
    n.event B p e = n.event B p' e := by
  refine PosExpr.eval_congr (X := Lᵒᵈ) e ?_
  rintro (t|b) ha
  · have ht := (Atom.valid_cone.mp (he _ ha)).sub
    exact cone_congr (L := L) (fun i hi => hj i (ht hi)) (fun i hi => hg i (ht hi))
  · rfl

theorem event_bind {α : Type*} (e : PosExpr α) (f : α → Event) :
    n.event B p (e.bind f) = e.kern n.hi (n.box B) (fun a => n.event B p (f a)) :=
  e.kern_bind _ _ _ _

variable [SupSet L] {sh : Shape} {rank : L → ℝ} {m : ℝ}

theorem Uniform.regular_of_pair (h : n.Uniform B sh rank m)
    (hi : i ∈ sh.Y) (hj : p.j i ∈ sh.Z)
    (hg : Function.Injective (p.tag i)) :
    (n.frame p i).Regular B rank m (sh.a i) (sh.c (p.j i)) := by
  have hi' := Shape.inl_axes.mpr hi
  have hj' := Shape.inr_axes.mpr hj
  exact ⟨h.grid, h.isRank, h.mass,
    (h.fans.compat hi' hj' (by simp)).comp_right _ hg,
    fun _ hb => (h.stable hb).stable hi',
    fun _ hb => ((h.stable hb).stable hj').comp _ hg⟩

namespace Law

variable (h : n.Law B sh rank m p)
include h

theorem regular (hi : i ∈ p.s) :
    (n.frame p i).Regular B rank m (sh.a i) (sh.c (p.j i)) :=
  h.regular_of_pair (h.pairing.left hi) (h.pairing.right _ hi) (h.bij i hi).1

theorem hi_mem : n.hi ∈ Icc n.lo n.hi := ⟨h.le, le_rfl⟩
theorem lo_mem : n.lo ∈ Icc n.lo n.hi := ⟨le_rfl, h.le⟩

variable {ok : Grant Λ → Prop} {u : L}

section Span

variable (hs : s ⊆ p.s) (ho : ∀ r, ok r → r.Valid B s)
include hs ho

theorem span_subset :
    insert n.hi (n.rect p s '' {r | ok r}) ⊆ Icc n.lo n.hi := by
  rintro _ (rfl | ⟨r,hr,rfl⟩)
  · exact h.hi_mem
  · exact h.rect_mem hs (ho r hr)

theorem span_mem : n.span p s ok ∈ Icc n.lo n.hi :=
  h.isRank.sInf_mem (insert_nonempty ..) (h.span_subset hs ho)

theorem span_le_rect (hr : ok r) : n.span p s ok ≤ n.rect p s r :=
  h.isRank.sInf_le (h.span_subset hs ho) (.inr ⟨r,hr,rfl⟩)

theorem le_span (hu : u ≤ n.hi) (hle : ∀ r, ok r → u ≤ n.rect p s r) :
    u ≤ n.span p s ok := by
  refine h.isRank.le_sInf (insert_nonempty ..) (h.span_subset hs ho) ?_
  rintro _ (rfl | ⟨r,hr,rfl⟩)
  · exact hu
  · exact hle r hr

theorem span_anti {ok' : Grant Λ → Prop} (hh : ∀ r, ok' r → ok r) :
    n.span p s ok ≤ n.span p s ok' :=
  h.le_span hs (fun r hr => ho r (hh r hr))
    (h.span_mem hs ho).2 (fun r hr => h.span_le_rect hs ho (hh r hr))

end Span

section Cone

variable (hA : A ≤ B) (ht : t.s ⊆ p.s)
include hA ht

theorem cone_mem : n.cone A p t ∈ Icc n.lo n.hi :=
  h.span_mem ht fun _ hr => hr.1.mono_box hA

theorem cone_le_rect (hr : r.Valid A t.s) (ha : t.Allows r) :
    n.cone A p t ≤ n.rect p t.s r :=
  h.span_le_rect ht (fun _ hr => hr.1.mono_box hA) ⟨hr,ha⟩

theorem le_cone (hu : u ≤ n.hi) (hle : ∀ r : Grant Λ,
    r.Valid A t.s → t.Allows r → u ≤ n.rect p t.s r) :
    u ≤ n.cone A p t :=
  h.le_span ht (fun _ hr => hr.1.mono_box hA) hu (fun r hr => hle r hr.1 hr.2)

theorem box_le_cone : n.box A ≤ n.cone A p t :=
  h.le_cone hA ht (h.grid.bound hA).2
    fun _ hr _ => (h.grid.anti hr.sub hA).trans box_le_rect

theorem cone_anti_box {C : Box} (hC : C ≤ A) : n.cone A p t ≤ n.cone C p t :=
  h.le_cone (hC.trans hA) ht (h.cone_mem hA ht).2
    fun _ hr => h.cone_le_rect hA ht (hr.mono_box hC)

theorem cone_mono {t' : Test}
    (hs : t'.s ⊆ t.s)
    (hle : ∀ x ∈ A.cell.closed, t.price.surplus x ≤ t'.price.surplus x) :
    n.cone A p t' ≤ n.cone A p t := by
  refine h.le_cone hA ht (h.cone_mem hA (hs.trans ht)).2 fun r hr ha => ?_
  refine le_trans (h.cone_le_rect hA (hs.trans ht) (hr.mono hs) ?_) (rect_subset hs)
  intro x hx
  exact (hr.cost_subset hs _).trans ((ha x hx).trans
    (hle x (Cell.closed_mono (Box.le_cell.mpr hr.sub) hx)))

end Cone

section Event

theorem atom_mem {a : Atom} (ha : a.Valid B p.s) :
    n.atom B p a ∈ Icc n.lo n.hi := by
  cases a with
  | box b => exact h.grid.bound ha
  | cone t => exact h.cone_mem le_rfl (Atom.valid_cone.mp ha).sub

theorem event_mem (he : e.Valid B p.s) :
    n.event B p e ∈ Icc n.lo n.hi := by
  induction e with
  | var => exact h.atom_mem (Event.valid_var.mp he)
  | top => exact h.grid.bound le_rfl
  | bot => exact h.hi_mem
  | sup _ _ ih jh =>
    obtain ⟨h₁,h₂⟩ := Event.valid_sup.mp he
    exact ⟨le_inf (ih h₁).1 (jh h₂).1, inf_le_of_left_le (ih h₁).2⟩
  | inf _ _ ih jh =>
    obtain ⟨h₁,h₂⟩ := Event.valid_inf.mp he
    exact ⟨le_sup_of_le_left (ih h₁).1, sup_le (ih h₁).2 (jh h₂).2⟩

theorem event_le_rect (hs : s ⊆ p.s) (he : e.Valid B s)
    (hr : e.Generator B s r) :
    n.event B p e ≤ n.rect p s r := by
  refine e.kern_le_of_clause ((h.grid.anti hr.1.sub le_rfl).trans box_le_rect) hr.2 ?_
  rintro (t|b) ha ga
  · have ht := (Atom.valid_cone.mp (he _ ha)).sub
    exact (h.cone_le_rect le_rfl (ht.trans hs) (hr.1.mono ht) ga).trans (rect_subset ht)
  · exact (h.grid.anti ga (he _ ha)).trans box_le_rect

theorem event_le_span (hs : s ⊆ p.s) (he : e.Valid B s)
    (ho : ∀ r, ok r → e.Generator B s r) :
    n.event B p e ≤ n.span p s ok :=
  h.le_span hs (fun r hr => (ho r hr).1) (h.event_mem (he.mono hs)).2
    (fun r hr => h.event_le_rect hs he (ho r hr))

end Event
end Law
end Net
end OAI.NumberTheory.BSD.RADCOM.Cones
