module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Raft over a curve

Depth-varying DC slot `U d` in its ambient directed union `Z`.
The cycles in degree 0 give curves by completion. Work uniformly
with *any* attached curve, to accommodate modifications of envelopes,
slots with multiple active pins, etc.

CRTs hold in DC. Together with a high-pole H¹ vanishing range this
gives excellent control of cycles by cochains, with the following
important applications:

* construction of the curve (`Raft.OK.centered`)
* bands are read directly on slots
* H¹ on slots reads principal parts modulo depth

The main technical tool is `Matches`: read a Laurent section through
a finite depth via a cochain that need not be a cycle globally, just
through that depth.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
open scoped DC

variable {R : Type} [Ring R]

open _root_.NumberField in
lemma vplace_nontrivial : Nontrivial VPlace := by
  obtain ⟨p, h, k⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField ℚ)
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  exact ⟨.finite ⟨p, k, h⟩, .infinite v, by simp⟩

attribute [local instance] vplace_nontrivial

structure Raft (Z : DC R) (U : Holes → DC R) where
  inc (d) : U d ⟶d Z
  anti : Antitone fun d => LinearMap.range (inc d).f

variable {Z : DC R} {U : Holes → DC R}

namespace Raft

variable (r : Raft Z U)
abbrev box (d) := LinearMap.range (r.inc d).f

abbrev sheet : Ledger Z.ob := ⟨r.box, r.anti⟩

abbrev line := r.sheet.line

abbrev sectionBox {A : Ob R} (σ : A →ₗ[R] Z) : Ledger A :=
  ⟨fun d => (r.box d).comap σ, fun _ _ h => Submodule.comap_mono (r.anti h)⟩

structure Bounds (c : ℝ) : Prop where
  cold (d) : c ≤ charge d → (U d).cycles 0 = ⊥
  hot (d) : charge d ≤ -c → (U d).Van 1

structure OK : Prop where
  inj (d) : Injective (r.inc d).f
  cover (x) : ∃ d, x ∈ r.box d
  meet (d e) : r.box d ⊓ r.box e ≤ r.box (d ⊔ e)
  join (d e) : r.box (d ⊓ e) ≤ r.box d ⊔ r.box e
  rates : ∃ c, Bounds (U := U) c

structure Stamp {A : Ob R} (σ : A →ₗ[R] Z) : Prop where
  mono : Injective σ
  range : LinearMap.range σ = Z.cycles 0

/-- The relation between the raft and the curve with filtration. -/
structure On {C : Curve R} (F : C.Fil) (σ : C.A →ₗ[R] Z) : Prop
    extends r.OK, Stamp σ, F.Fit (r.sectionBox σ)

abbrev Matches {C : Curve R} (F : C.Fil) (σ : C.A →ₗ[R] Z) (v) (t : ℝ) (x : Z) (y : C.L v) :=
  ∃ a, x - σ a ∈ r.line v t ∧ y - C.ev v a ∈ F.tail v t

lemma p_box {x d} (i) (h : x ∈ r.box d) : Z.p i x ∈ r.box d := by
  obtain ⟨x, rfl⟩ := h; exact ⟨_, ((r.inc _).p_f ..).symm⟩

lemma d_box {x d} (h : x ∈ r.box d) : Z.d x ∈ r.box d := by
  obtain ⟨x, rfl⟩ := h; exact ⟨_, ((r.inc _).d_f ..).symm⟩

lemma box_line {x d} (h : x ∈ r.box d) (v) : x ∈ r.line v (d v) := ⟨d, le_rfl, h⟩

lemma p_line {x v t} (i) (h : x ∈ r.line v t) : Z.p i x ∈ r.line v t := by
  obtain ⟨d, k, h⟩ := h; exact ⟨_, k, r.p_box i h⟩

lemma d_line {x v t} (h : x ∈ r.line v t) : Z.d x ∈ r.line v t := by
  obtain ⟨d, k, h⟩ := h; exact ⟨_, k, r.d_box h⟩

lemma line_anti (v) : Antitone (r.line v) := r.sheet.line_anti v

abbrev cycles : Ob R := Ob.of R (Z.cycles 0)

abbrev root (Z : DC R) : cycles (Z := Z) →ₗ[R] Z := (Z.cycles 0).subtype

abbrev baseBox := r.sectionBox (root Z)

/-- Canonical curve. -/
abbrev curve := r.baseBox.curve

abbrev fil := r.baseBox.fil

variable {r} {A : Ob R} {x : Z} {v : VPlace} {t : ℝ} {d : Holes}

lemma Stamp.cycle {σ : A →ₗ[R] Z} (m : Stamp σ) (x) : σ x ∈ Z.cycles 0 :=
  m.range ▸ (show σ x ∈ LinearMap.range σ from ⟨x, rfl⟩)

namespace OK

variable (o : r.OK)
include o

lemma change_at (hx : x ∈ r.box d) (h : x ∈ r.line v t) :
    x ∈ r.box (alter d v t) := by
  obtain ⟨p, l, k⟩ := h
  apply r.anti _ (o.meet d p ⟨hx, k⟩)
  exact cases_at v
    (by rw [alter_at]; exact l.trans (le_max_right ..))
    (fun w hw => by rw [alter_off _ _ hw]; exact le_max_left ..)

lemma all_box (h : ∀ v, x ∈ r.line v (d v)) : x ∈ r.box d := by
  have aux (S : Finset VPlace) :
      ∀ p : Holes, (∀ w ∉ S, p w = d w) → x ∈ r.box p → x ∈ r.box d := by
    induction S using Finset.induction_on with
    | empty =>
      intro p hp
      rw [show p = d from Finsupp.ext fun _ => hp _ (by simp)]
      exact id
    | @insert v S _ ih =>
      intro p hp hx
      refine ih _ (cases_at v (fun _ => alter_at ..) ?_) (o.change_at hx (h v))
      intro w ne k; rw [alter_off _ _ ne]; apply hp; simp [ne, k]
  obtain ⟨p, k⟩ := o.cover x
  exact aux (p-d).support p (by simp [sub_eq_zero]) k

lemma full_crt (x : Z) (v) (d : Holes) :
    ∃ y : Z, x - y ∈ r.line v (d v) ∧ ∀ w ≠ v, y ∈ r.line w (d w) := by
  obtain ⟨p, k⟩ := o.cover x
  have le : alter d v (p v) ⊓ alter p v (d v) ≤ p :=
    cases_at v (by simp) (fun _ ne => by simp [ne])

  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (o.join _ _ (r.anti le k))
  refine ⟨y, ?_, fun w ne => by simpa [ne] using r.box_line hy w⟩
  simpa using r.box_line hz v

lemma inc_part {i} {y : U d} (h : (r.inc d).f y ∈ Z.part i) :
    (U d).p i y = y :=
  o.inj d (by rw [← DC.Hom.p_f]; exact h)

lemma inc_cycle {i} {y : U d} (h : (r.inc d).f y ∈ Z.cycles i) :
    y ∈ (U d).cycles i :=
  ⟨o.inc_part h.1, o.inj d (by rw [← DC.Hom.d_f, map_zero]; exact h.2)⟩

lemma fill (van : (U d).Van 1) (h : x ∈ Z.cycles 1) (hx : x ∈ r.box d) :
    ∃ y ∈ r.box d, y ∈ Z.part 0 ∧ Z.d y = x := by
  obtain ⟨x, rfl⟩ := hx
  have hx := o.inc_cycle h
  obtain ⟨y, hy, e⟩ := (U d).exists_primitive 0 rfl hx.1 hx.2 (van.elim ..)
  exact ⟨_, ⟨y, rfl⟩, (r.inc _).homog hy, by rw [DC.Hom.d_f, e]⟩

variable {σ : A →ₗ[R] Z}

lemma bright (m : Stamp σ) (van : (U d).Van 1) : (r.sectionBox σ).Bright d := by
  rintro p q rfl a ha
  obtain ⟨y', hy', z', hz', e'⟩ := Submodule.mem_sup.mp (o.join p q ha)
  let y := Z.p 0 y'; let z := Z.p 0 z'
  have hy : y ∈ r.box p := r.p_box _ hy'
  have hz : z ∈ r.box q := r.p_box _ hz'
  have e : y + z = σ a := by rw [← show Z.p 0 (σ a) = σ a from (m.cycle a).1, ← e', map_add]
  have eq : Z.d y + Z.d z = 0 := by rw [← map_add, e]; exact (m.cycle a).2
  have k : Z.d y ∈ Z.cycles 1 := ⟨by simp [Z.pd, y], Z.dd _⟩
  obtain ⟨u, hu, g, l⟩ := o.fill van k (o.meet p q
    ⟨r.d_box hy, by rw [eq_neg_of_add_eq_zero_left eq]; exact Submodule.neg_mem _ (r.d_box hz)⟩)
  have : y-u ∈ LinearMap.range σ := by
    rw [m.range]
    exact ⟨Submodule.sub_mem _ (show y ∈ Z.part 0 from Z.pp_self ..) g,
      show Z.d (y-u) = 0 by rw [map_sub, l, sub_self]⟩
  obtain ⟨b, hb⟩ := this
  apply Submodule.mem_sup.mpr
  refine ⟨b, ?_, a-b, ?_, add_sub_cancel ..⟩

  · change σ _ ∈ r.box p
    rw [hb]
    exact Submodule.sub_mem _ hy (r.anti le_sup_left hu)
  · change σ _ ∈ r.box q
    rw [map_sub, ← e, hb, sub_sub_eq_add_sub, add_right_comm, add_assoc, add_sub_cancel_left]
    exact Submodule.add_mem _ (r.anti le_sup_right hu) hz

lemma cold (m : Stamp σ) (h : (U d).cycles 0 = ⊥) :
    (r.sectionBox σ).box d = ⊥ := by
  refine bot_unique ?_
  intro a ha
  obtain ⟨x, hx⟩ := ha
  have k := o.inc_cycle (hx.symm ▸ m.cycle a : (r.inc d).f x ∈ Z.cycles 0)
  rw [h, Submodule.mem_bot] at k
  exact m.mono (by rw [← hx, k, map_zero, map_zero])

lemma laws (m : Stamp σ) : (r.sectionBox σ).Laws where
  fin a := o.cover _
  inf _ _ _ h := o.meet _ _ h
  threshold := by
    obtain ⟨c, h⟩ := o.rates
    exact ⟨c, fun d l => o.cold m (h.cold d l), fun d l => o.bright m (h.hot d l)⟩

lemma centered : r.On r.fil (root Z) where
  toOK := o
  mono := Subtype.val_injective
  range := Submodule.range_subtype _
  toFit := r.baseBox.fit

end OK

variable {C : Curve R} {F : C.Fil} {σ : C.A →ₗ[R] Z} {y : C.L v}

lemma matches_logs (hx : x ∈ r.line v t) (hy : y ∈ F.tail v t) :
    r.Matches F σ v t x y :=
  ⟨0, by simpa, by simpa⟩

lemma matches_self (a : C.A) : r.Matches F σ v t (σ a) (C.ev v a) := ⟨a, by simp, by simp⟩

namespace Matches

lemma add {x' y'} (h : r.Matches F σ v t x y) (k : r.Matches F σ v t x' y') :
    r.Matches F σ v t (x+x') (y+y') := by
  obtain ⟨a, i, j⟩ := h; obtain ⟨b, k, l⟩ := k
  exact ⟨a+b, by rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ i k,
    by rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ j l⟩

lemma sub {x' y'} (h : r.Matches F σ v t x y) (k : r.Matches F σ v t x' y') :
    r.Matches F σ v t (x-x') (y-y') := by
  obtain ⟨a, i, j⟩ := h; obtain ⟨b, k, l⟩ := k
  exact ⟨a-b, by rw [map_sub, sub_sub_sub_comm]; exact Submodule.sub_mem _ i k,
    by rw [map_sub, sub_sub_sub_comm]; exact Submodule.sub_mem _ j l⟩

lemma smul (c : R) (h : r.Matches F σ v t x y) :
    r.Matches F σ v t (c • x) (c • y) := by
  obtain ⟨a, i, j⟩ := h
  exact ⟨c • a, by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ i,
    by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ j⟩

lemma mono (h : r.Matches F σ v t x y) {u} (l : u ≤ t) : r.Matches F σ v u x y := by
  obtain ⟨a, i, j⟩ := h
  exact ⟨a, r.line_anti _ l i, F.anti _ l j⟩

end Matches

namespace On
variable (g : r.On F σ)
include g

lemma laws_on : (r.sectionBox σ).Laws := g.laws g.toStamp
lemma good : F.Good := g.toFit.good g.laws_on

lemma rates_on {c} (h : Bounds (U := U) c) : F.Rates c where
  hot d k := g.toFit.hot g.laws_on (g.bright g.toStamp (h.hot d k))
  cold d k := (g.toFit.box g.laws_on d).trans (g.cold g.toStamp (h.cold d k))

lemma tail_iff {a} : C.ev v a ∈ F.tail v t ↔ σ a ∈ r.line v t := g.read ..

lemma reg_iff {a} : a ∈ F.reg d ↔ σ a ∈ r.box d := by
  rw [g.toFit.box g.laws_on]; rfl

lemma mem_line_iff (h : r.Matches F σ v t x y) :
    x ∈ r.line v t ↔ y ∈ F.tail v t := by
  obtain ⟨a, h, k⟩ := h
  rw [← sub_add_cancel x (σ a), ← sub_add_cancel y (C.ev v a),
    Submodule.add_mem_iff_right _ h, Submodule.add_mem_iff_right _ k, g.tail_iff]

lemma d_mem (h : r.Matches F σ v t x y) : Z.d x ∈ r.line v t := by
  obtain ⟨a, h, _⟩ := h
  simpa [show Z.d (σ a) = 0 from (g.cycle a).2] using r.d_line h

lemma p_zero (h : r.Matches F σ v t x y) : r.Matches F σ v t (Z.p 0 x) y := by
  obtain ⟨a, h, k⟩ := h
  exact ⟨a, by simpa [show Z.p 0 (σ a) = σ a from (g.cycle a).1] using r.p_line 0 h, k⟩

/-- Local cycle ⇒ read to matching depth. -/
lemma has_match (p : Z.p 0 x = x) (h : Z.d x ∈ r.line v t) :
    ∃ y, r.Matches F σ v t x y := by
  obtain ⟨d, hv, k⟩ := h
  obtain ⟨c, b⟩ := g.rates
  obtain ⟨w, ne⟩ := exists_ne v
  obtain ⟨t', l, m⟩ := less_charge d w (-c)
  have le : alter d w t' ≤ d := cases_at w (by simpa) (fun _ hn => by simp [hn])
  obtain ⟨z, hz, pz, e⟩ := g.fill (b.hot _ m) ⟨by simp [Z.pd, p], Z.dd _⟩ (r.anti le k)

  have : x-z ∈ LinearMap.range σ := by
    rw [g.range]
    exact ⟨Submodule.sub_mem _ p pz, show Z.d (x-z) = 0 by rw [map_sub, e, sub_self]⟩
  obtain ⟨a, ha⟩ := this
  exact ⟨C.ev v a, a, by rw [ha, sub_sub_cancel]; exact ⟨_, by simpa [ne.symm], hz⟩, by simp⟩

/-- Read a single local input with all other depths clear. -/
lemma one_match (v) (y : C.L v) (d : Holes) :
    ∃ x, Z.p 0 x = x ∧ r.Matches F σ v (d v) x y ∧
      ∀ w ≠ v, x ∈ r.line w (d w) := by
  obtain ⟨a, k⟩ := g.dense v (d v) y
  obtain ⟨x, hx, h⟩ := g.full_crt (σ a) v d
  exact ⟨Z.p 0 x, Z.pp_self .., g.p_zero ⟨a, by simpa using Submodule.neg_mem _ hx, k⟩,
    fun _ ne => r.p_line _ (h _ ne)⟩

lemma cycles_pair (x : U d) (h : x ∈ (U d).cycles 0) :
    ∃ a ∈ F.reg d, σ a = (r.inc d).f x := by
  have k : (r.inc d).f x ∈ LinearMap.range σ :=
    g.range ▸ ⟨(r.inc d).homog h.1, (r.inc d).cycle h.2⟩
  obtain ⟨a, k⟩ := k
  exact ⟨_, g.reg_iff.mpr ⟨_, k.symm⟩, k⟩

lemma reg_pair (a : C.A) (h : a ∈ F.reg d) :
    ∃ x ∈ (U d).cycles 0, σ a = (r.inc d).f x := by
  obtain ⟨x, e⟩ := g.reg_iff.mp h
  exact ⟨_, g.inc_cycle (by rw [e]; exact g.cycle a), e.symm⟩

def cycleReadAux (d) (x : (U d).cycles 0) := (g.cycles_pair (d:=d) x x.prop).choose

lemma cycleReadAux_spec (x : (U d).cycles 0) :
    σ (g.cycleReadAux d x) = (r.inc d).f x := (g.cycles_pair (d:=d) x x.prop).choose_spec.2

def cycleRead (d : Holes) : (U d).cycles 0 →ₗ[R] C.A where
  toFun := g.cycleReadAux d
  map_add' x y := g.mono (by
    rw [map_add, g.cycleReadAux_spec, g.cycleReadAux_spec,
      g.cycleReadAux_spec]
    exact map_add _ _ _)
  map_smul' c x := g.mono (by
    rw [map_smul, g.cycleReadAux_spec, g.cycleReadAux_spec]
    exact map_smul _ _ _)

lemma cycleRead_spec (x : (U d).cycles 0) :
    σ (g.cycleRead d x) = (r.inc d).f x := g.cycleReadAux_spec x

lemma cycleRead_mem (x : (U d).cycles 0) : g.cycleRead d x ∈ F.reg d :=
  (g.cycles_pair (d:=d) x x.prop).choose_spec.1

lemma cycleRead_inj (d) : Injective (g.cycleRead d) := fun _ _ h =>
  Subtype.ext (g.inj d (by rw [← g.cycleRead_spec, ← g.cycleRead_spec, h]))

def cycleEquiv (d) : (U d).cycles 0 ≃ₗ[R] F.reg d :=
  LinearEquiv.ofBijective ((g.cycleRead d).codRestrict _ g.cycleRead_mem)
    ⟨fun _ _ e => g.cycleRead_inj d (congrArg Subtype.val e), fun a => by
      obtain ⟨x, k, e⟩ := g.reg_pair _ a.prop
      exact ⟨⟨x, k⟩, Subtype.ext (g.mono ((g.cycleRead_spec ⟨x, k⟩).trans e.symm))⟩⟩

end On

end Raft
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
