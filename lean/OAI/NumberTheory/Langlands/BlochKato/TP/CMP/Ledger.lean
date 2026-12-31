module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve

/-!
# Constructing and modifying a curve from a ledger

A ledger records global sections via submodules, with the intersection
property, eventual vanishing, and eventual distributivity (from H¹
vanishing).

* Construction by completion of the global carrier.
* Perturbation theorem: in case of bounded displacement, keep the
  same curve, change the filtration.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

def alter (d : Holes) (v : VPlace) (t : ℝ) : Holes :=
  d + Finsupp.single v (t - d v)

@[simp] lemma alter_at (d : Holes) (v : VPlace) (t : ℝ) : alter d v t v = t := by
  simp [alter]

@[simp] lemma alter_off (d : Holes) {v w} (t : ℝ) (h : w ≠ v) : alter d v t w = d w := by
  simp [alter, h.symm]

lemma cases_at (v : VPlace) {P : VPlace → Prop}
    (here : P v) (off : ∀ w ≠ v, P w) (w : VPlace) : P w :=
  if h : w = v then h ▸ here else off w h

lemma charge_alter (d : Holes) (v : VPlace) (t : ℝ) :
    charge (alter d v t) = charge d + (t - d v) := by simp [alter]

lemma more_charge (d : Holes) (v : VPlace) (c : ℝ) :
    ∃ t ≥ d v, c ≤ charge (alter d v t) := by
  refine ⟨max 0 (c-charge d) + d v, le_add_of_nonneg_left (le_max_left ..), ?_⟩
  rw [charge_alter, add_sub_cancel_right]
  exact sub_le_iff_le_add'.mp (le_max_right ..)

lemma less_charge (d : Holes) (v : VPlace) (c : ℝ) :
    ∃ t ≤ d v, charge (alter d v t) ≤ c := by
  refine ⟨min 0 (c-charge d) + d v, add_le_of_nonpos_left (min_le_left ..), ?_⟩
  rw [charge_alter, add_sub_cancel_right]
  exact le_sub_iff_add_le'.mp (min_le_right ..)

variable {R : Type} [Ring R] {A : Ob R}

structure Ledger (A : Ob R) where
  box : Holes → Submodule R A
  anti : Antitone box

namespace Ledger
variable (r : Ledger A)

def Bright (d) :=
  ∀ p q : Holes, p ⊔ q = d → r.box (p ⊓ q) ≤ r.box p ⊔ r.box q

structure Laws : Prop where
  fin x : ∃ d, x ∈ r.box d
  inf p q : r.box p ⊓ r.box q ≤ r.box (p ⊔ q)
  threshold : ∃ c, (∀ d, c ≤ charge d → r.box d = ⊥) ∧
    ∀ d, charge d ≤ -c → r.Bright d

def line (v : VPlace) (t : ℝ) : Submodule R A where
  carrier := {x | ∃ d, t ≤ d v ∧ x ∈ r.box d}
  zero_mem' := ⟨Finsupp.single v t, by simp, Submodule.zero_mem _⟩
  smul_mem' s _ := by rintro ⟨d, h, k⟩; exact ⟨d, h, Submodule.smul_mem _ s k⟩
  add_mem' := by
    rintro _ _ ⟨d, h, k⟩ ⟨e, h', k'⟩
    exact ⟨d ⊓ e, le_inf h h',
      Submodule.add_mem _ (r.anti inf_le_left k) (r.anti inf_le_right k')⟩

lemma line_anti (v) : Antitone (r.line v) := by
  rintro _ _ e _ ⟨d, h, k⟩; exact ⟨d, e.trans h, k⟩

namespace Laws

variable {r} (g : Laws r)
include g

lemma change_at {v t x d} (hx : x ∈ r.box d) (h : x ∈ r.line v t) :
    x ∈ r.box (alter d v t) := by
  obtain ⟨e, k, h⟩ := h
  apply r.anti _ (g.inf d e ⟨hx, h⟩)
  refine cases_at v ?_ ?_
  · rw [alter_at]
    exact k.trans (le_max_right _ _)
  · intro w hw; rw [alter_off _ _ hw]; exact le_max_left _ _

lemma mem_box {x d} : x ∈ r.box d ↔ ∀ v, x ∈ r.line v (d v) := by
  refine ⟨fun h _ => ⟨d, le_rfl, h⟩, fun h => ?_⟩
  have aux (S : Finset VPlace) :
      ∀ e : Holes, (∀ v ∉ S, e v = d v) → x ∈ r.box e → x ∈ r.box d := by
    induction S using Finset.induction_on with
    | empty =>
      intro e he
      have : e = d := Finsupp.ext fun v => he v (Finset.notMem_empty v)
      rw [this]
      exact id
    | @insert v S _ ih =>
      intro e he hx
      apply ih (alter e v (d v)) _ (g.change_at hx (h v))
      refine cases_at v (fun _ => alter_at ..) ?_
      intro w hw k
      rw [alter_off _ _ hw]
      exact he _ (by simp [hw, k])
  obtain ⟨e, k⟩ := g.fin x
  refine aux (e-d).support _ ?_ k
  simp [sub_eq_zero]

lemma sep (v x) (h : ∀ t, x ∈ r.line v t) : x = 0 := by
  obtain ⟨d, hx⟩ := g.fin x
  obtain ⟨c, k, _⟩ := g.threshold
  obtain ⟨t, _, ht⟩ := more_charge d v c
  have e := g.change_at hx (h t)
  rwa [k _ ht, Submodule.mem_bot] at e

lemma split {d} (b : r.Bright d) (v y) :
    ∃ x, y - x ∈ r.line v (d v) ∧ ∀ w ≠ v, x ∈ r.line w (d w) := by
  obtain ⟨e, h⟩ := g.fin y
  let f := e ⊓ d
  let p := alter d v (f v)
  let q := alter f v (d v)
  have le : f ≤ d := inf_le_right
  have hi : p ⊔ q = d := by
    refine Finsupp.ext (cases_at v ?_ ?_)
    · simp [p, q, le v]
    · intro w hw; simp [p, q, hw, le w]
  have lo : p ⊓ q = f := by
    refine Finsupp.ext (cases_at v ?_ ?_)
    · simp [p, q, le v]
    · intro w hw; simp [p, q, hw, le w]
  have k : y ∈ r.box (p ⊓ q) := lo ▸ r.anti (show f ≤ e from inf_le_left) h
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp (b p q hi k)
  refine ⟨x, ?_, fun w hw => ⟨p, by simp [p, hw], hx⟩⟩
  rw [add_sub_cancel_left]
  exact ⟨q, by simp [q], hz⟩

end Laws

end Ledger

namespace Curve.Fil
variable {C : Curve R} {F : C.Fil} {r : Ledger C.A}

structure Fit (F : C.Fil) (r : Ledger C.A) : Prop extends F.Complete where
  read (v t x) : C.ev v x ∈ F.tail v t ↔ x ∈ r.line v t

namespace Fit
variable (f : F.Fit r) (g : r.Laws)
include f g

lemma box (d) : F.reg d = r.box d := by ext; simp [mem_reg, f.read, g.mem_box]

lemma inj (v) : Function.Injective (C.ev v) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  exact g.sep v x fun t => (f.read ..).mp (by simp [e])

lemma hot {d} (h : r.Bright d) : F.Hot d := by
  intro v y
  obtain ⟨x, k⟩ := f.dense v (d v) y
  obtain ⟨z, k₁, k₂⟩ := g.split h v x
  refine ⟨z, ?_, fun _ ne => (f.read ..).mpr (k₂ _ ne)⟩
  simpa using Submodule.add_mem _ k ((f.read ..).mpr k₁)

lemma good : F.Good where
  toComplete := f.toComplete
  inj := f.inj g
  finite := by simpa only [f.box g] using g.fin
  rates := by
    obtain ⟨c, h, k⟩ := g.threshold
    exact ⟨c, fun _ q => f.hot g (k _ q), fun d q => (f.box g d).trans (h d q)⟩

end Fit
end Curve.Fil

namespace Ledger

variable (r : Ledger A)

abbrev slip (v t) := A ⧸ r.line v t
abbrev slipQ (v t) := (r.line v t).mkQ

def back (v) {t u} (h : t ≤ u) : r.slip v u →ₗ[R] r.slip v t :=
  Submodule.mapQ _ _ LinearMap.id (r.line_anti v h)

def file (v) : Submodule R (∀ t, r.slip v t) where
  carrier := {x | ∀ ⦃t u⦄ (h : t ≤ u), r.back v h (x u) = x t}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {_ _} h k _ _ _ => by simp [h _, k _]
  smul_mem' := fun _ _ h _ _ _ => by simp [h _]

/-- Canonical curve by completion. -/
def curve : Curve R where
  A := A
  L v := Ob.of R (r.file v)
  ev v := (LinearMap.pi (r.slipQ v)).codRestrict _ (fun _ _ _ _ => rfl)

abbrev pull (v t) : r.curve.L v →ₗ[R] r.slip v t :=
  LinearMap.proj t ∘ₗ (r.file v).subtype

def fil : r.curve.Fil where
  tail v t := (r.pull v t).ker
  anti v := by
    intro t u h x k
    change x.val t = 0
    rw [← x.prop h, show x.val u = 0 from k, map_zero]

theorem fit : r.fil.Fit r where
  read v t x := Submodule.Quotient.mk_eq_zero _
  dense v t y := by
    obtain ⟨x, h⟩ := (r.line v t).mkQ_surjective (r.pull v t y)
    refine ⟨x, sub_eq_zero.mpr h.symm⟩
  sep _ _ h := Subtype.ext (funext h)
  complete v y h := by
    have k : (fun t => (y t).val t) ∈ r.file v := by
      intro t u le
      rw [(y u).prop le]
      exact sub_eq_zero.mp (h t u le)
    exact ⟨⟨_, k⟩, fun _ => sub_self _⟩

end Ledger

namespace Curve.Fil
variable {C : Curve R}

/-- Perturbation: take closure of ledger lines. -/
def regrade (F : C.Fil) (s : Ledger C.A) : C.Fil where
  tail v t := ⨅ u, (s.line v t).map (C.ev v) ⊔ F.tail v u
  anti v _ _ h := iInf_mono fun _ =>
    sup_le_sup (Submodule.map_mono (s.line_anti v h)) le_rfl

variable {F : C.Fil} {r s : Ledger C.A}

lemma Fit.regrade_left (f : F.Fit r) {v t u} (l : r.line v t ≤ s.line v u) :
    F.tail v t ≤ (F.regrade s).tail v u := by
  refine le_iInf fun b y k => ?_
  obtain ⟨x, h⟩ := f.dense v (max b t) y
  have m := Submodule.sub_mem _ k (F.anti _ (le_max_right ..) h)
  rw [sub_sub_cancel] at m
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, l ((f.read ..).mp m), rfl⟩, _, F.anti _ (le_max_left ..) h,
    add_sub_cancel ..⟩

lemma Fit.regrade_right (f : F.Fit r) {v t u} (l : s.line v u ≤ r.line v t) :
    (F.regrade s).tail v u ≤ F.tail v t :=
  iInf_le_of_le t (sup_le (Submodule.map_le_iff_le_comap.mpr fun _ h =>
    (f.read ..).mpr (l h)) le_rfl)

lemma Complete.interleave (f : F.Complete) (G : C.Fil)
    (le : ∀ v t, ∃ u, F.tail v u ≤ G.tail v t)
    (ge : ∀ v t, ∃ u, G.tail v u ≤ F.tail v t) : G.Complete := by
  choose a ha using le
  choose b hb using ge
  refine ⟨?_, fun v y h => f.sep _ _ fun t => hb v t (h _), ?_⟩
  · intro v t y
    obtain ⟨x, k⟩ := f.dense v (a v t) y
    exact ⟨_, ha v t k⟩
  intro v y h
  have aux (u : ℝ) (w : ℝ) (k : b v u ≤ w) :
      y w - y (b v u) ∈ F.tail v u := hb _ _ (h _ _ k)
  obtain ⟨z, k⟩ := f.complete v (fun t => y (b v t)) fun t s le => by
    rw [← sub_sub_sub_cancel_left _ _ (y (max (b v s) (b v t)))]
    exact Submodule.sub_mem _ (aux _ _ (le_max_right ..)) (F.anti _ le (aux _ _ (le_max_left ..)))

  refine ⟨z, fun t => ?_⟩
  let w := max (b v (a v t)) t
  have k' := Submodule.sub_mem _ (k (a v t)) (aux _ w (le_max_left ..))
  rw [sub_sub_sub_cancel_right] at k'
  simpa using Submodule.add_mem _ (ha v t k') (h t w (le_max_right ..))

lemma Fit.regrade_fit (f : F.Fit r)
    (le : ∀ v t, ∃ u, r.line v u ≤ s.line v t)
    (ge : ∀ v t, ∃ u, s.line v u ≤ r.line v t) :
    (F.regrade s).Fit s where
  toComplete := f.toComplete.interleave _
    (fun v t => (le v t).imp (fun _ => f.regrade_left))
    (fun v t => (ge v t).imp (fun _ => f.regrade_right))
  read v t x := by
    rw [regrade]
    change C.ev v x ∈ (⨅ _, _) ↔ _
    rw [Submodule.mem_iInf]
    refine ⟨fun h => ?_, fun h _ => Submodule.mem_sup_left ⟨_, h, rfl⟩⟩
    obtain ⟨u, k⟩ := le v t
    obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, e⟩ := Submodule.mem_sup.mp (h u)
    have : C.ev v (x-y) ∈ F.tail v u := by
      rw [map_sub, ← e, add_sub_cancel_left]; exact hz
    simpa using Submodule.add_mem _ (k ((f.read ..).mp this)) hy

end Curve.Fil

lemma Ledger.shift_line (r s : Ledger A) (u : Holes)
    (h : ∀ d, r.box d ≤ s.box (d - u)) (v t) :
    r.line v (t + u v) ≤ s.line v t := by
  rintro _ ⟨d, k, p⟩
  exact ⟨d-u, le_sub_iff_add_le.mpr k, h _ p⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
