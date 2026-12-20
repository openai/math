module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Row
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Twin
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Bloat
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Rectangular approximation at zero

Criterion: at split geometry the pair agrees with a box intersected
with an external grille. Also, erosion preserves rectangular
approximation; the total erosion constraint agrees with a cross.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Root
open Sheet Ob Arr Term OAI.NumberTheory.HeckeWeil.AR
variable {s : Kit} (r : Root s)

local notation "T" => r.Tpl Bool 1
local notation "S" => r.all Bool

private def Grating (t : T) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (U V : ι → r.Tpl Unit 1),
    t = Finset.univ.inf fun i => r.cross (U i) (V i)

private theorem grating_cross (U V : r.Tpl Unit 1) : r.Grating (r.cross U V) := by
  refine ⟨Unit,inferInstance,fun _ => U,fun _ => V,?_⟩
  rw [Finset.univ_unique, Finset.inf_singleton]

private theorem sum_inf {I J : Type} [Fintype I] [Fintype J] {L : Type*}
    [SemilatticeInf L] [OrderTop L] (f : I ⊕ J → L) :
    (Finset.univ.inf fun i => f (.inl i)) ⊓ (Finset.univ.inf fun j => f (.inr j)) =
      Finset.univ.inf f := by
  apply le_antisymm
  · apply Finset.le_inf
    rintro (i|j) _
    · exact inf_le_of_left_le (Finset.inf_le_of_le (Finset.mem_univ i) le_rfl)
    · exact inf_le_of_right_le (Finset.inf_le_of_le (Finset.mem_univ j) le_rfl)
  · exact le_inf
      (Finset.le_inf fun i _ => Finset.inf_le_of_le (Finset.mem_univ (.inl i)) le_rfl)
      (Finset.le_inf fun j _ => Finset.inf_le_of_le (Finset.mem_univ (.inr j)) le_rfl)

private theorem grating_meet {t u : T} (ht : r.Grating t) (hu : r.Grating u) :
    r.Grating (t ⊓ u) := by
  obtain ⟨I,_,A,B,rfl⟩ := ht
  obtain ⟨J,_,U,V,rfl⟩ := hu
  refine ⟨I ⊕ J, inferInstance, Sum.elim A U, Sum.elim B V, ?_⟩
  rw [← sum_inf (fun k => r.cross (Sum.elim A U k) (Sum.elim B V k))]
  rfl

private theorem via_grating (t : T) :
    r.Rect t ↔ ∀ ε : ℝ, 0 < ε → ∃ A, r.Grating A ∧
      (S).dist 0 (t ⊓ A) t = 0 ∧ (S).dist 0 A t < ε := by
  constructor
  · intro h ε he
    obtain ⟨I,f,U,V,h⟩ := h ε he
    exact ⟨_,⟨I,f,U,V,rfl⟩,h⟩
  · intro h ε he
    obtain ⟨_,⟨I,f,U,V,rfl⟩,h⟩ := h ε he
    exact ⟨I,f,U,V,h⟩

private theorem grating_rect {t : T} (g : r.Grating t) : r.Rect t := by
  rw [via_grating]
  intro ε he
  exact ⟨t,g,by rw [inf_idem, Stage.dist_self], (Stage.dist_self ..).trans_lt he⟩

public theorem cross_rect (U V : r.Tpl Unit 1) : r.Rect (r.cross U V) :=
  r.grating_rect (r.grating_cross U V)

/-- Two single positions form a split. -/
public theorem slots_split : Split (slot false) (slot true) where
  disj _ _ h := Bool.false_ne_true h
  cover := by rintro (_|_); exact .inl ⟨(),rfl⟩; exact .inr ⟨(),rfl⟩

private theorem tie_rect (U V : r.Tpl Unit 1) :
    r.Rect (r.tie (slot false) (slot true) U V) := by
  have l := r.grating_cross U ⊥
  have g := r.grating_cross ⊥ V
  rw [cross, cyl_bot, sup_bot_eq] at l
  rw [cross, cyl_bot, bot_sup_eq] at g
  exact r.grating_rect (r.grating_meet l g)

variable [s.Law]

private theorem meet_dist (t u a b : T) :
    (S).dist 0 (t ⊓ u) (a ⊓ b) ≤ (S).dist 0 t a + (S).dist 0 u b := by
  have h := (S).zero_mem_dom
  rw [Stage.dist_eq _ h, Stage.dist_eq _ h, Stage.dist_eq _ h]
  exact Val.d1_inf_le _ _ _ _ _

public theorem rect_meet {t u : T} (ht : r.Rect t) (hu : r.Rect u) :
    r.Rect (t ⊓ u) := by
  rw [via_grating] at ht hu ⊢
  intro ε he
  obtain ⟨a,ga,xa,ya⟩ := ht _ (half_pos he)
  obtain ⟨b,gb,xb,yb⟩ := hu _ (half_pos he)
  refine ⟨a ⊓ b,r.grating_meet ga gb,?_,?_⟩
  · erw [inf_inf_inf_comm]
    have h := r.meet_dist (t ⊓ a) (u ⊓ b) t u
    exact (h.trans (add_nonpos xa.le xb.le)).antisymm ((S).dist_nonneg (S).zero_mem_dom ..)
  · exact (r.meet_dist ..).trans_lt ((add_lt_add ya yb).trans_eq (add_halves ε))

public theorem rect_congr {t u : T} (ht : r.Rect t) (e : (S).dist 0 u t = 0) :
    r.Rect u := by
  have hz := (S).zero_mem_dom
  rw [via_grating] at ht ⊢
  intro ε he
  obtain ⟨a,ga,xa,ya⟩ := ht ε he
  have h (v : T) : (S).dist 0 v u ≤ (S).dist 0 v t := by
    have l := (S).dist_triangle hz v t u
    rwa [(S).dist_comm 0 t u, e, add_zero] at l
  refine ⟨a,ga,le_antisymm ?_ ((S).dist_nonneg hz ..),(h a).trans_lt ya⟩
  have k := r.meet_dist u a t a
  rw [e, Stage.dist_self, zero_add] at k
  exact (h _).trans (((S).dist_triangle hz _ _ _).trans (add_nonpos k xa.le))

public theorem rect_erode {t : T} (ht : r.Rect t) (η : ℝ) : r.Rect (t.erode η) := by
  rw [erode_eq_inf_top t]
  apply r.rect_meet ht
  let U := (⊤ : r.Tpl Unit 1).erode η
  apply r.rect_congr (r.cross_rect U U)
  apply r.dist_base_zero
  intro ω
  rw [r.cov_base_split slots_split]
  exact r.erosion_cross slots_split η (r.cov_base_legal _) (r.cov_base_legal _)

local notation "X" => r.Cf.letter Unit 1
local notation "Y" => r.Cf.letter Bool 1

/-- Peel the two single-slot letters apart. -/
@[expose] public def prism := r.Cf.peel slots_split.equiv 1 1

omit [s.Law] in
public theorem prism_on : r.prism :ₒ Y ⟶ X * X :=
  r.peel_typed slots_split

omit [s.Law] in
public theorem prism_iso : r.prism.Iso := by unfold prism; wt

private def shade (a : s.N.Cut) : T :=
  extCut s _ _ (r.prism.inv.map a)

section
omit [s.Law]

private theorem shade_bound (a : s.N.Cut) : r.prism.inv.map a ≤ (Y).full := by
  have h := r.prism_on; wt

private theorem prism_shade {a : s.N.Cut} (ha : a ≤ (X*X).full) :
    (r.shade a).map (X*X) r.prism = extCut s _ _ a := by
  rw [shade, map_extCut (r.shade_bound _) r.prism_on, r.prism_iso.map_inv,
    r.prism_iso.epi.map_comap (by rwa [r.prism_on.tgt])]

private theorem eval_shade (a : s.N.Cut) (c) :
    (r.shade a).eval c = c.core s * r.prism.inv.map a := by
  rw [shade, eval_extCut, inf_eq_left.mpr (r.shade_bound _)]

private theorem shade_sup (a b : s.N.Cut) :
    r.shade (a ⊔ b) = r.shade a ⊔ r.shade b := Term.ext fun c => by
  rw [eval_shade, Arr.map_sup, Cut.mul_sup_cut, eval_sup, eval_shade, eval_shade]

private theorem shade_inf (a b : s.N.Cut) :
    r.shade (a ⊓ b) = r.shade a ⊓ r.shade b := Term.ext fun c => by
  have h := r.prism_iso
  have m : r.prism.inv.Mono := by wt
  rw [eval_shade, m.map_inf, Cut.mul_inf_cut (c.core_le s) (r.shade_bound _) (r.shade_bound _),
    eval_inf, eval_shade, eval_shade]

private theorem shade_grid {a : s.N.Cut} (h : (X).Grid X a) : r.Grating (r.shade a) := by
  induction h with
  | @cross u v hu hv =>
    have g := r.grating_cross (extCut s _ _ u) (extCut s _ _ v)
    rw [cross, cyl_extCut _ _ hu, cyl_extCut _ _ hv] at g
    rw [shade_sup, shade, shade, r.prism_iso.map_inv, r.prism_iso.map_inv,
      prism, comap_peel_left _ hu, comap_peel_right_one _ hv, full_one, mul_one]
    exact g
  | inf _ _ ga gb =>
    rw [shade_inf]
    exact r.grating_meet ga gb

end

private theorem ρ_shade {a : s.N.Cut} (ha : a ≤ (X*X).full) :
    (S).ρ 0 (r.shade a) = len a := by
  have i := r.prism_iso
  have m : r.prism.inv.Mono := by wt
  have hw (ω) : (r.shade a).rk ((S).cov 0 ω) = len a := by
    rw [shade, rk_extCut (r.cov_base_legal _) (r.shade_bound _), m.len_map]
    rwa [src_inv, r.prism_on.tgt]
  change (∫ ω, (r.shade a).rk ((S).cov 0 ω) ∂(r.Ω.power Bool).μ) / 1 = _
  simp [hw]

private theorem shade_rect {a : s.N.Cut} (h : (X).Grille X a) : r.Rect (r.shade a) := by
  rw [via_grating]
  intro ε he
  obtain ⟨b,g,le,hb⟩ := h.approx ε he
  have m : r.shade a ≤ r.shade b := by
    rw [← inf_eq_left, ← shade_inf, inf_eq_left.mpr le]
  refine ⟨_,r.shade_grid g,?_,?_⟩
  · erw [inf_eq_left.mpr m, Stage.dist_self]
  · rw [Stage.dist_comm, (S).dist_of_le 0 m, ρ_shade _ g.bound, ρ_shade _ h.bound]
    linarith

/-- Rectangular approximation via agreement with a box
intersected with a grille. -/
public theorem rect_box (t : T) (U V : r.Tpl Unit 1) {a : s.N.Cut}
    (ga : (X).Grille X a)
    (h : ∀ ω, rdist ((S).cov 0 ω) (t.map (X*X) r.prism)
      (box (r.geo.P.repeatEmb (slot false)) (r.geo.P.repeatEmb (slot true)) U V ⊓
        extCut s _ _ a) = 0) :
    r.Rect t := by
  refine r.rect_congr (r.rect_meet (r.tie_rect U V) (r.shade_rect ga)) ?_
  apply r.dist_base_zero
  intro ω
  erw [← rdist_monic (r.cov_base_legal _) _ _ r.prism_on r.prism_iso.mono,
    map_inf_of_mono _ _ r.prism_on r.prism_iso.mono, r.prism_shade ga.bound]
  rw [prism, peel_tie]
  exact h ω

end OAI.NumberTheory.BSD.RADCOM.C10.Root
