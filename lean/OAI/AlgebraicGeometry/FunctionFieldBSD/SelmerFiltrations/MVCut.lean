module

import Mathlib.FieldTheory.Finiteness

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine

/-!
# Euler characteristic by two-chart Mayer–Vietoris with a finite cutoff

For windows cutting out just an acyclic subcomplex (in application:
truncate local sections by a deep lattice; truncate global Laurent data
to a finite exponent window).
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {A B C P Q : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup P] [AddCommGroup Q]

/-- Truncations of an arrow compatible and inducing a bijection on the discarded tails. -/
structure Cut (d : B →+ C) (p : B →+ P) (q : C →+ Q) : Prop where
  surj : Surjective p
  surj' : Surjective q
  maps (x) : p x = 0 → q (d x) = 0
  lifts (y) : q y = 0 → ∃ x, p x = 0 ∧ d x = y
  unique (x) : p x = 0 → d x = 0 → x = 0

lemma Cut.count {D : Type} [AddCommGroup D] [Finite P] [Finite Q]
    {d : B →+ C} {p : B →+ P} {q : C →+ Q}
    (h : Cut d p q) {f : A →+ B} {g : C →+ D}
    (hf : Injective f) (hfd : Exact f d) (hdg : Exact d g) (hg : Surjective g) :
    Finite A ∧ Finite D ∧ Nat.card A * Nat.card Q = Nat.card D * Nat.card P := by
  let d' : P →+ Q := p.liftOfSurjective h.surj ⟨q.comp d, fun x => h.maps x⟩
  have dp (x) : d' (p x) = q (d x) := by simp [d']
  let g' : Q →+ D := q.liftOfSurjective h.surj' ⟨g, fun y hy => by
    obtain ⟨_, _, rfl⟩ := h.lifts y hy; exact hdg.apply_apply_eq_zero _⟩
  have gq (y) : g' (q y) = g y := by simp [g']
  have hf' : Injective (p.comp f) :=
    (injective_iff_map_eq_zero _).mpr fun x hx => hf <| by
      rw [map_zero]; exact h.unique _ hx (hfd.apply_apply_eq_zero _)
  have hg' : Surjective g' := fun z => by
    obtain ⟨y,rfl⟩ := hg z; exact ⟨_, gq y⟩
  refine ⟨Finite.of_injective _ hf', Finite.of_surjective _ hg', ?_⟩
  have hd : Exact (p.comp f) d' := by
    intro t
    constructor
    · obtain ⟨x,rfl⟩ := h.surj t
      rw [dp]
      intro hx
      obtain ⟨z,hz,ez⟩ := h.lifts _ hx
      obtain ⟨a,ha⟩ := (hfd (x-z)).mp (by simp [ez])
      exact ⟨a, by simp [ha,hz]⟩
    · rintro ⟨a,rfl⟩
      simp [dp,hfd.apply_apply_eq_zero a]
  have hd' : Exact d' g' := by
    intro t
    constructor
    · obtain ⟨y,rfl⟩ := h.surj' t
      rw [gq,hdg]
      rintro ⟨x,rfl⟩; exact ⟨_, dp x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := h.surj x
      rw [dp,gq,hdg.apply_apply_eq_zero]
  rw [d'.ker.card_eq_card_quotient_mul_card_addSubgroup,
    g'.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d').toEquiv,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g' hg').toEquiv,
    hd.addMonoidHom_ker_eq, hd'.addMonoidHom_ker_eq,
    Nat.card_congr (AddMonoidHom.ofInjective hf').toEquiv]
  ac_rfl

def diff (f : A →+ C) (g : B →+ C) : A × B →+ C where
  toFun x := f x.1 - g x.2
  map_zero' := by simp
  map_add' := by simp [add_sub_add_comm]

@[simp] lemma diff_apply (f : A →+ C) (g : B →+ C) (x : A × B) :
    diff f g x = f x.1 - g x.2 := rfl

variable [Finite P] [Finite Q]

private lemma cut_cart {X U V W : Cx.{0}} {a : X ⟶ₖ U} {b : X ⟶ₖ V}
    {c : U ⟶ₖ W} {d : V ⟶ₖ W} (m : Cx.IsCart a b c d)
    (hu : ∀ i, i ≠ 0 → Subsingleton (U.H i))
    (hv : ∀ i, i ≠ 0 → Subsingleton (V.H i))
    (hw : ∀ i, i ≠ 0 → Subsingleton (W.H i))
    {p : U.H 0 × V.H 0 →+ P} {q : W.H 0 →+ Q}
    (cut : Cut (diff (c.H 0) (d.H 0)) p q) :
    (∀ i, 1 < i → Subsingleton (X.H i)) ∧
    Finite (X.H 0) ∧ Finite (X.H 1) ∧
    Nat.card (X.H 0) * Nat.card Q = Nat.card (X.H 1) * Nat.card P := by
  have e : (0 : ℤ) + 1 = 1 := rfl
  refine ⟨fun i hi => ⟨fun _ _ =>
    m.joint_inj (sub_add_cancel i 1) (hw _ (by omega))
      ((hu i (by omega)).elim ..) ((hv i (by omega)).elim ..)⟩,
    cut.count (f := (a.H 0).prod (b.H 0)) (g := m.δ e) ?_ ?_ ?_ ?_⟩
  · exact fun _ _ h => m.joint_inj (sub_add_cancel 0 1) (hw _ (by decide))
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨x,y⟩; simp [sub_eq_zero,m.mid_exact]
  · intro z; simp [m.right_exact]
  · intro z; rw [← m.left_exact]; exact ⟨(hu _ (by decide)).elim .., (hv _ (by decide)).elim ..⟩

variable {X : Scheme.{0}}

abbrev OH (M : X.Mod) (U : X.Opens) :=
  M.HOn ((TopSite X).yon U) 0

abbrev rOH (M : X.Mod) {U V : X.Opens} (i : V ≤ U) : OH M U →+ OH M V :=
  M.resH ((TopSite X).yonMap i.hom) 0

lemma mv_cut {k : Type} [Field k] [Finite k] (f : X ⟶ Sp k) {M : X.Mod} (h : M.QC)
    {U V I : X.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hi : IsAffineOpen I)
    (a : I ≤ U) (b : I ≤ V) (cover : ⊤ ≤ U ⊔ V) (inf : U ⊓ V ≤ I)
    {p : OH M U × OH M V →+ P} {q : OH M I →+ Q}
    (cut : Cut (diff (rOH M a) (rOH M b)) p q) :
    (Nat.card k : ℚ) ^ M.euler f * Nat.card Q = Nat.card P := by
  let F := M.ab.single 0
  obtain ⟨vac,fin0,fin1,card⟩ := cut_cart
    (Cx.IsCart.of_shortExact (F.shortExact_opens le_top le_top a b cover inf))
    (fun _ => (h.acyclicOn hu).subsingleton) (fun _ => (h.acyclicOn hv).subsingleton)
    (fun _ => (h.acyclicOn hi).subsingleton) cut
  let e i : M.H i ≃+ (F.openCx ⊤).H i := F.topRes_qiso.equiv i
  let := M.scalar f.spSections
  have euler : M.euler f = M.h f 0 - (M.h f 1 : ℤ) := by
    rw [ModSh.euler,finsum_eq_sum_of_support_subset _ (s := {0,1})]
    · simp [sub_eq_add_neg]
    intro n hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra! hn'
    have := vac n (by omega)
    have := (e n).injective.subsingleton
    exact hn (by simp [ModSh.h,Module.finrank_zero_of_subsingleton])
  have card' (i) [Finite ((F.openCx ⊤).H i)] :
      Nat.card ((F.openCx ⊤).H i) = Nat.card k ^ M.h f i := by
    have : Finite (M.H i) := .of_injective _ (e i).injective
    have : Module.Finite k (M.H i) := .of_finite
    rw [← Nat.card_congr (e i).toEquiv]
    exact Module.natCard_eq_pow_finrank
  rw [card',card'] at card
  have nz : (Nat.card k : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [euler,zpow_sub₀ nz,zpow_natCast,zpow_natCast,div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ nz)]
  rw [mul_comm (Nat.card P : ℚ)]
  exact_mod_cast card

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
