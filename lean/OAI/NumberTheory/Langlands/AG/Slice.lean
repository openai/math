module

public import OAI.NumberTheory.Langlands.AG.Sky
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Immersion

/-! # Arcs with given center and fixed parameter -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X : Space k} {R : CommAlgCat.{0} k}

set_option backward.isDefEq.respectTransparency.types false in
lemma avoid_sec (x : (Spec R).Pt) {T : Set (Spec R).Pt} (hf : T.Finite)
    (h : ∀ y ∈ T, ¬ x ≤ y) :
    ∃ s : (unit (Spec R)).Sec, x ∈ s.zeroSet ∧ ∀ y ∈ T, y ∉ s.zeroSet := by
  let f (y) := (ptSpec R y).asIdeal
  have : ¬ (f x : Set R) ⊆ ⋃ y ∈ T, (f y : Set R) := by
    rw [Ideal.subset_union_prime_finite hf x x (fun y _ _ _ => (ptSpec R y).isPrime)]
    rintro ⟨y, hy, he⟩
    exact h y hy ((ptSpec_le R).mp he)
  obtain ⟨a, hx, ha⟩ := Set.not_subset.mp this
  let s : (unit (Spec R)).Sec := ⟨fun x => x.hom a, by rintro A B y _ _ rfl; rfl⟩
  have e (y) : y ∈ s.zeroSet ↔ a ∈ f y := by
    have w : point (X := Spec R) (𝟙 R) (ptSpec R y) = y := by
      apply (ptSpec R).injective; rw [ptSpec_point, primeMap_id]
    exact (w ▸ s.value_zero (𝟙 R) (ptSpec R y))
  exact ⟨s, (e _).mpr hx, fun y hy hz =>
    ha (Set.mem_biUnion hy ((e _).mp hz))⟩

variable [ChartDimAPI k]

lemma Charted.finite_dimLC (hx : Charted X) {s : Set X.Pt} (hs : IsLocallyClosed s)
    {n : ℕ} (d : ∀ w ∈ s, dimCl w ≤ n) :
    {w ∈ s | dimCl w = n}.Finite := by
  let f := ptMap (X.red s).ι
  have hr := hx.red hs
  have e := hr.dimCl_immersion hx (hx.red_immersion hs)
  have h : DimLE (X.red s).space n := dim_le_iff.mpr fun x =>
    WithBot.coe_le_coe.mpr ((e x).symm.le.trans (d _ ((range_red s).subset ⟨x, rfl⟩)))
  refine ((hr.finite_hasDim h).image f).subset ?_
  rintro y ⟨hy, eq⟩
  obtain ⟨x, rfl⟩ := (range_red s).symm.subset hy
  rw [e] at eq
  exact ⟨x, WithBot.coe_inj.mpr eq, rfl⟩

private lemma slice (hx : Charted (Spec R)) {x : (Spec R).Pt} (hc : dimCl x = 0)
    {s : Set (Spec R).Pt} (hs : IsLocallyClosed s) (xs : x ∈ s)
    {n : ℕ} (d : ∀ w ∈ s, dimCl w ≤ n) :
    ∃ (U : Set (Spec R).Pt) (c : Fin n → (unit (Spec R)).Sec),
      IsOpen U ∧ x ∈ U ∧ ∀ w ∈ s, w ∈ U → ((∀ i, w ∈ (c i).zeroSet) ↔ w = x) := by
  induction n generalizing s with
  | zero =>
    have z (w) (hw : w ∈ s) : dimCl w = 0 := nonpos_iff_eq_zero.mp (d w hw)
    have hf := (hx.finiteLC hs).mpr z
    have := hx.t0
    have ht : IsClosed (s \ {x}) := by
      rw [show s \ {x} = ⋃ y ∈ s \ {x}, {y} by generalize s \ {x} = u; simp]
      exact hf.sdiff.isClosed_biUnion fun y hy =>
        isMax_iff_closed.mp (dimCl_eq_zero.mp (z y hy.1))
    exact ⟨_, Fin.elim0, ht.isOpen_compl, by simp, fun w hw wu =>
      ⟨fun _ => not_not.mp (fun ne => wu ⟨hw, ne⟩), fun _ i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨t, xt, hn⟩ := avoid_sec x (hx.finite_dimLC hs d) (by
      rintro y ⟨-, e⟩ le
      have := dimCl_le le
      rw [e, hc] at this
      exact (show 0 < (n.succ : ℕ∞) by positivity).not_ge this)
    have ht := t.isClosed_zeroSet (unit_isLine _).isBundle
    obtain ⟨U, c, ho, xu, h⟩ := ih (hs.inter ht.isLocallyClosed) ⟨xs, xt⟩ (by
      rintro w ⟨hw, wt⟩
      apply (ENat.lt_add_one_iff (by simp)).mp
      rw [← Nat.cast_succ]
      exact lt_of_le_of_ne (d w hw) (fun e => hn w ⟨hw, e⟩ wt))
    let a : Fin (n+1) → (unit (Spec R)).Sec := Fin.cases t c
    refine ⟨U, a, ho, xu, fun w hw wu => ⟨fun k =>
      (h w ⟨hw, k 0⟩ wu).mp (fun i => k i.succ), ?_⟩⟩
    rintro rfl
    exact Fin.cases xt ((h _ ⟨xs, xt⟩ xu).mpr rfl)

private lemma full_slice (hx : Charted (Spec R))
    (t : (unit (Spec R)).Sec)
    {x y : (Spec R).Pt} (hc : dimCl x = 0)
    (h : y ≤ x) (hx' : x ∈ t.zeroSet) (hy : y ∉ t.zeroSet) :
    ∃ (s : Set (Spec R).Pt) (n : ℕ) (c : Fin (n+1) → (unit (Spec R)).Sec),
      IsLocallyClosed s ∧ x ∈ s ∧ y ∈ s ∧ dimCl y = n + 1 ∧ c 0 = t ∧
        ∀ w ∈ s, (∀ i, w ∈ (c i).zeroSet) ↔ w = x := by
  have := hx.t0
  have lt : y < x := lt_of_le_of_ne h (fun e => hy (e.symm ▸ hx'))
  have dy := ENat.natCast_toNat (hx.hasDimAtlas.dimCl_lt_top y).ne
  cases n : (dimCl y).toNat with
  | zero =>
    rw [n, Nat.cast_zero] at dy
    have pos := dimCl_add_one_le lt
    rw [hc, zero_add, ← dy] at pos
    exact (zero_lt_one.not_ge pos).elim
  | succ n' =>
    rw [n, Nat.cast_succ] at dy
    have ht := t.isClosed_zeroSet (unit_isLine _).isBundle
    obtain ⟨U, c, ho, xu, e⟩ := slice hx hc (isClosed_closure.inter ht).isLocallyClosed
      (n := n') ⟨pt_le_iff.mp h, hx'⟩ (by
        rintro w ⟨hw, wt⟩
        apply (ENat.lt_add_one_iff (by simp)).mp
        rw [dy]
        exact Order.coheight_strictAnti
          (lt_of_le_of_ne (pt_le_iff.mpr hw) (fun e => hy (e.symm ▸ wt)))
          (hx.hasDimAtlas.dimCl_lt_top w))
    let a : Fin (n'+1) → (unit (Spec R)).Sec := Fin.cases t c
    refine ⟨closure {y} ∩ U, _, a, isClosed_closure.isLocallyClosed.inter ho.isLocallyClosed,
      ⟨pt_le_iff.mp h, xu⟩, ⟨subset_closure rfl, Specializes.mem_open h ho xu⟩,
      dy.symm, rfl, fun w hw => ⟨fun k =>
        (e w ⟨hw.1, k 0⟩ hw.2).mp (fun i => k i.succ), ?_⟩⟩
    rintro rfl
    exact Fin.cases hx' ((e _ ⟨hw.1, hx'⟩ xu).mpr rfl)

variable [AmpleAPI] [TapLiftAPI k] (A : ValEnv k) [IsAlgClosed A.K]
  (τ : A.R) (hτ : ¬ IsUnit τ)

include hτ

private lemma spec (hx : Charted (Spec R)) (t : (unit (Spec R)).Sec)
    {x y : (Spec R).Pt} (hc : dimCl x = 0)
    (h : y ≤ x) (xt : x ∈ t.zeroSet) (yt : y ∉ t.zeroSet) :
    ∃ r : (Spec R) A.R, A.center r = x ∧ t.eval r = τ := by
  obtain ⟨s, n, c, hs, xs, ys, d, rfl, z⟩ := full_slice hx t hc h xt yt
  let f := ((Spec R).red s).ι
  have hf := hx.red_immersion hs
  obtain ⟨x, rfl⟩ := (range_red s).symm.subset xs
  obtain ⟨y, rfl⟩ := (range_red s).symm.subset ys
  have h' : y ≤ x := hf.pt.isInducing.specializes_iff.mp h
  have hu := hx.red hs
  rw [hu.dimCl_immersion hx hf] at d
  obtain ⟨v, vc, ve⟩ := hu.arc_slice (fun i => (c i).pull f) h' (by simp [d]) (by
    intro w
    have e (i) : w ∈ ((c i).pull f).zeroSet ↔ ptMap f w ∈ (c i).zeroSet :=
      Set.ext_iff.mp ((c i).zeroSet_pull f) w
    exact (forall_congr' e).trans ((z _ ((range_red s).subset ⟨w, rfl⟩)).trans hf.pt.injective.eq_iff))
    A (fun _ => τ) (fun _ => hτ)
  exact ⟨f.app v, ((ptMap_point ..).symm).trans (congrArg _ vc), ve 0⟩

lemma Charted.arc (hx : Charted X) (t : (unit X).Sec)
    {x y : X.Pt} (hc : IsClosed {x})
    (h : y ≤ x) (xt : x ∈ t.zeroSet) (yt : y ∉ t.zeroSet) :
    ∃ r : X A.R, A.center r = x ∧ t.eval r = τ := by
  obtain ⟨R, f, hf, x, rfl⟩ := hx.piece x
  obtain ⟨y, h', rfl⟩ := hf.charted.generalizing hx hf.etale.etOpenMap h
  have := hx.t0
  rw [← isMax_iff_closed, ← dimCl_eq_zero, hf.charted.dimCl_etale hx hf.etale] at hc
  obtain ⟨r, rc, rt⟩ := spec A τ hτ hf.charted (t.pull f) hc h'
    ((t.zeroSet_pull f).symm.subset xt)
    (fun e => yt ((t.zeroSet_pull f).subset e))
  exact ⟨f.app r, (ptMap_point ..).symm.trans (congrArg _ rc), rt⟩

lemma Charted.anchor_arc (hx : Charted X) (t : (unit X).Sec)
    {B : ValEnv k} (u : X B.R)
    (un : t.eval u ≠ 0) (up : ¬ IsUnit (t.eval u))
    {C : Set X.Pt} (hc : IsLocallyClosed C) (uc : B.center u ∈ C) :
    ∃ v : X A.R, A.center v ∈ C ∧ t.eval v = τ := by
  obtain ⟨x, ⟨xc, e⟩, hx'⟩ := hx.existsClosedLC (hc.inter isClosed_closure.isLocallyClosed)
    ⟨_, uc, subset_closure (Set.mem_singleton _)⟩
  have h : point u ⊥ ≤ B.center u :=
    ((PrimeSpectrum.le_iff_specializes ..).mp bot_le).map (continuous_point _)
  obtain ⟨v, rfl, tv⟩ := hx.arc A τ hτ t hx' (h.trans (pt_le_iff.mpr e))
    (closure_minimal (Set.singleton_subset_iff.mpr ((t.value_zero u (IsLocalRing.closedPoint _)).mpr up))
      (t.isClosed_zeroSet (unit_isLine _).isBundle) e)
    ((t.value_zero ..).not.mpr un)
  exact ⟨v, xc, tv⟩

end OAI.NumberTheory.Langlands.AG
