module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest

/-!
# Choosing depth levels by descending target size
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {A B : Sample p}
variable {b : Base ι G} {T : Depth p C} {R : Budget G}

open Filter

namespace Depth

variable {η : ℝ}

private def Rich (T : Depth p C) (η : ℝ) (B : Sample p) (d : FaceIx B.block → ℝ) : Prop :=
  ∀ u v, u ≤ v →
    T.Paid η (B.stars.obj v) (B.stars.obj u).val.root (d u) (d v)

private lemma descending {I : Type} [PartialOrder I] [Finite I]
    (P : ∀ i : I, (∀ j, i < j → ℝ) → ℝ → Prop)
    (step : ∀ i ds, ∃ d, P i ds d) :
    ∃ d : I → ℝ, ∀ i, P i (fun j _ => d j) (d i) := by
  choose D h using step
  have wf : WellFounded ((· > ·) : I → I → Prop) := wellFounded_gt
  let d : I → ℝ := wf.fix D
  refine ⟨d,fun i => ?_⟩
  rw [show d i = _ from wf.fix_eq D i]
  exact h i _

private lemma exists_rich (m : T.Loss R b) (pos : 0 < η) (B : Sample p) (r : ℝ) :
    ∃ d, Rich T η B d ∧ ∀ u, r ≤ d u := by
  have step (u) (ds : ∀ v, u < v → ℝ) :
      ∃ e, r ≤ e ∧ ∀ v (h : u < v),
        T.Paid η (B.stars.obj v) (B.stars.obj u).val.root e (ds v h) := by
    apply Eventually.exists (f:=atTop)
    refine (eventually_ge_atTop r).and (eventually_all.mpr fun v =>
      eventually_all.mpr fun h => (m.anchor pos (B.stars.obj v) (ds v h)).mono fun _ k =>
        k _ ?_)
    exact (leOfHom (B.stars.map (homOfLE h.le))).1 (B.stars.obj u).val.root_mem
  obtain ⟨d,h⟩ := descending _ step
  refine ⟨d,fun u v l => ?_,fun u => (h u).1⟩
  obtain rfl|lt := l.eq_or_lt
  · exact paid_same pos _ _ _ le_rfl
  · exact (h u).2 v lt

private def Flow (T : Depth p C) (t u : Thread p) (e d : WithTop ℝ) : Prop :=
  ∀ (h : t ≤ u) (r : Reading T.L t) (s : Reading T.L u),
    MapsTo (r.res s h) (T.net r e) (T.net s d)

variable {d : FaceIx B.block → ℝ}

private def Rich.level (k : Rich T η B d) : T.Level B :=
  ⟨fun v => d v, fun u v f => (k u v f.le).map (B.stars.map f)⟩

variable [LinearOrder ι] {ℓ : ℝ} {bw : ι → ℝ} {U H l : ℝ} {j : Join A B}

private lemma row_row (g : Drift ℓ bw U H η l j) (k : Rich T η B d)
    {v v'} {s s'} (h : Mix.row A.block v s ≤ Mix.row A.block v' s') :
    T.Flow (j.art (Mix.row A.block v s)) (j.art (Mix.row A.block v' s')) (d v) (d v') := by
  have vv : v ≤ v' := h.2
  have paid := k v v' vv
  have guide := g.guides h
  rw [j.art_row,j.art_row] at guide ⊢
  refine fun le => Paid.res guide le paid rfl (fun i => ?_)
  change ((B.stars.obj v').val.put _ s'.val).wind _ = _
  rw [Aster.put_wind, _root_.ite_eq_right]
  intro mem
  have root : (B.stars.obj v).val.root ∈ v.val :=
    (B.test.val.face v).le (B.stars.obj v).val.root_mem
  exact (Finset.mem_sdiff.mp (s'.property mem)).2 (vv root)

private lemma source_row (m : T.Loss R b) (g : Drift ℓ bw U H η l j)
    (v : FaceIx B.block) {e d : ℝ}
    (c : ∀ x ≥ l, ∀ w, (∀ g, Fits x U H (w g)) → R.cross e d w)
    {u s} (h : Mix.source _ _ u ≤ Mix.row A.block v s)
    {e' : WithTop ℝ} (high : e ≤ e') :
    T.Flow (j.art (Mix.source _ _ u)) (j.art (Mix.row A.block v s)) e' d := by
  rw [j.art_source, j.art_row]
  intro le r t
  refine T.direct r t le (fun i => ?_)
  refine ⟨0, homOfLE ((Thread.const_le ..).mp le i),
    MapsTo.mono_left (m.cover _ ?_) (T.anti _ high)⟩
  let root := (A.stars.obj u).val.root
  have mem : root ∈ s.val :=
    h.1 ((A.test.val.face u).le (A.stars.obj u).val.root_mem)
  have slot := s.property mem
  have ne : root ≠ (B.stars.obj v).val.root :=
    fun eq => (Finset.mem_sdiff.mp slot).2
      (eq.symm ▸ (B.test.val.face v).le (B.stars.obj v).val.root_mem)
  refine ⟨fun h => (ne h).elim, fun _ => ?_⟩
  change R.cross _ _ (((B.stars.obj v).val.put _ s.val).wind root)
  rw [Aster.put_wind,_root_.ite_eq_left mem]
  obtain ⟨x,lx,draft⟩ := g.piece v i
  exact c x lx _ (draft root slot).fits

private lemma guarded (m : T.Loss R b) (g : Drift ℓ bw U H η l j)
    (k : Rich T η B d) {e : ℝ}
    (c : ∀ v, ∀ x ≥ l, ∀ w, (∀ g, Fits x U H (w g)) → R.cross e (d v) w)
    (a : T.Level A) (ha : a.Deep e) :
    T.Guarded a k.level j := by
  suffices ∀ x y, x ≤ y → T.Flow (j.art x) (j.art y)
      (T.weight a k.level x) (T.weight a k.level y) from
    fun S x y f => this x y f.le (j.mono f.le) (S.read x) (S.read y)
  intro x y h
  induction x using Join.casesMix with
  | source u =>
    rw [weight_source]
    induction y using Join.casesMix with
    | source v =>
      rw [weight_source, j.art_source, j.art_source]
      exact fun le r s => T.direct r s le fun _ =>
        ⟨0,A.stars.map (homOfLE h.1),a.maps _⟩
    | row v s =>
      rw [weight_row]
      exact source_row m g v (c v) h (ha u)
  | row v s =>
    induction y using Join.casesMix with
    | source => exact (Finset.not_nonempty_empty (v.property.2.mono h.2)).elim
    | row =>
      rw [weight_row, weight_row]
      exact row_row g k h

theorem Loss.late (m : T.Loss R b) (B : Sample p) (u h η : ℝ) (pos : 0 < η) (r : ℝ) :
    ∃ a : T.Level B, a.Real ∧ a.Deep r ∧
      ∀ᶠ l in atTop, ∀ ⦃A⦄ (j : Join A B), Drift ℓ bw u h η l j →
        ∀ z : T.Level A, z.Deep (R.fee u h) → T.Guarded z a j := by
  obtain ⟨d,k,deep⟩ := exists_rich m pos B r
  refine ⟨k.level, fun v => WithTop.coe_lt_top (d v), fun v =>
    WithTop.coe_le_coe.mpr (deep v), ?_⟩
  obtain ⟨L,c⟩ := eventually_atTop.1 (eventually_all.mpr fun v => R.late u h (d v))
  filter_upwards [eventually_ge_atTop L] with l le A j g
  exact guarded m g k (fun v x hx => c x (le.trans hx) v)

end Depth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
