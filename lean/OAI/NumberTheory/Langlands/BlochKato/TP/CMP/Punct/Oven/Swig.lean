module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Gulp

/-!
# Virtual evaluation in the two modes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

theorem peg_pole (A a) : Pegs K A (F.pole A a) := by
  induction A using Finset.induction_on with
  | empty => rw [pole_empty]; exact .zero
  | insert i A n h =>
    rw [pole,Finset.sum_insert n]
    exact (F.peg_pin (Finset.mem_insert_self ..) a).add (h.widen (Finset.subset_insert ..))

section Glue
variable {R : Type} [Ring R] {ι : Type}
  {X : Type} [AddCommGroup X] [Module R X] {Y : Type} [AddCommGroup Y] [Module R Y]
  (P : Submodule R X) (p : ι → Submodule R X) (f : ∀ i, p i →ₗ[R] Y)

theorem glue (cover : ∀ x ∈ P, ∃ i, x ∈ p i) (dir : Directed (· ≤ ·) p)
    (agree : ∀ i j x m n, f i ⟨x,m⟩ = f j ⟨x,n⟩) :
    ∃ g : P →ₗ[R] Y, ∀ x i h, g x = f i ⟨x.val,h⟩ := by
  have k (x : P) : ∃ y, ∀ i h, y = f i ⟨x,h⟩ :=
    let ⟨_,h⟩ := cover _ x.prop
    ⟨_, fun _ => agree _ _ _ h⟩
  choose g hg using k
  refine ⟨⟨⟨g,?_⟩,?_⟩,hg⟩
  · intro x y
    obtain ⟨i,h⟩ := cover _ x.prop
    obtain ⟨j,l⟩ := cover _ y.prop
    obtain ⟨m,s,t⟩ := dir i j
    rw [hg x m (s h), hg y m (t l), ← map_add]
    exact hg _ _ ((p m).add_mem (s h) (t l))
  · intro c x
    change g _ = c • g x
    obtain ⟨i,h⟩ := cover _ x.prop
    rw [hg x i h,← map_smul]
    exact hg _ _ ((p i).smul_mem c h)
end Glue

namespace Reader

open scoped Classical
variable {F} (r : F.Reader)

abbrev here (a) : F.page r.face a →ₗ[F.target.R] r.sky :=
  r.sip (d := F.pole r.face a) (F.peg_pole r.face a) (r.row.good a)

abbrev start : F.box r.face 0 →ₗ[F.target.R] r.sky :=
  r.sip (d := 0) Pegs.zero r.row.zero

theorem agree (a b) {x} (m n) : r.here a ⟨x,m⟩ = r.here b ⟨x,n⟩ := by
  rcases le_total a b with h | h
  · exact r.sip_mono _ _ _ _ (F.pole_mono h) ..
  · exact (r.sip_mono _ _ _ _ (F.pole_mono h) ..).symm

variable (m : Mode)

private theorem make :
    ∃ g : F.folio m r.face →ₗ[F.target.R] r.sky, ∀ x a h, g x = r.here a ⟨x.val,h⟩ :=
  glue _ _ r.here (fun _ h => let ⟨_,_,k⟩ := F.pages h; ⟨_,k⟩)
    F.page_mono.directed_le (fun _ _ _ => r.agree _ _)

@[no_expose] def taste := (r.make m).choose

theorem tasting (x) (a h) : r.taste m x = r.here a ⟨x,h⟩ :=
  (r.make m).choose_spec x a h

theorem taste_zero (x) (ha : 0 ≤ a) (hx : x.val ∈ F.page r.face a) :
    r.taste m x = 0 ↔ x.val ∈ ⨆ c ∈ r.cut, F.box r.face (F.spray r.face a - fun _ => c) := by
  rw [r.tasting m x a hx]
  exact r.sip_zero _ _ (F.pole_nonneg ha) _

theorem opening (x) (h) : r.taste m x = r.start ⟨x,h⟩ := by
  rw [r.tasting m x 0 (by rw [page_zero]; exact h)]
  exact r.sip_mono _ _ _ _ (F.pole_zero _).le _ _

abbrev region : Mode → Submodule F.target.R r.sky
| .laurent => r.strat.sea F.T
| .disk => r.strat.pool F.T 0

theorem range : (r.taste m).range = r.region m := by
  cases m with
  | disk =>
    change (r.taste _).range = r.strat.pool F.T 0
    have e : (r.taste .disk).range = r.start.range := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact ⟨_, (r.opening _ x (F.disk_page.le x.prop)).symm⟩
      · rintro _ ⟨x,rfl⟩
        exact ⟨⟨x,F.box_le x.prop⟩,r.opening _ _ x.prop⟩
    rw [e]
    refine (r.sip_range Pegs.zero r.row.zero).trans ?_
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact r.out_initial x
    · simpa using r.out_covers .zero (a := 0) (by simp)
  | laurent =>
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨a,_,h⟩ := F.pages x.prop
      rw [r.tasting _ x a h]
      have k : (r.here a).range ≤ r.region .laurent := by
        rw [here,sip_range]
        rintro _ ⟨y,rfl⟩
        exact r.out_sea _ y
      exact k ⟨_,rfl⟩
    · refine iSup_le (fun b => ?_)
      let a := max (-b) 0
      have ha : 0 ≤ a := le_max_right ..
      have k : r.strat.pool F.T (-a) ≤ (r.here a).range := by
        rw [here,sip_range]
        exact r.out_covers _ (F.pole_pin r.port.here ha)
      refine (r.strat.pool_anti F.T (neg_le.mp (le_max_left ..))).trans (k.trans ?_)
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨x,F.page_le (m := .laurent) ha x.prop⟩, r.tasting _ _ _ _⟩

variable {r} {s : F.Reader}

theorem Link.tasting (l : r.Link s) {x} (j k) :
    l.sent (r.taste m ⟨x,j⟩) = s.taste m ⟨x,k⟩ := by
  obtain ⟨a,ha,h⟩ := F.pages j
  rw [r.tasting _ _ a h,s.tasting _ _ a (F.page_widen l.sub (Mode.nn ha) h)]
  exact l.sipping _ _ _ _ (F.pole_widen l.sub (Mode.nn ha)) ..

variable (r)

abbrev initialGlob : F.homebase →ₗ[F.E.R] r.C.A :=
  (r.globe Pegs.zero).comp (Submodule.inclusion (F.W_here le_rfl))

theorem first (x) : r.stamp (r.initialGlob x) =
    (r.port.emb 0).f (rinse F.F r.cut 0 x).val :=
  r.applied_le Pegs.zero _ Away.zero Pegs.zero (by simp) x.prop

theorem taste_title (y) (h) :
    r.taste m ⟨F.title y,h⟩ =
      r.strat.emit F.T ((r.C.ev F.v).comp r.initialGlob) y := by
  revert h
  rw [F.title_more r.row.zero le_rfl]
  intro h
  rw [r.opening m _ ((plate_range r.row.zero).le ⟨_,rfl⟩)]
  refine (r.sip_plate Pegs.zero r.row.zero _ _).trans ?_
  exact (r.strat.emit_comp F.T (r.read Pegs.zero)
    (Submodule.inclusion (F.W_here le_rfl)) y).symm

end Reader

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
