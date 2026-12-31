module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Panel.PairWindow
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.BlochKato.GCC.Orbit

/-! Two patching steps.

* Compatible approximations up to arbitrarily fine (not necessarily directed)
  windows on G suffice for exact alignment.
* Alignment after a sufficiently varied family of quadratic extensions
  of the base implies alignment.
 -/

set_option autoImplicit false
open Topology TopologicalSpace Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

private lemma Roof.hit (G : Roof Γ) (s : Set (Subgroup Γ)) (h : ∀ U ∈ s, U.index = 2)
    {g : G} {W : Set G} (hw : W ∈ 𝓝 g) :
    ∀ᶠ U : s in cofinite, ∃ x ∈ W, G.π x ∈ U.val := by
  obtain ⟨D, sub, op, hg⟩ := mem_nhds_iff.mp hw
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : G => {x | x * y ∈ D})
    (fun _ => op.preimage (continuous_id.mul continuous_const))
    (fun x _ => Set.mem_iUnion.mpr ⟨x⁻¹ * g, by simpa⟩)
  let B := {U : s | ¬∃ x ∈ W, G.π x ∈ U.val}
  let code (U : B) : Set (↥t) := {y | G.π y ∈ U.val.val}
  have test (U : B) (x : G) (y : ↥t) (xy : x * y.val ∈ D) :
      G.π x ∈ U.val.val ↔ y ∉ code U := by
    have ne : ¬ (G.π x ∈ U.val.val ↔ y ∈ code U) := by
      intro e
      exact U.2 ⟨_, sub xy, by
        rw [map_mul]
        exact (Subgroup.mul_mem_iff_of_index_two (h _ U.val.2)).mpr e⟩
    tauto
  apply mem_cofinite.mpr
  change B.Finite
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro U V e
  apply Subtype.ext
  apply Subtype.ext
  ext γ
  obtain ⟨x, rfl⟩ := G.surjective γ
  obtain ⟨y, hy, xy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  rw [test U x ⟨y, hy⟩ xy, test V x ⟨y, hy⟩ xy, e]

end OAI.NumberTheory.Langlands.BlochKato.GCC

/-! ## Ultralimit -/

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Ultra

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {ι : Type*} (l : Ultrafilter ι) (S : ι → Subgroup A)

private def points : Subgroup A where
  carrier := {x | ∃ f : ι → A, Tendsto f l (𝓝 x) ∧ ∀ᶠ i in l, f i ∈ S i}
  mul_mem' := by
    rintro _ _ ⟨_, tx, ex⟩ ⟨_, ty, ey⟩
    exact ⟨_, tx.mul ty, (ex.and ey).mono fun i e => (S i).mul_mem e.1 e.2⟩
  one_mem' := ⟨_, tendsto_const_nhds, Eventually.of_forall fun i => (S i).one_mem⟩
  inv_mem' := by
    rintro _ ⟨_, tx, ex⟩
    exact ⟨_, tx.inv, ex.mono fun i => (S i).inv_mem⟩

variable [CompactSpace A]
variable {B : Type} [Group B] [TopologicalSpace B] [CompactSpace B] [T2Space B]

private lemma iso (p : A →* B) (cp : Continuous p)
    (hit : ∀ b W, W ∈ 𝓝 b → ∀ᶠ i in l, ∃ x ∈ S i, p x ∈ W)
    (inj : ∀ x ∈ (points l S).topologicalClosure, p x = 1 → x = 1) :
    ∃ e : (points l S).topologicalClosure ≃ₜ* B, ∀ x, e x = p x := by
  let H := (points l S).topologicalClosure
  let q := p.comp H.subtype
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_topologicalClosure _).isCompact
  have cq : Continuous q := cp.comp continuous_subtype_val
  have iq : Function.Injective q := by
    rw [← q.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    exact fun x h => Subtype.ext (inj x x.2 h)
  have sq : Function.Surjective q := by
    intro b
    change b ∈ Set.range q
    by_contra hb
    obtain ⟨W, hw, cw, sub⟩ := exists_mem_nhds_isClosed_subset
      ((isCompact_range cq).isClosed.isOpen_compl.mem_nhds hb)
    obtain ⟨f, hf⟩ := (hit b _ hw).choice
    let x := (l.map f).lim
    have t : Tendsto f l (𝓝 x) := (l.map f).le_nhds_lim
    have hx : x ∈ H := (points l S).le_topologicalClosure ⟨_, t, hf.mono fun _ h => h.1⟩
    have : p x ∈ W := cw.mem_of_tendsto ((cp.tendsto x).comp t) (hf.mono fun _ h => h.2)
    exact sub this ⟨⟨x, hx⟩, rfl⟩
  let e := MulEquiv.ofBijective q ⟨iq, sq⟩
  have ce : Continuous e.toEquiv := cq
  exact ⟨⟨e, ce, ce.homeoOfEquivCompactToT2.symm.continuous⟩, fun _ => rfl⟩

end Ultra

open Ultra
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
variable {G P : Roof Γ} {r : G → P → Prop}

private lemma limit_iso {ι : Type*} (l : Ultrafilter ι) (S : ι → Subgroup (G × P))
    (closed : IsClosed {x : G × P | r x.1 x.2})
    (one : ∀ g p, r g p → (g = 1 ↔ p = 1))
    (left : ∀ g W, W ∈ 𝓝 g → ∀ᶠ i in l, ∃ x ∈ S i, x.1 ∈ W)
    (right : ∀ p W, W ∈ 𝓝 p → ∀ᶠ i in l, ∃ x ∈ S i, x.2 ∈ W)
    (lim : ∀ x : G × P, ∀ f, Tendsto f l (𝓝 x) → (∀ᶠ i in l, f i ∈ S i) → r x.1 x.2) :
    ∃ e : G ≃ₜ* P, ∀ g, r g (e g) := by
  have sub : ((points l S).topologicalClosure : Set (G × P)) ⊆ {x | r x.1 x.2} := by
    apply closure_minimal _ closed
    rintro x ⟨f, t, h⟩
    exact lim x f t h
  obtain ⟨a, ha⟩ := iso l S (MonoidHom.fst ..) continuous_fst left
    (fun x hx e => Prod.ext e ((one _ _ (sub hx)).mp e))
  obtain ⟨b, hb⟩ := iso l S (MonoidHom.snd ..) continuous_snd right
    (fun x hx e => Prod.ext ((one _ _ (sub hx)).mpr e) e)
  refine ⟨a.symm.trans b, fun g => ?_⟩
  obtain ⟨x, rfl⟩ := a.surjective g
  change r _ (b (a.symm (a x)))
  rw [a.symm_apply_apply, ha, hb]
  exact sub x.2

end OAI.NumberTheory.Langlands.BlochKato.GCC

/-! ## Patching -/

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

variable {G P : Roof Γ} {r : G → P → Prop}

namespace Paired

private lemma approx (h : Paired G P r) (w : Panel G) (u : Panel P)
    (a : Aligned w.K u.K (w.image u r)) :
    ∃ S : Subgroup (G × P), (∀ g, ∃ p, (g, p) ∈ S) ∧ (∀ p, ∃ g, (g, p) ∈ S) ∧
      ∀ g p, (g, p) ∈ S → ∃ g', r g' p ∧ w.f g' = w.f g := by
  obtain ⟨e, he, ha⟩ := a
  let f : G × P →* u.K := (e.toMonoidHom.comp w.f).comp (MonoidHom.fst ..)
  refine ⟨f.eqLocus (u.f.comp (MonoidHom.snd ..)), ?_, ?_, ?_⟩
  · intro g
    obtain ⟨p, hp⟩ := u.surjective (e (w.f g))
    exact ⟨p, hp.symm⟩
  · intro p
    obtain ⟨g, hg⟩ := (e.surjective.comp w.surjective) (u.f p)
    exact ⟨g, hg⟩
  intro g p eq
  change e (w.f g) = u.f p at eq
  obtain ⟨x, hx⟩ := h.right p
  obtain ⟨c, hc, ec⟩ := ha _ _ ⟨_, _, hx, rfl, rfl⟩
  obtain ⟨d, hd⟩ := (e.surjective.comp w.surjective) c
  change e (w.f d) = c at hd
  have : G.π d = 1 := by rw [← w.π_f, ← he, hd, hc]
  refine ⟨_, h.symm.conj_right hx this, e.injective ?_⟩
  rw [eq, ec]
  simp only [map_mul, map_inv, hd]

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]

public lemma patch_window (h : Paired G P r)
    (ha : ∀ X : URep G, ∃ (w : Panel G) (u : Panel P),
      w.f.ker ≤ X.ρ.ker ∧ Aligned w.K u.K (w.image u r)) :
    Aligned G P r := by
  let ι := {D | D ∈ 𝓝 (1 : G)}
  have st (D : ι) : ∃ S : Subgroup (G × P), (∀ g, ∃ p, (g, p) ∈ S) ∧ (∀ p, ∃ g, (g, p) ∈ S) ∧
      ∀ x : G × P, x ∈ S → ∃ d ∈ D.val, r (d * x.1) x.2 := by
    obtain ⟨X, hx⟩ := Panel.small D.2
    obtain ⟨w, u, le, a⟩ := ha X
    obtain ⟨S, l, r', hs⟩ := h.approx w u a
    refine ⟨S, l, r', fun x hx' => ?_⟩
    obtain ⟨g, hr, eq⟩ := hs _ _ hx'
    have : g * x.1⁻¹ ∈ w.f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, eq, mul_inv_cancel]
    exact ⟨_, hx (le this), by simpa⟩
  choose S left right hs using st
  have : Nonempty (↥ι) := ⟨⟨_, univ_mem⟩⟩
  have : IsCodirectedOrder (↥ι) := ⟨fun x y =>
    ⟨⟨_, inter_mem x.2 y.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
  apply h.aligned_iff.mpr
  apply limit_iso (Ultrafilter.of (atBot (α := ↥ι))) S h.closed h.one_iff
  · intro g W hw
    exact Eventually.of_forall fun i => by
      obtain ⟨p, hp⟩ := left i g
      exact ⟨_, hp, mem_of_mem_nhds hw⟩
  · intro p W hw
    exact Eventually.of_forall fun i => by
      obtain ⟨g, hg⟩ := right i p
      exact ⟨_, hg, mem_of_mem_nhds hw⟩
  intro x f t hf
  obtain ⟨d, hd⟩ := (hf.mono (fun i => hs i (f i))).choice
  have td : Tendsto d (Ultrafilter.of (atBot (α := ↥ι))) (𝓝 1) := by
    intro V hv
    have hi : ∀ᶠ i : ι in Ultrafilter.of (atBot (α := ↥ι)), i ≤ ⟨V, hv⟩ :=
      Ultrafilter.of_le _ (eventually_le_atBot _)
    exact (hi.and hd).mono (fun _ e => e.1 e.2.1)
  rw [nhds_prod_eq] at t
  have t' := (td.mul t.fst).prodMk_nhds t.snd
  rw [one_mul] at t'
  exact h.closed.mem_of_tendsto t' (hd.mono fun _ e => e.2)

public lemma patch_sub (h : Paired G P r)
    (s : Set (Subgroup Γ)) (inf : s.Infinite)
    (idx : ∀ U ∈ s, U.index = 2)
    (ha : ∀ U ∈ s, ∃ hu, Aligned (G.sub U hu) (P.sub U hu) (fun g p => r g.val p.val)) :
    Aligned G P r := by
  have st (U : s) : ∃ S : Subgroup (G × P),
      (∀ g, G.π g ∈ U.val → ∃ p, (g, p) ∈ S) ∧
      (∀ p, P.π p ∈ U.val → ∃ g, (g, p) ∈ S) ∧
      ∀ x ∈ S, r x.1 x.2 := by
    obtain ⟨hu, a⟩ := ha U.val U.2
    have : CompactSpace U.val := isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_of_isOpen _ hu).isCompact
    obtain ⟨e, he⟩ := (h.sub hu).aligned_iff.mp a
    let f : (G.sub U.val hu) →* G × P :=
      (G.tab _).subtype.prod ((P.tab _).subtype.comp e.toMonoidHom)
    refine ⟨f.range, fun g hg => ⟨_, ⟨⟨g, hg⟩, rfl⟩⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx⟩ := e.surjective ⟨p, hp⟩
      exact ⟨_, x, Prod.ext rfl (congrArg Subtype.val hx)⟩
    · rintro _ ⟨x, rfl⟩
      exact he x
  choose S left right hs using st
  have := inf.to_subtype
  apply h.aligned_iff.mpr
  apply limit_iso (Ultrafilter.of cofinite) S h.closed h.one_iff
  · intro g W hw
    apply Ultrafilter.of_le
    exact (G.hit s idx hw).mono fun U hx => by
      obtain ⟨x, hx, e⟩ := hx
      obtain ⟨p, hp⟩ := left U x e
      exact ⟨_, hp, hx⟩
  · intro p W hw
    apply Ultrafilter.of_le
    exact (P.hit s idx hw).mono fun U hx => by
      obtain ⟨x, hx, e⟩ := hx
      obtain ⟨g, hg⟩ := right U x e
      exact ⟨_, hg, hx⟩
  · intro x f t hf
    exact h.closed.mem_of_tendsto t (hf.mono fun i => hs i _)

end Paired

end OAI.NumberTheory.Langlands.BlochKato.GCC
