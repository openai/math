module

public import OAI.NumberTheory.Langlands.Bose.Delete

/-! # Approximate path expansion of semantic reads -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology


variable {f g : Space → ℝ}

theorem Fan.exists_prof (h : IsAffSup f) : ∃ F : Fan Space, f = F.prof := by
  obtain ⟨ι, _, _, e, k⟩ := h.exists_iSup_aff
  exact ⟨⟨ι, e⟩, funext fun z => (k z).trans (Fan.prof_eq ⟨ι, e⟩ z).symm⟩

theorem Route.exists_prof (h : IsPL f) : ∃ C : Route, f = C.prof := by
  obtain ⟨_, _, hg, hk, rfl⟩ := h
  obtain ⟨F, rfl⟩ := Fan.exists_prof hg
  obtain ⟨G, rfl⟩ := Fan.exists_prof hk
  let C : Route := ⟨G.I, fun i => F.move (-G.e i)⟩
  refine ⟨C, ?_⟩
  ext z
  obtain ⟨j, e⟩ := G.exists_index z
  refine le_antisymm ((C.le_iff).mpr ?_) ((C.prof_le j z).trans ?_)
  · intro i
    simp [C, sub_eq_add_neg]
    linarith [Fan.le_prof (G.mem i) z]
  · simp [C, e, sub_eq_add_neg]

private theorem lower (F : Fan Space) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Clause Space, c.Steep ∧ c.o.2 = F.prof 0 ∧ c.profile ≤ F.prof ∧
      ∀ z, F.prof z - ε ≤ c.profile z := by
  obtain ⟨a, ha, eq⟩ := F.exists_eq 0
  obtain ⟨d, p, _⟩ := (F.move (0, -ε)).clause
  have e (z) : d.profile z = F.prof z - ε := by simp [p, aff, sub_eq_add_neg]
  let c : Clause Space := ⟨a, d.endpoints⟩
  rw [aff_zero] at eq
  refine ⟨c, ?_, eq.symm, ?_, ?_⟩
  · intro b hb
    have := d.le_profile hb 0
    rw [aff_zero, e, eq] at this
    exact this.trans_lt (sub_lt_self _ he)
  · refine fun z => Clause.profile_le (fun b hb => ?_)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Fan.le_prof ha z
    · exact (d.le_profile hb z).trans (by rw [e]; exact (sub_lt_self _ he).le)
  · intro z
    rw [← e]
    exact Clause.profile_le (fun _ h => c.le_profile (List.mem_cons_of_mem _ h) z)

theorem Mask.approx (h : IsPL f) {ε : ℝ} (he : 0 < ε) :
    ∃ m : Mask Space, m.Valid ∧ m.profile 0 < f 0 ∧ m.profile ≤ f ∧
      ∀ z, f z - ε ≤ m.profile z := by
  obtain ⟨C, rfl⟩ := Route.exists_prof h
  suffices ∀ t : Finset C.I, ∃ m : Mask Space, m.Valid ∧ m.profile 0 < C.prof 0 ∧
      (∀ i ∈ t, m.profile ≤ (C.f i).prof) ∧ ∀ z, C.prof z - ε ≤ m.profile z by
    obtain ⟨m, v, l, g, k⟩ := this Finset.univ
    exact ⟨m, v, l, fun z => C.le_iff.mpr fun i => g i (Finset.mem_univ _) z, k⟩
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨i, e⟩ := C.exists_eq 0
    obtain ⟨c, p, _⟩ := ((C.f i).move (0, -ε)).clause
    have eq (z) : (base c).profile z = (C.f i).prof z - ε := by
      simp [p, aff, sub_eq_add_neg]
    exact ⟨base c, valid_base _, by rw [eq, e]; exact sub_lt_self _ he, by simp,
      fun z => by rw [eq]; exact sub_le_sub (C.prof_le i z) le_rfl⟩
  | @insert i t _ ih =>
    obtain ⟨m, v, l, g, k⟩ := ih
    obtain ⟨c, s, e, g', k'⟩ := lower (C.f i) he
    have w : (m.clip c).Valid := valid_clip.mpr ⟨v, by rw [e]; exact l.trans_le (C.prof_le i 0), s⟩
    refine ⟨m.clip c, w, by rwa [clip_zero w], ?_, ?_⟩
    · intro j hj z
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (min_le_right ..).trans (g' z)
      · exact (min_le_left ..).trans (g j hj z)
    · exact fun z => le_min (k z) ((sub_le_sub (C.prof_le i z) le_rfl).trans (k' z))

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A} {y : A}

theorem Read.expand (hd : σ.Euclidean)
    (h : Read σ s x y f) {ε : ℝ} (he : 0 < ε) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (t : Back Space K B)
      (w : Sheet Space B) (φ : A →ₐ[K] B),
      Step σ s x t w φ ∧
      ∃ C : Route, C.Has σ t w (φ y) ∧ ∀ z, f z - ε ≤ C.prof z := by
  obtain ⟨m, v, l, g, k⟩ := Mask.approx h.pl he
  obtain ⟨B, _, _, t, w, φ, push, pull, p⟩ := m.unpack σ s x y
  exact ⟨B, inferInstance, inferInstance, t, w, φ, ⟨push, pull.drop (h.free m v l g) (Mask.del hd v)⟩,
    m.route, p, by simpa using k⟩

theorem Read.expand_many (hd : σ.Euclidean)
    {ι : Type} {y : ι → A} {f : ι → Space → ℝ}
    (h : ∀ i, Read σ s x (y i) (f i)) {ε : ℝ} (he : 0 < ε) (u : Finset ι) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (t : Back Space K B)
      (w : Sheet Space B) (φ : A →ₐ[K] B),
      Step σ s x t w φ ∧
      ∀ i ∈ u, ∃ C : Route, C.Has σ t w (φ (y i)) ∧ ∀ z, f i z - ε ≤ C.prof z := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨A, inferInstance, inferInstance, s, x, _, Step.refl, by simp⟩
  | @insert i u _ ih =>
    obtain ⟨B, _, _, t, w, φ, k, p⟩ := ih
    obtain ⟨D, _, _, v, z, ψ, k', q⟩ := Read.expand hd (k.push.read (h i)) he
    refine ⟨D, inferInstance, inferInstance, v, z, _, k.trans k', fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact q
    obtain ⟨C, hc, hf⟩ := p _ hj
    exact ⟨C, k'.push.has hc, hf⟩

namespace Read

variable (hd : σ.Euclidean)
include hd

theorem max (h : Read σ s x y f) (k : Read σ s x y g) :
    Read σ s x y (f ⊔ g) := by
  apply limit (h.pl.max k.pl)
  intro ε he
  obtain ⟨_, _, _, _, _, _, p, C, hc, hf⟩ := h.expand hd he
  obtain ⟨_, _, _, _, _, _, p', D, hD, hg⟩ := (p.push.read k).expand hd he
  refine (p.trans p').pull.read (((p'.push.has hc).pair hd hD).mono
    ((h.pl.max k.pl).sub (.const ε)) (fun z => ?_))
  rw [sup_sub]
  exact sup_le_sup (hf _) (hg _)

theorem add (h : Read σ s x y f) {y'} (k : Read σ s x y' g) :
    Read σ s x (y+y') (f ⊓ g) := by
  apply limit (h.pl.min k.pl)
  intro ε he
  obtain ⟨_, _, _, _, _, _, p, C, hc, hf⟩ := h.expand hd he
  obtain ⟨_, _, _, _, _, _, p', D, hD, hg⟩ := (p.push.read k).expand hd he
  apply (p.trans p').pull.read
  rw [map_add]
  refine (((p'.push.has hc).add hD).read hd).mono
    ((h.pl.min k.pl).sub (.const ε)) (fun z => ?_)
  rw [Route.prof_add, inf_sub]
  exact inf_le_inf (hf _) (hg _)

theorem neg (h : Read σ s x y f) : Read σ s x (-y) f := by
  apply limit h.pl
  intro ε he
  obtain ⟨_, _, _, _, _, _, p, C, hc, hf⟩ := h.expand hd he
  apply p.pull.read
  rw [map_neg]
  exact (hc.neg.read hd).mono (h.pl.sub (.const ε)) hf

theorem zero (hf : IsPL f) : Read σ s x 0 f := by
  obtain ⟨C, rfl⟩ := Route.exists_prof hf
  exact Route.Has.zero.read hd

theorem scalar (hf : IsPL f) (c : K)
    (hc : σ.τ.charge c ≤ ↑(-(f 0)/σ.b)) :
    Read σ s x (algebraMap K A c) f := by
  obtain ⟨C, rfl⟩ := Route.exists_prof hf
  obtain ⟨i, e⟩ := C.exists_eq 0
  have cov : Covers σ s x (algebraMap K A c) (C.f i) := by
    intro a ha
    apply Taps.scalar (hc.trans _)
    apply WithBot.coe_le_coe.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (by rw [e]; exact Fan.fee_le ha)) σ.pos.le
  exact (cov.read hd).mono C.pl (C.prof_le i)

theorem smul (h : Read σ s x y f) (c : K) (d : ℝ)
    (hc : σ.τ.charge c ≤ ↑(-d/σ.b)) :
    Read σ s x (c • y) (fun z => f z + d) := by
  apply limit (h.pl.add (.const d))
  intro ε he
  obtain ⟨B, _, _, t, w, φ, p, C, ⟨u, e, k⟩, hf⟩ := h.expand hd he
  let D : Route := ⟨C.I, fun i => (C.f i).move (0, d)⟩
  apply p.pull.read
  have cv : D.Has σ t w (φ (c • y)) := by
    refine ⟨fun i => c • u i, ?_, ?_⟩
    · change ∑ i, c • u i = _
      rw [← Finset.smul_sum, e, map_smul]
    · intro i a ha
      obtain ⟨b, hb, rfl⟩ := Fan.mem_move.mp ha
      rw [show b+(0, d) = (b.1, b.2+d) by ext <;> simp]
      exact (k i _ hb).smul hc
  refine (cv.read hd).mono ((h.pl.add (.const d)).sub (.const ε)) (fun z => D.le_iff.mpr ?_)
  intro i
  simp [D, aff]
  linarith [(hf z).trans (C.prof_le i z)]

end Read
end OAI.NumberTheory.Langlands.Bose
