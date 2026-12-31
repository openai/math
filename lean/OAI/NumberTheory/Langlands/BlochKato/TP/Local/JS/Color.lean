module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Refinement by color preserves periodic vanishing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio

private lemma splice {D R : Type} [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] [Ring R] {F : Fabric R D} {v a b c : D}
    (ha : F.Monic {v} a) (hb : 0 ≤ b) (eq : c = a+b) (d : D) :
    ∃ (i : F.To {v,b} (d-a) {v,c} d) (j : F.To {v,c} d {v,a} d),
      ∀ x, j.map.cycles 0 x = 0 → ∃ u, i.map.cycles 0 u = x := by
  rw [Set.pair_comm v b, Set.pair_comm v c, Set.pair_comm v a]
  have bot : d-a-b = d-c := by rw [eq]; abel
  have hc : 0 ≤ c := eq ▸ add_nonneg ha.nonneg hb
  have i := F.insertTo {v} hb hc (sub_le_self d ha.nonneg) bot.le
  have j := F.insertTo {v} hc ha.nonneg le_rfl (bot ▸ sub_le_self _ hb)
  have s := DC.Short.ofSES (show SES i.map.f j.map.f from {
    inj := ha.insert_injective hb hc (sub_add_cancel ..) bot.ge i
    ex := F.exact_segment ha.nonneg rfl (Set.subset_insert ..) _ _
    surj := j.same_surj
  })
  refine ⟨i,j,fun x h => ?_⟩
  obtain ⟨u,hu,eq⟩ := s.lift x.2.1 (congrArg Subtype.val h)
  exact ⟨⟨u,hu,s.cycle hu (by rw [eq]; exact x.2.2)⟩,Subtype.ext eq⟩

namespace Scene
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} (s : Scene p F)

def Gone (z : DuoLight p) (e : Seam K) : Prop :=
  ∀ (he : s.zone e) {d}, s.wrap d → ∀ {t} (ht : 0 ≤ t), s.run he d ht z = 0

variable {s} {e f : Seam K} {z : DuoLight p} {t : ℝ} {q : ℕ}

lemma natural (he : s.zone e) (hf : s.zone f) (ht : 0 ≤ t)
    {d d' : Paint K} (le : d ≤ d')
    (i : F.To (s.window e t) d (s.window f t) d') (z : DuoLight p) :
    s.run hf d' ht z ∘ₗ i.map.cycles 0 = i.map.cycles 0 ∘ₗ s.run he d ht z :=
  s.couple.natural _ _ _ _ le i z

lemma gone_zero : s.Gone z 0 := by
  intro he d _ t ht
  have g : F.Guard (s.window 0 t) 0 := F.guard_mem (by simp [window,edge,u]) le_rfl
  apply LinearMap.ext
  intro x
  have h := g.zero le_rfl (add_zero d).le (s.run he d ht z x).val
  rw [F.up_self] at h
  exact Subtype.ext h

open LinearMap in
lemma Gone.add (runs : s.Runs) (per : z^q = z) (hq : 2 ≤ q)
    (he : s.zone e) (hf : s.zone f) (h : s.Gone z e) (k : s.Gone z f) :
    s.Gone z (e+f) := by
  intro hsum d hd t ht
  have m := runs.monic he ht
  obtain ⟨i,j,lift⟩ := splice m (runs.monic hf ht).nonneg
    (show s.u (e+f) = _ from map_add _ e f) d
  have iz : s.run hsum d ht z ∘ₗ i.map.cycles 0 = 0 := by
    rw [natural hf hsum ht (sub_le_self d m.nonneg), k hf (runs.sub hd e), comp_zero]
  have zj : j.map.cycles 0 ∘ₗ s.run hsum d ht z = 0 := by
    rw [← natural hsum he ht le_rfl, h he hd, zero_comp]
  have sqz : s.run hsum d ht z ^ 2 = 0 := by
    rw [sq,Module.End.mul_eq_comp]
    apply LinearMap.ext
    intro x
    obtain ⟨u,hu⟩ := lift (s.run hsum d ht z x) (LinearMap.congr_fun zj x)
    rw [comp_apply, ←hu]
    exact LinearMap.congr_fun iz u
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [← per,map_pow,pow_add,sqz,zero_mul]

lemma refine_color (runs : s.Runs) (per : z^q = z) (hq : 2 ≤ q) (he : s.zone e)
    (L : GField)
    (mono : ∀ {f}, s.zone f → f ≤ e → f ≠ 0 → ∀ σ, f.MonoHue L σ → s.Gone z f) :
    s.Gone z e := by
  classical
  have m (T : Finset L.G) : s.zone (∑ σ ∈ T, e.piece L σ) :=
    he.subedge (Finset.sum_nonneg fun σ _ => Seam.piece_nonneg he.nonneg L σ) <|
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun σ _ _ => Seam.piece_nonneg he.nonneg L σ)).trans_eq (e.sum_piece L)
  suffices ∀ T, s.Gone z (∑ σ ∈ T, e.piece L σ) by
    rw [← e.sum_piece L]
    exact this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact gone_zero
  | @insert σ T h ih =>
    rw [Finset.sum_insert h]
    refine Gone.add runs per hq (he.piece ..) (m T) ?_ ih
    by_cases hz : e.piece L σ = 0
    · rw [hz]; exact gone_zero
    exact mono (he.piece ..) (Seam.piece_le he.nonneg L σ) hz σ (e.monoHue_piece L σ)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
