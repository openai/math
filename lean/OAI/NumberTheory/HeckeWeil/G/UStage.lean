module
public import OAI.NumberTheory.HeckeWeil.G.UBare
public import OAI.NumberTheory.HeckeWeil.G.Restart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace Ultra

variable {P : Type} {ν : P → ℝ} {ι : Type 1} {U : Ultrafilter ι} [Free U]

section

variable {S : ι → Bare ν} {A : (bare U S).F}

lemma lim_charge (v : P) {x : ∀ i, (S i).X (A i)} {a : (bare U S).X A}
    {y : ∀ i, (S i).Y v (A i)} {b : (bare U S).Y v A}
    (hx : Lim x a.val) (hy : Lim y b) :
    Tendsto (fun i => charge ((S i).R v) (x i) (y i)) U
      (𝓝 (charge ((bare U S).R v) a b)) :=
  tendsto_charge_of_ray (fun i => ((S i).solar v).toIsSolar) ((bare U S).solar v).toIsSolar
    hx.size fun t _ => (lim_R_dil hx v t).dist hy

lemma lim_fee (s : Finset P)
    {x m : ∀ i, (S i).X (A i)} {a b : (bare U S).X A}
    {z : ∀ i v, (S i).Y v (A i)} {c : ∀ v, (bare U S).Y v A}
    (hx : Lim x a.val) (hm : Lim m b.val) (hz : ∀ v, Lim (fun i => z i v) (c v)) :
    Tendsto (fun i => (S i).fee s (x i) (m i) (z i)) U
      (𝓝 ((bare U S).fee s a b c)) :=
  tendsto_finsetSum s fun v _ => ((lim_charge v hx (hz v)).sub (hx.pair hm)).const_mul _

lemma testable_rep {m : (bare U S).X A} (hm : (bare U S).Testable m) :
    ∃ x : ∀ i, (S i).X (A i), Lim x m.val ∧ ∀ i, (S i).Testable (x i) := by
  induction hm with
  | anchor _ t => exact ⟨_, lim_anchor tendsto_const_nhds, fun _ => .anchor ..⟩
  | act g _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    cases g using gate_cases
    rename_i p g
    refine ⟨_, hx.gmove p g, fun i => ?_⟩
    unfold move
    split
    · exact .act _ (h i)
    · exact .zero
  | ten _ _ ih ik =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, hy, k⟩ := ik
    exact ⟨_, hx.gten hy, fun i => .ten (h i) (k i)⟩
  | stack I _ ih =>
    choose x hx h using ih
    exact ⟨_, lim_stack I hx, fun i => .stack I (fun j => h j i)⟩
  | mix I g _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    exact ⟨_, hx.gmix I g, fun i => .mix _ _ (h i)⟩

end

variable (U) (S : ι → Stage ν)
local notation "B" => bare U (fun i => Stage.toBare (S i))

/-- Templates with eventually bounded height (and tight ultralimit). -/
def quotes : Quotes B :=
  fun {A} a c => ∃ x : ∀ i, (S i).X (A i), Lim x a.val ∧ ∀ᶠ i in U, (S i).h (x i) ≤ ↑c

lemma quote_testable {A : (B).F} {m : (B).X A} (hm : (B).Testable m) :
    quotes U S m 0 := by
  obtain ⟨x, hx, h⟩ := testable_rep hm
  exact ⟨x, hx, .of_forall fun i => ((h i).height (S i).isHeight).le⟩

lemma feasible : Feasible (B).tests (quotes U S) where
  zero _ := quote_testable U S .zero
  ticks _ _ _ := quote_testable U S (.stack _ fun _ => .anchor ..)
  ten := by
    rintro _ _ _ _ _ _ ⟨x, hx, h⟩ ⟨y, hy, k⟩
    exact ⟨_, hx.gten hy, (h.and k).mono fun i p => by
      rw [Stage.h_ten, WithTop.coe_add]; exact add_le_add p.1 p.2⟩
  fee_le := by
    rintro _ _ _ ⟨x, hx, h⟩ s - _ _ ⟨hm, rfl⟩
    obtain ⟨y, hy, k⟩ := testable_rep hm
    exact le_of_tendsto (lim_fee s hx hy hy.gR) (h.mono fun i p =>
      (S i).feasible.fee_le p (Finset.empty_subset s) ⟨k i, rfl⟩)

variable [ResetAPI]

/-- Ultralimit stage (tight generic, full locals, reset height). -/
@[implicit_reducible] def stage : Stage ν :=
  (feasible U S).reset

lemma witnessed : Witnessed (stage U S).tests (stage U S).h :=
  (feasible U S).witnessed

lemma robust : Robust (stage U S) := (feasible U S).robust

variable {U S} {A : (stage U S).F} {x : ∀ i, (S i).X (A i)}
    {a : (stage U S).X A} {c : WithTop ℝ}

lemma stage_le (hx : Lim x a.val) (h : ∀ᶠ i in U, (S i).h (x i) ≤ c) :
    (stage U S).h a ≤ c :=
  (feasible U S).reset_le_wt fun _ e => ⟨x, hx, e ▸ h⟩

lemma stage_lower (hx : Lim x a.val) (h : c < (stage U S).h a) :
    ∀ᶠ i in U, c < (S i).h (x i) := by
  simp only [← not_le, Ultrafilter.eventually_not]
  exact fun he => h.not_ge (stage_le hx he)

lemma stage_le_lim (hx : Lim x a.val) {f : ι → WithTop ℝ}
    (hf : Tendsto f U (𝓝 c)) (h : ∀ᶠ i in U, (S i).h (x i) ≤ f i) :
    (stage U S).h a ≤ c := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ge_of_tendsto hf ?_
  filter_upwards [h, stage_lower hx hb] with _ h₁ h₂ using h₂.le.trans h₁

end OAI.NumberTheory.HeckeWeil.G.Ultra
