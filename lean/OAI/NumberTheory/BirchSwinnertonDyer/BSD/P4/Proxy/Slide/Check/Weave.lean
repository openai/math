module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Accurate.Alignment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Coupled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check

open Masks Interp Interp.Propagation BSD.Common Filter
open CategoryTheory
open scoped BSD.Common.Analytic

open BSD.P2

section

variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  {p : Param} {P : Package S U u} {σ : Emb} {n : ℕ+} {k : ℕ}
  {α J : Type} {Q : Pencil} {b : ℚ} {τ : Emb}
  {z : α → ℂ} {E : α → Table Q b J} {s : α → Set J}
  {bad : Set (S.Index n)} {c : S.Index n → (P.back σ).scene.D → ℂ}
  {i j : ι} {zi : (U i).Index n → ℂ} {zj : (U j).Index n → ℂ}

local notation "Scol" => S.Col n p.w k
local notation "C" => Backdrop.scene (P.back σ)

local notation "Bcol" => Col Q b k
local notation "Bm" => Beam τ k p.ρ p.η p.q p.L z E

private lemma rate_upper (k : ℕ) : Real.exp k ≤ e k 2 :=
  Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- All compositions of a beam with calibrated probes. -/
private def system (hi : Accurate p P σ bad c zi) (F : Bm s) :
    Setpiece p P σ badᶜ k F.I Bcol where
  allowed g M := ∃ f, Calibrated p P σ bad c g f ∧ M = F.mat ∘ f
  lift := by rintro g M ⟨f, h, _⟩; exact h.lift
  hol := by
    rintro g _ ⟨f, h, rfl⟩ v j d s plot x hx _
    exact (F.hol v j _).comp (h.hol d s plot x hx)
  upper := by
    rintro g _ ⟨f, h, rfl⟩ x hx v
    exact (F.upper _ (h.bound x hx) v).trans
      (mul_le_mul_of_nonneg_right (rate_upper k) (norm_nonneg _))
  lower := by
    rintro g _ ⟨f, h, rfl⟩ x hx v
    exact (F.lower _ (h.bound x hx) v).trans
      (mul_le_mul_of_nonneg_right (rate_upper k) (norm_nonneg _))
  sources a := by
    obtain ⟨g, f, h, t⟩ := hi.sources a
    exact ⟨g, _, ⟨f, h, rfl⟩, t⟩
  align := by
    rintro g g' _ _ ⟨f, h, rfl⟩ ⟨f', h', rfl⟩ l hl a t t' keep x _
    exact congrArg F.mat ((h.eqn l hl a t keep x).trans
      (h'.eqn [] (by simpa using radius_nonneg p P) a t' keep x).symm)

private lemma beam_card (h : 0 ≤ p.ρ) (F : Bm s) :
    (Fintype.card F.I : ℝ) ≤ Fintype.card Bcol := by
  have hinj : Function.Injective (F.mat 0) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    simpa [hx] using F.lower 0 (by simpa) x
  exact_mod_cast (by simpa using LinearMap.finrank_le_finrank_of_injective hinj :
    Fintype.card F.I ≤ Fintype.card Bcol)

private lemma few_card (Q : Pencil) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, 1 + (Fintype.card (Col Q b m.factorial) : ℝ) ≤ e m.factorial t := by
  have lim := (Real.tendsto_exp_div_pow_atTop 1).comp (factorial_real_top.atTop_mul_const' ht)
  filter_upwards [lim.eventually (eventually_ge_atTop (((b:ℝ)+1)/t)),
    factorial_real_top.eventually (eventually_ge_atTop (1 + (Q.deg : ℝ)))] with m hm big
  have hk : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  change (1 : ℝ) + Q.deg ≤ m.factorial at big
  change _ ≤ e m.factorial t / (m.factorial * t)^1 at hm
  rw [pow_one, mul_comm _ t, le_div_iff₀ (by positivity), ← mul_assoc,
    div_mul_cancel₀ _ ht.ne'] at hm
  exact (add_le_add le_rfl (Q.card_hMon_power_upper hb.le _)).trans (by linarith only [big, hm])

private lemma positive_card (Q : Pencil) (b : ℚ) (k : ℕ) :
    (0:ℝ) < Fintype.card (Col Q b k) := by
  exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Col Q b k))

private def share (F : Bm s) : ℝ :=
  1 - (Fintype.card F.I : ℝ)/Fintype.card Bcol + 2*p.η

variable {ε : ℝ}

/-- One of two complementary bit tests. -/
private lemma block (r : Ready p P σ n k)
    (light : Light p bad)
    (hi : Accurate p P σ bad c zi) (hj : Accurate p P σ bad c zj)
    (hi' : Available p P σ n k ((P.back σ).dest i) (P.dst σ i))
    (hj' : Available p P σ n k ((P.back σ).dest j) (P.dst σ j))
    (hε : 0 < ε)
    (Vi Vj : Submodule ℂ (Scol → ℂ))
    (di : DimGE Vi (1-ε/2)) (dj : DimGE Vj (1-ε/2))
    (fi : Funded p P σ i Vi) (fj : Funded p P σ j Vj)
    (few : 1 + (Fintype.card Bcol : ℝ) ≤ e k 1)
    (ui : (U i).Index n → α) (uj : (U j).Index n → α)
    (ei : ∀ a, z (ui a) = zi a) (ej : ∀ a, z (uj a) = zj a)
    (F : Bm s) :
    ((U i).table S n p.w).Block ((U j).table S n p.w)
      σ τ (E ∘ ui) (E ∘ uj) (s ∘ ui) (s ∘ uj) p.L p.r (1+p.η) k ε (share F) := by
  have full : 1-p.η ≤ mass badᶜ := by
    rw [Package.mass_compl]
    exact sub_le_sub_left ((div_le_iff₀ (by exact_mod_cast T.deg_pos n)).mpr light) _
  have ab := beam_card r.valid.ρ.le F
  obtain ⟨W, dim, loc⟩ := (system hi F).localize r (by linarith only [ab, few]) full ab
    (positive_card Q b k)
  refine ⟨W ⊓ (cols Bcol Vi ⊓ cols Bcol Vj), ?_, fun x hx hx1 => ?_⟩
  · exact dim_meet dim (dim_meet (cols_dim di) (cols_dim dj) le_rfl)
      (by unfold share; exact le_of_eq (by ring))
  · have go (l : ι) (av : Available p P σ n k ((P.back σ).dest l) (P.dst σ l))
        (V : Submodule ℂ (Scol → ℂ)) (fund : Funded p P σ l V) (hxv : x ∈ cols Bcol V)
        (zl : (U l).Index n → ℂ) (hl : Accurate p P σ bad c zl)
        (u : (U l).Index n → α) (el : ∀ a, z (u a) = zl a) :
        ((U l).table S n p.w).Blocked σ τ (E ∘ u) (s ∘ u) p.L p.r (1+p.η) k ε x := by
      intro a
      obtain ⟨g, f, h, t, e⟩ := hl a
      obtain ⟨v, -, hv, approx⟩ := loc x hx.1 hx1 av a g _ ⟨f, h, rfl⟩ t
      exact fund.pair_beam r.valid r.hk a F few x hxv h (u a) ((el a).trans e)
        (fun w hw => ⟨v w, hv _ hw, approx _ hw⟩) hε
    exact ⟨go i hi' Vi fi hx.2.1 zi hi ui ei, go j hj' Vj fj hx.2.2 zj hj uj ej⟩

theorem move (hp : p.Valid P.K) {ξ} (pad : Margin p ξ) (light : Light p bad)
    (hi : Accurate p P σ bad c zi) (hj : Accurate p P σ bad c zj)
    {d cost : ℝ} (margin : 1/p.r + 1/(1+p.η) + d/p.L < 1) (room : 16*p.η ≤ cost)
    (marker : Markable τ p.ρ p.η p.q p.L z E s)
    (ui : (U i).Index n → α) (uj : (U j).Index n → α)
    (ei : ∀ a, z (ui a) = zi a) (ej : ∀ a, z (uj a) = zj a) :
    ((U i).table S n p.w).Moves ((U j).table S n p.w) atTop σ τ
      (E ∘ ui) (E ∘ uj) (s ∘ ui) (s ∘ uj) d cost := by
  refine ⟨p.L, by linarith only [hp.L], p.r, one_pos.trans_le hp.r,
    1+p.η, add_pos one_pos hp.η, margin, fun ε hε => ?_⟩
  filter_upwards [ready p P σ n hp pad, available_dst p P σ n hp i, available_dst p P σ n hp j,
    funded (σ := σ) hp n i (half_pos hε), funded (σ := σ) hp n j (half_pos hε),
    few_card Q marker.1 one_pos,
    marker.2] with m r ai aj fi fj few pair
  obtain ⟨r⟩ := r
  obtain ⟨Vi, di, fi⟩ := fi
  obtain ⟨Vj, dj, fj⟩ := fj
  obtain ⟨F, G, h⟩ := pair
  refine ⟨share F, share G, ?_,
    block r light hi hj ai aj hε Vi Vj di dj fi fj few ui uj ei ej F,
    block r light hi hj ai aj hε Vi Vj di dj fi fj few ui uj ei ej G⟩
  have h' := (le_div_iff₀ (positive_card ..)).mpr h
  rw [add_div] at h'
  unfold share
  linarith only [h', room, hp.η]

end

variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  (P : Package S U u) (σ : Emb) {n : ℕ+}
  {i j : ι} {zi : (U i).Index n → ℂ} {zj : (U j).Index n → ℂ}
  {bad : Set (S.Index n)} {c : S.Index n → (P.back σ).scene.D → ℂ}

theorem moving_impl (N M : ℕ) :
    let p := choose N M
    p.Valid P.K → Light p bad →
    Accurate p P σ bad c zi →
    Accurate p P σ bad c zj →
    ∀ {d cost : ℝ}, 1/p.r + 1/(1+p.η) + d/p.L < 1 → 16*p.η ≤ cost →
    ((U i).table S n p.w).Slides ((U j).table S n p.w) σ zi zj N d cost := by
  intro p hp light hi hj d cost margin room Q b J α z E s τ marker
  -- For two-scale use, match the outer (M) peak parameter if eligible.
  by_cases h : Margin p (extra M)
  · exact move hp h light hi hj margin room marker
  · exact move hp ⟨hp.η, le_rfl, hp.gain⟩ light hi hj margin room marker

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
