module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Grain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Scroll

/-!
# Store and count sky books over the rational field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter Stage Topology MPoly MvPolynomial

variable {μ : Type} [Finite μ]

open Classical in
def store (l h : μ → ℝ) (n : ℕ) (s : Finset K) : Finset (Poly μ) :=
  (Fintype.piFinset (fun _ : grid l h n => s)).map ⟨scroll _, scroll_injective Subtype.val_injective⟩

variable {l h : μ → ℝ} {n : ℕ} {s : Finset K} {f : Poly μ}

lemma card_store : (store l h n s).card = s.card ^ (grid l h n).card := by
  classical
  rw [store, Finset.card_map, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe]

lemma mem_store : f ∈ store l h n s ↔ rectAt n l h f ∧ ∀ e ∈ grid l h n, f.coeff e ∈ s := by
  classical
  simp only [store, Finset.mem_map, Fintype.mem_piFinset, Function.Embedding.coeFn_mk,
    rectAt_iff_grid]
  constructor
  · rintro ⟨a,ha,rfl⟩
    constructor
    · intro e he
      obtain ⟨e,rfl⟩ := scroll_support he
      exact e.property
    · intro e he
      exact (scroll_coeff Subtype.val_injective a ⟨e,he⟩).symm ▸ ha ⟨e,he⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_, fun e => h₂ _ e.property, scroll_eq Subtype.val_injective
      (fun e he => ⟨⟨e,h₁ he⟩,rfl⟩) fun _ => rfl⟩

variable {w : ℝ} {u : Ultrafilter ℕ} {S : ℕ → Finset K}

lemma store_stock (hs : ∀ n, ∀ a ∈ S n, Grain n w 0 a) :
    pile u (fun n => store l h n (S n)) ⊆ ground (book u lowland (sky w) l h) := by
  intro z
  induction z using Germ.inductionOn with | _ z =>
  intro hz
  have hg : ∀ᶠ n in u, rectAt n l h (z n) ∧ ∀ e, Grain n w 0 ((z n).coeff e) := by
    filter_upwards [mem_pile.mp hz] with n hn
    obtain ⟨hr,hc⟩ := mem_store.mp hn
    refine ⟨hr, fun e => ?_⟩
    by_cases he : (z n).coeff e = 0
    · rw [he]; exact grain_zero
    exact hs n _ (hc _ (rectAt_iff_grid.mp hr (mem_support_iff.mpr he)))
  exact mem_book.mpr ⟨mem_over.mpr (hg.mono fun _ h e => (h.2 e).1),
    mem_bound'.mpr fun _ _ he => hg.mono fun _ h x e => ((h.2 e).mono he.le).2 x,
    mem_rect.mpr (hg.mono fun _ h => h.1)⟩

lemma store_cover (hu : (u : Filter ℕ) ≤ atTop) {r} (hr : 0 < r)
    (hs : ∀ n a, Grain n w r a → a ∈ S n) :
    ground (book u lowland (sky w) l h) ⊆ pile u (fun n => store l h n (S n)) := by
  intro z
  induction z using Germ.inductionOn
  intro hz
  rw [mem_pile]
  obtain ⟨hF,hp,ha⟩ := mem_book.mp hz
  filter_upwards [mem_over.mp hF, (mem_bound hu).mp hp r hr, mem_rect.mp ha]
    with n hF hp ha
  exact mem_store.mpr ⟨ha, fun e _ => hs n _ ⟨hF e, fun x => hp x e⟩⟩

def tally (l h : μ → ℝ) (n : ℕ) (v : ℝ) := ((grid l h n).card : ℝ) * (n.factorial * v)

variable (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma tally_limit (l h : μ → ℝ) (v : ℝ) :
    Tendsto (fun n => tally l h n v / wt (Nat.card μ) n) u (𝓝 (breadth l h * v)) := by
  refine (((grid_limit l h).mono_left hu).mul_const v).congr fun n => ?_
  rw [tally, wt, pow_succ]
  have := (fac_pos n).ne'
  field_simp

lemma store_lower (hf : Fits (book u lowland (sky w) l h)) :
    breadth l h * w ≤ Rate (book u lowland (sky w) l h) := by
  choose S hc hs using fun n => grain_stock n w
  refine Brim.le_price ?_ (store_stock hs) hf
  intro b hb
  filter_upwards [(tally_limit hu l h w).eventually (lt_mem_nhds hb)] with n hn
  rw [card_store, Nat.cast_pow, mul_comm _ b]
  apply (Real.exp_le_exp.mpr ((lt_div_iff₀ (wt_pos _ _)).mp hn).le).trans
  rw [tally, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (hc n) _

variable [Balance]

lemma store_ticket (hw : 0 ≤ w) {d : ℝ} (hd : breadth l h * w < d) :
    Ticket (Nat.card μ) (ground (book u lowland (sky w) l h)) d := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, 0 < r ∧ breadth l h * (r + (w + r + r * drift)) < d := by
    let f (r : ℝ) := breadth l h * (r + (w + r + r * drift))
    have hf : Continuous f := by unfold f; fun_prop
    have hd' : f 0 < d := by simpa [f]
    exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (hf.continuousWithinAt.eventually (gt_mem_nhds hd'))).exists
  choose S hc hs using fun n => grain_cover n hw hr
  refine ticket_of_card ⟨_, AddSubgroup.zero_mem _⟩ (store_cover hu hr hs) ?_
  filter_upwards [(tally_limit hu l h _).eventually (gt_mem_nhds he),
    (exp_late hr 3).filter_mono hu] with n hn hx
  rw [card_store, Nat.cast_pow, mul_comm _ d]
  apply le_trans _ (Real.exp_le_exp.mpr ((div_lt_iff₀ (wt_pos _ _)).mp hn).le)
  rw [tally, Real.exp_nat_mul, mul_add, Real.exp_add]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((hc n).trans
    (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)) _

lemma store_mass : Legal (book u lowland (sky w) l h) ∧
    rate lowland (book u lowland (sky w) l h) = breadth l h * max w 0 := by
  rcases le_or_gt 0 w with hw|hw
  · have hf := (store_ticket hu hw (lt_add_one (breadth l h * w))).small
    refine ⟨⟨tame_book,hf⟩,?_⟩
    rw [rate, lowland_d, Nat.cast_one, div_one, max_eq_left hw]
    exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ hd =>
      (store_ticket hu hw hd).price_le) (store_lower hu hf)
  · rw [dark hu (by rwa [sky_width]), max_eq_right hw.le, rate_bot, mul_zero]
    exact ⟨legal_bot,rfl⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
