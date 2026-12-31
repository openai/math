module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Spread
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Decoder

/-!
# Recovering Frobenius masks from triangle contact

We use two nearby lifts. Each row total and column total of triangle ranks
is tight; hence decoding by pairwise intersections is tight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet Set _root_.MeasureTheory _root_.Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {p : Nat.Primes} {S : RankPP Mat} {φ : G} {b : ℝ}

/-- At a large width; horizontal width one, vertical full depth b. -/
structure Screen (S : RankPP Mat) (p : Nat.Primes) (φ : G) (b : ℝ) where
  box : Set (Phase G p) → Set (Phase G p) → Cut S
  tri : Profile G → Cut S
  left : ∀ t, MeasurableSet t → ∃ c, Stroke (phaseMeasure G p) (box · t) c
  right : ∀ s, MeasurableSet s → ∃ c, Stroke (phaseMeasure G p) (box s) c
  base : Stroke (phaseMeasure G p) (box univ) b
  contact {s t f} : ContactZone φ f s t (logPrime p)⁻¹ b → box s t ≤ tri f

namespace Screen

variable (e : Screen S p φ b)

abbrev image (t) := e.box univ t

@[simp] lemma rk_full : (e.image univ).rk = b * logPrime p := by
  simpa using e.base.rk MeasurableSet.univ

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
local instance [T2Space G] : LocallyCompactSpace (Phase G p) := by
  have c : Continuous (fun z : TimeGroup G => z.1.toAdd) := by fun_prop
  have h : IsLocallyClosed (phaseSet G p) :=
    ⟨{z | z.1.toAdd < logPrime p}, {z | 0 ≤ z.1.toAdd},
      isOpen_lt c continuous_const, isClosed_le continuous_const c, inter_comm ..⟩
  exact h.locallyCompactSpace

variable [T2Space G] [SecondCountableTopology G]
variable {L R : Set G} {D : Decoder L R} {η}
variable (a : D.Arrays p φ (logPrime p)⁻¹ b η)

def hit (M : Set (D.ι × D.ι)) : Cut S :=
  mix Finset.univ (fun j => e.tri (a.col j)) (fun i => e.tri (a.row i)) M

lemma le_hit {M : Set (D.ι × D.ι)} {t} (ht : MeasurableSet t)
    (h : ∀ y ∈ t, ∀ i j,
      (phaseFrob φ y ∈ L → (i,j) ∈ D.mark) →
      (phaseFrob φ y ∈ R → (i,j) ∉ D.mark) → (i,j) ∈ M) :
    e.image t ≤ e.hit a M := by
  refine spread_pair e.left e.right MeasurableSet.univ ht (fun x _ y hy => ?_)
  obtain ⟨i,j,hl,hr,u,hu,v,hv,w⟩ := a.zone x y
  refine ⟨_,hu,_,hv,fun isub jsub hc hd => ?_⟩
  have z := w isub jsub hc hd
  exact le_trans (le_inf (e.contact z.1) (e.contact z.2))
    (le_mix _ (fun j => e.tri (a.col j)) (fun i => e.tri (a.row i)) _
      (Finset.mem_univ i) (Finset.mem_univ j) (h y hy i j hl hr))

lemma le_col : e.image univ ≤ Finset.univ.sup (fun j => e.tri (a.col j)) := by
  refine spread_pair e.left e.right MeasurableSet.univ MeasurableSet.univ (fun x _ y _ => ?_)
  obtain ⟨_,j,_,_,_,hu,_,hv,w⟩ := a.zone x y
  exact ⟨_,hu,_,hv,fun isub jsub hc hd =>
    le_trans (e.contact (w isub jsub hc hd).2)
      (Finset.le_sup (f := fun j => e.tri (a.col j)) (Finset.mem_univ j))⟩

lemma budget {δ}
    (hr : ∑ i, (e.tri (a.row i)).rk ≤ b * logPrime p + δ)
    (hc : ∑ i, (e.tri (a.col i)).rk ≤ b * logPrime p + δ) :
    (e.hit a D.mark).rk + (e.hit a D.markᶜ).rk ≤
      b * logPrime p + (1 + Fintype.card D.ι) * δ := by
  refine le_trans (mix_bound ..) ?_
  rw [Finset.card_univ, add_mul, one_mul, ← add_assoc]
  refine add_le_add hr (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sub_le_iff_le_add, add_comm]
  exact le_trans hc (add_le_add (e.rk_full.symm.trans_le (Cut.rk_mono (e.le_col a))) le_rfl)

lemma error {t} (ht : MeasurableSet t) {l r} (hl : MeasurableSet l) (hr : MeasurableSet r)
    (il : l ⊆ t) (fl : MapsTo (phaseFrob φ) l L) (fr : MapsTo (phaseFrob φ) r R)
    {ε} (h₁ : b * (phaseMeasure G p).real t < b * (phaseMeasure G p).real l + ε)
    (h₂ : b * (phaseMeasure G p).real tᶜ < b * (phaseMeasure G p).real r + ε)
    (pay : (e.hit a D.mark).rk + (e.hit a D.markᶜ).rk ≤ b * logPrime p + ε) :
    dist (e.image t) (e.hit a D.mark) < 4 * ε := by
  have lo : e.image l ≤ e.hit a D.mark :=
    e.le_hit a hl (fun _ hy _ _ h _ => h (fl hy))
  have hi : e.image r ≤ e.hit a D.markᶜ :=
    e.le_hit a hr (fun _ hy _ _ _ h => h (fr hy))
  have sub : e.image l ≤ e.image t := e.base.mono hl ht il
  have meet := Cut.rk_mono (le_inf sub lo)
  have high := Cut.rk_mono hi
  rw [Cut.dist_eq_gap, Cut.gap, Cut.gap, inf_comm (e.hit a D.mark)]
  have yy : b * logPrime p =
      b * (phaseMeasure G p).real t + b * (phaseMeasure G p).real tᶜ := by
    rw [measureReal_compl ht]
    simp only [phaseMeasure_real_univ]
    ring
  linarith [show (e.image l).rk = _ from e.base.rk hl,
    show (e.image r).rk = _ from e.base.rk hr,
    show (e.image t).rk = _ from e.base.rk ht]

omit [T2Space G] [SecondCountableTopology G] in
lemma hit_mem {P : Cut S → Prop} (zero : P ⊥) (join : ∀ {x y}, P x → P y → P (x ⊔ y))
    (meet : ∀ {x y}, P x → P y → P (x ⊓ y))
    (tri : ∀ f, P (e.tri f)) : P (e.hit a D.mark) := by
  classical
  have sup {f : D.ι → Cut S} (hf : ∀ i, P (f i)) (s : Finset D.ι) : P (s.sup f) := by
    induction s using Finset.induction_on with
    | empty => rwa [Finset.sup_empty]
    | insert _ _ _ ih => rw [Finset.sup_insert]; exact join (hf _) ih
  exact sup (fun _ => meet (tri _) (sup (fun _ => tri _) _)) _

variable {α : Type} {l : Filter α} (E : α → Screen S p φ b)

/-- Asymptotic triangle cost suffices to recover Frobenius phase patches
from any visible lattice containing the triangles. -/
lemma recover (hb : 0 < b)
    (cost : ∀ f : Profile G, f.Jordan → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l, ((E i).tri f).rk ≤ b * logPrime p * f.mass + δ)
    {P : Cut S → Prop} (zero : P ⊥) (join : ∀ {x y}, P x → P y → P (x ⊔ y))
    (meet : ∀ {x y}, P x → P y → P (x ⊓ y))
    (tri : ∀ i f, P ((E i).tri f))
    {A : Set G} (mA : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∃ x, P x ∧
      dist ((E i).image (phaseFrob φ ⁻¹' A)) x < ε := by
  let π := phaseFrob (p := p) φ
  have c : Continuous π := continuous_phaseFrob φ
  have ht : MeasurableSet (π ⁻¹' A) := mA.preimage c.measurable
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨U, u, ku, mu⟩ := close_mass (phaseMeasure G p) b ht h4
  obtain ⟨V, v, kv, mv⟩ := close_mass (phaseMeasure G p) b ht.compl h4
  have d : Disjoint (π '' U) (π '' V) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    exact v hy (show π y ∈ A by rw [h]; exact u hx)
  obtain ⟨D⟩ := Decoder.exists_decoder (ku.image c) (kv.image c) d
  have hp := logPrime_pos p
  let n : ℝ := Fintype.card D.ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let z := b * logPrime p
  have hz : 0 < z := by unfold z; positivity
  let η := ε / 4 / (1 + n) / (z + n)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a⟩ := Decoder.arrays_exists D (φ := φ) (b := b) (p := p) (inv_pos.mpr hp) hη
  have est (f : D.ι → Profile G) (hf : ∀ i, (f i).Jordan)
      (w : ∑ i, (f i).mass ≤ (logPrime p)⁻¹ * logPrime p + η) :
      ∀ᶠ i in l, ∑ j, ((E i).tri (f j)).rk ≤ z + (z+n)*η := by
    rw [inv_mul_cancel₀ hp.ne'] at w
    filter_upwards [eventually_all.mpr fun j => cost (f j) (hf j) η hη] with i h
    calc
      _ ≤ ∑ j, (z * (f j).mass + η) := Finset.sum_le_sum fun j _ => h j
      _ = z * (∑ j, (f j).mass) + n * η := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ z * (1 + η) + n * η := by gcongr
      _ = _ := by ring
  filter_upwards [est a.row a.jordan_row a.row_le, est a.col a.jordan_col a.col_le]
    with i r c
  refine ⟨_, (E i).hit_mem a zero join meet (tri i), ?_⟩
  refine lt_of_lt_of_le ((E i).error a ht ku.measurableSet kv.measurableSet u
    (mapsTo_image ..) (mapsTo_image ..) mu mv ?_) (by linarith)
  refine ((E i).budget a r c).trans ?_
  gcongr
  change (1 + n) * ((z + n) * η) ≤ ε / 4
  simp [η, mul_div_cancel₀ _ (show z+n ≠ 0 by positivity),
    mul_div_cancel₀ _ (show 1+n ≠ 0 by positivity)]

end Screen

/-- Cost of the last vertical layer at horizontal width one. -/
lemma last_layer {N : Profile G → ℝ → ℝ → ℝ} (h : Market N)
    {f : Profile G} (hf : f.Jordan) {k η : ℝ} (hk : 0 < k) (he : 0 < η) :
    ∀ᶠ d in atTop, N f d 1 - N f (d-k) 1 ≤ k * f.mass + η := by
  let δ := η / k / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC⟩ := h.growth hf δ hδ
  filter_upwards [eventually_gt_atTop k, eventually_ge_atTop (C+k),
    eventually_ge_atTop ((f.moment + δ)/δ + k)] with d hd hc ht
  have pos := sub_pos.mpr hd
  have nd : 0 ≤ d := hk.le.trans hd.le
  have up : N f (d-k) 1 ≤ (d-k)*f.mass + 1*f.moment + δ*(d-k+1) := by
    rw [add_comm _ (δ*_)]
    exact le_trans (sub_le_iff_le_add.mp (le_trans (le_abs_self _)
      (hC _ _ pos.le zero_le_one (by linarith)))) (add_le_add le_rfl (min_le_right _ _))
  have sec := (h.concave_left hf 1).slope_anti_adjacent (x := 0) (mem_Ici.mpr le_rfl) nd pos
    (sub_lt_self d hk)
  rw [sub_sub_cancel, sub_zero] at sec
  have sec' : (N f d 1 - N f (d-k) 1) / k ≤ f.mass + δ + δ := by
    refine sec.trans ((div_le_iff₀ pos).mpr ?_)
    rw [← le_sub_iff_add_le, div_le_iff₀ hδ] at ht
    linarith [h.nonneg f 0 1]
  refine le_trans ((div_le_iff₀ hk).mp sec') (le_of_eq ?_)
  unfold δ
  field_simp
  ring

end OAI.NumberTheory.Langlands.BlochKato.Spines
