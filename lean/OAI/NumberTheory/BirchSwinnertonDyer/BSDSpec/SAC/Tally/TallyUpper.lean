module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally.TallyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Upper comparison: a list passing literal tests with tolerance tending to
zero passes the ordinary tests, by entrywise choice of decompositions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally

open Ordinary Filter Topology
open scoped ENNReal

variable {I D : Type} {s : I → Slot} {F : FieldOfWork} {G : Bases s}
variable {p : Pole} {c : D → Condition s}

variable {u : Ultrafilter ℕ} {δ : ℕ → ℝ} {L : ℕ → Type} {a : Lists G L}

/-! ## Passing in the limit -/

private abbrev Holds (u : Ultrafilter ℕ) (a : Lists G L) (P : (n : ℕ) → (Frame s G n → Qbar) → Prop) :=
  ∀ᶠ n in u.toFilter, ∀ i, P n (a n i)

private lemma neglig (hz : Holds u a (fun _ x => x = 0)) :
    rate u F G a = 0 := by
  refine tendsto_nhds_unique (tendsto_rate ..) (tendsto_const_nhds.congr' (hz.mono ?_))
  intro n hn
  have : Set.range (a n) ⊆ {0} := Set.range_subset_iff.mpr hn
  have h : count a n ≤ 1 := (Set.ncard_le_ncard this).trans (by simp)
  refine le_antisymm bot_le ((bp_mono G F n h).trans ?_)
  simp [bp]

private lemma refl : rate u F G (a-a) = 0 := by
  rw [sub_self]
  exact neglig (Eventually.of_forall fun _ _ => rfl)

open BSD in
private lemma bounded (hb : Holds u a (fun n x => x ∈ box F G p n)) :
    BoundedAt u F G p a := by
  have hs := (poles p).finite_baseSupport.image (fun v => (v.abs : ℚ → ℝ))
  refine ⟨hb.mono fun _ h i m => (h i m).1, ⟨hs.toFinset, hb.mono ?_⟩,
    fun v ε he => hb.mono ?_⟩
  · intro n h i m v hv
    refine ((h i m).2 v).trans ?_
    obtain ⟨w,rfl⟩ := absolute.surjective v
    rw [base_absolute,hs.mem_toFinset] at hv
    have he : p.val (.inl (absolute w)) = 0 := by
      by_contra he
      exact hv ⟨_, P2.Pole.mem_baseSupport he, rfl⟩
    rw [he,mul_zero,Real.exp_zero]
  · intro n h i m
    refine ((h i m).2 v).trans ?_
    gcongr
    linarith

private lemma read_pass (hd : Tendsto δ u.toFilter (𝓝 0))
    {e : Expr (Marker s)} {t}
    (hb : BoundedAt u F G p a)
    (h : Holds u a (fun n => passes F G p (δ n) n e t)) :
    weak u F G p e t a := by
  induction e generalizing a t with
  | atom m =>
    rcases m with d|⟨i,x⟩
    · exact ⟨_, refl, bounded h⟩
    · exact ⟨_, refl, hb, h⟩
  | const c =>
    by_cases ht : t ≤ c
    · exact Or.inl ht
    exact Or.inr (neglig (h.mono fun _ hh i => (show _ ∨ _ from hh i).resolve_left ht))
  | shift _ _ ih | scale _ _ _ ih => exact ih hb h
  | inf _ _ ih kh =>
    exact ⟨ih hb (h.mono fun _ hh i => (hh i).1), kh hb (h.mono fun _ hh i => (hh i).2)⟩
  | add e f ih kh =>
    intro r q hrq
    have hh := h.and (hd.eventually (gt_mem_nhds (sub_pos.mpr hrq)))
    have aux (n : ℕ) (i : L n)
        (hn : (∀ j, passes F G p (δ n) n (.add e f) t (a n j)) ∧ δ n < t - (r+q)) :
        ∃ b c, b ∈ box F G p n ∧ c ∈ box F G p n ∧ b+c = a n i ∧
          passes F G p (δ n) n e r b ∧ passes F G p (δ n) n f q c := by
      obtain ⟨b,hb,c,hc,h'⟩ := hn.1 i r q (by linarith [hn.2])
      exact ⟨_,_,hb,hc,h'⟩
    choose! b c hbc using aux
    have hb : BoundedAt u F G p b :=
      bounded (hh.mono fun n hn i => (hbc n i hn).1)
    have hc : BoundedAt u F G p c :=
      bounded (hh.mono fun n hn i => (hbc n i hn).2.1)
    exact ⟨_,_,neglig (hh.mono fun n hn i => sub_eq_zero.mpr (hbc n i hn).2.2.1),hb,hc,
      ih hb (hh.mono fun n hn i => (hbc n i hn).2.2.2.1),
      kh hc (hh.mono fun n hn i => (hbc n i hn).2.2.2.2)⟩

private lemma read_sections [∀ n, Fintype (L n)]
    (hd : Tendsto δ u.toFilter (𝓝 0))
    (h : Holds u a (fun n x => x ∈ sections F G p c (δ n) n)) :
    rate u F G a ∈ rates u F G p c := by
  refine Good.mem ⟨bounded (h.mono fun _ hn i => (hn i).1),fun j => ?_⟩
  have hb : BoundedAt u F G (c j).p.val a :=
    bounded (h.mono fun _ hn i => ((hn i).2 j).1)
  exact ⟨_,refl,hb,read_pass hd hb (h.mono fun _ hn i => ((hn i).2 j).2)⟩

variable [Finite I] {x y : ℝ}

private lemma upper_ultra (hd : Tendsto δ u.toFilter (𝓝 0))
    (h : IsGreatest (rates u F G p c) (ENNReal.ofReal x)) (hxy : x < y) (hy : 0 < y) :
    ∀ᶠ n in u.toFilter, value F G p c (δ n) n < y := by
  let L (n) := sections F G p c (δ n) n
  let a : Lists G (fun n => L n) := fun _ => Subtype.val
  let : ∀ n, Fintype (L n) := fun _ => (sections_finite ..).fintype
  have hlt : rate u F G a < ENNReal.ofReal y :=
    (h.2 (read_sections hd (Eventually.of_forall fun _ i => i.prop))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hy).mpr hxy)
  filter_upwards [(tendsto_rate u F a).eventually (gt_mem_nhds hlt)] with n hn
  rw [count,show Set.range (a n) = L n from Subtype.range_val] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff hy).mp hn

/-! ## Ordinary upper estimate -/

private lemma diagonal {P : ℝ → ℕ → Prop}
    (ok : ∀ v : Ultrafilter ℕ, v.toFilter ≤ atTop →
      ∀ δ : ℕ → ℝ, Tendsto δ v.toFilter (𝓝 0) → ∀ᶠ n in v.toFilter, P (δ n) n) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, P d n := by
  by_contra! bad
  let d (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  obtain ⟨φ,hφ,hbad⟩ := extraction_forall_of_frequently (fun n => bad (d n) (by unfold d; positivity))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let δ := d ∘ Function.invFun φ
  have he (n) : δ (φ n) = d n :=
    congrArg d (Function.leftInverse_invFun hφ.injective n)
  have hd : Tendsto δ (u.map φ).toFilter (𝓝 0) := by
    change Tendsto δ (Filter.map φ _) _
    rw [tendsto_map'_iff, show δ ∘ φ = d from funext he]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have htop : (u.map φ).toFilter ≤ atTop :=
    hφ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have : ∀ᶠ n in u.toFilter, P (δ (φ n)) (φ n) := ok _ htop _ hd
  obtain ⟨n,hn⟩ := this.exists
  rw [he] at hn
  exact hbad n hn

lemma upper
    (h : ∀ v : Ultrafilter ℕ, v.toFilter ≤ atTop →
      IsGreatest (rates v F G p c) (ENNReal.ofReal x)) (hxy : x < y) (hy : 0 < y) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, value F G p c d n < y :=
  diagonal fun _ hv _ hd => upper_ultra hd (h _ hv) hxy hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally
