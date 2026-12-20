module

public import OAI.NumberTheory.BSD.C04.D.Laws
import OAI.NumberTheory.ShaFiniteness.Twist.Hull
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
# Transporting tests on tapes

Each of the tests is closed under a notion of "limit"/"combination"
given by preservation of appropriate algebraic relations.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.C04

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes} {E : Geo} {X : State ι}
variable {I : Type*} {Ls : I → Type*} [∀ i, RankLat (Ls i)]
variable {L : Type*} [RankLat L]
variable {ovs : ∀ i, Sector → ℝ → Ls i → Ls i → ℝ} {ov : Sector → ℝ → L → L → ℝ}
variable {gs : ∀ i, TapeSym ι pr → Ls i} {g : TapeSym ι pr → L}

private def others {Γ α : Type} [Finite α] (q : α → Γ) (j : α) : TapeTerm Γ :=
  .joinAll (fun k : {k // k ≠ j} => .gen (q k))

private theorem eval_others {Γ α : Type} [Finite α] (q : α → Γ) (j : α)
    (p : Γ → L) :
    (others q j).eval p = ⨆ k, ⨆ (_ : k ≠ j), p (q k) := by
  simp [others, iSup_subtype]

private theorem transfer_base (f : Filter I)
    (hs : ∀ᶠ i in f, TapeBase E X (ovs i) (gs i))
    (eql : ∀ t u : TapeTerm (TapeSym ι pr),
      (∀ᶠ i in f, t.eval (gs i) = u.eval (gs i)) → t.eval g = u.eval g)
    (overlap : ∀ v : Sector, v.p ∈ pr → ∀ d : ℝ, 0 < d →
      ∀ (s : TapeSym ι pr) (t : TapeTerm (TapeSym ι pr)) (r : ℝ),
        (∀ᶠ i in f, ovs i v d (gs i s) (t.eval (gs i)) = r * len (gs i s)) →
        ov v d (g s) (t.eval g) = r * len (g s)) :
    TapeBase E X ov g := by
  have indep {α : Type} [Finite α] (q : α → TapeSym ι pr)
      (hi : ∀ᶠ i in f, iSupIndep (fun j => gs i (q j))) :
      iSupIndep (fun j => g (q j)) := by
    intro j
    have hev : ∀ᶠ i in f,
        (TapeTerm.inf (.gen (q j)) (others q j)).eval (gs i) = TapeTerm.bot.eval (gs i) := by
      filter_upwards [hi] with i h
      simpa only [TapeTerm.eval, eval_others] using disjoint_iff.mp (h j)
    apply disjoint_iff.mpr
    simpa only [TapeTerm.eval, eval_others] using eql _ _ hev
  have localIndep {α : Type} [Finite α] (q : α → TapeSym ι pr)
      (v : Sector) (hv : v.p ∈ pr)
      (hi : ∀ᶠ i in f, TapeIndep (ovs i) v (fun j => gs i (q j))) :
      TapeIndep ov v (fun j => g (q j)) := by
    intro d hd j
    have hh := overlap v hv d hd (q j) (others q j) 0
    simp only [eval_others, zero_mul] at hh
    exact hh (hi.mono fun _ h => h d hd j)
  have incl {s t : TapeSym ι pr} {v : Sector} (hv : v.p ∈ pr) {D : ℝ}
      (hi : ∀ᶠ i in f, TapeIncl (ovs i) v D (gs i s) (gs i t)) :
      TapeIncl ov v D (g s) (g t) := by
    intro d hd hd'
    exact overlap v hv d hd s (.gen t) d (hi.mono fun _ h => h d hd hd')
  have parts {α : Type} [Finite α] {s : TapeSym ι pr} (q : α → TapeSym ι pr)
      (hi : ∀ᶠ i in f, gs i s = ⨆ j, gs i (q j)) :
      g s = ⨆ j, g (q j) := by
    have hh := eql (.gen s) (.joinAll (fun j => .gen (q j)))
    simp only [TapeTerm.eval_joinAll, TapeTerm.eval] at hh
    exact hh hi
  constructor
  · intro z hz
    exact eql (.gen z) .bot (hs.mono fun _ h => h.invalid z hz)
  · intro B hu v hv P hP β hβ
    exact eql (.gen (.pt B.band (-v) (-P) β B.h)) (.gen (.pt B.band v P β B.h))
      (hs.mono fun _ h => h.neg B hu hv hP hβ)
  · intro B hu r hr
    exact parts (fun J : r => .age J B.h) (hs.mono fun _ h => h.age_parts B hu hr)
  · intro B hu v hv P hP β hβ r hr
    exact parts (fun J : r => .pt J v P β B.h)
      (hs.mono fun _ h => h.pt_parts B hu hv hP hβ hr)
  · intro v hv t ht ha r hr hfit
    refine ⟨indep (fun J : r => .age J t) ?_, localIndep (fun J : r => .age J t) v hv ?_⟩
    · exact hs.mono fun _ h => (h.period v hv ht ha r hr hfit).1
    · exact hs.mono fun _ h => (h.period v hv ht ha r hr hfit).2
  · intro α κ _ _ B hu v hv P hP hpi β hβ t ht j hj a ha hspan
    constructor
    · apply indep (TapeSym.mixed B.band v P β t j a)
      exact hs.mono fun _ h =>
        (h.mixed_indep B hu hv P hP hpi hβ t ht j hj a ha hspan).1
    · intro s hs' hactive hsplit
      apply localIndep (TapeSym.mixed B.band v P β t j a) s hs'
      exact hs.mono fun _ h =>
        (h.mixed_indep B hu hv P hP hpi hβ t ht j hj a ha hspan).2 s hs' hactive hsplit
  · intro s hs' B u hu hw
    exact incl hs' (hs.mono fun _ h => h.prime_incl s hs' B hu hw)
  · intro s hs' j hj I I' hII t t' ht htt ha
    exact incl hs' (hs.mono fun _ h => h.age_cross s hs' j hj I I' hII ht htt ha)
  · intro s hs' j hj I I' hII v hv P Q hf β hβ t t' ht htt ha
    exact incl hs' (hs.mono fun _ h =>
      h.pt_cross s hs' j hj I I' hII hv P Q hf hβ ht htt ha)
  · intro s hs' hun I v hv P Q hP hQ hc t t' ht htt ha
    exact incl hs' (hs.mono fun _ h =>
      h.pt_contact s hs' hun I hv hP hQ hc ht htt ha)

/-- Transport the tape laws along a filter. -/
public theorem TapeLaws.transfer
    {C : ℝ} {hts : ∀ i, Ls i → WithTop ℝ} {ht : L → WithTop ℝ}
    (f : Filter I)
    (hs : ∀ᶠ i in f, TapeLaws E C X (hts i) (ovs i) (gs i))
    (hrank : total L = X.rank)
    (eql : ∀ t u : TapeTerm (TapeSym ι pr),
      (∀ᶠ i in f, t.eval (gs i) = u.eval (gs i)) → t.eval g = u.eval g)
    (rank : ∀ (t : TapeTerm (TapeSym ι pr)) (r : ℝ),
      (∀ᶠ i in f, len (t.eval (gs i)) = r) → len (t.eval g) = r)
    (cost : ∀ (s : TapeSym ι pr) (r : ℝ),
      (∀ᶠ i in f, hts i (gs i s) ≤ ↑(len (gs i s) * r)) →
      ht (g s) ≤ ↑(len (g s) * r))
    (overlap : ∀ v : Sector, v.p ∈ pr → ∀ d : ℝ, 0 < d →
      ∀ (s : TapeSym ι pr) (t : TapeTerm (TapeSym ι pr)) (r : ℝ),
        (∀ᶠ i in f, ovs i v d (gs i s) (t.eval (gs i)) = r * len (gs i s)) →
        ov v d (g s) (t.eval g) = r * len (g s)) :
    TapeLaws E C X ht ov g := by
  have inc {a b c : TapeSym ι pr} (hi : ∀ᶠ i in f, gs i a ⊓ gs i b ≤ gs i c) :
      g a ⊓ g b ≤ g c := by
    have hh := eql (.sup (.inf (.gen a) (.gen b)) (.gen c)) (.gen c)
    simp only [TapeTerm.eval, sup_eq_right] at hh
    exact hh hi
  constructor
  · exact transfer_base f (hs.mono fun _ h => h.toTapeBase) eql overlap
  · exact hrank
  · exact eql (.gen (.inc 0)) .bot (hs.mono fun _ h => h.inc_zero)
  · intro e e' he he'
    exact eql (.gen (.inc (e ⊔ e'))) (.sup (.gen (.inc e)) (.gen (.inc e')))
      (hs.mono fun _ h => h.inc_sup he he')
  · intro e he
    exact rank (.gen (.inc e)) _ (hs.mono fun _ h => h.inc_len he)
  · intro e he
    have hh := cost (.inc e) 0
    simp only [mul_zero, WithTop.coe_zero] at hh
    exact hh (hs.mono fun _ h => h.inc_ht he)
  · intro B hu
    exact cost _ _ (hs.mono fun _ h => h.age_ht B hu)
  · intro B hu v hv F _ _ P hP β hβ
    exact cost _ _ (hs.mono fun _ h => h.pt_ht B hu hv F hP hβ)
  · intro u v w htri s t hs' ht hsum
    exact inc (hs.mono fun _ h => h.triangle htri hs' ht hsum)
  · intro I v hv P hP w hw hsum β hβ t t' ht ht' hu
    exact inc (hs.mono fun _ h => h.pt_add I hv P hP hw hsum hβ ht ht' hu)
  · intro α _ B hu v hv P hP t hok
    have hh := rank (t.map (TapeAtom.sym B.band v P))
    simp only [TapeTerm.eval_map] at hh
    exact hh _ (hs.mono fun _ h => h.frame_rank B hu hv P hP t hok)

/-! Uniform finite bounds. -/

universe u

private theorem exists_bound_scaled
    (E : Geo) (C : ℝ) (X : State ι) (s : TapeSym ι pr) :
    ∃ r : ℝ, ∀ {L : Type u} [RankLat L] {ht : L → WithTop ℝ}
      {ov : Sector → ℝ → L → L → ℝ} {g : TapeSym ι pr → L},
      TapeLaws E C X ht ov g → ht (g s) ≤ ↑(len (g s) * r) := by
  by_cases hv : s.Valid E X
  · cases s with
    | inc e =>
      refine ⟨0, fun h => ?_⟩
      simpa using h.inc_ht hv
    | age I t =>
      obtain ⟨ht, hu⟩ := hv
      exact ⟨_, fun h => h.age_ht ⟨I, t, ht⟩ hu⟩
    | pt I v P β t =>
      obtain ⟨hv, hP, hβ, ht, hu⟩ := hv
      obtain ⟨F, hF, hPF⟩ := ShaFiniteness.exists_defined hP
      exact ⟨_, fun h => h.pt_ht ⟨I, t, ht⟩ hu hv (ShaFiniteness.hull F)
        (ShaFiniteness.Defined.mono (ShaFiniteness.le_hull F) hPF) hβ⟩
  · refine ⟨0, fun h => ?_⟩
    rw [mul_zero, WithTop.coe_zero, h.invalid s hv, ← h.inc_zero]
    exact h.inc_ht le_rfl

public theorem TapeLaws.exists_symbol_bound
    (E : Geo) (C : ℝ) (X : State ι) (s : TapeSym ι pr) :
    ∃ r : ℝ, ∀ {L : Type u} [RankLat L] {ht : L → WithTop ℝ}
      {ov : Sector → ℝ → L → L → ℝ} {g : TapeSym ι pr → L},
      TapeLaws E C X ht ov g → ht (g s) ≤ ↑r := by
  obtain ⟨r, hr⟩ := exists_bound_scaled.{u} E C X s
  refine ⟨X.rank * max r 0, ?_⟩
  intro L _ ht ov g h
  refine (hr h).trans (WithTop.coe_le_coe.mpr ?_)
  rw [← h.rank]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (len_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (len_le_total _) (le_max_right _ _))

public theorem TapeLaws.ht_ne_top {C : ℝ} {ht : L → WithTop ℝ}
    (h : TapeLaws E C X ht ov g) (s : TapeSym ι pr) : ht (g s) ≠ ⊤ := by
  obtain ⟨_, hr⟩ := TapeLaws.exists_symbol_bound E C X s
  exact ((hr h).trans_lt (WithTop.coe_lt_top _)).ne

end OAI.NumberTheory.BSD.C04
