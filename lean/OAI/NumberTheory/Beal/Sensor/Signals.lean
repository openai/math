module

public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Sensor.Listening

/-! Relating page readings to hearing the combined signal through the cap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

section

variable {W : World L.series} {I : Sector} {p : Probe L.series I L.R}
    {x y : W.Val L.R}

theorem has_add_left (hx : W.Has p x) :
    W.Has p (x+y) ↔ W.Has p y :=
  ⟨fun h => by simpa using h.sub hx, hx.add⟩

theorem has_add_right (hy : W.Has p y) :
    W.Has p (x+y) ↔ W.Has p x := by
  rw [add_comm, has_add_left hy]

/-- Isolate a term by subtraction. -/
theorem has_of_sum {ι : Type} [Fintype ι] (j : ι) {f : ι → W.Val L.R}
    (hs : W.Has p (∑ i, f i))
    (hf : ∀ i ≠ j, W.Has p (f i)) :
    W.Has p (f j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  exact (has_add_right (has_sum fun i hi => hf i (Finset.mem_erase.mp hi).1)).mp hs

end

/-! ## Pages -/

section

variable (W : World L.series)

def sIn (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sig i k (x k w (P.page i j))

def sOut (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sigCoeff i j k * R.sIn W x i j k w

def sMix (x : W.Val (fun _ => J → X)) (i : D) : W.Val L.R :=
  fun k w => R.sigMix i k (x k w)

variable {W} {x : W.Val (fun _ => J → X)}

theorem sMix_eq (i : D) :
    R.sMix W x i = ∑ j, R.sOut W x i j := by
  funext k w
  simp [sMix, sOut, sIn, sigMix]

variable [Finite X] [Nonempty X] [Fintype J]

theorem sees_pageBase :
    W.Sees R.pageBase x ↔
      ∀ s, (W.shift (-up (S.raiseBy T s))).Sees (R.bare s) (fun k w => x k w s) := by
  rw [pageBase, sees_pi]
  exact forall_congr' fun _ => sees_raise (R.raise_nonneg _)

theorem typed_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.Typed (P.win i).cut.I (R.sIn W x i j) :=
  (assigns_pi.mp hx.assigns (P.page i j)).typed (R.sig_typed i)

theorem at_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.At (up ((S.port T i).level j)) (R.sIn W x i j) := by
  have h := ((R.sees_pageBase.mp hx (P.page i j)).assigns.zero.map (R.sig i))
  rw [shift_at, sub_neg_eq_add, zero_add, at_slot] at h
  exact h

variable [Profiles]

def channel (_R : S.Run T L) (lower : Bool) (i : D) (j : Fin N) : ℝ → ℝ :=
  (S.port T i).channel (S.curve T i (P.core i)) lower j

theorem channel_iff (hx : W.Sees R.pageBase x) (lower : Bool) (i : D) (j : Fin N) :
    W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) ↔
      (W.shift (-up (S.raiseBy T (P.page i j)))).Has
        (L.view (P.win i).cut .id 0 (S.depth T lower i j)) (R.sIn W x i j) := by
  rw [at_slot]
  exact has_mul_iff ((S.port T i).radial_channel _ _ (R.ok.curve _ _))
    ((R.ok.port i).level j) (R.val_sigCoeff i j) (R.typed_sIn hx i j) (R.at_sIn hx i j)

variable [Fintype D]

theorem sees_pages (lower : Bool) :
    W.Sees (R.pages lower) x ↔ W.Sees R.pageBase x ∧
      ∀ i j, W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) := by
  rw [pages, sees_pi]
  simp only [sees_raise (R.raise_nonneg _), pageRead, sees_sup,
    sees_finset_sup, Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    have hb := R.sees_pageBase.mpr fun s => (h s).1
    refine ⟨hb, fun i j => (R.channel_iff hb _ _ _).mpr ?_⟩
    have hh := ((h (P.page i j)).2.2 i).2 j
    rw [ite_eq_left rfl, sees_read (R.sig_typed i)] at hh
    exact hh.2
  · rintro ⟨hb, hh⟩ s
    have h := R.sees_pageBase.mp hb s
    refine ⟨h, h.assigns, fun i => ⟨h.assigns, fun j => ?_⟩⟩
    split
    · subst s
      exact (sees_read (R.sig_typed i)).mpr ⟨h.assigns, (R.channel_iff hb lower i j).mp (hh i j)⟩
    · exact sees_bot.mpr h.assigns

/-- Upper bound: separate slot readings suffice to hear through the cap. -/
theorem signal_upper (hx : W.Sees (R.pages false) x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i) := by
  obtain ⟨hb, hs⟩ := (R.sees_pages false).mp hx
  rw [sMix_eq]
  refine has_sum fun j _ => ?_
  by_cases ha : a = P.core i
  · subst a
    specialize hs i j
    rw [channel, Port.channel_upper] at hs
    exact hs
  · exact has_mul_auto (R.radial_cap _ _) ((R.ok.port i).level j)
      (R.val_sigCoeff i j) (R.typed_sIn hb i j) (R.at_sIn hb i j)
      (fun r hr => listen_eq_zero.mpr (R.ok.exterior i j ha r hr))

/-- Lower bound: the cap suffices for the lower slot readings. -/
theorem signal_lower (hb : W.Sees R.pageBase x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i)) :
    W.Sees (R.pages true) x := by
  refine (R.sees_pages true).mpr ⟨hb, fun i j => ?_⟩
  specialize hs i (P.core i)
  rw [sMix_eq] at hs
  have hc := R.ok.curve i (P.core i)
  have hrad := (S.port T i).radial_channel true j hc
  -- At the lower channel profile all but one summand are automatic.
  refine has_of_sum j (hs.mono ?_) ?_
  · exact L.view_mono hrad hc.radial_cap (fun _ => (S.port T i).channel_le true j hc)
  · exact fun k hne => has_mul_auto hrad ((R.ok.port i).level k)
      (R.val_sigCoeff i k) (R.typed_sIn hb i k) (R.at_sIn hb i k)
      (fun _ => (R.ok.port i).listen_other j hne)

end

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
