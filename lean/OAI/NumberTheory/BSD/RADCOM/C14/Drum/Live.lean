module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Spend

/-!
# Survival on a slot: telescoping

Consume tests below cap, cheapest first. Then consume a last cap
(prefix) test: nothing left since test forces zero in a final slice.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Reel MeasureTheory

variable {W : Coh} [W.Here] (D : Drum W)

/-- Length alive, pulled back from tape to slot. -/
def live (H : Strip W) (A B : Box) (w : ℝ) (s : Finset Test) (t : ℝ) : ℝ :=
  len ((D.ev B w).comap (D.tape.alive H (D.ink A) A.mass w s t))

lemma live_int (H : Strip W) (A B : Box) (w : ℝ) (s : Finset Test) {a b : ℝ} :
    IntervalIntegrable (D.live H A B w s) volume a b :=
  Antitone.intervalIntegrable (fun _ _ l =>
    len_mono ((D.ev B w).comap_mono (D.tape.alive_anti _ _ _ _ _ l)))

namespace Good

variable [BackAPI] {D} (h : D.Good) {A B : Box} {w ε μ N : ℝ}
  {H : Strip W} {X : W.G.Back.Cut}

include h

lemma live_ge {s : Finset Test} {a b : ℝ} (l : a ≤ b) (x : W.Regular (D.S B w) X)
    (pass : ∀ τ ∈ s, τ.cost < b →
      X ≤ (D.ev B w).comap (D.tape.pass H (D.ink A) A.mass w τ)) :
    (b - a) * len X ≤ ∫ t in a..b, D.live H A B w s t := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on l intervalIntegrable_const (D.live_int ..)
  intro t ht
  unfold live
  apply len_mono
  rwₒ [←Arr.map_le_iff_le_comap, le_alive_iff]
  exact ⟨by rw [tape_full]; wt, fun τ htau c =>
    (Arr.map_le_iff_le_comap (by wt)).mpr (pass _ htau (c.trans_le ht.2))⟩

variable [BackLocal] [DrumAPI]
  (hn : 0 ≤ N) (hw : N+2 ≤ w)
  (free : ∀ u, 0 ≤ u → W.Free (D.T u) (H u))
  (stops : D.tape.Stops H N)
  (tiny : B.mass ≤ 2) (fare : D.Fare A B ε)
  {f : W.G.Back.Cut → ℝ} (fuel : D.Fuel H μ B w f)

include hn hw free stops tiny fare fuel

lemma pay_cap (x : W.Regular (D.S B w) X) :
    B.nuLo * (w - D.waste B ε - (N+2)) * len X + f X ≤ W.cost (D.S B w) X := by
  let τ : Test := ⟨0,N+2,false⟩
  have v : τ.Valid A.mass w :=
    ⟨le_refl _, show 0 ≤ N+2 by linarith, show 0 + (N+2) ≤ w by linarith⟩
  have bot : D.step H A B w X τ = ⊥ := by
    rw [step]
    apply bot_unique
    apply inf_le_of_right_le
    change (D.ev B w).comap ((D.tape.read w 0 (N+2)).comap (H (N+2))) ≤ ⊥
    have stop := stops (d := 2) (w := N+2) (by norm_num) (by linarith) (by linarith)
    have t := free (N+2) (by linarith)
    have le : H (N+2) ≤ (D.tape.suf (N+2) 2).comap ⊥ :=
      (Arr.map_le_iff_le_comap (by wt)).mp stop.le
    apply (Arr.comap_mono _ (Arr.comap_mono _ le)).trans
    rwₒ [←Arr.comap_comp (g := D.tape.suf ..), h.tape.suf_read le_rfl
      (by linarith) (by linarith), ←Arr.comap_comp]
    exact (h.mono_read_ev tiny (by linarith) (by linarith)).ker.le
  have e : D.toll H A τ = 0 := (free _ (v.width A.mass_nonneg)).cost
  simpa only [bot, Cut.len_bot, sub_zero, fuel.bot, cost_bot, e, add_zero] using
    h.pay_step free fare fuel v x

lemma bill (s r : Finset Test) {a : ℝ} (ha : a ≤ N+2) (x : W.Regular (D.S B w) X)
    (pass : ∀ τ ∈ s, τ.cost < N+2 → τ ∉ r →
      X ≤ (D.ev B w).comap (D.tape.pass H (D.ink A) A.mass w τ))
    (valid : ∀ τ ∈ r, τ.Valid A.mass w ∧ a ≤ τ.cost ∧ τ.cost ≤ N+2) :
    B.nuLo * ((w - D.waste B ε - a) * len X - ∫ t in a..N+2, D.live H A B w s t) + f X ≤
      W.cost (D.S B w) X + ∑ τ ∈ r, D.toll H A τ := by
  classical
  have := B.nuLo_pos
  induction r using Finset.strongInductionOn generalizing a X with
  | _ r ih =>
    rcases r.eq_empty_or_nonempty with e|ne
    · have g := h.live_ge ha x (fun τ ht c => pass τ ht c (by simp [e]))
      rw [e, Finset.sum_empty]
      linear_combination h.pay_cap hn hw free stops tiny fare fuel x + B.nuLo * g
    obtain ⟨τ,hτ,m⟩ := r.exists_min_image Test.cost ne
    obtain ⟨v,b,c⟩ := valid τ hτ
    have g := h.live_ge b x (fun σ ht l =>
      pass σ ht (l.trans_le c) (fun h => l.not_ge (m _ h)))
    have recu := ih _ (Finset.erase_ssubset hτ) c (h.regular_step free v x)
      (by
        intro σ hs l n
        by_cases e : σ = τ
        · subst σ; exact inf_le_right
        exact inf_le_of_left_le (pass σ hs l (fun hr => n (Finset.mem_erase.mpr ⟨e,hr⟩))))
      (fun σ hs =>
        let hr := Finset.mem_of_mem_erase hs
        ⟨(valid _ hr).1, m _ hr, (valid _ hr).2.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := τ.cost)
          (D.live_int ..) (D.live_int ..), ← r.add_sum_erase _ hτ]
    have p := h.pay_step free fare fuel v x
    dsimp only at p
    linear_combination recu + p + B.nuLo * g

lemma slot_income (s : Finset Test) (valid : ∀ τ ∈ s, τ.Valid A.mass w) {δ : ℝ}
    (cheap : W.d (D.S B w) + ∑ τ ∈ s with τ.cost < N+2, D.toll H A τ ≤
      B.nuLo * ((w - D.waste B ε + δ) * (D.ρ * B.mass))) :
    D.ρ * B.mass * (μ - δ) ≤ ∫ t in (0:ℝ)..N+2, D.live H A B w s t := by
  have g := h.bill hn hw free stops tiny fare fuel s {τ ∈ s | τ.cost < N+2}
    (a := 0) (by linarith) (X := (W.H (D.S B w)).full) (by wt)
    (fun _ ht c n => (n (Finset.mem_filter.mpr ⟨ht,c⟩)).elim)
    (fun τ ht =>
      let ⟨hs,c⟩ := Finset.mem_filter.mp ht
      ⟨valid _ hs, (valid _ hs).cost, c.le⟩)
  have p := fuel.full
  rw [Ob.len_full, rk_H, (h.bundle_S ..).cost_full] at g
  rw [h.rank_S] at g p
  apply le_of_mul_le_mul_left _ B.nuLo_pos
  linear_combination g + p + cheap

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
