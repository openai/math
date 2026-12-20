module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Net

/-!
# Trace convexity on archimedean samples

Apply scored motion to the common stage. Includes approximate
convexity of the jar peak.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise Classical

variable {K α : Type} [Field K] [NumberField K] {D : Deck} {B : TPM.Board D K}
variable {σ : Arch K} {t : ℕ+}

abbrev glow (p : B.Panel (.arch σ) t) :=
  Burner.arch p.price (.id ℂ)

variable {θ : ℝ} {W : Stage D θ}

namespace Tape

variable {H : Prop} {C f : ℝ} {A : Tape ℂ α W}

lemma Good.mobile (h : A.Good H C t f) :
    TPM.Mobile (D:=D) C t (W.place lo) (W.place hi) A.N := by
  intro j
  rcases h.stable j with a|a
  · exact .inl a
  · exact .inr ⟨a lo,a hi,(leg_le ..).trans h.volume⟩

lemma arch_here [Fintype α] (A : Tape ℂ α W) (p : B.Panel (.arch σ) t) (k) :
    cost (A.render (glow p) (hereAt k)) =
      let T := fun x => ∑ i, A.a x i
      if T = 0 then (⊥:EReal)
      else TPM.archNet p (A.N.map (W.place k)) (A.w k) T := by
  rw [Tape.render_here, glow, Burner.cost_arch]; rfl

end Tape

variable [TPM.Buckets]
variable {u : Ultrafilter ℕ+} (hu : u.toFilter ≤ atTop) (s : TPM.Sample B u (.arch σ))

variable [Finite α]

include hu

lemma Trace.convex {m : Listing D ℂ α} {H : Prop} {f} (h : Trace θ H f m)
    (hθ : θ ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (i : B.Packet (.arch σ)) in s.f.toFilter, ∀ a b : ℝ,
      (∀ v ∈ m i.1 (glow i.2) (hereAt lo), cost v ≤ a) →
      (∀ v ∈ m i.1 (glow i.2) (hereAt hi), cost v ≤ b) →
      ∀ v ∈ m i.1 (glow i.2) (hereAt mid),
        cost v ≤ ↑((1-θ)*a+θ*b+ε) := by
  let := Fintype.ofFinite α
  obtain ⟨W,C,c,h⟩ := h
  filter_upwards [TPM.Buckets.convex hu s hθ (l:=W.place lo)
    (r:=W.place hi) (m:=W.place mid) W.mix c hε] with i g a b ha hb v hv
  obtain ⟨A,h,rfl,q⟩ := h _ _ _ _ hv
  specialize ha _ (q ..)
  specialize hb _ (q ..)
  simp only [Tape.arch_here] at ha hb ⊢
  split
  · exact bot_le
  rename_i nz
  rw [ite_eq_right nz,EReal.coe_le_coe_iff] at ha hb
  rw [EReal.coe_le_coe_iff,show A.w mid = _ from funext A.linear]
  apply (g _ h.mobile _ _ (A.score lo) (A.score hi) (h.osc lo) (h.osc hi) _).trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hb hθ.1)) le_rfl

variable [Nonempty α]
variable (M : Mesh) {n : ℕ} (hn : 0 < n)

include hn

lemma high_convex {x y z : XCfg D.S K α} (hx : x.Valid) (hy : y.Valid)
    (hθ : θ ∈ Set.Icc 0 1) (hz : Mix θ x y z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.f.toFilter,
      high M n i.2 z ≤ (1-θ)*high M n i.2 x + θ*high M n i.2 y + ε := by
  have hz' := (hz.valid hθ hx hy).sep
  have e := (Press.truePress σ).tour (M:=M) (n:=n) (H:=False) False.elim hz
  filter_upwards [Trace.convex hu s e hθ (mul_pos (Nat.cast_pos.mpr hn) hε)] with i h
  simp only [hereAt, scale_one, triple] at h
  rw [high_arch, high_arch, high_arch, archJar_complex]
  have g := press_good (Press.truePress σ) M hn i.1 (b:=glow i.2) (Burner.bounded_arch _ _)
  apply g.peak_le hz'
  rw [mul_add, mul_add, mul_left_comm _ (1-θ), mul_left_comm _ θ]
  exact h _ _ (fun _ => g.le_peak hx.sep) (fun _ => g.le_peak hy.sep)

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
