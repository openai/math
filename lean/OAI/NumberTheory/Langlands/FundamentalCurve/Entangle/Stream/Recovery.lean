module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream.Pin

/-! # Simultaneous attainment -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

namespace Stream

variable (S : Stream q ι)

def Hits (a : ∀ i, L i) (X) := S.val X a = S.cap X (q a) ∧ S.val X a ≠ ⊥

def Recovery (a) := ∀ X ∈ tests ι, S.Hits a X

def Regular (y) := ∃ a, q a = y ∧ S.Recovery a

variable [∀ i, CutOK (L i)] [U.CI]

private theorem hits_add (hx : X ∈ tests ι) (hy : Y ∈ tests ι) (a) :
    S.Hits a (X+Y) ↔ S.Hits a X ∧ S.Hits a Y := by
  unfold Hits
  rw [S.val_add hx hy,S.cap_add hx hy,EReal.add_ne_bot_iff]
  constructor
  · rintro ⟨h,u,v⟩
    have cx : AddLECancellable (S.val X a) := by
      obtain ⟨x,e⟩ := S.val_real hx u
      rw [e]; exact EReal.addLECancellable_coe _
    have cy : AddLECancellable (S.val Y a) := by
      obtain ⟨x,e⟩ := S.val_real hy v
      rw [e]; exact EReal.addLECancellable_coe _
    refine ⟨⟨(S.le _ _).antisymm ?_,u⟩, ⟨(S.le _ _).antisymm ?_,v⟩⟩
    · exact cy.add_le_add_iff_right.mp ((add_le_add le_rfl (S.le _ _)).trans_eq h.symm)
    · exact cx.add_le_add_iff_left.mp ((add_le_add (S.le _ _) le_rfl).trans_eq h.symm)
  · rintro ⟨⟨h,u⟩,e,v⟩
    exact ⟨by rw [h,e],u,v⟩

theorem hits_recovery (hx : X ∈ interior (tests ι)) {a} (h : S.Hits a X) :
    S.Recovery a := by
  intro Y hy
  have mem (n : ℕ) : n • X ∈ tests ι := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (tests_cone ι).smul (by positivity) (interior_subset hx)
  have multi (n : ℕ) : S.Hits a ((n+1) • X) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul]
      exact (S.hits_add (mem _) (interior_subset hx) _).mpr ⟨ih,h⟩
  have t : Tendsto (fun n : ℕ => X - (↑(n+1 : ℕ) : ℝ)⁻¹ • Y) atTop (𝓝 X) := by
    have p : Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (p.smul (tendsto_const_nhds (x := Y))).const_sub X
  obtain ⟨n,hn⟩ := (t.eventually (mem_interior_iff_mem_nhds.mp hx)).exists
  have hz := (tests_cone ι).smul (show 0 ≤ (↑(n+1 : ℕ) : ℝ) by positivity) hn
  rw [smul_sub,smul_inv_smul₀ (by positivity),Nat.cast_smul_eq_nsmul] at hz
  exact ((S.hits_add hz hy _).mp (by rw [sub_add_cancel]; exact multi n)).2

theorem regular_iff (hx : X ∈ interior (tests ι)) (y) :
    S.Regular y ↔ S.cap X y ≠ ⊥ := by
  constructor
  · rintro ⟨a,rfl,h⟩
    obtain ⟨e,v⟩ := h X (interior_subset hx)
    rwa [← e]
  · intro h
    obtain ⟨a,rfl,e⟩ := S.cap_attain h
    exact ⟨a,rfl,S.hits_recovery hx ⟨e,by rwa [e]⟩⟩

omit [U.CI] in
theorem bot_recovery [CutOK M] : S.Recovery ⊥ :=
  fun X hx => by simp [Hits,S.val_bot,S.cap_bot hx]

omit [U.CI] in
theorem top_recovery : S.Recovery ⊤ :=
  fun X hx => ⟨by simp [S.cap_top hx],S.top_ok hx⟩

omit [U.CI] [∀ i, CutOK (L i)] in
theorem recovery_reg {a} (h : S.Recovery a) : ∀ᶠ i in U.f, (S.c i).reg (a i) := by
  obtain ⟨X,hx⟩ := (tests_cone ι).thick
  exact S.regularly (h X (interior_subset hx)).2

omit [U.CI] in section

private theorem ev (hx : X ∈ tests ι) {a} (ha : S.Recovery a) :
    Tendsto (S.atCut X a) U.f (𝓝 (S.cap X (q a)).toReal) := by
  obtain ⟨e,v⟩ := ha X hx
  rw [← e]; apply S.hit
  rw [EReal.coe_toReal (S.val_ne hx _) v]

theorem exists_rate (y) :
    ∃ l : Test ι →ₗ[ℝ] ℝ, ∀ a, q a = y → S.Recovery a → ∀ Z,
      Tendsto (S.atCut Z a) U.f (𝓝 (l Z)) := by
  have m (Z : Test ι) : ∃ t, ∀ a, q a = y → S.Recovery a →
      Tendsto (S.atCut Z a) U.f (𝓝 t) := by
    obtain ⟨X,hx,Y,hy,rfl⟩ := (tests_cone ι).exists_sub Z
    refine ⟨(S.cap X y).toReal - (S.cap Y y).toReal, ?_⟩
    rintro a rfl ha
    refine ((S.ev hx ha).sub (S.ev hy ha)).congr ?_
    intro i; simp [atCut,Chart.d,mul_sub]
  choose f hf using m
  by_cases h : S.Regular y
  · obtain ⟨a,e,ha⟩ := h
    refine ⟨⟨⟨f,?_⟩,?_⟩, fun b k hb Z => hf Z b k hb⟩
    · intro X Y
      apply tendsto_nhds_unique (hf _ a e ha)
      refine ((hf X a e ha).add (hf Y a e ha)).congr ?_
      intro i; simp [atCut,Chart.d,mul_add]
    · intro r Z
      apply tendsto_nhds_unique (hf _ a e ha)
      refine ((hf Z a e ha).const_mul r).congr ?_
      intro i; simp [atCut,Chart.d,mul_left_comm r]
  · exact ⟨0, fun a e ha => (h ⟨a,e,ha⟩).elim⟩

def rate (y) := (S.exists_rate y).choose

theorem rate_lim {a} (ha : S.Recovery a) (Z) :
    Tendsto (S.atCut Z a) U.f (𝓝 (S.rate (q a) Z)) :=
  (S.exists_rate _).choose_spec a rfl ha Z

theorem cap_rate {y} (hy : S.Regular y) (hx : X ∈ tests ι) :
    S.cap X y = S.rate y X := by
  obtain ⟨a,rfl,h⟩ := hy
  rw [← (h X hx).1]
  exact S.of_hit (S.recovery_reg h) (S.rate_lim h X)

end

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
