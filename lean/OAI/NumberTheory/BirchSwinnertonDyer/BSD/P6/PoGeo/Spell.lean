module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Program

/-!
# Scrolls with shifts

For a program with full pipe, the cusp hits are already a bounded filtration;
a spell gives this and all twists in the same range.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter Ad.Door Common.TruncPath ExtQ
open scoped TensorProduct Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
variable {X : Leaf V} {Y : Leaf W} {n : ℕ} {F G : Scroll V}

def Call (n : ℕ) (X : Leaf V) (F : Scroll V) : Prop :=
  ∀ b : ℤ, |b| ≤ n → ∃ L t a, ∃ r : Program L t a (X.twist b), ∀ i, r.far i = F (i+b)

structure Spell (n : ℕ) (X : Leaf V) (F : Scroll V) : Prop where
  top : F (-(n:ℤ)) = ⊤
  bot : F ((n:ℤ)+1) = ⊥
  call : Call n X F

/-- Two spells whose convolution can be programmed too. -/
structure Chord (n : ℕ) (X : Leaf V) (F G : Scroll V) : Prop where
  left : Spell n X F
  right : Spell n X G
  call : Call (2*n) (X.tensor X) (overlay F G)

lemma Call.present (h : Call n X F) :
    ∃ L t a, ∃ r : Program L t a X, r.far = F := by
  have h := h 0 (by simp)
  rw [Leaf.twist_zero] at h
  obtain ⟨_, _, _, r, hr⟩ := h
  exact ⟨_, _, _, r, funext fun i => by rw [hr, add_zero]⟩

lemma Spell.anti (h : Spell n X F) : Antitone F := by
  obtain ⟨_, _, _, r, rfl⟩ := h.call.present
  intro _ _ e
  apply r.p.hits_mono
  simp only [Batch.far]
  intro x hx
  rw [Leaf.mem_pack] at hx ⊢
  exact fun j ↦ (r.d.seed j).far_antitone e (hx j)

lemma Chord.spell (h : Chord n X F G) :
    Spell (2*n) (X.tensor X) (overlay F G) where
  call := h.call
  top := by
    rw [show (-((2*n : ℕ):ℤ)) = -(n:ℤ) + -(n:ℤ) by omega]
    exact overlay_top h.left.top h.right.top
  bot := by
    rw [show ((2*n : ℕ):ℤ) = (n:ℤ) + n by omega]
    exact overlay_bot h.left.anti h.right.anti h.left.bot h.right.bot

lemma Call.through (h : Call n X F) (p : Pipe X Y) :
    Call n Y (p.hits ∘ F) := by
  intro b hb
  obtain ⟨_, _, _, r, hr⟩ := h b hb
  exact ⟨_, _, _, r.thenPipe (p.twist b), fun i => by
    rw [Program.far_thenPipe, Pipe.hits_twist, hr]; rfl⟩

lemma Spell.through (h : Spell n X F) {p : Pipe X Y} (hp : p.Full) :
    Spell n Y (p.hits ∘ F) where
  call := h.call.through p
  top := by simp [h.top, p.full_iff.mp hp]
  bot := by simp [h.bot, p.hits_bot]

lemma Chord.through [FiniteDimensional ℚ V]
    (h : Chord n X F G) {p : Pipe X Y} (hp : p.Full) :
    Chord n Y (p.hits ∘ F) (p.hits ∘ G) where
  left := h.left.through hp
  right := h.right.through hp
  call := by
    rw [show overlay _ _ = (p.tensor p).hits ∘ overlay F G from
      funext fun _ => (p.hits_tensor p h.left.anti h.right.anti _).symm]
    exact h.call.through (p.tensor p)

private lemma line_hom (hmono : X.mono = 1) (x : V) (hx : x ≠ 0)
    (stable : ∀ᶠ g in 𝓝 1, X.gal g (emb ℚ_[2] x) ∈ ℚ_[2] ∙ emb ℚ_[2] x) :
    ∃ (Y : Leaf ℚ) (f : ℚ →ₗ[ℚ] V),
      Y.mono = 1 ∧ Y.Hom X f ∧ Function.Injective f ∧ f 1 = x := by
  let f := LinearMap.toSpanSingleton ℚ V x
  have fx : f 1 = x := one_smul _ _
  have inj : Function.Injective f := smul_left_injective ℚ hx
  obtain ⟨e, he⟩ := (f.baseChange ℚ_[2]).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((BC.injective_bc ℚ_[2]).mpr inj))
  refine ⟨⟨1, fun g ↦ e ∘ₗ X.gal g ∘ₗ f.baseChange ℚ_[2]⟩, f, rfl,
    ⟨fun _ ↦ by rw [hmono]; rfl, ?_⟩, inj, fx⟩
  filter_upwards [stable] with g hg y
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg
  have hy : y = aug ℚ_[2] y • emb ℚ_[2] 1 := by
    apply (aug ℚ_[2]).injective
    simp
  have he' : e (emb ℚ_[2] x) = emb ℚ_[2] 1 := by
    simpa [fx] using LinearMap.congr_fun he (emb ℚ_[2] 1)
  rw [hy, map_smul, map_smul, map_smul, map_smul]
  simp [fx, ← hc, he']

lemma Spell.line (s : Spell n X F) (h : POendGoal) (hmono : X.mono = 1) (x : V)
    (stable : ∀ᶠ g in 𝓝 1, X.gal g (emb ℚ_[2] x) ∈ ℚ_[2] ∙ emb ℚ_[2] x) :
    ∃ i : ℤ, |i| ≤ n ∧ emb ℂ x ∈ F i ∧
      ∀ᶠ g in 𝓝 1, X.gal g (emb ℚ_[2] x) = cycl₂ g ^ (-i) • emb ℚ_[2] x := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  obtain ⟨Y, f, hm, hf, inj, rfl⟩ := line_hom hmono x hx0 stable
  let p := hf.reverse inj
  have hp : p.Full := hf.reverse_full inj
  -- The line has some edge index i in range.
  obtain ⟨i, hi, htop, hbot⟩ := p.exists_edge (F := F)
    (show -(n:ℤ) ≤ n by omega)
    (by rw [s.top]; exact p.full_iff.mp hp)
    (by rw [s.bot, p.hits_bot])
  refine ⟨i, abs_le.mpr hi, ?_, ?_⟩
  · have : emb ℂ 1 ∈ p.hits (F i) := htop.symm ▸ Submodule.mem_top
    rw [show p = hf.reverse inj from rfl, Leaf.Hom.hits_reverse, Submodule.mem_comap,
      baseChange_emb] at this
    exact this
  -- Twist the program to make this index zero; marker rule then applies.
  obtain ⟨_, _, _, r, hr⟩ := s.call i (abs_le.mpr hi)
  have hloc := h.marker (Y.twist i) hm (r.thenPipe (p.twist i))
    (by rw [Program.far_thenPipe, Pipe.hits_twist, hr, zero_add, htop])
    (by rw [Program.far_thenPipe, Pipe.hits_twist, hr, add_comm, hbot])
  filter_upwards [hloc, (hf.twist i).gal] with g hg he
  specialize he (emb ℚ_[2] 1)
  rw [hg, End.one_apply, baseChange_emb] at he
  change _ = cycl₂ g ^ i • X.gal g _ at he
  symm
  conv_lhs => rw [he, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (cycl₂_ne_zero g))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
