module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Play
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Price

/-!
# Model prices and extension from home
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


open Module

section

variable {F : Type} [Field F] {I : Tracks}

/-- Converse purity test from the Euler relation. -/
lemma music_pure (C : Music F I) (h : (finrank F C.C.H1 : ℤ) = I.charge) :
    C.C.Pure := by
  have := C.finite0
  have := C.finite1
  have := C.finite2
  have e : Function.Exact C.C.d0' C.C.q1 := fun _ => C.C.q1_eq_zero'
  have h0 := C.C.d0'.finrank_range_add_finrank_ker
  have h1 := C.C.q1.finrank_range_add_finrank_ker
  have h2 : finrank F C.C.d1.range + finrank F C.C.Z = finrank F C.C.X1 :=
    C.C.d1.finrank_range_add_finrank_ker
  have h3 := C.C.d1.range.finrank_le
  rw [e.linearMap_ker_eq, LinearMap.range_eq_top.mpr C.C.q1_surjective, finrank_top] at h1
  rw [Tracks.charge, ← finrank_eq_card_basis C.b0, ← finrank_eq_card_basis C.b1,
    ← finrank_eq_card_basis C.b2] at h
  apply Trio.Pure.mk'
  · have ke : LinearMap.ker C.C.d0' = LinearMap.ker C.C.d0 := LinearMap.ker_codRestrict ..
    rw [← LinearMap.ker_eq_bot, ← ke, ← Submodule.finrank_eq_zero]
    omega
  · exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

end

open Module
variable {c : Coord V} {hc : c.Integral} {s : Seed hc}
variable {ι κ : Type}

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
variable {w : K} {hw : ‖w‖ < 1}
local notation "E" => c.et w hw
local notation "A" => CRep.liveTrio (c.et w hw)

namespace Model
variable (b : Model s hw)

/-- Cohomology of the model is the true cohomology. -/
def eqv : b.music.C.H1 ≃ₗ[K] (A).H1 :=
  LinearEquiv.ofBijective b.play.h1 b.quasi.bij1

lemma eqv_apply (x) : b.eqv x = b.play.h1 x := rfl

lemma eqv_q (z) : b.eqv (b.music.C.q1 z) = (A).q1 (b.play.z z) := b.play.h1_q1 _

lemma pure_iff : b.music.C.Pure ↔ (A).Pure := b.quasi.pure_iff

/-- Frame in model cohomology. -/
def frame (x : Basis ι K (A).H1) : Basis ι K b.music.C.H1 :=
  x.map b.eqv.symm

lemma eqv_frame (x : Basis ι K (A).H1) (i) : b.eqv (b.frame x i) = x i := by
  rw [frame, Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- The price attached by this model to a frame. -/
def bill (x : Basis ι K (A).H1) : ℝ :=
  b.music.price p (b.frame x)

lemma bill_change [Fintype ι] (h : (A).Pure) (x : Basis ι K (A).H1) (y : Basis κ K (A).H1) :
    b.bill x + weigh p x y = b.bill y := by
  have := b.music.price_change p (b.pure_iff.mpr h) (b.frame x) (b.frame y)
  unfold frame at this
  rw [weigh_map] at this
  exact this


include b

lemma card [Fintype ι] (h : (A).Pure) (x : Basis ι K (A).H1) :
    Fintype.card ι = Fintype.card c.ι := by
  have := (b.music.card_eq_charge (b.pure_iff.mpr h) (b.frame x)).trans s.tracks_charge
  omega

lemma pure_of_card [Fintype ι] (x : Basis ι K (A).H1)
    (h : Fintype.card ι = Fintype.card c.ι) : (A).Pure :=
  b.pure_iff.mp (music_pure _ (by
    rw [finrank_eq_card_basis (b.frame x), h, s.tracks_charge]))

variable {K' : Type} [NormedField K'] [NormedAlgebra ℚ_[p] K']
  [IsUltrametricDist K'] [CompleteSpace K']
variable {w' : K'} {hw' : ‖w'‖ < 1}

local notation "A'" => CRep.liveTrio (c.et w' hw')

lemma bill_align [Fintype ι] (b' : Model s hw') (hy : (A').Pure)
    (σ : K →A[ℚ_[p]] K') (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hs : σ w = w') (h : b.Align b' σ hs)
    (x : Basis ι K (A).H1) (y : Basis ι K' (A').H1)
    (e : ∀ i, (c.etMap σ.toAlgHom σ.cont hw hw' hs).h1 (x i) = y i) :
    (A).Pure ∧ b.bill x = b'.bill y := by
  have hx := b.pure_of_card x (b'.card hy y)
  refine ⟨hx, (h.map.price p (b.pure_iff.mpr hx) (b'.pure_iff.mpr hy) hσ _ _ (fun i => ?_)).symm⟩
  have hh := congrArg (fun f => f.h1 (b.frame x i)) h.comm
  dsimp only at hh
  rw [Trio.Map.comp_h1, Trio.Map.comp_h1, ← b.eqv_apply, b.eqv_frame, e] at hh
  exact b'.eqv.injective (hh.trans (b'.eqv_frame y i).symm)

end Model

variable (K) (p) in
def scalar : ℚ_[p] →A[ℚ_[p]] K where
  __ := Algebra.ofId ℚ_[p] K
  cont := continuous_algebraMap _ _

lemma zeroBound (p : Nat.Primes) : ‖(0 : ℚ_[p])‖ < 1 := by simp

lemma Model.extend_home [Fintype ι]
    (a : Model s (zeroBound p)) (u : Basis ι ℚ_[p] V.H1)
    {h0 : ‖(0 : K)‖ < 1} (hy : (c.et 0 h0).liveTrio.Pure)
    (y : Basis ι K (c.et 0 h0).liveTrio.H1) (e : ∀ i, c.etLift K (u i) = y i) :
    (c.et 0 (zeroBound p)).liveTrio.Pure ∧
    ∃ b : Model s h0, b.bill y = a.bill (u.map c.etHere) := by
  let σ := scalar p K
  obtain ⟨b,h⟩ := Model.exists_align σ (map_zero _) (spec_le σ) a h0
  obtain ⟨hx,he⟩ := a.bill_align b hy σ (fun _ => norm_algebraMap' ..) _ h
    (u.map c.etHere) y (fun i => by rw [Basis.map_apply]; exact e i)
  exact ⟨hx, b, he.symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
