module

public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.Jets.PrismLift
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Jets.Main

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

local notation "p" => v.resPrime.val

private def reindex (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])

variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

private def ghost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) :
    BProbe Z.series I (X Z b) :=
  if hs : s.1 ≤ b.shifts then
    ((high Z hκ b hs).heights I g).pull
      (fun j => (listen Z b s.1 ((reindex v).symm s.2) j).toAddMonoidHom)
  else ⊥

variable {Z hκ b}
variable {s : Slot v.resPrime K}

local notation "F" => mainProbe Z hκ b
local notation "G" => ghost Z hκ b

private lemma ghost_tracks (hs : s.1 ≤ b.shifts) (I : Sector) :
    Tracks (G s I) := by
  unfold ghost
  simp only [dite_eq_left hs]
  exact ((high Z hκ b hs).tracks I).pull _

private lemma ghost_le (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    G s I g ≤ F I g := by
  refine BProbe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht,hb⟩ := has_main.mp hx
  rw [ghost, dite_eq_left hs, BProbe.has_pull]
  let τ := (reindex v).symm s.2
  refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
    (high Z hκ b hs).has_mul (fun j => branch Z b τ j (Over.basis K i))
      (has_late Z hκ b hs g (hb i)))).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)⟩
  change _ = listen Z b _ _ _ _
  rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

private lemma ghost_killed (hC : Placed Z b C) (hs : s.1 ≤ b.shifts)
    (I : Sector) (g : Strip b) :
    (G s I g).pull (C.act (P.eta s)) = ⊥ := by
  rw [ghost, dite_eq_left hs, BProbe.pull_pull]
  let τ := (reindex v).symm s.2
  have he : emb v τ = s.2 := (reindex v).apply_symm_apply _
  have h := hC.eta s.1 τ
  rw [he, Prod.mk.eta] at h
  refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change listen Z b s.1 τ j (C.rep _ j * x) = 0
  rw [map_mul, hj, zero_mul]

variable (hκ)

private def assemble (hC : Placed Z b C) : Frame Z.series P b where
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  «F» := F
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg _ := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := G
  ghost_le := ghost_le
  ghost_killed := ghost_killed hC
  sup_ghost hs I := (ghost_tracks hs I).sup
  interp_ghost hs I := (ghost_tracks hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply (BProbe.cap_pull_le ..).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [ghost, dite_eq_left hs]
    exact le_cap_high Z hκ b hs I hD hg _

private lemma realized (hC : Placed Z b C) : Realized (assemble hκ hC) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has ((G (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindex v).symm (emb v τ) = τ := (reindex v).symm_apply_apply τ
  rw [ghost, dite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  rw [e]
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩

end Build

/-- The lower jet theorem. The hypotheses are two other components:
the profile laws, and the arithmetic prisms. -/
public theorem lower [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Prisms K) : Lower K := by
  intro v
  obtain ⟨P,hP⟩ := h v.resPrime
  refine ⟨P, ?_⟩
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b hP
  exact ⟨_, realized hκ hC⟩

end OAI.NumberTheory.Beal.Jets
