module

public import OAI.Geometry.PlaneColoring.Parity.Stripes
import OAI.Geometry.PlaneColoring.OneSidedCircleTangents
import OAI.Geometry.PlaneColoring.LocalCoverGeometry
import OAI.Geometry.PlaneColoring.Cover.BeamTangents
import OAI.Geometry.PlaneColoring.PhaseSymmetries

/-!
# Records on the rim and mates

The record consists of closed predicates, and captures the palette and
interface graph as well as liveness. The latter gives the persistence rule
for pair blockers.

We show how the mate data is compatible with symmetries, and how recurrence
of a rim membership gives a tangent.
-/

public section

namespace OAI.Geometry.PlaneColoring.Parity

open Words Filter Set _root_.Topology

variable {H : Cover} {x y : ℂ} {θ : ℝ} {p : Palette}

lemma persists [H.Good] (hle : record H y ≤ record H x)
    (hp : p.card = 2) (hl : H.Letter x p) (hsub : p ⊆ H.M y) :
    H.Letter y p := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hp
  by_contra hn
  have hlive := (H.live_pair_iff (hsub (show a ∈ _ by simp)) (hsub (show b ∈ _ by simp))).mpr
    (fun h => hn h.letter)
  exact hl.not_live (hle.2.2 hlive)

lemma record_link [H.Good] (e : record H x = record H y) (hp : p.card = 2) :
    H.Letter x p ↔ H.Letter y p := by
  have go {x y : ℂ} (e : record H x = record H y) (hl : H.Letter x p) :
      H.Letter y p := by
    have hb : H.Blocker x p := ⟨hl,hp.ge⟩
    exact persists e.ge hp hl (hb.subset.trans e.le.1)
  exact ⟨go e,go e.symm⟩

lemma eventually_record_le (H : Cover) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, record H y ≤ record H x := by
  have live : ∀ᶠ y in 𝓝 x, ∀ p, H.Live y p → H.Live x p := by
    refine eventually_all.mpr fun p => ?_
    by_cases h : H.Live x p
    · exact Eventually.of_forall fun _ _ => h
    · exact ((H.isClosed_live p).isOpen_compl.eventually_mem h).mono fun _ hn h => (hn h).elim
  filter_upwards [H.eventually_M_subset x,H.eventually_edge_local x,live] with y hm he hl
  exact ⟨hm,fun p => he p.1 p.2,fun p => hl p⟩

lemma eventually_tip_le (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) :
    ∀ᶠ β in germ θ t, ∀ k, record H (tip x β k) ≤ record H (tip x θ k) := by
  refine eventually_all.mpr fun k => ?_
  have hc : Continuous (fun β => tip x β k) := by unfold tip; fun_prop
  exact (hc.continuousAt.eventually (eventually_record_le ..)).filter_mono germ_le

private lemma relabel_le (h : record H x ≤ record H y) (σ : Equiv.Perm Color) :
    record (H.relabel σ) x ≤ record (H.relabel σ) y := by
  refine ⟨?_, ?_, ?_⟩
  · change (H.relabel σ).M x ⊆ (H.relabel σ).M y
    rw [Cover.M_relabel,Cover.M_relabel]
    exact Finset.image_subset_image h.1
  · rintro ⟨a,b⟩
    change (H.relabel σ).Edge x a b → (H.relabel σ).Edge y a b
    obtain ⟨a,rfl⟩ := σ.surjective a
    obtain ⟨b,rfl⟩ := σ.surjective b
    rw [Cover.edge_relabel,Cover.edge_relabel]
    exact fun he => h.2.1 (show (a,b) ∈ _ from he)
  · intro p
    change (H.relabel σ).Live x p → (H.relabel σ).Live y p
    rw [← show (p.image σ.symm).image σ = p by simp [Finset.image_image]]
    rw [Cover.live_relabel,Cover.live_relabel]
    exact fun hl => h.2.2 hl

lemma tip_tangent {k : Hex} {c : Color} (h : ∃ᶠ β in germ θ true, c ∈ H.M (tip x β k)) :
    H.Tangent (tip x θ k) c (θ + k.val + 3/2) := by
  have ha : Tendsto (· + (k.val : ℝ)) (germ θ true) (germ (θ+k.val) true) :=
    (map_add_germ ..).le
  have hb : Tendsto (fun β => tip x β k) (germ θ true) (beam (tip x θ k) (θ+k.val+3/2)) :=
    (circle_beam_gt ..).comp ha
  intro hn
  exact h ((hb.eventually hn).mono fun _ h hm => h (H.mem_M.mp hm))

private lemma angle_rot (θ : ℝ) (k i : Hex) :
    ray (θ + k.val + i.val) = ray (θ + (i+k).val) := by
  simpa [add_comm k i] using (ray_hex_add θ k i.val).symm

lemma tip_rot (x : ℂ) (θ : ℝ) (k i : Hex) :
    tip x (θ+k.val) i = tip x θ (i+k) :=
  congrArg (x + ·) (angle_rot θ k i)

lemma Recurring.rot (h : Recurring H x θ) (k : Hex) : Recurring H x (θ+k.val) := by
  refine ⟨h.ordinary.add_nat _,?_,?_⟩
  · intro w
    obtain ⟨w,rfl⟩ := (rho k).surjective w
    rw [Cover.cl_add_hex,Cover.cl_add_hex]
    exact fun hw => h.repeat_words hw
  · intro i c
    rw [tip_rot]
    intro hc
    exact (h.tangent _ c hc).congr (by
      rw [ray_add _ (3/2),ray_add (θ + k.val + i.val),angle_rot])

lemma Recurring.relabel (h : Recurring H x θ) (σ : Equiv.Perm Color) :
    Recurring (H.relabel σ) x θ := by
  refine ⟨h.ordinary.relabel σ,?_,?_⟩
  · intro w
    obtain ⟨w,rfl⟩ := (rename σ).surjective w
    rw [Cover.cl_relabel,Cover.cl_relabel]
    exact fun hw => h.repeat_words hw
  · intro i c
    obtain ⟨c,rfl⟩ := σ.surjective c
    simpa [Cover.tangent_relabel] using h.tangent i c

variable {p₀ q₀ : Shot} {b : Bool}

lemma Mate.rot (h : Mate H x p₀ q₀ b) (k : Hex) :
    Mate H x (p₀.rot k) (q₀.rot k) (b ^^ parity k) := by
  refine ⟨?_,h.anchor_rec.rot k,h.mate_rec.rot k,?_,?_,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := h.gap
    dsimp only [Shot.rot]
    constructor <;> linarith
  · rw [show (!(b ^^ parity k)) = ((!b) ^^ parity k) by cases b <;> cases parity k <;> rfl]
    exact h.firm.rot k
  · exact fun t => congrArg (rho k) (h.swaps t)
  · ext w
    obtain ⟨w,rfl⟩ := (rho k).surjective w
    dsimp only [Shot.rot]
    rw [Cover.cl_add_hex,Cover.cl_add_hex,h.repeats]
  · intro i
    dsimp only [Shot.rot]
    rw [tip_rot,tip_rot,h.tips]

lemma Mate.relabel (h : Mate H x p₀ q₀ b) {σ : Equiv.Perm Color} (hσ : σ 5 = 5) :
    Mate (H.relabel σ) x (p₀.relabel σ) (q₀.relabel σ) b := by
  refine ⟨h.gap,h.anchor_rec.relabel σ,h.mate_rec.relabel σ,h.firm.relabel hσ,?_,?_,?_⟩
  · exact fun t => congrArg (rename σ) (h.swaps t)
  · ext w
    obtain ⟨w,rfl⟩ := (rename σ).surjective w
    dsimp only [Shot.relabel]
    rw [Cover.cl_relabel,Cover.cl_relabel,h.repeats]
  · exact fun i => le_antisymm (relabel_le (h.tips i).le σ) (relabel_le (h.tips i).ge σ)

end OAI.Geometry.PlaneColoring.Parity
