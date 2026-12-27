module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Rare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Edge


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Paired Dyad
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated]

open Metric MeasureTheory Potential Potential.Local

private lemma sh_add {f g : ℂ → EReal} {s : Set ℂ} (hf : SH f s) (hg : SH g s) :
    SH (fun z => f z + g z) s where
  isOpen := hf.isOpen
  ne_top hz := EReal.add_ne_top (hf.ne_top hz) (hg.ne_top hz)
  usc hz := (hf.usc hz).add' (hg.usc hz)
    (EReal.continuousAt_add (.inl (hf.ne_top hz)) (.inr (hg.ne_top hz)))
  leMean_circ {z r} hz hr hi := by
    have hm := hi (mem_closedBall_self hr.le)
    obtain ⟨h,k⟩ : f z ≠ ⊥ ∧ g z ≠ ⊥ := by simpa using hz
    rw [EReal.toReal_add (hf.ne_top hm) h (hg.ne_top hm) k]
    exact (hf.leMean_circ h hr hi).add (hg.leMean_circ k hr hi)

variable {T : ZMod 2 → Ban ℂ S} {F : Crew T} {c : ℂ}

def bar (F : Crew T) (i : ZMod 2) (z : ℂ) := Det.D ((F.d z).p i)

open ArcCat in
lemma Tuned.sh (h : Tuned F c) (i) : SH (bar F i) (ball c 1) := by
  obtain ⟨b,hb⟩ := h
  have hm : Meter c (b.p i) (fun z => (F.d z).p i - 𝟙 _) := hb.meter .p i
  obtain ⟨f,hf,hv,-⟩ := Germ.Impl.thin_inside c zero_lt_one _ hm.marked.recurs.thin
  have hn : NColumn (f + 𝟙 _ - 𝟙 _) := by simpa
  refine Germ.Impl.nuclear_sh hn fun z hz => ?_
  have hd : ‖z-c‖ < 1 := by rwa [← dist_eq_norm]
  rw [Functor.map_add, CategoryTheory.Functor.map_id, ← value_mem, hv hz]
  simp [bar,(hm.agrees hd.le).tsum_eq]

  exact congrArg _ (sub_add_cancel _ _)

variable {R : ℤ → Ban ℂ S}

lemma Concert.across {G : Crew R} (h : Concert G c)
    (z : ℂ) (hz : z ∈ closedBall c 1) :
    AcrossParity (G.d z).p (G.fold.ev z) := by
  intro i
  refine ⟨Iso.refl _,fun j => ?_⟩
  simpa using! (h.steps hz).p.comm _ _ j.2

/-- Regularity somewhere, in addition to analytic fold. -/
structure Key (F : Crew T) (p : ℂ → ∀ j, R j ⟶ R j) (c : ℂ) : Prop where
  tuned : Tuned F c
  across : ∀ z ∈ closedBall c 1, AcrossParity (p z) (F.ev z)
  ex : ∃ z ∈ ball c 1, burden (p z) < ∞

lemma Concert.key {G : Crew R} (h : Concert G c)
    (hx : ∃ z ∈ ball c 1, burden (G.d z).p < ∞) :
    Key G.fold (fun z => (G.d z).p) c := ⟨h.tuned,h.across,hx⟩

namespace Key

variable {p : ℂ → ∀ j, R j ⟶ R j} (h : Key F p c) {z : ℂ}
include h

lemma diagonal (hz : z ∈ ball c 1) : Diagonal (p z) (F.ev z) :=
  ⟨h.across z (ball_subset_closedBall hz), h.tuned.pivot (ball_subset_closedBall hz)⟩

lemma regular_iff (hz : z ∈ ball c 1) :
    burden (p z) < ∞ ↔ ∀ i, bar F i z ≠ ⊥ := by
  simp only [bar, Det.D_ne_bot_iff]
  exact (h.diagonal hz).regular_iff.symm

lemma proper (i) : Proper (bar F i) (ball c 1) := by
  obtain ⟨z,hz,hr⟩ := h.ex
  exact (h.tuned.sh i).proper (convex_ball _ _).isPreconnected
    ⟨z,hz,(h.regular_iff hz).mp hr i⟩

lemma polar :
    ∃ g, Proper g (ball c 1) ∧ ∀ z ∈ ball c 1, (g z ≠ ⊥ ↔ burden (p z) < ∞) := by
  have e (z : ℂ) (hz : z ∈ ball c 1) :
      bar F 0 z + bar F 1 z ≠ ⊥ ↔ burden (p z) < ∞ := by
    rw [h.regular_iff hz]
    simp
    refine ⟨fun ⟨h₀,h₁⟩ i => ?_,fun h => ⟨h 0,h 1⟩⟩
    rcases (show i = 0 ∨ i = 1 from by revert i; decide) with rfl | rfl <;> assumption
  obtain ⟨z,hz,hr⟩ := h.ex
  exact ⟨_, (sh_add (h.tuned.sh 0) (h.tuned.sh 1)).proper
    (convex_ball _ _).isPreconnected ⟨z,hz,(e z hz).mpr hr⟩, e⟩

lemma ae : ∀ᵐ z, z ∈ ball c 1 → burden (p z) < ∞ := by
  obtain ⟨g,hg,e⟩ := h.polar
  filter_upwards [hg.ae_ne_bot] with z h hz
  exact (e z hz).mp (h hz)

lemma curvature : ∃ μ, HasCurvature (fun z => imprint (p z)) μ (ball c 1) := by
  obtain ⟨μ,hμ⟩ := (h.proper 1).exists_riesz
  obtain ⟨ν,hν⟩ := (h.proper 0).exists_riesz
  refine ⟨_, (hμ.curv.sub hν.curv).congr ((ae_restrict_iff' measurableSet_ball).mpr ?_)⟩
  filter_upwards [h.ae] with z hr hz
  exact ((h.diagonal hz).formula (hr hz)).symm

variable (hac : Acyclic (F.ev c)) {s : Set ℂ} (hs : s ∈ 𝓝 c)
include hac hs

lemma select (q : ℂ → Prop) (hq : ∃ᶠ z in ap c, q z) :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 c) ∧ TightFill (F.ev ∘ a) ∧ (∀ n, a n ∈ s) ∧
      (∀ n, a n ∈ ball c 1) ∧ (∀ n, burden (p (a n)) < ∞) ∧ ∀ n, q (a n) := by
  have e : ∀ᶠ z in ap c, z ∈ s ∧ z ∈ ball c 1 ∧ burden (p z) < ∞ := by
    filter_upwards [ap_le_nhds c hs, ap_le_nhds c (ball_mem_nhds c zero_lt_one),
      ap_le_ae c h.ae] with z hs hz hr
    exact ⟨hs,hz,hr hz⟩
  obtain ⟨a,ha,ht,hf⟩ := h.tuned.select hac _ (hq.and_eventually e)
  exact ⟨a,ht,hf,fun n => (ha n).2.1, fun n => (ha n).2.2.1,
    fun n => (ha n).2.2.2, fun n => (ha n).1⟩

/-- Approximate value at an acyclic center; then apply
`HasCurvature.exp_mean` (also gives no atom). -/
theorem value (hw : ∀ a : ℕ → ℂ, Tendsto a atTop (𝓝 c) → (∀ n, a n ∈ s) →
    TamedPair (F.ev ∘ a)) :
    Tendsto (fun z => imprint (p z)) (ap c) (𝓝 (τ (F.ev c))) := by
  intro U hU
  by_contra np
  obtain ⟨a,ht,hf,ha,hb,hr,hn⟩ := h.select hac hs (fun z => imprint (p z) ∉ U)
    (fun he => np (he.mono fun _ => not_not.mp))
  have t := hw a ht ha
  have xc : TrimPair (F.ev c) :=
    (hw (fun _ => c) tendsto_const_nhds (fun _ => mem_of_mem_nhds hs)).trimPair 0
  have hlim : Tendsto (fun n => τ (F.ev (a n))) atTop (𝓝 (τ (F.ev c))) :=
    τ_tendsto_tamed (F.ev c) (fun n => F.d (a n)) (fun n => F.diff _) t hf xc hac
      (fun j i => (h.tuned.continuousAt j i).tendsto.comp ht)
  obtain ⟨n,hU⟩ := (hlim.eventually (p := fun x => x ∈ U) hU).exists
  apply hn n
  rw [(h.diagonal (hb n)).torsion (hr n) (t.trimPair n)]
  exact hU

end Key
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
