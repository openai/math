module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Statement
import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Inversion
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Solve for exact endpoints

We abstract the endpoint problem using `Candidate`: to leading order
the endpoint is the dictionary displacement. This covers both the
unperturbed compact flow for registration and the perturbed implementation
for micro patches.

The batch solver produces coefficients simultaneously at all indices
of a hyperfinite family, as a `ColArray`, i.e. nearly internal.
It also preserves analytic discs (with no joint NI assumption there).
The input endpoint targets need not be volume-preserving for these results;
perfect endpoint realization is promised when they are.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open MotionJet
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Asymptotic.CW.RegSolver

open GermDictionary
open scoped FastCol

def Goal [Scale] (ε : ℝ) (F : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  Germ (fun x => F x - x) (ε^2)

end HarmonicTransfer.Asymptotic.CW.RegSolver

namespace HarmonicTransfer.Asymptotic.CW.Calibrate

open GermDictionary Function Metric Set
open scoped FastCol

variable [Scale]

abbrev Map := AsymptoticVector3 → AsymptoticVector3
def Volume (f : Map) : Prop :=
  ∀ x ∈ GermDictionary.B, (jacobianWithin univ f x).det = 1

structure Candidate (ε : ℝ) (q : Q) (f : Map) : Prop where
  plate : Patch.Plate f
  close (x) (hx : x ∈ GermDictionary.B) : ‖f x - x - d.output q x‖ ≤ ε^2

section

variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]

structure Aim (ε : ℝ) (f : Ultra ι → Map) : Prop where
  disp (j) : Germ (fun x => f j x - x) (ε^2)
  ni : NearlyInternalOn (uncurry f) (univ ×ˢ GermDictionary.B)

structure Trial (ε : ℝ) (g : Ultra ι → Q → Map) : Prop where
  ok (j : Ultra ι) (q : Q) : ‖q‖ ≤ ε → Candidate ε q (g j q)
  ni {q : Ultra ι → Q} : NearlyInternal q → (∀ j, ‖q j‖ ≤ ε) →
    NearlyInternalOn (fun p => g p.1 (q p.1) p.2) (univ ×ˢ GermDictionary.B)

structure Hits (ε : ℝ) (f : Ultra ι → Map) (g : Ultra ι → Q → Map)
    (q : Ultra ι → Q) : Prop where
  ni : NearlyInternal q
  bound (j) : ‖q j‖ ≤ ε^2
  matches_vol (j) : Volume (f j) → EqOn (g j (q j)) (f j) GermDictionary.B

variable (ι) in
structure Solver (ε : ℝ) where
  coeff : (Ultra ι → Map) → (Ultra ι → Q → Map) → Ultra ι → Q
  works {f : 𝓡 → Ultra ι → Map} {g : 𝓡 → Ultra ι → Q → Map} :
    (∀ z, ‖z‖ < 1 → Aim ε (f z)) →
    (∀ z, ‖z‖ < 1 → Calibrate.Trial ε (g z)) →
    (∀ j, ∀ x ∈ GermDictionary.B, Disc (fun z => f z j x)) →
    (∀ j, ∀ x ∈ GermDictionary.B, RigOn (fun p : 𝓡 × Q => g p.1 j p.2 x)
      ({z | ‖z‖ < 1} ×ˢ {q | ‖q‖ ≤ ε})) →
    (∀ z, ‖z‖ < 1 → Hits ε (f z) (g z) (coeff (f z) (g z))) ∧
    ∀ j, Disc (fun z => coeff (f z) (g z) j)

end

/-! ### The linearized displacement -/

theorem v_disc {q : 𝓡 → Q} (hq : Disc q) (t : 𝓡) (x : AsymptoticVector3) :
    Disc (fun z => d.v (q z) t x) := by
  let L : Q →ₗ[𝓡] AsymptoticVector3 :=
    { toFun := fun p => d.v p t x
      map_add' := fun _ _ => good.add _ _ t x
      map_smul' := fun _ _ => good.smul _ _ t x }
  exact hq.map (L.mkContinuous 1
    (fun p => (GermDictionary.good.v_jetNorm p t x).norm.trans_eq (one_mul _).symm))

omit [Scale] in
theorem sq_le_self {a : ℝ} (h : 0 ≤ a) (k : a ≤ 1) : a^2 ≤ a := by
  rw [sq]
  exact mul_le_of_le_one_right h k

variable {ε : ℝ}

theorem Candidate.delta {q : Q} {g} (hg : Candidate ε q g) :
    Germ (fun x => g x - x - d.output q x) (ε^2) :=
  Germ.rebind (Germ.sub (Germ.sub hg.plate.toGerm Germ.id)
    (good.output_germ q)) hg.close

theorem Candidate.displacement {q : Q} {g} (hg : Candidate ε q g) (hq : ‖q‖ ≤ ε^2) :
    Germ (fun x => g x - x) (ε^2) := by
  have h := Germ.mono (Germ.add hg.delta (good.output_germ q)) (max_le le_rfl hq)
  simpa only [sub_add_cancel] using h

/-! ### Strict iteration -/

section

variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]

private def update (f : Ultra ι → Map) (g : Ultra ι → Q → Map)
    (u : ColArray ι Q₀) (j : Ultra ι) : Map :=
  let q := cget u j
  fun x => f j x - x - (g j q x - x - d.output q x)

variable {f : Ultra ι → Map} {g : Ultra ι → Q → Map}

private theorem update_fam (hf : Aim ε f) (hg : Calibrate.Trial ε g)
    {u} (hu : ‖u‖ ≤ ε) : Family (update f g u) (ε^2) where
  germ j := Germ.mono (Germ.sub (hf.disp j)
    (hg.ok j _ ((norm_cget_le u j).trans hu)).delta) (max_le le_rfl le_rfl)
  ni := by
    have nu := ColArray.ni u
    have gn := hg.ni nu (fun j => (norm_cget_le u j).trans hu)
    have no := good.output_ni.comp (S := (univ : Set (Ultra ι)) ×ˢ GermDictionary.B)
      ((nu.comp NearlyInternalOn.id.fst (mapsTo_univ _ _)).prod NearlyInternalOn.id.snd)
        (mapsTo_univ _ _)
    exact (hf.ni.sub NearlyInternalOn.id.snd).sub ((gn.sub NearlyInternalOn.id.snd).sub no)

private theorem hit_of_fixed {l : (Ultra ι → Map) → ColArray ι Q₀}
    (hp : 0 < ε) (hs : ε < 1) (hl : LiftBatch d l)
    (hf : Aim ε f) (hg : Calibrate.Trial ε g)
    {u} (hu' : ‖u‖ ≤ ε) (hfp : l (update f g u) = u) :
    Hits ε f g (cget u) := by
  have hu : ‖u‖ ≤ ε^2 := (congrArg norm hfp).symm.trans_le <| hl.bound (update_fam hf hg hu')
  have b j := (norm_cget_le u j).trans hu
  refine ⟨ColArray.ni u, b, ?_⟩
  intro j hv
  have hc := hg.ok j _ ((norm_cget_le u j).trans hu')
  refine eq_of_seen (hc.displacement (b j)) (hf.disp j)
    ((sq_le_self hp.le hs.le).trans_lt hs) hc.plate.det hv ?_
  have hsaw := hl.seen (update_fam hf hg hu') j
  rw [hfp] at hsaw
  intro x hx i hi
  have e := hsaw x hx i hi
  simp only [update, Pi.sub_apply] at e
  linear_combination e

theorem solver [∀ i, Nonempty (ι i)] (hp : 0 < ε) (hs : ε < 1) :
    Nonempty (Calibrate.Solver ι ε) := by
  obtain ⟨l, hl⟩ := good.batch ι
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓡, ‖θ‖ = ε := NormSurj.exists_eq hp
  refine ⟨⟨fun f g => cget (boxLimit fun u => l (update f g u)), ?_⟩⟩
  intro f g hf hg df dg
  let F z u := l (update (f z) (g z) u)
  have hr : RigOn (uncurry F) ({z | ‖z‖ < 1} ×ˢ closedBall 0 ε) := by
    intro p dp mp
    have hm z hz := (mp z hz).1
    have hu z hz := mem_closedBall_zero_iff.mp (mp z hz).2
    refine hl.disc (fun z hz => ⟨_, update_fam (hf _ (hm _ hz)) (hg _ (hm _ hz)) (hu z hz)⟩) ?_
    intro j x hx
    have dq := dp.snd.map (cgetL j)
    have dd := dg j x hx (dp.fst.prodMk dq) fun z hz =>
      ⟨hm _ hz, (norm_cget_le ..).trans (hu _ hz)⟩
    exact (((df j x hx).compose_open dp.fst hm).sub (.const x)).sub
      ((dd.sub (.const x)).sub (good.output_disc dq hx))
  have hb z hz u (hu : ‖u‖ ≤ ε) : ‖F z u‖ ≤ ε^2 :=
    hl.bound (update_fam (hf z hz) (hg z hz) hu)
  have hk := IsBox.closedBall (X := ColArray ι Q₀) hp.le
  obtain ⟨d, h⟩ := hk.boxLimit_spec F hr (hθ.trans_lt hs) (by
    intro z hz u hu
    refine ⟨_, ?_, smul_inv_smul₀ (norm_pos_iff.mp (hθ.symm ▸ hp)) _⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hθ, inv_mul_le_iff₀ hp, ← sq]
    exact hb z hz _ (mem_closedBall_zero_iff.mp hu))
  refine ⟨?_, fun j => (d Disc.id (fun _ => id)).map (cgetL j)⟩
  intro z hz
  obtain ⟨m, hfp, _⟩ := h z hz
  exact hit_of_fixed hp hs hl (hf z hz) (hg z hz)
    (mem_closedBall_zero_iff.mp (hk.smul_subset (hθ.trans_le hs.le) m)) hfp

end

/-! ### The ideal compact flow -/

theorem fuel {q : Q} (hq : ‖q‖ ≤ ε) (hs : ε < 1) :
    Tiny.Fuel 1 ε 1 (d.v q) where
  small := hs
  reg := good.reg q
  jet p := (good.jetNorm q p).mono hq
  sol := good.div q
  supp _ {x} hx := by
    by_contra h
    apply not_le_of_gt hx
    exact (clen_le_two_mul_cmag x).trans
      ((mul_le_mul_of_nonneg_left (good.supp h).1.le zero_le_two).trans (by norm_num))
  silent ht := by
    funext x
    by_contra h
    exact ht (Ioo_subset_Ioo (by norm_num) (by norm_num) (good.supp h).2)

def ideal (q : Q) : Map := Tiny.step (d.v q) 0 1

theorem ideal_candidate {q : Q} (hq : ‖q‖ ≤ ε) (hs : ε < 1) :
    Candidate ε q (ideal q) := by
  have h := (fuel hq hs).good
  refine ⟨Patch.plate_step_of_superset h (fun t _ x _ => good.div q t x)
    (subset_univ _) trivial trivial, ?_⟩
  intro x _
  exact (h.linear trivial trivial trivial).trans_eq (by rw [div_one, sq])

theorem ideal_trial {ι} (hs : ε < 1) :
    Calibrate.Trial ε (fun _ : Ultra ι => ideal) where
  ok _ _ hq := ideal_candidate hq hs
  ni {q} hq hb := by
    have joint := Tiny.Good.step_ni_param (S := univ) (fun j _ => (fuel (hb j) hs).good)
      (good.ni.comp ((hq.comp NearlyInternalOn.id.fst (mapsTo_univ _ _)).prod NearlyInternalOn.id.snd)
        (mapsTo_univ _ _))
    exact joint.comp (NearlyInternalOn.id.fst.prod
      ((NearlyInternalOn.const 0).prod ((NearlyInternalOn.const 1).prod NearlyInternalOn.id.snd)))
      fun _ _ => ⟨trivial, trivial, trivial, trivial⟩

theorem ideal_rig (hs : ε < 1) (x) :
    RigOn (fun p : 𝓡 × Q => ideal p.2 x) ({z | ‖z‖ < 1} ×ˢ {q | ‖q‖ ≤ ε}) :=
  fun _ dp mp => Tiny.disc_step (fun z hz => (fuel (mp z hz).2 hs).good)
    (fun t _ x _ => v_disc dp.snd t x) trivial trivial trivial

theorem aim_const {ι} {f} (hf : RegSolver.Goal ε f) :
    Aim ε (fun _ : Ultra ι => f) where
  disp _ := hf
  ni := by
    have h : NearlyInternalOn f GermDictionary.B := by
      simpa only [sub_add_cancel] using hf.reg.ni.add NearlyInternalOn.id
    exact h.comp NearlyInternalOn.id.snd fun _ hp => hp.2

end HarmonicTransfer.Asymptotic.CW.Calibrate

namespace HarmonicTransfer.Asymptotic.CW.RegSolver

open GermDictionary Calibrate Set
open scoped FastCol

/-!
## Exact germ matching for registration (normalized coordinates)

This specifies just the steps in normalized coordinates, before physical implementation.
Assume a target on the strict unit ball with uniform CJet bound for its displacement.
When this target is volume-preserving, one can register onto it by the flow of
the dictionary velocity. The coefficient solver gives strict-box bounds and
preserves discs.
-/

theorem solve [Scale] {ε : ℝ} (hp : 0 < ε) (hs : ε < 1) :
    ∃ s : (AsymptoticVector3 → AsymptoticVector3) → Q,
      (∀ F, Goal ε F → ‖s F‖ ≤ ε^2 ∧
        ((∀ x ∈ GermDictionary.B, (jacobianWithin univ F x).det = 1) →
          EqOn (Tiny.step (d.v (s F)) 0 1) F GermDictionary.B)) ∧
      (∀ F : 𝓡 → AsymptoticVector3 → AsymptoticVector3, (∀ z, ‖z‖ < 1 → Goal ε (F z)) →
        (∀ x ∈ GermDictionary.B, Disc (fun z => F z x)) → Disc (fun z => s (F z))) := by
  let ι := fun _ : ℕ => Unit
  let j : Ultra ι := Ultra.mk (fun _ => ())
  obtain ⟨s⟩ := solver (ι := ι) hp hs
  have tr := Calibrate.ideal_trial (ι := ι) hs
  refine ⟨fun f => s.coeff (fun _ => f) (fun _ => ideal) j, ?_, ?_⟩
  · intro f hf
    have h := (s.works (fun _ _ => aim_const hf) (fun _ _ => tr)
      (fun _ _ _ => .const _) (fun _ x _ => ideal_rig hs x)).1 0 (by simp)
    exact ⟨h.bound j, h.matches_vol j⟩
  · exact fun f hf df => (s.works (fun z hz => aim_const (hf z hz))
      (fun _ _ => tr) (fun _ x hx => df x hx) (fun _ x _ => ideal_rig hs x)).2 j

theorem tiny [Scale] (q : Q) (hq : ‖q‖ < 1) :
    Tiny.Good univ univ 1 ‖q‖ (d.v q) :=
  (fuel le_rfl hq).good

end HarmonicTransfer.Asymptotic.CW.RegSolver

end

end OAI.MathematicalPhysics.NavierStokes
