module

public import OAI.NumberTheory.Beal.Segre.Mesh
public import OAI.NumberTheory.Beal.Segre.Read
public import OAI.NumberTheory.Beal.Profile.Laws
public import OAI.NumberTheory.Beal.Degree.DegreeBound
import OAI.NumberTheory.Beal.Segre.Bonus
import OAI.NumberTheory.Beal.Profile.Hinge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ)

/-- Same profile on all inputs. -/
def fresh (f : ℝ → ℝ) : Read Z.series (envs g n Z.R) :=
  inputs g n (fun _ => Z.win _ .id 0 f)

namespace Mesh

/-- Joint trial reading. -/
def trial (M : Mesh) : Read Z.series (envs g n Z.R) :=
  fresh Z g n M.G ⊔ outputs g n (Z.win g.all .id 0 M.F)

variable (M : Mesh) [Z.WindowLaws]

section roof
variable {I : Sector} {X : Z.ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)]
    {A : ∀ z, Env (X z)}

private lemma read_sup {J : Type} {x : ∀ z, X z → Z.R z}
    (hx : ∀ᶠ z in Z.U, (A z).Typed I (x z))
    (f : J → ℝ → ℝ) (hf : ∀ j, Radial 0 (f j)) {s : Finset J} (hs : s.Nonempty) :
    ((Z.win I .id 0 (s.sup' hs f)).read x : Read Z.series A) =
      s.sup (fun j => (Z.win I .id 0 (f j)).read x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    have hg : Radial 0 (s.sup' hs f) :=
      Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => hf j)
    rw [Finset.sup'_cons hs, Finset.sup_cons, ← ih, ← Probe.read_sup hx, win_sup (hf j) hg]
    rfl

private lemma realizes_roof [Bose] {s : M.J → ℝ} (hs : ∀ j, 0 < s j)
    (x : ∀ z, X z → Z.B) (y : ∀ z, X z → Z.R z)
    (hx : ∀ z, (A z).Typed I (x z))
    (hy : ∀ z w, x z w ∈ (Z.lab z.1).S z.2 ∧ Z.red z (x z w) = y z w) :
    ((Z.win I .id 0 (roof M.h s)).read y : Read Z.series A).Realizes
      (fun z => ∑ j, (Leg.power (Z.series.lab z)
        ((Z.series.lab z).scl (s j / Z.b z.1) • x z)).atSite (up (M.h j))) := by
  have e : (fun z w => Z.red z (x z w)) = y := funext fun z => funext fun w => (hy z w).2
  have ht : ∀ᶠ z in Z.U, (A z).Typed I (fun w => Z.red z (x z w)) :=
    .of_forall fun z _ _ h => congrArg _ (hx z h)
  rw [← e, roof_as_sup, read_sup Z ht _ (fun j => Radial.hinge _ _ (hs j))]
  exact Read.realizes_finset_sup fun j _ =>
    realizes_hinge (u := fun i => (Z.lab i).lab.scl _) (hs j)
      (.of_forall fun i => (Z.lab i).lab.av_scl _)
      (.of_forall fun z => ⟨hx z, fun w => (hy z w).1⟩)

end roof

variable [Bose]

private lemma oneCost_eq (I : Sector) {s : M.J → ℝ} (hs : ∀ j, 0 < s j) :
    oneCost Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) s =
      (Z.win I .id 0 (roof M.h s)).cap 0 := by
  rw [Probe.cap, ← Probe.defect_of_ge (tap_le_win_zero (radial_roof _ _ hs)), ← Probe.cost_read_id]
  symm
  exact (realizes_roof Z M hs (fun z => (Z.lab z.1).lift z.2) (fun _ => id)
    (fun _ => Env.typed_atom) (fun z x => ⟨(Z.lab z.1).lift_mem x, (Z.lab z.1).red_lift x⟩)).cost

private lemma exposed [DecidableEq M.J] (I : Sector) :
    Exposed Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) M.s (fun j => I.mass * M.exposure j) := by
  intro j
  have hd := (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).2.const_mul I.mass
  rw [mul_neg] at hd
  refine ⟨_,hd,?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (M.spos j))] with t ht
  have hs (i) : 0 < (M.s + Pi.single j t : M.J → ℝ) i := by
    rcases eq_or_ne i j with rfl | hij
    · simpa using (neg_lt_iff_pos_add'.mp ht)
    · simpa [hij] using M.spos i
  have h₁ := radial_roof M.h _ hs
  have h₂ := radial_roof M.h M.s M.spos
  have hi := h₁.logIntegrable_sub h₂ |t| fun _ hr => by
    simpa using roof_lip M.h M.s j t 0 hr
  have he :
      (Z.win I .id 0 (roof M.h (M.s + Pi.single j t))).cap 0 -
        (Z.win I .id 0 (roof M.h M.s)).cap 0 =
        Asymptotic.const Z.U (I.mass *
          ∫ r, roof M.h (M.s + Pi.single j t) r - roof M.h M.s r ∂logHaar) := by
    rw [Probe.cap, Probe.cap, sub_sub_sub_cancel_right,
      win_len_sub h₁ h₂ hi, Shape.card_id, Nat.cast_one, one_mul]
  exact (congrArg₂ (· - ·) (oneCost_eq Z M I hs) (oneCost_eq Z M I M.spos)).trans he

omit [Bose] in
private lemma batch {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)] {A : ∀ z, Env (X z)}
    {J D : Type} [Fintype J] [Fintype D] (a : J → Plane)
    {R : D → Read L A} (p : ∀ z, J → D → Leg (L.lab z) (X z))
    (h : ∀ d, (R d).Realizes (fun z => ∑ j, (p z j d).atSite (a j))) :
    (Finset.univ.sup R).Realizes (fun z => ∑ j, (∑ d, p z j d).atSite (a j)) := by
  refine (Read.realizes_finset_sup (fun d _ => h d)).congr (.of_forall fun z => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f : Leg (L.lab z) (X z) →+ Body (L.lab z) (X z) :=
    ⟨⟨(·.atSite (a j)), Leg.atSite_zero _⟩, fun x y => x.atSite_add y _⟩
  exact (map_sum f (p z j) Finset.univ).symm

private lemma realizes_fresh :
    (fresh Z g n M.G).Realizes
      (fun z => ∑ j, (plain Z.lab Z.b (fun _ => M.s) z j).atSite (up (M.h j))) := by
  unfold fresh inputs
  refine batch (L := Z.series) (A := envs g n Z.R) (D := Bool × Fin n) (fun j => up (M.h j))
    (fun z j i => Leg.power _ (valAt Z.lab Z.b (fun _ => M.s) z j i)) fun i => ?_
  exact realizes_roof Z M (A := envs g n Z.R) (I := g.side i.1) M.spos
    (fun z x => (Z.lab z.1).lift z.2 (x i)) (fun _ x => x i)
    (fun _ _ _ he => congrArg _ (he i le_rfl))
    (fun z _ => ⟨(Z.lab z.1).lift_mem _, (Z.lab z.1).red_lift _⟩)

private lemma realizes_trial :
    (M.trial Z g n).Realizes
      (fun z => ∑ j, (M.trialLegs Z n z j).atSite (up (M.h j))) := by
  let p (z : Z.ι) (j) (k : Fin (2*n-1)) := Leg.power (Z.series.lab z)
    ((Z.series.lab z).scl (M.so j / Z.b z.1) • convLift Z n z k)
  have ho : (outputs g n (Z.win g.all .id 0 M.F)).Realizes
      (fun z => ∑ j, (∑ k, p z j k).atSite (up (M.h j))) := by
    unfold outputs
    refine batch (L := Z.series) (fun j => up (M.h j)) p fun k => ?_
    exact realizes_roof Z M (A := envs g n Z.R) (I := g.all) M.sopos (fun z => convLift Z n z k)
      (fun _ x => coeff x k) (fun _ => typed _) (fun _ => convLift_spec Z _ k)
  refine ((M.realizes_fresh Z g n).sup ho).congr (.of_forall fun z => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Leg.atSite_add _ _ _).symm

lemma trial_lower [SegreTheory] :
    Asymptotic.const Z.U ((2*(n:ℝ) - √(2*(n:ℝ)))/2 * (g.ω * M.gain)) ≤
      (M.trial Z g n).cost - (fresh Z g n M.G).cost := by
  classical
  rw [(M.realizes_trial Z g n).cost, (M.realizes_fresh Z g n).cost, gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω (M.e _)]
  exact SegreTheory.bound Z.u Z.lab Z.b Z.rate (fun i => g.side i.1) 0
    (fun j => up (M.h j)) M.s (fun j => g.ω * M.exposure j) M.e (M.trialLegs Z n)
    M.spos M.ele M.enonneg (fun j => mul_nonneg g.omega_pos.le (M.exposure_nonneg j))
    (fun i => by simpa only [g.mass_side] using M.exposed Z (g.side i.1)) (M.bonus Z n)

end Mesh
end OAI.NumberTheory.Beal.Segre
