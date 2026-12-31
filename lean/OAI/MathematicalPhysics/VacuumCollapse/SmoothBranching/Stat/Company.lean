module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant

/-!
# Assembly for statistical realization

* `Company` is the output of statistical rendering on the cylinder,
  including selection of the offset where we will weld the exterior.
* From there we weld, hit two Cauchy programs, and continue by the slab theory.

This joins V.D, Ri, Rh, Rf and parts of Rg. There are two bookkeeping
issues. We have to get the cylinder solution, weld and slab evolutions
for the **same** noise realization. We use eventuality in the high-probability
filter and frequent success on a selected cut. Also, we have to observe
orders of choices (such as fixing the collar before asking arbitrary
accuracy on the exterior). Here we use levels; the high frequency comes
only after level two.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

open Filter Set Ultra Cyl Render DeckStat

/-- Given effective solutions with very high regularity (level one)
and a requested accuracy (level two), render the cylinder as well as
preparing two disk traces. -/
public class Company : Prop where
  render [Freq] [Later] (k m : ℕ) (μ : Hy Album) (sμ : Std 1 μ)
      (n : Hy ℕ) (sn : Std 1 n) (hn : Huge 0 (Nat.cast n)) (hμ : Ev (μ.Good n))
      (M : Hy ℝ) (sM : Std 2 M) (hM : Ev (2 ≤ M)) :
    ∃ v : Family (Dice → Vacuum),
      (∀ᶠ (ω : Family Dice) in odds, Ev ((v ω).OK k m μ M)) ∧
      Ri.Fork (met (μ.g μ.a₀)) (μ.b μ.a₀) (fun ω => met ((v ω).h μ.a₀))

namespace Rehearsal

open Rf.F Geometry Bichar

variable {n : Hy ℕ} {μ : Hy Album} {M : Hy ℝ}

/-! ## Rendering on the cylinder, with brightness upgrade -/

@[expose] public def Pure (zone : Set (V 4)) (g : Met) : Prop :=
  ∀ z, z ≠ 0 → z ∈ zone → Coord.einstein g z = 0

lemma pure [EAlg.GeometryAPI] {v : Vacuum} {μ : Album} {k m n : ℕ} {M : ℝ}
    (hμ : μ.Good n) (h : v.OK k m μ M) (hk : 2 ≤ k) :
    Pure (region μ.α) (met (v.h μ.a₀)) := by
  obtain ⟨_,hc⟩ := h.mem hμ.anchor
  exact fun z _ hz => (h.vac hμ.anchor).einstein (h.good hμ.anchor)
    (hc.1.of_le (by exact_mod_cast hk)) hz

lemma render [Company] [BrightAPI] [EAlg.GeometryAPI] [Freq] [Later]
    (k m : ℕ) (sn : Std 1 n) (hn : ¬ Std 0 n)
    (sμ : Std 1 μ) (hμ : Ev (μ.Good n)) (sM : Std 2 M) (hM : Ev (2 ≤ M)) :
    ∃ v : Family (Dice → Vacuum),
      (∀ᶠ (ω : Family Dice) in odds,
        Ev ((v ω).Good k m μ M ∧ Pure (region μ.α) (met ((v ω).h μ.a₀)))) ∧
      Ri.Fork (met (μ.g μ.a₀)) (μ.b μ.a₀) (fun ω => met ((v ω).h μ.a₀)) := by
  obtain ⟨m₀,h⟩ := BrightAPI.upgrade
  let k' := max k 4
  let m' := max m m₀
  have hk : 4 ≤ k' := le_max_right ..
  have hm : m₀ ≤ m' := le_max_right ..
  have hex : Ev (∃ D ≥ M, ∀ v : Vacuum, v.OK k' m' μ D → v.Good k' m' μ M) := by
    filter_upwards [not_std_iff.mp hn 4 (.const _), hμ, hM] with _ hn' hμ' hM'
    obtain ⟨D, hD, hd⟩ := h hn'.le hμ' M hM'
    exact ⟨D,hD,fun _ => hd hk hm⟩
  obtain ⟨D, sD, hup⟩ :=
    (Std.ev_exists (k := 2) (by ustd [sM, sμ.mono (by decide)])).mp hex
  have hD : Ev (2 ≤ D) := by
    filter_upwards [hup, hM] with _ hd hm using hm.trans hd.1
  obtain ⟨v,hv,hf⟩ := Company.render k' m' μ sμ n sn (huge_natCast_iff.mpr hn) hμ D sD hD
  refine ⟨v, hv.mono fun ω ho => ?_, hf⟩
  filter_upwards [hup, ho, hμ] with _ hu hgood hm
  exact ⟨(hu.2 _ hgood).of_le (le_max_left ..) (le_max_left ..),
    pure hm hgood ((by decide : 2 ≤ 4).trans hk)⟩

/-! ## From raw disks to actual solutions on the two slabs -/

variable {P : Hy Plan} {F : Hy (ℝ → Setup)} {δ : Hy ℝ}
  {zone : Hy (Set (V 4))} {g : Hy Met} {b : Hy Glow}

@[expose] public def Evolved (k m : ℕ) (M τ : ℝ) (P : Plan) (S : Setup) (w : Weld) (i : Side) : Prop :=
  ∃ s : Kernel.Scale, s.Good m ∧ M < s.K ∧ s.reach * s.K ^ 2 ≤ τ ∧
    ∃ u, (S.slab i).Back (w.compile P S i) (k + 80) τ s u

/-- Implication out of a program, for a single side. -/
lemma evolve [Freq] [Later] [Cache] [ReturnAPI] (k m : ℕ)
    (sF : Std 2 F) (sδ : Std 2 δ)
    (h : ∀ d : ℕ, Ev (Setup.Family F d P δ zone g b))
    {ℓ : Hy ℝ} (hℓ : Ev (|ℓ| ≤ δ)) (sM : Std 2 M)
    {τ : Hy ℝ} (sτ : Std 2 τ) (hτ : Ev (0 < τ)) (i : Side)
    {a : Program} (ha : a.Good ((F ℓ).slab i)) :
    ∀ᶠ (ω : Family Dice) in odds,
      ∀ (w : Hy Weld) (v : Hy Met),
        (∀ d : ℕ, Ev (w.Good d P ℓ (F ℓ) zone v)) →
        a.Play ((F ℓ).slab i) ω (w.compile P (F ℓ) i) →
        Ev (Evolved k m M τ P (F ℓ) w i) := by
  let f : Hy (ℝ → Slab) := fun q => (F q).slab i
  have sf : Std 2 f := sF.map (fun G q => (G q).slab i)
  have hf (d : ℕ) : Ev (Slab.Family f d δ) := (h d).mono (fun G => G.slabs i)
  refine (ReturnAPI.evolve sf sδ hf hℓ ha).mono fun ω ho w v hw hplay => ?_
  refine ho (w.compile P (F ℓ) i) (fun d => ?_) hplay (k + 80) m M τ sM sτ hτ
  filter_upwards [h (d+8), hℓ, hw (d+8)] with _ h' hl hw'
  exact (Cache.compile (h'.good hl) hw' le_rfl le_rfl i).initial

/-- A weld disk and two successful evolutions. -/
@[expose] public def Receipt (k m : ℕ) (M τ : ℝ) (P : Plan) (F : ℝ → Setup)
    (zone : Set (V 4)) (g₁ : Met) : Prop :=
  ∃ (ℓ : ℝ) (w : Weld), |ℓ| ≤ τ ∧ w.Good 8 P ℓ (F ℓ) zone g₁ ∧
    ∀ i, Evolved k m M τ P (F ℓ) w i

/-- Handshake: for any high-probability condition on the rendered cylinder solutions,
find a realization meeting it together with a weld and two evolutions. -/
public lemma meet [Freq] [Later] [Cache] [Rh.Bridge] [ReturnAPI] (k m : ℕ)
    (sP : Std 2 P) (hP : Huge 1 P.B)
    (sF : Std 2 F) (sδ : Std 2 δ)
    (h : ∀ d : ℕ, Ev (Setup.Family F d P δ zone g b))
    (sM : Std 2 M) {τ : Hy ℝ} (sτ : Std 2 τ) (hτ : Ev (τ ∈ Ioc 0 δ))
    {actual : Family (Dice → Met)} (hf : Ri.Fork g b actual)
    (Z : Set (Family Dice))
    (hv : ∀ᶠ (ω : Family Dice) in odds, @ω ∈ Z ∧ Ev (Pure zone (actual ω))) :
    ∃ (ω : Family Dice), @ω ∈ Z ∧ Ev (Receipt k m M τ P F zone (actual ω)) := by
  -- Ri: choose offset and raw trace program before drawing the noise.
  have hτ' : Ev (0 < τ) := hτ.mono (fun x => x.1)
  have hroom : Ev (20 * P.D < P.R) :=
    (h 0).mono fun hx => (hx.good (ℓ := 0) (by simpa using hx.pos.le)).D_lt
  obtain ⟨ℓ,d,hℓ,hd,hfreq⟩ := hf P τ sP sτ hτ' hP hroom
  have hℓ' : Ev (|ℓ| ≤ δ) := by
    filter_upwards [hℓ,hτ] with _ hl ht using hl.trans ht.2
  -- Rh: the frequent condition including cylinder success continues to a weld.
  obtain ⟨a,ha,hfreq'⟩ := Rh.Bridge.weld sP sF sδ h hℓ' hd actual Z
    ((hfreq.and_eventually hv).mono fun _ ⟨hh,hz,hpure⟩ => ⟨hz,hh zone hpure⟩)
  -- Rf: now take a common realization.
  have side (i) := evolve k m sF sδ h hℓ' sM sτ hτ' i (ha i)
  obtain ⟨ω, ⟨hz,w,hw,hplay⟩,hp,hf⟩ :=
    (hfreq'.and_eventually ((side .past).and (side .future))).exists
  refine ⟨ω,hz,?_⟩
  filter_upwards [hℓ, hw 8, hp w _ hw (hplay _), hf w _ hw (hplay _)] with _ hl hw' hp' hf'
  refine ⟨ℓ,w,hl,hw',fun i => ?_⟩
  cases i
  · exact hp'
  · exact hf'

/-! ## Cache: fix a collar before demanding realization accuracy -/

def Readback (k m : ℕ) (P : Plan) (U : Set (V 4)) (M : ℝ) (g₁ : Met) : Prop :=
  ∃ (s' : Kernel.Scale) (D : Draw), s'.Good m ∧ M < s'.K ∧ D.Valid k P U g₁ M s'

def Prep (k m j : ℕ) (P : Plan) (zone : Set (V 4)) (g : Met) (b : Glow)
    (x : ℝ × (ℝ → Setup) × Set (V 4)) : Prop :=
  Setup.Family x.2.1 j P x.1 zone g b ∧ P.Collar x.2.2 ∧
  ∀ M : ℝ, 2 ≤ M → ∃ τ ∈ Ioc 0 x.1,
    ∀ g₁, Receipt k m M τ P x.2.1 zone g₁ → Readback k m P x.2.2 M g₁

lemma prepare [Cache] (k m j : ℕ) (hj : 80 ≤ j)
    {P : Plan} {zone : Set (V 4)} {g : Met} {b : Glow}
    (hu : Plan.Under (j+20) zone g b) (h : P.Ready (j+20) zone g b) :
    ∃ x, Prep k m j P zone g b x := by
  obtain ⟨δ,F,U,hf,hc,hr⟩ := Cache.make hj hu h
  refine ⟨(δ,F,U),hf,hc,fun M hM => ?_⟩
  obtain ⟨τ,hτ,hr'⟩ := hr M hM
  refine ⟨τ,hτ,?_⟩
  rintro g₁ ⟨ℓ,w,hℓ,hw,he⟩
  unfold Evolved at he
  choose r hgood hlarge hreach hback using he
  obtain ⟨d,hd⟩ := hr' hℓ le_rfl hw r ((hgood _).mono (Nat.zero_le _)) (hreach _) hback
  exact ⟨_,d,hgood _,hlarge _,hd⟩

/-! ## The realization -/

variable [Company] [BrightAPI] [EAlg.GeometryAPI] [Cache] [Rh.Bridge] [ReturnAPI]

lemma realizePlan [Freq] [Later] (k m : ℕ)
    (sn : Std 1 n) (hn : ¬ Std 0 n)
    (sμ : Std 1 μ) (hμ : Ev (μ.Good n))
    {j : Hy ℕ} (sj : Std 2 j) (hj : ¬ Std 0 j)
    (sP : Std 2 P) (hP : Huge 1 P.B)
    (hu : Ev (Plan.Under (j+20) (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀)))
    (hr : Ev (P.Ready (j+20) (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀))) :
    Ev (∃ U, P.Collar U ∧ ∀ M : ℝ, 2 ≤ M →
      ∃ v : Vacuum, v.Good k m μ M ∧ Readback k m P U M (met (v.h μ.a₀))) := by
  have sm := sμ.mono (by decide : 1 ≤ 2)
  have hj' (d : ℕ) : Ev (d < j) := not_std_iff.mp hj d (.const _)
  -- Prepare collar.
  have prep : Ev (∃ x, Prep k m j P (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀) x) := by
    filter_upwards [hu,hr,hj' 80] with _ hu hr hj using prepare k m _ hj.le hu hr
  obtain ⟨x,sx,hx⟩ := (Std.ev_exists (k := 2) (by ustd [sm,sP,sj])).mp prep
  refine ev_exists.mpr ⟨x.2.2, ev_and.mpr ⟨hx.mono (fun p => p.2.1),?_⟩⟩
  refine (Std.ev_forall (k := 2) (by ustd [sx,sm,sP])).mpr fun M sM => ev_imp.mpr fun hM => ?_
  -- Accuracy now given. Get scale margin.
  have stage : Ev (∃ τ ∈ Ioc 0 x.1,
      ∀ g₁, Receipt k m M τ P x.2.1 (region μ.α) g₁ → Readback k m P x.2.2 M g₁) := by
    filter_upwards [hx,hM] with _ p h using p.2.2 M h
  obtain ⟨τ,sτ,hstage⟩ := (Std.ev_exists (k := 2) (by ustd [sx,sm,sP,sM])).mp stage
  have setups (d : ℕ) :
      Ev (Setup.Family x.2.1 d P x.1 (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀)) := by
    filter_upwards [hx,hj' d] with _ p h using p.1.mono h.le p.1.pos le_rfl
  -- Render at high frequency.
  obtain ⟨v,hv,hf⟩ := render k m sn hn sμ hμ sM hM
  obtain ⟨ω,hgood,hrec⟩ := meet k m sP hP (sx.map fun t => t.2.1) (sx.map Prod.fst)
    setups sM sτ (hstage.mono fun h => h.1) hf {ω : Family Dice | Ev ((v ω).Good k m μ M)}
    (hv.mono fun _ ho => ev_and.mp ho)
  refine ev_exists.mpr ⟨v ω, ev_and.mpr ⟨hgood,?_⟩⟩
  filter_upwards [hstage,hrec] with _ hs hr using hs.2 _ hr

variable [UnderAPI]

public theorem statistical : End := by
  constructor
  intro k m
  -- Frequency follows level two.
  let : Freq := ⟨Nat.cast (giant 3), fun _ hx => hx.lt_giant_real (by decide)⟩
  let : Later := ⟨fun _ hx => hx.lt_giant_real (by decide)⟩
  apply ev_const.mp
  -- Require Album regularity enough for an unlimited setup order j.
  choose need enough using UnderAPI.under
  let j : Hy ℕ := giant 1
  have sj : Std 1 j := std_giant (by decide)
  have hj : ¬ Std 0 j := not_std_giant (by decide)
  let n₀ : Hy ℕ := max (j+20) (need (j+20))
  have sn₀ : Std 1 n₀ := sj.map fun d => max (d+20) (need (d+20))
  refine ev_exists.mpr ⟨n₀, ?_⟩
  refine (Std.ev_forall (k := 1) (by ustd [sn₀])).mpr fun n sn => ev_imp.mpr fun h₀ => ?_
  refine (Std.ev_forall (k := 1) (by ustd [sn])).mpr fun μ sμ => ev_imp.mpr fun hμ => ?_
  have h : Ev (j+20 ≤ n) := h₀.mono fun hi => (max_le_iff.mp hi).1
  have hn : ¬ Std 0 n := fun hs => hj (hs.of_le (h.mono fun hi => le_self_add.trans hi))
  -- Require B unlimited even relative to level one.
  let B : Hy ℝ := Nat.cast (giant 2)
  have hB' : Huge 1 B := fun _ hx => hx.lt_giant_real (by decide)
  have sB : Std 2 B := (std_giant (by decide : 0 < 2)).map Nat.cast
  refine ev_exists.mpr ⟨B, ?_⟩
  have lt : 1 ≤ 2 := by decide
  refine (Std.ev_forall (k := 2) (by ustd [sB, sn.mono lt, sμ.mono lt])).mpr fun P sP =>
    ev_imp.mpr fun hr => ev_imp.mpr fun hB => ?_
  refine realizePlan k m sn hn sμ hμ (sj.mono lt) hj sP (hB'.mono hB) ?_ ?_
  · filter_upwards [h₀,hμ] with _ h0 hm using enough _ _ (max_le_iff.mp h0).2 hm
  · filter_upwards [hr,h] with _ hr hh using hr.of_le hh

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rehearsal.statistical

end Rehearsal

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
