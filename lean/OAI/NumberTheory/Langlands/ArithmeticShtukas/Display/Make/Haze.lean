module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Perfect
public import OAI.NumberTheory.Langlands.Wires.Restrict
public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.PrepProof
import OAI.NumberTheory.Langlands.UFrame.Rich
import OAI.NumberTheory.Langlands.ULPlan.Transfers.ULPrefix
import OAI.NumberTheory.Langlands.UFrame.BrewDist

/-!
Ambient subsystem cut out in the amber (iterated generic brew).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y : (U.brew fun _ => B).N} {d ε : ℝ}
variable {H : Cloud} [H.Central]
local notation "hh" => fun _ : I => H
local notation "K" => U.brew hh

namespace Choir

variable (k : Choir P a U H)

/-- Subsystem of all panel values in a choir. -/
def haze : (K).W.Subsystem k.F where
  allowed d := {
    mem := fun {X} p => ∃ f : Panel P U X d, k.value f = p
    top := ⟨_, k.value_full ..⟩
    bot := by
      intro X
      refine ⟨(Panel.full P U X d).post 0, ?_⟩
      rw [value_post, AF.map_zero, Mor.zero_push]
    sup := by
      rintro X _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      refine ⟨((f.pull fst).meet (g.pull snd)).post (desc (aid X) (aid X)), ?_⟩
      rw [value_post, value_meet, value_pull, value_pull, ← AF.prodSb,
        AF.prodSb_eq_sup, Mor.push_sup]
      simp [← Mor.seq_push, ← AF.map_seq]
    inf := by rintro X _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨_, k.value_meet f g⟩
    map := by rintro X Y m _ ⟨f, rfl⟩; exact ⟨_, k.value_post f m⟩
    pre := by rintro X Y m _ ⟨f, rfl⟩; exact ⟨_, k.value_pull f m⟩
  }

lemma compatible : k.haze.Compatible := by
  intro d e h X p
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.short h, by rw [value_short, hf, ((K).W.down_epic _ _).push_pull]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, k.value_lift f h⟩

lemma through (m : Riff P U X Y) : k.haze.Through (k.mat m) :=
  fun d => ⟨_, k.value_graph m d⟩

lemma sc (X : (E).N) (t : ℝ) :
    k.mat (X := X) (Y := X) (fun _ => .sc t _) = (K).W.scalar t (k.F X) :=
  Eq.trans (congrArg (U.bmat hh _ _) (funext fun i => (k.read i).mat_sc ..)) (U.bmat_scalar ..)

lemma central : k.haze.Central := by
  intro t X d
  rw [← (K).W.coeff_scalar, ← k.sc]
  exact k.through _ d

lemma covers [U.CI] (l : P.Law) (p : Preparation P a) :
    (dewning P a U).haze.Covers := by
  rintro X d _ ⟨g, rfl⟩
  obtain ⟨f, perf, e⟩ := g.exists_perfect l p
  obtain ⟨m, hm⟩ := perf.graph (dewning P a U)
  refine ⟨X, m, ⟨f, hm.symm⟩, ?_⟩
  unfold Panel.fog at e
  rw [← e, value_post, ← hm, ← AF.graphOver_top, AF.snd_push_graphOver, Mor.push_top]

end Choir

/-! ## Generic projections -/

/-- A single fog cut has a countable presentation per row: separability
of lengths upgraded to separability of the cut values in the length metric.
Cost ε budgeted across the outer ultralimit. -/
private lemma dense_probes {x : a.Ends ℕ} (hx : Probes P x) {X : B.N}
    (f : Form P X d) (he : 0 < ε) :
    ∃ n : D.Pt → ℕ, (len _).sbDist
      (a.g.bsub (fun _ => B) d ((a.g.bconst B) X) (fun z => f.spot (x (n z))))
      (f.val (dew P a)) ≤ ε := by
  have h : ∀ᶠ z in a.g.f, ∃ n, dist (f.spot (x n)) (f.spot z) ≤ ε := by
    filter_upwards [a.ae] with z hz
    obtain ⟨V, hV⟩ := hx ⟨z, hz⟩
    let g : Form P X d := { f with M := Ink.const (f.M.atPt z), R := Ink.const (f.R.atPt z) }
    have meet (w : D.Pt) : (f.meet g).spot w = f.spot w ⊓ f.spot z :=
      f.val_meet g _
    have r : Tendsto (fun n => dist (f.spot (x n)) (f.spot z)) V.f
        (𝓝 (dist (f.spot z) (f.spot z))) := by
      simp only [dist_formula, gap, ← meet]
      exact ((((hV f).sub (hV (f.meet g))).const_mul 2).add_const _).sub (hV f)
    rw [dist_self] at r
    exact (r.eventually (ge_mem_nhds he)).exists
  obtain ⟨n, hn⟩ := a.g.eventually_exists.mp h
  refine ⟨n, ?_⟩
  rw [← bsub_dew]
  simp only [Sb.dist_eq] at hn
  exact le_of_tendsto (a.g.bsub_dist (fun _ => B) d ((a.g.bconst B) X)
    (fun z => f.spot (x (n z))) f.spot) hn

local notation "K0" => Choir.dewning P a U
local notation "G" => a.g.bconst B
local notation "aa" => fun _ : I => a.g.brew (fun _ => B)
local notation "A" => U.brew aa

private lemma haze_countable [U.CI] (sep : Separable a P)
    {p : Sb ((A).W.eval d ((K0).F X))} (hp : (K0).haze.Mem p) :
    ∃ s : ∀ i : I, ℕ → Sb (B.W.eval d (see i X)), ∃ n : I → D.Pt → ℕ,
      U.bsub aa d ((K0).F X)
        (fun i => a.g.bsub (fun _ => B) d (G (see i X)) (fun z => s i (n i z))) = p := by
  obtain ⟨f, rfl⟩ := hp
  obtain ⟨x, hx⟩ := exists_probes sep
  obtain ⟨e, he, te⟩ := Panel.small_pos U
  choose n hn using fun i => dense_probes hx (f.cell i) (he i)
  refine ⟨fun i j => (f.cell i).spot (x j), n, (U.bsub_eq_iff ..).mpr ?_⟩
  exact squeeze_zero (fun i => UFrame.sbDist_nonneg ..) hn te

section MDS

private def SharpL (B : Cloud) {X Y : B.N} (m : B.W.Mat X Y)
    (p : Sb (B.W.eval d X)) : Prop :=
  ∀ t, (len B.C).profile ((B.W.coeff m d).push p).obj t =
    min ((len B.C).profile p.obj t) (B.W.rank Y)

private def SharpR (B : Cloud) {X Y : B.N} (m : B.W.Mat X Y)
    (p : Sb (B.W.eval d Y)) : Prop :=
  ∀ t, (len B.C).profile (B.W.coeff m d ≫ₐ p.proj).range.obj t =
    min ((len B.C).profile p.quot t) (B.W.rank X)

variable (m : ∀ i, B.W.Mat (U.pass (fun _ => B) i X) (U.pass (fun _ => B) i Y))
omit [B.Central]

private lemma passL (p : U.RawCut bb d X) (h : ∀ i, SharpL B (m i) (p i)) :
    SharpL E (U.bmat bb X Y m) (U.bsub bb d X p) := by
  intro t
  rw [← U.bedge_coeff, ← U.bsub_push]
  apply U.jar_profile_min
  · exact (U.jar_transfers bb).h_sub (U.jar_preservesDepth bb) _ _
  · exact (U.jar_transfers bb).h_sub (U.jar_preservesDepth bb) _ _
  · exact .of_forall h

private lemma passR (p : U.RawCut bb d Y) (h : ∀ i, SharpR B (m i) (p i)) :
    SharpR E (U.bmat bb X Y m) (U.bsub bb d Y p) := by
  intro t
  rw [← U.bedge_coeff]
  apply U.jar_profile_min
  · exact (U.jar_transfers bb).h_image_quot (U.jar_preservesDepth bb) _ _ _ _
  · exact (U.jar_transfers bb).h_quot (U.jar_preservesDepth bb) _ _
  · exact .of_forall h

end MDS

namespace Choir

lemma rank_dewning (X : (E).N) :
    (A).W.rank ((K0).F X) = (E).W.rank X :=
  ((K0).rank X).trans (one_mul _)

lemma projects [U.CI] (sep : Separable a P) : (K0).haze.Projects where
  has_rank r hr := by
    obtain ⟨X, hX⟩ := (E).W.has_rank r hr
    exact ⟨X, (rank_dewning (P := P) (a := a) X).trans hX⟩
  mds_sub X Y w p h := by
    choose s n hs using fun k => haze_countable sep (h k)
    choose m hm using fun i => Wires.mds_sub (W := B.W) (see i X) (see i Y)
      (fun j => w j.unpair.1) (fun j => s j.unpair.1 i j.unpair.2)
    refine ⟨_, (K0).through (fun i => .const (m i)), fun k => ?_⟩
    rw [← hs k]
    apply passL
    intro i
    apply passL
    intro z
    specialize hm i (Nat.pair k (n k i z))
    rw [Nat.unpair_pair] at hm
    exact hm
  mds_quot X Y w p h := by
    choose s n hs using fun k => haze_countable sep (h k)
    choose m hm using fun i => Wires.mds_quot (W := B.W) (see i X) (see i Y)
      (fun j => w j.unpair.1) (fun j => s j.unpair.1 i j.unpair.2)
    refine ⟨_, (K0).through (fun i => .const (m i)), fun k => ?_⟩
    rw [← hs k]
    apply passR
    intro i
    apply passR
    intro z
    specialize hm i (Nat.pair k (n k i z))
    rw [Nat.unpair_pair] at hm
    exact hm

lemma enough [RestrictionKit.{0}] [U.CI] (l : P.Law) (sep : Separable a P)
    (p : Preparation P a) : (K0).haze.Enough where
  compat := (K0).compatible
  covers := covers l p
  containsK := RestrictionKit.containsK_of_central (K0).central
  projects := projects sep

end Choir
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
