module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Wall
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.UFrame.BrewDist

/-!
# Lifting disk families through the display
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Filter Cloud Wires
open scoped Topology

variable [Serre.Available.{0}] [Brew] [Blend] [ExtensionKit.{0,0}]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {P : Pod B D} {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {X : B.N} {d ε : ℝ}
local notation "Sea" => V.brew fun _ => B
local notation "Core" => U.brew fun _ => B
local notation "Pool" => U.brew fun _ => Sea
local notation "Dew" => a.g.brew fun _ => B
local notation "Fog" => U.brew fun _ => Dew
local notation "β" => U.bconst B
local notation "γ" => a.g.bconst B
local notation "EC" => eval (Cloud.W Core)
local notation "EA" => eval (Cloud.W (Rig.actor R))
local notation "EF" => eval (Cloud.W Fog)

/-- A disk-dependent cut at one width. -/
abbrev Sail (D : DiskChart) (B : Cloud) (d : ℝ) (X : B.N) :=
  D.Pt → Sb (B.W.eval d X)

namespace Sail

variable (P) in
structure Split (m : D.Pt → B.W.Mat X X) : Prop where
  poly : P.Poly m
  idem z : m z ≫ₐ m z = m z

def sail (m : D.Pt → B.W.Mat X X) (d : ℝ) : Sail D B d X :=
  fun z => (B.W.coeff (m z) d).range

/-- Uniform approximation by polynomial idempotent images. -/
def Breeze (p : Sail D B d X) (P : Pod B D) : Prop :=
  ∀ ε, 0 < ε → ∃ m, Split P m ∧ ∀ z, dist (p z) (sail m d z) ≤ ε

variable (p : Sail D B d X)

variable (a U) in
abbrev high : Sb (EF d (U.bconst Dew (γ X))) :=
  U.bsub _ d _ (fun _ => a.g.bsub _ d (γ X) p)

variable (U) in
abbrev low (z : a.Ends I) : Sb (EC d (β X)) :=
  U.bsub _ d (β X) (fun i => p (z i))

/-- Genuine display at Gauss with the prescribed endpoint values. -/
def Lift (R : Rig S a U) (u : Sb (R.actor.W.eval d (β X))) : Prop :=
  R.ambient.sub u = p.high a U ∧ ∀ z, (R.ep z).sp u = p.low U z

variable {p}

omit [B.Central] in
lemma Lift.unique {u u'} (h : p.Lift R u) (h' : p.Lift R u') : u = u' :=
  R.ambient.sub_injective (h.1.trans h'.1.symm)

omit [Serre.Available] [Brew] [Blend] [ExtensionKit] in
private lemma printed {A B : Cloud} {F : AF A.N B.N} {s : A.Spree B F} {X : A.N}
    {f : Mor (A.W.eval d X) (A.W.eval d X)} {g} (h : s.Rel d f g)
    (hf : f ≫ₐ f = f) : s.sp f.range = g.range := by
  have le : f.range ≤ (f - aid _).ker := by
    rintro _ ⟨x, rfl⟩
    rw [Mor.mem_ker, Mor.sub_apply, ← Mor.seq_apply, hf]
    simp
  refine le_antisymm ((s.mono le).trans ((h.sub (s.rel_aid d X)).le_ker.trans ?_)) h.range_le
  intro x hx
  refine ⟨x, ?_⟩
  simpa [sub_eq_zero] using hx

variable (U) in
abbrev score (m : D.Pt → B.W.Mat X X) : Script B D U (β X) (β X) :=
  fun _ => m

local notation "CP" => coeff (Cloud.W Pool)

omit [Blend] [ExtensionKit] [B.Central] in
private lemma range_mat (X : (Core).N)
    (m : ∀ i, B.W.Mat (U.pass _ i X) (U.pass _ i X)) :
    ((Core).W.coeff (U.bmat _ X X m) d).range =
      U.bsub _ d X (fun i => (B.W.coeff (m i) d).range) := by
  rw [← U.bedge_coeff, ← U.bsub_range]

lemma Split.lift {m : D.Pt → B.W.Mat X X} (hm : Split P m) (h : R.Holds P) (d : ℝ) :
    ∃ u, (sail m d).Lift R u ∧ ∀ {K} (s : Shot S a U K),
      (R.slot s).sp u = (CP ((score U m).slot s) d).range := by
  obtain ⟨x, hx⟩ := h.acts (score U m) (fun _ => hm.poly)
  have idem : R.actor.W.coeff x d ≫ₐ R.actor.W.coeff x d = R.actor.W.coeff x d := by
    apply R.ambient.arr_injective
    rw [← coeff_seq, Emb.arr_coeff, Emb.arr_coeff, Emb.mat_seq, hx.realize]
    unfold Script.ambient
    rw [← U.bmat_seq]
    simp only [← a.g.bmat_seq, score, hm.idem]
  refine ⟨(R.actor.W.coeff x d).range, ⟨?_, fun z => ?_⟩,
    fun s => printed (hx.slot s d) idem⟩
  · rw [Emb.sub_range, Emb.arr_coeff, hx.realize, Script.ambient]
    refine (range_mat (U.bconst Dew (γ X)) (fun _ => a.g.bmat _ (γ X) (γ X) m)).trans ?_
    exact congrArg _ (funext fun _ => range_mat (γ X) m)
  · rw [printed (hx.endpoint z d) idem, Script.endpoint, range_mat]
    rfl

omit [Serre.Available] [Brew] [Blend] in
private lemma emb_iso {H K : Cloud} (e : H.Emb K) {Y : H.N} :
    Isometry (e.sub (d := d) (X := Y)) := by
  refine Isometry.of_dist_eq fun p q => ?_
  simp only [Sb.dist_eq, Length.sbDist, ← e.sub_sup, ← e.sub_inf, e.sb_sub]

private lemma ep_dist (h : R.Holds P) (z) (p q : Sb (EA d (β X))) :
    dist ((R.ep z).sp p) ((R.ep z).sp q) ≤ dist p q := by
  conv_rhs => rw [← one_mul (dist p q), ← h.ep_scale z]
  rw [Sb.dist_eq, Sb.dist_eq]
  exact ((R.ep z).obs d).dist_le p q

omit [Blend] [ExtensionKit] [B.Central] in
private lemma bound (X : (Core).N)
    (p q : U.RawCut (fun _ => B) d X) (h : ∀ i, dist (p i) (q i) ≤ ε) :
    dist (U.bsub _ d X p) (U.bsub _ d X q) ≤ ε := by
  simp only [Sb.dist_eq] at h ⊢
  exact le_of_tendsto (U.bsub_dist _ d X p q) (.of_forall h)

lemma Breeze.lift (hp : p.Breeze P) (h : R.Holds P) :
    ∃ u, p.Lift R u := by
  have approx : ∀ ε > (0 : ℝ), ∃ v : Sb (EA d (β X)),
      dist (p.high a U) (R.ambient.sub v) ≤ ε ∧
      ∀ z, dist (p.low U z) ((R.ep z).sp v) ≤ ε := by
    intro ε he
    obtain ⟨m, hm, hε⟩ := hp ε he
    obtain ⟨u, hu, -⟩ := hm.lift h d
    refine ⟨u, ?_, fun z => ?_⟩
    · rw [hu.1]
      exact bound _ _ _ (fun _ => bound (γ X) p (sail m d) hε)
    · rw [hu.2]
      exact bound (β X) _ _ (fun _ => hε _)
  have := h.complete
  have e := emb_iso R.ambient (d := d) (Y := β X)
  have hit : p.high a U ∈ Set.range (R.ambient.sub (X := β X)) := by
    apply e.isClosedEmbedding.isClosed_range.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨v, hv, -⟩ := approx (ε/2) (half_pos he)
    exact ⟨_, ⟨v, rfl⟩, hv.trans_lt (half_lt_self he)⟩
  obtain ⟨u, hu⟩ := hit
  refine ⟨u, hu, fun z => ?_⟩
  refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) dist_nonneg)
  obtain ⟨v, hv, hv'⟩ := approx (ε/2) (half_pos he)
  rw [← hu, e.dist_eq] at hv
  calc
    _ ≤ _ := dist_triangle _ ((R.ep z).sp v) _
    _ ≤ ε/2 + ε/2 := add_le_add ((ep_dist h z u v).trans hv) ((dist_comm ..).trans_le (hv' z))
    _ = _ := by rw [add_halves, zero_add]

end Sail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
