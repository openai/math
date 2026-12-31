module

public import OAI.NumberTheory.Langlands.OrdersVisible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under

/-! # Verification of the visibility rules on poses -/

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve Sites OAI.NumberTheory.Langlands.HeckeLFunctions PrimeSpectrum

variable {k : Type} [Field k]
variable {R : Type} [Ring R] [Algebra k R]

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Permission Context

private def Signal {B : Type} [CommRing B] [Algebra k B] (ρ : B →ₐ[k] R)
    (I : Ideal B) (P : Prop) : Prop :=
  (P → ∃ b ∈ I, IsUnit (ρ b)) ∧
  (¬P → ∀ b ∈ I, ρ b = 0)

private lemma Signal.map {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    {ρ : B →ₐ[k] R} {τ : C →ₐ[k] R} {I : Ideal B} {P}
    (h : Signal ρ I P)
    (f : B →ₐ[k] C) (w : R →ₐ[k] R) (he : ∀ b, τ (f b) = w (ρ b)) :
    Signal τ (I.map f) P := by
  constructor
  · intro hp
    obtain ⟨b, hb, hu⟩ := h.1 hp
    exact ⟨f b, Ideal.mem_map_of_mem _ hb, (he b).symm ▸ hu.map w⟩
  · intro hp
    suffices I.map f ≤ RingHom.ker τ from fun c hc => RingHom.mem_ker.mp (this hc)
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    exact RingHom.mem_ker.mpr (show τ (f b) = 0 from by rw [he, h.2 hp b hb, map_zero])

private lemma Signal.visible {D : Display k} {Y : Type} [TopologicalSpace Y] {M : Marks Y D}
    {X : D.Test} {ρ : X.base.unop →ₐ[k] R} {t P}
    (h : Signal ρ ((M.m t).on X) P) (hp : P) :
    (M).orders.Visible X ρ t := by
  obtain ⟨b, hb, hu⟩ := h.1 hp
  exact ⟨b, basicOpen_le_affD hb, hu⟩

variable {G : Ground} {g : Game G k} {A : Arena G} {s : Scores A g.R}
variable [T2Space G.Pt] [LocallyCompactSpace G.Pt] [s.Play g.model]
variable (ho : g.OperatorRules s)
variable (hl : (g.stage (free G.Z 1)).Localizes 1 s)
include ho

include hl in
private lemma unarySignal (p : (free G.Z 1).Pose) (a : Pattern G.Pt) :
    Signal (g.read p) ((g.stage (free G.Z 1)).unaryIdeal 1 s a) True := by
  obtain ⟨F, hF⟩ := a.exists_envelope
  obtain ⟨U, hU⟩ := F.exists_envelope
  obtain ⟨b, hb⟩ := hl.gate hF.cutoff hU

  refine ⟨fun _ => ⟨b, Shadow.Stage.pass_mem (hb.pass hF), ?_⟩,
    fun h => (h trivial).elim⟩
  have he := (ho.read b).equivariant 1 (p 0)
  dsimp only at he
  have hh : (fun i => (1 : (free G.Z 1).Pose) i * p 0) = p := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim ..
    simp
  rw [hh] at he
  rw [he, ← s.rank_eq_one, s.rank_tr _ (hl.strict b).rat, s.rank_eq_one]
  exact hb.isUnit_read

include hl in
public lemma SingleRules.sees [ContinuousConstSMul G.Z G.Pt]
    (h : g.SingleRules s) : g.Sees s where
  xVisible p t := by
    apply Signal.visible (P := True) _ trivial
    rw [Marks.m, h.single_on]
    exact unarySignal ho hl p _

variable [g.GraphRules]

omit [T2Space G.Pt] [LocallyCompactSpace G.Pt] [s.Play g.model] in
private lemma graphSignal (x y : G.Z) (a : Pattern G.Z) :
    Signal (g.read ![x,y]) (g.graphIdeal ⊥ a) (x / y ∉ a.carrier) := by
  have env (b : Pattern G.Z) (hb : x / y ∉ b.carrier) :
      ∃ F, b.Envelope F ∧ x / y ∉ F.carrier := by
    obtain ⟨F, hF, hn⟩ := b.exists_envelope_under (fun z _ => z ≠ x / y)
      (fun _ _ _ _ _ => id) (fun z hz =>
        ⟨_, lt_add_one _, isOpen_ne_fun continuous_id' continuous_const |>.mem_nhds
          (show z ≠ x / y from fun e => hb (e ▸ hz))⟩)
    exact ⟨F, hF, fun h => hn _ h rfl⟩

  constructor
  · intro ha
    obtain ⟨F, hF, hfn⟩ := env a ha
    obtain ⟨U, hU, hun⟩ := env F hfn
    obtain ⟨d, hd⟩ := GraphRules.exists_gate (g := g) ⊥ hF.cutoff hU
    obtain ⟨z, hl, hr, -⟩ := ho.pole hd.denom x y (Pattern.of_notMem hun)
    exact ⟨d, g.mem_graphIdeal (hd.tests.soft hF), ⟨⟨_, z, hl, hr⟩, rfl⟩⟩
  · intro ha b hb
    obtain ⟨F, hF, ht⟩ := GraphRules.mem_iff.mp hb
    exact (ht x y).zero ((a.nonneg _).trans_lt (hF.margin _ (not_not.mp ha)))

namespace CurveRules

variable [ContinuousConstSMul G.Z G.Pt] (h : g.CurveRules s)
variable (res sep : Bool) (P : Permission G.Z)
local notation "M" => g.powerMarking res s sep P
local notation "X" => g.board res sep P.ctx

private def Ok (t : P.Support G.Pt) (p : P.ctx.Pose) : P.Marker → Prop
  | .unary _ => True
  | .graph q => p q.i / p q.j ∉ (t (.graph q)).val

include hl h

private lemma signal (t : P.Support G.Pt) (p) (i) :
    Signal (g.read p) (((M i).m (t i).val).on X) (Ok P t p i) := by
  cases i with
  | unary i =>
    let w := g.plan (coord P.ctx i).toOne
    change Signal _ ((((g.line _ _ _).ord _).restrict _).on X) True
    rw [g.restrict_sub_on _ w, h.line_board]
    exact (unarySignal ho hl _ _).map _ _ (g.read_map w p)
  | graph q =>
    let w := g.plan (Context.pair (coord P.ctx q.i) (coord P.ctx q.j))
    change Signal _ ((((g.plane _ _).ord _).restrict _).on X) _
    rw [g.restrict_sub_on _ w, h.plane_board]
    have e := g.read_map w p
    rw [pair_act] at e
    simp only [eval_coord] at e
    exact (graphSignal ho _ _ _).map _ _ e

private lemma vis (t : P.Support G.Pt) (p) (hp : Safe t p) :
    (M).orders.Visible X (g.read p) t := by
  have hok : ∀ i, Ok P t p i
    | .unary _ => trivial
    | .graph q => hp q
  choose b hb hu using fun i => (h.signal ho hl res sep P t p i).1 (hok i)
  refine ⟨∏ i, b i, ?_, ?_⟩
  · change _ ≤ ((M).parts.patch t).on X
    rw [Orders.Parts.patch, Orders.patch_on_inf, Orders.basicOpen_prod]
    exact Finset.inf_mono_fun (fun i _ => basicOpen_le_affD (hb i))
  · classical
    generalize (Finset.univ : Finset P.Marker) = u
    induction u using Finset.induction_on with
    | empty => simp
    | insert i _ hi ih =>
      rw [Finset.prod_insert hi, map_mul]
      exact (hu i).mul ih

private lemma safe (t : P.Support G.Pt) (p)
    (hv : (M).orders.Visible X (g.read p) t) : Safe t p := by
  let := s.nontrivial
  obtain ⟨b, hb, hu⟩ := hv
  intro q
  let i : P.Marker := .graph q
  change Ok P t p i
  by_contra hn
  have he : basicOpen b ≤ affD (((M i).m (t i).val).on X) :=
    hb.trans ((M).parts.patch_le _ i X)
  obtain ⟨n, hn'⟩ := (basicOpen_le_affD_iff _ _).mp he
  have hh := (h.signal ho hl res sep P t p i).2 hn _ hn'
  exact (hu.pow n).ne_zero (by rwa [← map_pow])

omit ho hl h in
private lemma sandwich {D : Display k} {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] {N : Marks Y D} (hn : N.Law)
    {U : Set Y} (hu : IsOpen U) (Z : D.Test) (t : CompactsOn U) :
    ∃ b ∈ (N.m t.val).on Z, ∃ u : CompactsOn U,
      (N.patch u.val).on Z ≤ basicOpen b := by
  obtain ⟨c, hc, hu'⟩ := (Pattern.baseOn t.val).exists_envelope_under
    (fun x _ => x ∈ U) (fun _ _ _ _ _ => id)
    (fun x hx => ⟨_, lt_add_one _, hu.mem_nhds (t.2 hx)⟩)
  obtain ⟨b, hb, hd⟩ := hn.sandwich Z hc
  refine ⟨b, hb, ⟨c.foot, fun x => hu' x⟩, ?_⟩
  change (N.patch c.foot).on Z ≤ _
  rw [← hn.patch, ← affD_span_singleton]
  exact affD_mono fun x hx => Ideal.mem_span_singleton.mpr (hd x hx)

private lemma cut :
    (M).orders.VisCut X g.read := by
  have laws : ∀ i, (M i).Law
    | .unary _ => (h.laws res sep).unary.toLaw.restrict _
    | .graph _ => (h.laws res sep).binary.toLaw.restrict _
  intro t
  choose b hb hu using fun i =>
    sandwich (laws i) (i.open_region G.Pt) X (t i)
  choose u hu using hu
  refine ⟨∏ i, b i, u, ?_, fun p => ?_⟩
  · rw [Orders.basicOpen_prod]
    exact Finset.le_inf fun i _ => ((M).parts.patch_le u i X).trans (hu i)
  by_cases hok : ∀ i, Ok P t p i
  · exact .inl (h.vis ho hl _ _ _ _ _ (fun q => hok (.graph q)))
  right
  obtain ⟨i, hn⟩ := not_forall.mp hok
  obtain ⟨_, e⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [e, map_mul, (h.signal ho hl res sep P t p i).2 hn _ (hb i), zero_mul]

public lemma seesCurve : g.SeesCurve s where
  toSees := h.toSingleRules.sees ho hl
  yVisible res sep p t := by
    apply Signal.visible (P := True) _ trivial
    rw [Marks.m, h.line_board]
    exact unarySignal ho hl p _
  powerVisible _ _ _ := h.vis ho hl _ _ _ _ _
  powerSafe _ _ _ := h.safe ho hl _ _ _ _ _
  powerVisCut := h.cut ho hl

end CurveRules

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
