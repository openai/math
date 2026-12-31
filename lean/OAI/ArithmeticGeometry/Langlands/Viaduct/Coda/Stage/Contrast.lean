module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Stage
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Cut
public import OAI.NumberTheory.Langlands.WireSys.Compact
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.House
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Shadow
import OAI.NumberTheory.Langlands.Meter.MulJoint
import OAI.NumberTheory.Langlands.LabelTensor
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Splitting a frame across two blocks

1. Split the frame transition link, via unary label u on the block D.
2. This forces jointness on R ⊗ D of u with the array label (`solo`).
3. Their joint label can be copied in R ⊗ D ⊗ D, sharing the row.
   These copies are independent by the row collision identity.
4. Thus we can read two arrays and transition on the product of two
   independent copies of this joint label.
5. That gives exactly the same law as in the split-row experiment!
-/

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic

open Set MeasurableSpace
open Probability.Langlands.GridSpectrum
open scoped Analysis.Langlands.RealOrth
open _root_.MeasureTheory Function Port
open scoped Ac
open Badge

variable {W : Ac.{0}} [Tensor W] {B : WireSys W} {X Y D : W} {p : Button B}
namespace Stage

open Analysis.Langlands

variable [B.Complete] (g : Stage p)

/-! ### Copies despite a shared row -/

lemma solo_probe (e : Option ℕ × ℕ) : Probe p g.D (g.solo.cell (lamp e)) := by
  rw [solo, Scene.cell_lamp]
  rcases e with ⟨_|i, j⟩
  · rw [g.soloScene.cut_eq _ _ ((Port.refl _).tensor (g.block.c.p j)) ?_ (inr_trans_tensor ..)]
    · exact .ray _
    · rw [inl_trans_tensor, refl_trans]; rfl
  · rw [← g.block.cut_trans g.soloScene (.inr ..) (i := i) (k := j) rfl rfl, B.ten.port_inr]
    exact .block _

variable {L : WireSys W} {j : B.Emb L}

section

variable {G : Type} [MeasurableSpace G] (u : B.Label g.D G)

/-- Joint observation: the block array + extra-row bits (`solo`) and unary `u`. -/
def act := g.solo.prod (u.lcyl p.R)

def tests := {s | MeasurableSet s ∧ Probe p g.D ((g.act u).cell s)}

lemma π : IsPiSystem (g.tests u) := by
  rintro s ⟨ms, hs⟩ t ⟨mt, ht⟩ -
  exact ⟨ms.inter mt, by rw [Meter.cell_inter _ ms mt]; exact hs.inf ht⟩

variable {u}

lemma tests_right (h : g.solo.Joint (u.lcyl _)) {s : Set G} (ms : MeasurableSet s) :
    Prod.snd ⁻¹' s ∈ g.tests u := by
  refine ⟨measurable_snd ms, ?_⟩
  rw [act, ← h.right.cell_eq ms]
  exact Probe.block (u.cell s)

lemma gen (h : g.solo.Joint (u.lcyl _)) :
    generateFrom (g.tests u) = (inferInstance : MeasurableSpace (Extra × G)) := by
  have r : Measurable[generateFrom (g.tests u)] Prod.snd :=
    fun _ ms => measurableSet_generateFrom (g.tests_right h ms)
  have l : Measurable[generateFrom (g.tests u)] Prod.fst := by
    rw [measurable_iff_le_map]
    refine (see_all (C := range lamp)
      (fun e => measurableSet_generateFrom (mem_range_self _))).trans
      (generateFrom_le ?_)
    rintro _ ⟨e, rfl⟩
    change MeasurableSet[generateFrom (g.tests u)] (Prod.fst ⁻¹' lamp e)
    refine measurableSet_generateFrom ⟨measurable_fst (lamp_ms _), ?_⟩
    rw [act, ← h.left.cell_eq (lamp_ms _)]
    exact g.solo_probe _
  exact le_antisymm (generateFrom_le fun _ hs => hs.1) (fun _ ms => l.prodMk r ms)

def span (h : g.solo.Joint (u.lcyl _)) :
    (g.act u).measure.FiniteSpanningSetsIn (g.tests u) :=
  ⟨fun _ => univ, fun _ => g.tests_right h MeasurableSet.univ,
    fun _ => measure_lt_top _ _, iUnion_const _⟩

/-- Independence despite the shared row. Test the generating π-system of probes. -/
lemma independence [L.Independent] (f : Flickers j p.P) (h : g.solo.Joint (u.lcyl _))
    (k : ((g.act u).cyl12 g.D).Joint ((g.act u).cyl13 g.D)) :
    (((g.act u).cyl12 g.D).prod ((g.act u).cyl13 g.D)).measure =
      (g.act u).measure.prod (g.act u).measure := by
  refine (Measure.prod_eq_generateFrom (g.gen h) (g.gen h) (g.π u) (g.π u)
    (g.span h) (g.span h) ?_).symm
  rintro s ⟨ms, ps⟩ t ⟨mt, pt⟩
  rw [Meter.measure_apply _ (ms.prod mt), Meter.measure_apply _ ms, Meter.measure_apply _ mt,
    k.cell_prod ms mt, Meter.cyl12, Meter.cyl13, Meter.cell_push, Meter.cell_push,
    act12, act13, Probe.collision f g.block.mass g.block.mass ps pt]
  simp only [B.rk_bot, sub_zero, ENNReal.ofReal_mul (B.rk_nonneg _)]

end

/-! ### Splitting, and jointness of readings -/

variable [B.Independent] (d : Turn g.story.μ) (u : B.Label g.D (Orth d.n))

lemma ratio_at (s : B.Splits _ (g.link d) u)
    (e : RankHom (B.pred (g.D ⊗ₒ g.D)) (B.pred X)) :
    ((u.cyl g.D).push e).HasMul ((u.lcyl g.D).push e)⁻¹ ((g.link d).push e) := by
  rw [← Meter.push_inv, show g.link d = u.edge from s]
  exact ((u.commute_cyl_lcyl u).inv_right.mul).push e

lemma ratio (s : B.Splits _ (g.link d) u) :
    ((u.lcyl p.R).cyl12 g.D).HasMul ((u.lcyl p.R).cyl13 g.D)⁻¹ ((g.link d).lcyl p.R) := by
  rw [Meter.cyl12_lcyl, Meter.cyl13_lcyl]
  exact g.ratio_at d u s _

lemma offdiag :
    (g.solo.cyl12 g.D).Commute ((u.lcyl p.R).cyl13 g.D) := by
  rw [Meter.cyl13_lcyl]; exact g.solo.commute_cyl12_lcyl u

/-- Unary label left = transition × unary label right. Both factors commute with
`solo` on the left (by array jointness and disjoint wires, respectively). -/
lemma joint (s : B.Splits _ (g.link d) u) : g.solo.Joint (u.lcyl _) := by
  apply Meter.Commute.joint
  apply (Meter.commute_push_iff (f := B.rankCyl12 g.D) (by simp [g.block.mass])).mp
  exact (g.b12.joint (g.b_link d)).commute.hasMul_right (g.offdiag d u).inv_right.inv_right
    (g.ratio d u s).inv_right

lemma double (h : g.solo.Joint (u.lcyl _)) :
    ((g.act u).cyl12 g.D).Joint ((g.act u).cyl13 g.D) := by
  have c : ((u.lcyl p.R).cyl12 g.D).Commute (g.solo.cyl13 g.D) := by
    rw [Meter.cyl12_lcyl]; exact (g.solo.commute_cyl13_lcyl u).symm
  have m : ((u.lcyl p.R).cyl12 g.D).Commute ((u.lcyl p.R).cyl13 g.D) := by
    rw [Meter.cyl12_lcyl, Meter.cyl13_lcyl]; exact (u.commute_cyl_lcyl u).push _
  rw [act, Meter.cyl12, Meter.cyl13, h.push_prod, h.push_prod]
  exact ((g.b12.joint g.b13).commute.prod_left c (h.push _)).prod_right
    ((g.offdiag d u).prod_left m (h.push _)) (h.push _) |>.joint

/-! ### The common two-block observation law -/

/-- On two independent copies read both Extra arrays and the relative frame. -/
def independentLaw :=
  ((g.act u).measure.prod (g.act u).measure).map
    (fun x => ((x.1.1, x.2.1), x.1.2 * x.2.2⁻¹))

omit [B.Independent] in
/-- In a context with two blocks (extras may be shared or split), suppose we
can push in copies of `act` independently, reading the transition via the
ratio of their `u` labels. Then both halves and the transition have a joint
law independent of the context. -/
lemma observation_law (t : Test)
    (h : g.solo.Joint (u.lcyl _))
    {E : Type} [Countable E] (s : Seating g X Bool E)
    {a b : E} (ex : E → Bool) (hex : Injective ex) (ha : ex a = false)
    {l r : RankHom (B.pred (p.R ⊗ₒ g.D)) (B.pred X)}
    {m : B.Label X (Orth d.n)}
    -- Array and relative frame readings.
    (L : s.screen.Read (g.solo.push l) (Film.solo false a))
    (R : s.screen.Read (g.solo.push r) (Film.solo true b))
    (O : s.screen.Read m (fun z => d.O (z.pair false true)))
    -- Splitting in this context; independent copies.
    (split : ((u.lcyl p.R).push l).HasMul ((u.lcyl p.R).push r)⁻¹ m)
    (k : ((g.act u).push l).Joint ((g.act u).push r))
    (ind : (((g.act u).push l).prod ((g.act u).push r)).measure =
      (g.act u).measure.prod (g.act u).measure) :
    g.story.μ.map (d.observe t (ex b)) = g.independentLaw d u := by
  -- First read on the pair of copies.
  have ko := split.read (k.left.trans (h.right.push _)) (k.right.trans (h.right.push _)).inv
  have reads := ((k.left.trans (h.left.push _)).prod (k.right.trans (h.left.push _))).prod ko
  rw [independentLaw, ← ind, ← reads.measure_eq]
  -- Then on the film.
  let i (u : Bool) := cond u 1 0
  have hi : Injective i := by rintro (_|_) (_|_) <;> simp [i]
  have sh := s.shoot t i ex hi hex
  have film := (L.prod R).prod O
  rw [film.measure_eq, ← sh.map_eq, Measure.map_map film.measurable sh.measurable]
  refine congrArg (fun f => g.story.μ.map f) (funext fun z => ?_)
  simp only [comp_apply, Film.pair_shoot, Film.solo_shoot, ha]
  rfl

lemma shared_law [L.Independent] (t : Test)
    (f : Flickers j p.P) (s : B.Splits _ (g.link d) u) :
    g.story.μ.map (d.observe t false) = g.independentLaw d u := by
  have h := g.joint d u s
  have k := g.double d u h
  exact g.observation_law d u t h g.rowSeat (fun _ => false) (injective_of_subsingleton _) rfl
    g.b12 g.b13 (g.b_link d) (g.ratio d u s) k (g.independence f h k)

/-! ### Comparison: separate extras -/

def twins (q : Port X Y) : Sleeve (fun _ : Bool => X) (Y ⊗ₒ Y) :=
  pairOf ((Apart.both ..).through ⟨q, rfl⟩ ⟨q, rfl⟩)

local notation "Duo" => p.R ⊗ₒ g.D

def separateSeat : Seating g (Duo ⊗ₒ Duo) Bool Bool :=
  ⟨by simp [p.massR, g.block.mass], twins (.inr ..), twins (.inl ..), by
    rintro (_|_) (_|_)
    · exact (Apart.both p.R g.D).symm.post (.inl Duo Duo)
    · exact (Apart.both Duo Duo).through ⟨inr p.R g.D, rfl⟩ ⟨inl p.R g.D, rfl⟩
    · exact (Apart.both Duo Duo).symm.through ⟨inr p.R g.D, rfl⟩ ⟨inl p.R g.D, rfl⟩
    · exact (Apart.both p.R g.D).symm.post (.inr Duo Duo)⟩

/-- Push the split equation to the separate seating, keeping track of the readings. -/
lemma separate_ratio (s : B.Splits _ (g.link d) u) :
    ∃ m : B.Label (Duo ⊗ₒ Duo) (Orth d.n),
      g.separateSeat.screen.Read m (fun z => d.O (z.pair false true)) ∧
      ((u.lcyl p.R).cyl Duo).HasMul ((u.lcyl p.R).lcyl Duo)⁻¹ m := by
  obtain ⟨e, he⟩ := rankHom_port_exists B ((inr p.R g.D).tensor (inr p.R g.D))
  refine ⟨(g.link d).push e, ?_, ?_⟩
  · rw [link, Meter.push_map]
    have H := g.separateSeat.reads_pair false true (by simp) _ e he
      (inl_trans_tensor ..) (inr_trans_tensor ..)
    exact H.map _ _
  · have el : (u.lcyl p.R).cyl Duo = (u.cyl g.D).push e :=
      Meter.ext fun S _ => by
        change _ = e (B.ten.cyl g.D (u.cell S))
        rw [he, port_cyl, B.ten.port_inr]; rfl
    have er : (u.lcyl p.R).lcyl Duo = (u.lcyl g.D).push e :=
      Meter.ext fun S _ => by
        change _ = e (B.ten.lcyl g.D (u.cell S))
        rw [he, port_lcyl, B.ten.port_inr]; rfl
    rw [el, er]
    exact g.ratio_at d u s e

lemma separate_law (t : Test) (s : B.Splits _ (g.link d) u) :
    g.story.μ.map (d.observe t true) = g.independentLaw d u := by
  obtain ⟨_, o, ratio⟩ := g.separate_ratio d u s
  have h := g.joint d u s
  have k := ((g.act u).commute_cyl_lcyl (g.act u)).joint
  refine g.observation_law d u t h g.separateSeat id injective_id rfl ?_ ?_
    o ratio k (Meter.measure_pair_of_joint k)
  · exact Seating.reads_solo _ _ _ (.inl ..) _ (fun _ => (B.ten.port_inl ..).symm) rfl rfl
  · exact Seating.reads_solo _ _ _ (.inr ..) _ (fun _ => (B.ten.port_inr ..).symm) rfl rfl

/-- Cutting with one relative frame. See `Cut`. -/
public theorem turnCut [L.Independent] (f : Flickers j p.P) (b : B.AllSplit) :
    TurnCut g.story.μ := by
  intro turn t
  let : IsCompactLie (Orth turn.n) := { nss := RealOrth.nss }
  obtain ⟨w, s⟩ := b _ _ _ (g.cocycle turn)
  rw [g.shared_law turn w t f s, g.separate_law turn w t s]

end Stage
end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
