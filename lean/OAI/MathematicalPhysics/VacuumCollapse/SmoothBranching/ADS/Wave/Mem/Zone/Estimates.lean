module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Zone.Paired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Volley estimates

On paths of physical lane data with the specified geometry and
calibration, estimates for the currents contributed by the flat
and through kernels. The paired part is treated in Paired. Here we

* peel off the paired part;
* rapidly estimate the remaining interactions;
* construct testers to take advantage of the localization gain;
* assemble the estimates in weak form, hence obtain pointwise
  estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Zone

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealLinear
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Peeling the paired terms

Glue the lattice formula for the total interaction to the expansion
into helicities minus the paired contribution. To estimate the
remainder it will suffice to estimate one ordered interaction.
-/

section

variable [Request] [Design] [Block] [Loom]

private theorem Tally.same {f g} {a} (h : Tally f a) (e : ∀ u v, g u v = f u v) :
    Tally g a := by
  rwa [show g = f from funext fun u => funext (e u)]

private theorem tally_mark [IntegrationTheory] [ArcTheory] {S : Scene} {q : ℝ}
    {f : K → Word → Word → KC} {a : K → KC}
    (ht : ∀ t ∈ S.samples, Tally (f t) (a t))
    (hs : ∀ t u v, f t u v ≠ 0 → Short u ∧ Short v)
    (hp : ∀ u v, S.Mark q (fun t => f t u v)) :
    S.Mark q a := by
  let g t := Function.uncurry (f t)
  have hl (t) (h : t ∈ S.samples) : LiftsOn (g t) gridZ.set := by
    refine (ht t h).lifts.mono fun _ hx => ?_
    have ⟨hu, hv⟩ := cartInt_prod.mp hx
    exact ⟨gridZ_word.mp hu, gridZ_word.mp hv⟩
  have hv (t) (_ : t ∈ S.samples) p (_ : CartInt p) (hn : g t p ≠ 0) : Price 0 p := by
    obtain ⟨u, v⟩ := p
    have ⟨hu, hv⟩ := hs t u v hn
    exact ⟨hu.price, hv.price⟩
  refine (Scene.mark_grid ?_ hl hv).congr ?_
  · exact fun p _ => hp p.1 p.2
  · intro t h
    rw [gridZ_prod ((hl t h).integrable_gridZ ⟨0, hv t h⟩)]
    exact (ht t h).eq

/-! ### Individual term -/

open Classical

section

variable (z : Zone) (w : Word) (j : Fin 2)

/-- The tested bra. -/
def bra (t) (V) := hue (z.runner w j t) V

/-- One ordered interaction (before weight). -/
def race (u v : Word) (i k l : Fin 2) (t : K) (V : Pattern KC) : KC :=
  dart (u = w)
    ((z.runner u i t).packet z.b.ℓ) ((z.runner v k t).packet z.b.ℓ)
    ((z.bra w j t V).packet z.b.ℓ) ((z.runner (u + v - w) l t).packet z.b.ℓ)

/-- Cases left after peeling. -/
structure Tie (u v : Word) (i k l : Fin 2) : Prop where
  fst : u ∈ z.cast
  snd : v ∈ z.cast
  fourth : u + v - w ∈ z.cast
  kept : ¬(u = w ∧ z.star v ∧ i = j ∧ l = k)

private def keptSum (t : K) (V : Pattern KC) (u v : Word) : KC :=
  z.lam t ^ afGap w u v • ∑ i, ∑ k, ∑ l,
    if z.Tie w j u v i k l then z.race w j u v i k l t V else 0

private theorem tie_exists (t V u v) (hn : z.keptSum w j t V u v ≠ 0) :
    ∃ i k l, z.Tie w j u v i k l := by
  by_contra! h
  exact hn (by simp [keptSum, h])

/-- Localized tester, suitable for amplitude calibration. -/
structure Lens (V : K → Pattern KC) : Prop where
  web {t} : t ∈ delta → (z.lane w).Web (V t)
  price {t} : t ∈ delta → Price (-z.b.m) (V t)
  pinch {t} : t ∈ delta → Pinched z.b.r z.b.m (V t)
  arc : Arc V

/-- Would-be paired piece. -/
private def piece (t : K) (V) (v : Word) :=
  ∑ k, payment z.b.ℓ (bet (z.runner w j t) (z.runner v k t) V)

private theorem paired (t V v) :
    (∑ i, ∑ k, ∑ l, if l = k ∧ i = j then z.race w j w v i k l t V else 0) =
      z.piece w j t V v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [payment_eq, race, add_sub_cancel_left, show (w = w) = True by simp]
  rfl

end

variable {z : Zone} {w : Word}

theorem Lens.dab {V} (h : z.Lens w V) (m : z.Map) (hw : w ∈ z.cast)
    {t} (ht : t ∈ delta) : Dab z.b (V t) :=
  ⟨⟨(m.orbit hw).web_wide (h.web ht), h.price ht⟩, h.pinch ht⟩

variable [Through] [FitTheory] [AFTheory] [TubeTheory] [ThroughBoxTheory]

namespace Play

variable (p : z.Play) (n : Polish z.b) (hw : w ∈ z.cast)
include p n hw

private theorem peel {t} (ht : t ∈ z.S.samples) {j V}
    (hy : RadNice ((z.bra w j t V).packet z.b.ℓ)) (u v) :
    z.keptSum w j t V u v =
      z.lam t ^ afGap w u v • dart (u = w) (z.X t u) (z.X t v)
        ((z.bra w j t V).packet z.b.ℓ) (z.X t (u + v - w)) -
      if u = w ∧ v ∈ z.stars then z.lam t ^ satDeg v • z.piece w j t V v else 0 := by
  have s := p.shot ht
  by_cases ha : u ∈ z.cast ∧ v ∈ z.cast ∧ u + v - w ∈ z.cast
  · obtain ⟨hu, hv, hf⟩ := ha
    have nice {_u} (a : _u ∈ z.cast) (k) :=
      n _ (((p.orbit a).ride k).easy (z.S.samples_subset ht)).toMild
    rw [s.wave hu, s.wave hv, s.wave hf, dart_sum _ (nice hu) (nice hv) hy (nice hf), keptSum]
    change _ = z.lam t ^ afGap w u v • (∑ i, ∑ k, ∑ l, z.race w j u v i k l t V) - _
    split
    next h =>
      obtain ⟨rfl, h⟩ := h
      rw [gap_diag, ← paired, ← smul_sub]
      simp only [← Finset.sum_sub_distrib]
      refine congrArg (_ • ·) (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
      by_cases e : l = k ∧ i = j
      · rw [ite_eq_left e, ite_eq_right (fun a => a.kept ⟨rfl, h, e.2, e.1⟩)]
        exact (sub_self _).symm
      · rw [ite_eq_right e, ite_eq_left ⟨hu, hv, hf, fun a => e ⟨a.2.2.2, a.2.2.1⟩⟩, sub_zero]
    next h =>
      rw [sub_zero]
      have k i k l : z.Tie w j u v i k l :=
        ⟨hu, hv, hf, fun a => h ⟨a.1, a.2.1⟩⟩
      simp only [ite_eq_left (k ..)]
  · have eq : z.keptSum w j t V u v = 0 := by
      by_contra h
      obtain ⟨_, _, _, k⟩ := tie_exists _ _ _ _ _ _ _ h
      exact ha ⟨k.fst, k.snd, k.fourth⟩
    have neg : ¬(u = w ∧ v ∈ z.stars) := by
      rintro ⟨rfl, h⟩
      exact ha ⟨hw, p.stars h, by rw [add_sub_cancel_left]; exact p.stars h⟩
    have nice (u) := (s.cased.plain.band u).nice
    have live {u} (h : z.X t u ≠ 0) := of_not_not (mt s.off h)
    rw [eq, ite_eq_right neg, sub_zero]
    symm
    refine smul_eq_zero.mpr (.inr ?_)
    by_contra h
    obtain ⟨e, f, g⟩ := dart_support _ (nice _) (nice _) hy (nice _) h
    exact ha ⟨live e, live f, live g⟩

variable [ThroughTheory] [IntegrationTheory] [GenericTheory] [kProb2.Finite] [SingleTheory]
  [MomentTheory] [ArcTheory] [KIPTheory]

/-- To estimate the remainder, one may estimate a single unpaired
interaction. -/
theorem rest_of_race (j) {V} (h : z.Lens w V) {q}
    (hr : ∀ u v i k l, z.Tie w j u v i k l →
      z.S.Mark q (fun t => z.race w j u v i k l t (V t))) :
    z.S.Mark q (fun t => z.rest w j t (V t)) := by
  apply tally_mark (f := fun t => z.keptSum w j t (V t))
  · intro t ht
    have a := p.shot ht
    have d := z.S.samples_subset ht
    have y : RadNice ((z.bra w j t (V t)).packet z.b.ℓ) :=
      n _ (easy_hue (((p.orbit hw).ride j).easy d) (h.dab p.toMap hw d).toAmp).toMild
    rw [rest_eq, ((a.amp hw j).test (h.web d)).1]
    have hi := (p.short hw).int
    have t1 := tally_dart (z.lam t) a.cased hi y
    have t2 := Tally.finite_slice hi (fun _ h => (p.short (p.stars h)).int)
      (fun v => z.lam t ^ satDeg v • z.piece w j t (V t) v)
    exact (t1.sub t2).same (p.peel n hw ht y)
  · intro t u v hn
    obtain ⟨_, _, _, k⟩ := tie_exists _ _ _ _ _ _ _ hn
    exact ⟨p.short k.fst, p.short k.snd⟩
  · intro u v
    rw [← zero_add q]
    refine (p.mark_lam (afGap w u v)).smul
      (Scene.Mark.sum fun i _ => .sum fun k _ => .sum fun l _ => ?_)
    by_cases e : z.Tie w j u v i k l
    · simp only [ite_eq_left e]; exact hr _ _ _ _ _ e
    · simp only [ite_eq_right e]; exact .zero

end Play
end

/-!
## Unpaired interactions

Stamp rerouting lets us work with common frequencies per lane.
This is useful both for helicity mismatch within one lane and
for interactions across different lanes. We then have the estimates
for flips, splitting and scatter from Weave; the remaining case is
a matched interaction with a harmonic partner, gaining twice the
harmonic weight.
-/

section

section

variable [Zoom]

/-! ### Path focusing -/

def shorten (S : Scene) (t : K) := focus S * t

theorem shorten_maps (S : Scene) : Set.MapsTo (shorten S) delta delta := by
  have h : Price 0 (focus S) := by
    cases S
    · exact Price.one
    · exact (Price.mon 0.01).mono (by norm_num)
  intro t ht
  simpa only [shorten, mem_delta, zero_add] using h.mul_high (mem_delta.mp ht)

theorem shorten_zero (S : Scene) : shorten S 0 = 0 := mul_zero _

theorem shorten_arc (S : Scene) : Arc (shorten S) := (Arc.const _).mul .id

variable {b : Belt}

theorem Gliding.shorten_path [ArcTheory] {L g} (h : Gliding b L g) (S : Scene) :
    Gliding b (fun t => L (shorten S t)) (fun t => g (shorten S t)) where
  track ht := h.track (shorten_maps S ht)
  glides := {
    arc :=
      have a : LeafPath _ := h.glides.arc
      have f : Arc (fun t => (L t).frm.val) := a.line.1
      have c := shorten_arc S
      have d := shorten_maps S
      ⟨⟨f.comp c d, a.line.2.1.comp c d, a.line.2.2.comp c d⟩,
        fun _ _ => rfl, (fun ψ => (a.g.apply ψ).comp c d), .const 0⟩
    frame t ht := by rw [shorten_zero]; exact h.glides.frame _ (shorten_maps S ht)
    time t ht := by rw [shorten_zero]; exact h.glides.time _ (shorten_maps S ht)
    rad t ht := by rw [shorten_zero]; exact h.glides.rad _ (shorten_maps S ht)
    slope t ht := by rw [shorten_zero]; exact h.glides.slope _ (shorten_maps S ht)
    lip t ht := by rw [shorten_zero]; exact h.glides.lip _ (shorten_maps S ht)
  }

/-- A rapid estimate with analytic control on a possibly smaller disc
suffices for our samples. -/
theorem rapid_mark [ArcTheory] {S : Scene} {f : K → KC}
    (hp : ∀ t ∈ delta, Price 4.8 (f t))
    (ha : Arc (fun t => f (shorten S t))) :
    S.Mark 4.5 f := by
  cases S
  · exact Scene.Mark.whole_iff.mpr
      ⟨by simpa only [shorten, focus, one_mul] using ha,
        fun t ht => (hp t ht).mono (by norm_num)⟩
  · exact .of_small (show (0:ℝ) ≤ 0.01 by norm_num)
      (fun t ht => (hp t ht).mono (by norm_num)) ha

/-! ### Rerouting -/

def via (b : Belt) (x : Lane) (j : Fin 2) (t : K) (u : Pattern KC) : Leaf :=
  ⟨x.L t, j, x.common t, fun ψ => x.fuse b.ℓ j t ψ • u ψ⟩

theorem via_eq (x : Lane) (j) (t) (u) :
    (via b x j t u).packet b.ℓ = (hue (x.leaf j t) u).packet b.ℓ := by
  have e := (x.L t).packOne_stamp_add b.ℓ j (x.common t) (x.g j t - x.common t) u
  rw [add_sub_cancel] at e
  exact e.symm

theorem via_price {x : Lane} {j t} {ψ : K} {u : Pattern KC} {q}
    (h : Price q (u ψ)) : Price q ((via b x j t u).U ψ) :=
  ((show Price 0 (x.fuse b.ℓ j t ψ) from Price.phase _).smul h).mono (by rw [zero_add])

structure Rig (b : Belt) (S : Scene) (x : K → Leaf) : Prop where
  easy {t} : t ∈ delta → Easy b (x t)
  glide : Glides (floss b.m) (fun t => x (shorten S t))

variable {x : Lane} {P : Prop} {S : Scene}

theorem Orbit.rig [ArcTheory] (h : Orbit b S P x) (j) {u : K → Pattern KC}
    (hu : ∀ t ∈ delta, Amp b (u t)) (ha : Arc u) :
    Rig b S (fun t => via b x j t (u t)) :=
  have a (t) (ht : t ∈ delta) : Amp b (via b x j t (u t)).U :=
    ⟨(h.fuse ht j).smul_web (hu t ht).web, fun ψ => via_price ((hu t ht).price.apply ψ)⟩
  have c : Arc (fun t => (via b x j (shorten S t) (u (shorten S t))).U) :=
    fun ψ y => ((h.arc_fuse j).apply ψ).mul
      (((ha.apply ψ).apply y).comp (shorten_arc S) (shorten_maps S))
  ⟨fun ht => ⟨⟨h.common.track ht, (a _ ht).web⟩, (a _ ht).price⟩,
    ((h.common.shorten_path S).ride j (fun _ ht => a _ (shorten_maps S ht)) c).glide⟩

theorem Lane.Round.via_eq {t} (h : x.Round t) (j) :
    via b x j t (x.U j t) = x.leaf j t := by
  simp [via, leaf, fuse, (h j).1, stamp_zero]

end

variable [Request] [Design] [Block] [Loom]

section

variable (z : Zone) (w : Word) (j : Fin 2)

def rear (V : K → Pattern KC) (t : K) :=
  via z.b (z.lane w) j t (V t)

def fore := z.rear w j ((z.lane w).U j)

theorem rear_packet (V) (t) :
    (z.rear w j V t).packet z.b.ℓ = (z.bra w j t (V t)).packet z.b.ℓ :=
  via_eq ..

theorem fore_packet (t) :
    (z.fore w j t).packet z.b.ℓ = (z.runner w j t).packet z.b.ℓ :=
  via_eq ..

end

variable [ArcTheory]
variable {z : Zone} {w u v : Word} {i j k l : Fin 2} {V : K → Pattern KC}

theorem Map.front (m : z.Map) (hw : w ∈ z.cast) (j) :
    Rig z.b z.S (z.fore w j) :=
  have h := m.orbit hw
  h.rig j (fun _ ht => h.amp ht j) (h.arc_U j)

theorem Lens.backside (h : z.Lens w V) (m : z.Map) (hw : w ∈ z.cast) (j) :
    Rig z.b z.S (z.rear w j V) :=
  (m.orbit hw).rig j (fun _ ht => (h.dab m hw ht).toAmp) h.arc

theorem Lens.rear_pinch (h : z.Lens w V) (j) {t} (ht : t ∈ delta) :
    Pinched z.b.r z.b.m (z.rear w j V t).U := by
  obtain ⟨α, f⟩ := h.pinch ht
  exact ⟨α, fun ψ => (f ψ).imp_right via_price⟩

variable [WeaveTheory]

/-! ### Different labels -/

theorem Map.cross (m : z.Map) (hw : w ∈ z.cast) (h : z.Lens w V)
    (r : z.Tie w j u v i k l) (hne : u ≠ w) :
    z.S.Mark 4.5 (fun t => z.race w j u v i k l t (V t)) := by
  let X := z.fore u i
  let Y := z.fore v k
  let B := z.rear w j V
  let C := z.fore (u + v - w) l
  suffices q : z.S.Mark 4.5 (fun t => Fabric.flat.entry z.b.ℓ (X t) (Y t) (B t) (C t)) from
    q.congr fun t _ => by
      rw [race, dart, ite_eq_right hne, sub_zero]
      simp only [X, Y, B, C, Fabric.entry, fore_packet, rear_packet]
  have x := m.front r.fst i
  have y := m.front r.snd k
  have b := h.backside m hw j
  have c := m.front r.fourth l
  have g := z.b.woven .flat
  have gap (t) (ht : t ∈ delta) :
      Unequal z.b.r z.b.m z.b.ℓ (X t) (Y t) (B t) (C t) :=
    ⟨x.easy ht, y.easy ht, b.easy ht, c.easy ht, m.gap r.fst hw hne t ht⟩
  rcases m.balance r.fst r.snd hw r.fourth (by rw [add_sub_cancel]) hne with a | ⟨e, f, a⟩
  · have s (t) (ht : t ∈ delta) :
        Scatter z.b.r z.b.m z.b.ℓ (X t) (Y t) (B t) (C t) := by
      obtain ⟨k, n, o, e⟩ := a t ht
      exact ⟨gap t ht, k, n, o, e⟩
    apply rapid_mark
    · intro t ht
      exact ((g.scatter (s t ht)).2 (.inr (.inr (.inl (h.rear_pinch j ht))))).mono
        (by rlinear [z.b.ledger])
    · exact g.arc_scatter (fun _ ht => s _ (shorten_maps z.S ht)) x.glide y.glide b.glide c.glide
  · refine Scene.Mark.zero.congr fun t hs => Eq.symm ?_
    have ht := z.S.samples_subset hs
    exact g.split (gap t ht) (m.pair r.fst r.snd t ht) (.inr rfl)
      (.inr (congrArg (fun d => (z.lane d).L t) f.symm))
      (.inl (congrArg (fun d => (z.lane d).L t) e.symm)) (.inl (a t ht).symm)

/-! ### Different helicities -/

def joinWing (x y : Leaf) : Wing := ⟨x.L, x.g, x.hel, y.hel, x.U, y.U⟩

theorem uniform_join {t} (h : (z.lane v).Round t) (k l) :
    (joinWing (z.fore v k t) (z.fore v l t)).Uniform := by
  simp only [fore, rear, h.via_eq]
  exact fun ψ => ⟨((h k).2 ψ).1, ((h k).2 ψ).2, ((h l).2 ψ).2⟩

theorem Map.helicity (m : z.Map) (hw : w ∈ z.cast) (h : z.Lens w V)
    (hv : v ∈ z.cast) (hne : ¬(i = j ∧ k = l)) :
    z.S.Mark 4.5 (fun t => z.race w j w v i k l t (V t)) := by
  let F t : Fold :=
    ⟨joinWing (z.fore w i t) (z.rear w j V t), joinWing (z.fore v k t) (z.fore v l t)⟩
  suffices a : ∀ g, z.S.Mark 4.5 (fun t => (F t).cut g z.b.ℓ) by
    refine ((a .flat).sub (a .through)).congr fun t _ => ?_
    change payment _ _ = _
    rw [payment_eq, race, add_sub_cancel_left, show (w = w) = True by simp,
      ← fore_packet, ← fore_packet, ← rear_packet, ← fore_packet]
    rfl
  have x := m.front hw i
  have y := m.front hv k
  have b := h.backside m hw j
  have c := m.front hv l
  have e (t) (ht : t ∈ delta) : (F t).Easy z.b.r z.b.m z.b.ℓ :=
    ⟨m.pair hw hv _ ht, ⟨x.easy ht, b.easy ht⟩, y.easy ht, c.easy ht⟩
  intro g
  apply rapid_mark
  · intro t ht
    exact (((z.b.woven g).flip (e t ht) hne).2 (.inl (.inr (h.rear_pinch j ht)))).mono
      (by rlinear [z.b.ledger])
  refine ((z.b.woven g).arc (fun _ ht => e _ (shorten_maps z.S ht))
    ⟨x.glide, b.glide, y.glide, c.glide, .inr ?_⟩).1
  rcases m.steer with a|a
  · refine .inl fun t ht => ?_
    rw [shorten_zero]
    have f : (F (shorten z.S t)).a.L = (F 0).a.L := a _ hw _ (shorten_maps z.S ht)
    have g : (F (shorten z.S t)).b.L = (F 0).b.L := a _ hv _ (shorten_maps z.S ht)
    rw [f, g]
    exact ⟨rfl, rfl⟩
  · exact .inr (.inr fun _ ht => uniform_join (a _ hv _ (shorten_maps z.S ht)) k l)

/-! ### Harmonic partner -/

variable [RibbonTheory] [AFTheory] [ThroughBoxTheory]

theorem partner_charge {b : Belt} (n : Polish b) {x y u} (p : Duo b x y) (h : Dab b u)
    {c : KC} {q} (hc : Price q c) :
    Price (q + q + b.gold)
      (payment b.ℓ (bet x (hue y (c • y.U)) u)) := by
  have lp : Price b.gold (bill b.ℓ (bet x y u)) := h.mask.lead.price p
  have ep : Price b.gold (miss b.ℓ (bet x y u)) :=
    (h.mask.error.price p).mono (by unfold Belt.gain Belt.gold; rlinear [b.ledger])
  rw [miss_eq] at ep
  have fee := ep.add lp
  rw [sub_add_cancel, payment_eq] at fee
  have nice := n _ p.snd.toMild
  have e := dart_partner_smul True (n _ p.fst.toMild) nice
    (n _ (easy_hue p.fst h.toAmp).toMild) nice c c
  have m : (hue y (c • y.U)).packet b.ℓ = c • y.packet b.ℓ :=
    Line.packOne_smul ..
  rw [← m] at e
  rw [payment_eq]
  exact e.symm ▸ (hc.mul hc.conj).mul fee

theorem Map.harmonic (m : z.Map) (n : Polish z.b) (hw : w ∈ z.cast) (h : z.Lens w V)
    (hv : v ∈ z.cast) (hne : ¬z.star v) (j k) :
    z.S.Mark 4.5 (fun t => z.race w j w v j k k t (V t)) := by
  suffices a : BoundArc 4.5
      (fun t => payment z.b.ℓ (bet (z.runner w j t) (z.runner v k t) (V t))) from
    Scene.Mark.extend a fun t _ => by
      rw [payment_eq, race, add_sub_cancel_left, show (w = w) = True by simp]
      rfl
  have r := m.route hw hv j k
  refine ⟨r.pay_arc (fun _ ht => (h.dab m hw ht).toAmp) h.arc, fun t ht => ?_⟩
  let a := z.weight v
  let y := z.runner v k t
  let y' := hue y (mon (-a) • y.U)
  have p := r.duo ht
  have s : Duo z.b (z.runner w j t) y' :=
    ⟨p.fst, easy_hue p.snd ((m.orbit hv).amp_scaled ht k), p.geom⟩
  have hp : Price a (algebraMap K KC (mon a)) := (Price.mon a).ofK
  have g := partner_charge n s (h.dab m hw ht) hp
  have e : hue y' (mon a • y'.U) = y := by
    change hue y (mon a • mon (-a) • y.U) = y
    rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]
    rfl
  rw [algebraMap_smul, e] at g
  refine g.mono ?_
  simp only [Belt.gold, a, Belt.weight, ite_eq_right hne]
  rlinear [z.b.ledger]

/-! ### Remainder estimate -/

variable [Through] [FitTheory] [TubeTheory] [ThroughTheory] [IntegrationTheory]
  [GenericTheory] [kProb2.Finite] [SingleTheory] [MomentTheory] [KIPTheory]

theorem Play.rest_mark (p : z.Play) (n : Polish z.b) (hw : w ∈ z.cast) (j) (h : z.Lens w V) :
    z.S.Mark 4.5 (fun t => z.rest w j t (V t)) := by
  refine p.rest_of_race n hw j h ?_
  intro u v i k l r
  by_cases e : u = w
  · subst u
    by_cases f : i = j ∧ k = l
    · obtain ⟨rfl, rfl⟩ := f
      exact p.harmonic n hw h r.snd (fun a => r.kept ⟨rfl, a, rfl, rfl⟩) _ _
    · exact p.helicity hw h r.snd f
  · exact p.cross hw h r e

end

/-!
## Testers

Lens conditions on the testers, to use the remainder estimate.
For beat testers and tester differences we pay a crude cost 2.2,
covers inverse scale squared. For longitude differences of beat
testers note the extra decay off the click window however, needed
for pinching.
-/

section

variable [Request] [Design] [Block] [Loom]

variable {z : Zone} {w : Word} {τ : K → K} {a : K} {d : ℝ}

/-- Lens condition after scaling for cost. -/
def Slit (z : Zone) (w : Word) (d : ℝ) (V : K → Pattern KC) :=
  z.Lens w (fun t => mon (2.2 - d) • V t)

theorem Orbit.p_bounds {b : Belt} {S : Scene} {P : Prop} {x : Lane}
    (h : Orbit b S P x) : 0 < x.p ∧ x.p < 100 := by
  constructor <;> rlinear [h.widths, b.ledger]

/-! ### Amplitude and spin -/

def blot (v : Y → KC) (τ) := flash τ (fun _ => v)

theorem Map.lens_flash (m : z.Map) (hw : w ∈ z.cast) {U : K → Pattern KC}
    (hu : ∀ t ∈ delta, (z.lane w).Web (U t))
    (hp : ∀ t ∈ delta, Price (-z.b.m) (U t)) (ha : Arc U)
    (h : Click (z.lane w).p τ) : z.Lens w (fun t => flash τ (U t)) :=
  have x := m.orbit hw
  have g (t) (ht : t ∈ delta) : Dab z.b (flash τ (U t)) :=
    (x.flash_mask h).dab ⟨x.web_wide (hu t ht), hp t ht⟩
  ⟨fun ht => h.ribbon.smul_web (hu _ ht), fun ht => (g _ ht).price,
    fun ht => (g _ ht).pinch, arc_flash ha τ⟩

theorem Map.lens_spin (m : z.Map) (hw : w ∈ z.cast) (j) (h : Click (z.lane w).p τ) :
    z.Lens w (fun t => flash τ ((z.lane w).U j t)) :=
  have x := m.orbit hw
  m.lens_flash hw (fun _ ht => x.web ht j) (fun _ ht => (x.amp ht j).price) (x.arc_U j) h

section

variable (m : z.Map) (hw : w ∈ z.cast) {v : Y → KC}
  (hv : PhaseBand (z.lane w).s (z.lane w).q v)
  (hp : Price (-(z.lane w).q) v)
include m hw hv hp

theorem Map.lens_blot (h : Click (z.lane w).p τ) : z.Lens w (fun _ => blot v τ) :=
  m.lens_flash hw (fun _ _ => Web.const hv)
    (fun _ _ _ => hp.mono (by rlinear [(m.orbit hw).widths])) (.const _) h

theorem Map.slit_blot [ArcTheory] [RibbonTheory] (hd : 100 ≤ d) (ha : Price d a)
    (h : Click (z.lane w).p τ) :
    z.Slit w d (fun _ => blot v (roll a τ) - blot v τ) := by
  have x := m.orbit hw
  let c := mon (2.2 - d)
  have g : Click (z.lane w).p (c • (roll a τ - τ)) := by
    obtain ⟨α, e⟩ := h.roll_sub_support (x.p_bounds.2.le.trans hd) ha
    refine ⟨(Ribbon.const c).smul ((h.roll a).ribbon.sub h.ribbon),
      ((Price.mon _).smul (h.roll_sub_price x.p_bounds.2 hd ha)).mono
        (by rlinear [x.widths, z.b.ledger]),
      α, fun ψ hn => e _ fun f => hn ?_⟩
    rw [Pi.smul_apply, f, smul_zero]
  have f : c • (blot v (roll a τ) - blot v τ) = blot v (c • (roll a τ - τ)) := by
    funext ψ
    rw [Pi.smul_apply, Pi.sub_apply, blot, blot, blot, flash, flash, flash, Pi.smul_apply,
      Pi.sub_apply, smul_assoc, sub_smul]
  change z.Lens w (fun _ => c • (blot v (roll a τ) - blot v τ))
  rw [f]
  exact m.lens_blot hw hv hp g

end

/-! ### Beat -/

def hush (τ : K → K) := τ - fun _ => integralZ circleZ τ

theorem ribbon_hush {p} (h : Click p τ) : Ribbon p (hush τ) :=
  h.ribbon.sub (Ribbon.const _)

theorem tap_hush {f} (hf : integralZ circleZ f = 0) :
    tap (hush τ) f = tap τ f := by
  rw [hush, tap_left_sub]
  have e : tap (fun _ => integralZ circleZ τ) f = 0 := by
    change integralZ circleZ (fun ψ => integralZ circleZ τ • f ψ) = 0
    rw [integralZ_smul, hf, smul_zero]
  rw [e, sub_zero]

variable [IntegrationTheory] [RibbonTheory]

theorem hush_roll {p} (h : Click p τ) (a : K) :
    hush (roll a τ) = roll a (hush τ) := by
  rw [hush, show integralZ circleZ (roll a τ) = _ from
    circleZ_translate a h.ribbon.periodic h.ribbon.lifts]
  rfl

theorem Orbit.knock {b S P x} (hx : Orbit b S P x) (h : Click x.p τ) :
    Knock b (hush τ) := by
  have g : b.r - b.m ≤ x.p := by rlinear [hx.widths, b.ledger]
  obtain ⟨α, k⟩ := h.support
  refine ⟨⟨(ribbon_hush h).mono hx.widths.2.1, fun ψ => ?_, ?_⟩, α, fun ψ => ?_⟩
  · exact ((h.price ψ).sub (h.mean_price.mono hx.p_bounds.1.le)).mono (by rlinear [b.ledger])
  · change integralZ circleZ (fun ψ => τ ψ - integralZ circleZ τ) = 0
    rw [integralZ_sub, circleZ_const, sub_self]
  · by_cases e : τ ψ = 0
    · right
      rw [hush, Pi.sub_apply, e, zero_sub]
      exact (h.mean_price.mono g).neg
    · exact .inl ((k ψ e).mono g)

theorem Map.slit_twist (m : z.Map) (hw : w ∈ z.cast) (j)
    {g : K → K} (hg : Ribbon (z.lane w).p g) (hp : Price d (saw g))
    (hs : ∃ α, ∀ ψ, Price (z.lane w).p (wrapAngle (ψ - α)) ∨
      Price (d + (z.lane w).p) (saw g ψ)) :
    z.Slit w d (fun t => twist z.b.ℓ g ((z.lane w).U j t)) := by
  let x := z.lane w
  have h : Orbit z.b z.S (z.star w) x := m.orbit hw
  let c := mon (2.2 - d)
  have e {p t ψ} (ht : t ∈ delta) (f : Price p (saw g ψ)) :
      Price (p - d) ((c • twist z.b.ℓ g (x.U j t)) ψ) :=
    ((Price.mon (2.2 - d)).smul ((f.div (z.b.margin.price.pow 2).low).smul
      (Price.I.smul ((h.zero_price ht j).apply ψ)))).mono (by push_cast; rlinear [z.b.ledger])
  refine ⟨fun ht => (Ribbon.const c).smul_web (web_twist _ hg (h.web ht j)),
    fun ht ψ => (e ht (hp ψ)).mono (by rlinear [z.b.ledger]),
    fun ht => ?_, fun ψ y => ?_⟩
  · obtain ⟨α, k⟩ := hs
    refine ⟨α, fun ψ => ?_⟩
    rcases k ψ with k|k
    · exact .inl (k.mono (by rlinear [h.widths, z.b.ledger]))
    · exact .inr ((e ht k).mono (by rlinear [h.widths, z.b.ledger]))
  · exact (Arc.const c).smul ((Arc.const (saw g ψ / z.b.ℓ ^ 2)).smul
      ((Arc.const KC.I).mul (((h.arc_U j).apply ψ).apply y)))

def ear (z : Zone) (w) (j) (τ : K → K) (t) :=
  twist z.b.ℓ (hush τ) ((z.lane w).U j t)

theorem Map.slit_ear [GenericTheory] (m : z.Map) (hw : w ∈ z.cast) (j)
    (h : Click (z.lane w).p τ) :
    z.Slit w 0 (z.ear w j τ) := by
  have p : Price (z.lane w).p (saw (hush τ)) := by
    rw [hush, saw_sub]
    exact h.saw_price.sub ((Ribbon.const (p := (z.lane w).p) _).price_saw
      (fun _ => h.mean_price))
  exact m.slit_twist hw j (ribbon_hush h) (p.mono (m.orbit hw).p_bounds.1.le)
    ⟨0, fun ψ => .inr ((p ψ).mono (by rw [zero_add]))⟩

theorem Map.slit_ear_diff (m : z.Map) (hw : w ∈ z.cast) (j)
    (hd : 100 ≤ d) (ha : Price d a) (h : Click (z.lane w).p τ) :
    z.Slit w d (fun t => z.ear w j (roll a τ) t - z.ear w j τ t) := by
  have p := (m.orbit hw).p_bounds
  have e : hush (roll a τ) - hush τ = roll a τ - τ := by
    rw [hush_roll h]
    exact sub_sub_sub_cancel_right _ _ _
  have f (t) : z.ear w j (roll a τ) t - z.ear w j τ t =
      twist z.b.ℓ (roll a τ - τ) ((z.lane w).U j t) := by
    funext ψ
    rw [← e, Pi.sub_apply, ear, ear, twist, twist, twist, saw_sub, Pi.sub_apply,
      sub_div, sub_smul]
  simp only [f]
  exact m.slit_twist hw j ((h.roll a).ribbon.sub h.ribbon)
    (h.roll_saw_price p.1.le ha) (h.roll_saw_support (p.2.le.trans hd) ha)

end

/-!
## Assembly of estimates
-/

section

variable [Request] [Design] [Block] [Loom]

private theorem mark_re [ArcTheory] {S : Scene} {q} {f : K → KC}
    (h : S.Mark q f) : S.Mark q (fun t => (f t).re) :=
  Scene.Mark.extend ⟨h.arc.re, fun t ht => (h.price t ht).re⟩
    (fun _ ht => congrArg KC.re (S.print_eq f ht))

private theorem mark_twice [ArcTheory] {S : Scene} {q} {f : K → K}
    (h : S.Mark q f) : S.Mark q (fun t => 2 * f t) :=
  ((Scene.Mark.const (Price.ofNat 2)).mul h).mono (by rw [zero_add])

namespace Play

variable [Through] [FitTheory] [TubeTheory] [ThroughTheory] [IntegrationTheory]
  [GenericTheory] [kProb2.Finite] [SingleTheory] [MomentTheory] [ArcTheory]
  [RibbonTheory] [WeaveTheory] [LeadingTheory] [ElemTheory] [Pack.PolarTheory]
  [AFTheory] [ThroughBoxTheory] [KIPTheory]
variable {z : Zone} {w : Word} (p : z.Play) (n : Polish z.b)

include p n in
private theorem slit_rest (hw : w ∈ z.cast) (j) {V d} (h : z.Slit w d V) :
    z.S.Mark (z.b.gain + d) (fun t => z.rest w j t (V t)) := by
  refine (((Scene.Mark.const (Price.mon (-(2.2 - d)))).smul (p.rest_mark n hw j h)).congr ?_).mono
    (by unfold Belt.gain; rlinear [z.b.ledger])
  intro t _
  rw [map_smul, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul]

include p

/-! ### Amplitude -/

private theorem lead_bound (hw : w ∈ z.cast) (j) :
    z.S.Mark (z.weight w - z.b.fee) ((z.lane w).Z₀ j) := by
  have x := p.orbit hw
  refine Scene.mark_web x.p_bounds.1 (fun _ ht => ((p.shot ht).amp hw j).leading) ?_
  intro v hv hp τ h
  have l := p.lens_blot hw hv hp h
  refine ((mark_re (p.mark_lead hw j (l.dab p.toMap hw zero_mem_delta))).congr ?_).mono
    (by unfold Belt.gold Belt.fee; rlinear [x.widths, z.b.ledger])
  intro t ht
  exact (congrArg KC.re ((p.shot ht).ip_lead hw j (l.web zero_mem_delta))).symm.trans
    (tap_flash τ (fun _ => v) _).symm

private theorem web_E (hw : w ∈ z.cast) (j) (t) (ht : t ∈ z.S.samples) :
    (z.lane w).Web ((z.lane w).E j t) :=
  have a := (p.shot ht).amp hw j
  a.exact.sub a.leading

private theorem tap_blot (hw : w ∈ z.cast) (j) {t v τ}
    (l : z.Lens w (fun _ => blot v τ)) (ht : t ∈ z.S.samples) :
    tap τ (fun ψ => (kip2 v ((z.lane w).E j t ψ)).re) =
      (z.account w j (dropIn (miss z.b.ℓ) (blot v τ)) t + z.rest w j t (blot v τ)).re :=
  (tap_flash τ (fun _ => v) _).trans
    (congrArg KC.re ((p.shot ht).ip_error hw j (l.web zero_mem_delta)))

include n

private theorem amp_bound (hw : w ∈ z.cast) (j) :
    z.S.Mark (z.weight w + z.b.r - z.b.fee) ((z.lane w).E j) := by
  have x := p.orbit hw
  refine Scene.mark_web x.p_bounds.1 (p.web_E hw j) ?_
  intro v hv hp τ h
  have l := p.lens_blot hw hv hp h
  have k : z.weight w + z.b.gain ≤ 4.5 := by
    unfold weight Belt.gain
    rlinear [z.b.weight_bounds (z.star w), z.b.ledger]
  have a := (p.mark_error hw j (l.dab p.toMap hw zero_mem_delta)).add
    ((p.rest_mark n hw j l).mono k)
  exact ((mark_re a).congr (fun _ ht => (p.tap_blot hw j l ht).symm)).mono
    (by unfold Belt.gain Belt.fee; rlinear [x.widths, z.b.ledger])

private theorem amp_fast (hs : z.star w) (j) :
    z.S.Quick (z.b.r - z.b.fee) ((z.lane w).E j) := by
  have hw := p.stars hs
  have x := p.orbit hw
  refine Scene.quick_web x.p_bounds.1 (p.web_E hw j) ?_
  intro v hv hp d a hd ha τ h
  have l := p.lens_blot hw hv hp h
  have k := p.lens_blot hw hv hp (h.roll a)
  have g := p.moving_error n hs j hd ha (l.dab p.toMap hw zero_mem_delta)
    (k.dab p.toMap hw zero_mem_delta)
  have r := p.slit_rest n hw j (p.slit_blot hw hv hp hd ha h)
  refine ((mark_re (g.add r)).congr ?_).mono
    (by unfold Belt.gain Belt.fee; rlinear [x.widths, z.b.ledger])
  intro t ht
  rw [tap_left_sub, p.tap_blot hw j k ht, p.tap_blot hw j l ht, map_sub,
    ← KC.sub_re, add_sub_add_comm]
  rfl

/-! ### Spin -/

omit n

private theorem ribbon_spin (hw : w ∈ z.cast) (j) {t} (ht : t ∈ z.S.samples) :
    Ribbon (z.lane w).p ((z.lane w).mError j t) := by
  have hu := (p.orbit hw).web (z.S.samples_subset ht) j
  unfold Lane.mError
  simp only [kip2_kc]
  exact ((hu.conj.mul (p.web_E hw j t ht)).integral_y).re

private theorem tap_spin (hw : w ∈ z.cast) {τ} (h : Click (z.lane w).p τ) (j)
    {t} (ht : t ∈ z.S.samples) :
    tap τ ((z.lane w).mError j t) =
      (z.account w j (spinProbe z.b τ) t + z.rest w j t (flash τ ((z.lane w).U j t))).re := by
  have e := (p.shot ht).ip_error hw j ((p.lens_spin hw j h).web (z.S.samples_subset ht))
  rw [account] at e ⊢
  exact (tap_flash _ _ _).trans (congrArg KC.re e)

include n

private theorem spin_bound (hs : z.star w) :
    z.S.Mark (z.b.r + z.b.D - 3 * z.b.H)
      (fun t => (z.lane w).mError 1 t - (z.lane w).mError 0 t) := by
  have hw := p.stars hs
  have x := p.orbit hw
  refine Scene.mark_tap x.p_bounds.1
    (fun _ ht => (p.ribbon_spin hw 1 ht).sub (p.ribbon_spin hw 0 ht)) ?_
  intro τ h
  have g := p.mark_spin hs (x.flash_mask h)
  have k : z.b.gain + z.b.bridge ≤ 4.5 := by
    unfold Belt.gain Belt.bridge
    rlinear [z.b.ledger]
  have r j := p.rest_mark n hw j (p.lens_spin hw j h)
  refine ((mark_re (g.add (((r 1).sub (r 0)).mono k))).congr ?_).mono
    (by unfold Belt.gain Belt.bridge; rlinear [x.widths, z.b.ledger])
  intro t ht
  rw [map_sub, p.tap_spin hw h 1 ht, p.tap_spin hw h 0 ht,
    ← KC.sub_re, add_sub_add_comm]

/-! ### Beat -/

omit n in
private theorem ribbon_B (hs : z.star w) (j) (t) (ht : t ∈ z.S.samples) :
    Ribbon (z.lane w).p ((z.lane w).bError j t) :=
  have b := (p.shot ht).beat hs j
  b.exact.sub b.leading

private theorem tap_beat (hs : z.star w) (j) {τ} (h : Click (z.lane w).p τ)
    {t} (ht : t ∈ z.S.samples) :
    tap τ ((z.lane w).bError j t) =
      (z.account w j (blow z.b.ℓ (hush τ)) t).re +
      2 * (z.rest w j t (z.ear w j τ t)).re :=
  (tap_hush ((p.shot ht).beat hs j).mean).symm.trans
    (p.beat_error n ht hs j ((p.orbit (p.stars hs)).knock h) (ribbon_hush h))

private theorem beat_bound (hs : z.star w) (j) :
    z.S.Mark (z.b.r - z.b.fee) ((z.lane w).bError j) := by
  have hw := p.stars hs
  have x := p.orbit hw
  refine Scene.mark_tap x.p_bounds.1 (p.ribbon_B hs j) ?_
  intro τ h
  have g := mark_re (p.mark_blow hw j (x.knock h))
  have r := p.slit_rest n hw j (p.slit_ear hw j h)
  rw [add_zero] at r
  exact ((g.add (mark_twice (mark_re r))).congr
    (fun _ ht => (p.tap_beat n hs j h ht).symm)).mono
      (by unfold Belt.gain Belt.fee; rlinear [x.widths, z.b.ledger])

private theorem beat_fast (hs : z.star w) (j) :
    z.S.Quick (z.b.r - z.b.fee) ((z.lane w).bError j) := by
  have hw := p.stars hs
  have x := p.orbit hw
  refine Scene.quick_tap x.p_bounds.1 (p.ribbon_B hs j) ?_
  intro d a hd ha τ h
  have k := x.knock (h.roll a)
  rw [hush_roll h] at k
  have g := mark_re (p.moving_blow n hs j hd ha (x.knock h) k)
  have r := p.slit_rest n hw j (p.slit_ear_diff hw j hd ha h)
  refine ((g.add (mark_twice (mark_re r))).congr ?_).mono
    (by unfold Belt.gain Belt.fee; rlinear [x.widths, z.b.ledger])
  intro t ht
  rw [tap_left_sub, p.tap_beat n hs j (h.roll a) ht, p.tap_beat n hs j h ht, hush_roll h,
    map_sub, KC.sub_re, KC.sub_re, mul_sub, add_sub_add_comm]

/-- Estimates on physical envelopes along the path, including fast
estimates and the enhanced gain on the helicity comparison. -/
theorem estimates (hw : w ∈ z.cast) : Reach z.b z.S (z.star w) (z.lane w) where
  lead := p.lead_bound hw
  amp := p.amp_bound n hw
  beat := p.beat_bound n
  quick := p.amp_fast n
  quick_beat := p.beat_fast n
  spin := p.spin_bound n

end Play
end

/-! ## Assembly -/

private theorem polish [Zoom] [IntegrationTheory] [GenericTheory] [ElemTheory]
    [FourierTheory] [WarpTheory] [DispatchTheory] (b : Belt) : Polish b := by
  intro x hx
  let m := b.r / 10 ^ 120
  have pos := b.ledger.1
  have hm : 0 < m := by unfold m; positivity
  have l : Stitch.Spool b.r m b.ℓ :=
    ⟨⟨b.margin.pos, b.margin.price, hm.le, by unfold m; rlinear [pos]⟩,
      by unfold Stitch.tick m; rlinear [pos], hm⟩
  exact (l.window (hx.mono (by
    have p := b.margin.margin
    unfold floss at p
    unfold m
    rlinear [p, pos]))).packet

theorem volley [Request] [Design] [Block] [Loom]
    [Through] [FitTheory] [TubeTheory] [ThroughTheory] [IntegrationTheory]
    [GenericTheory] [KBridgeTheory] [SingleTheory] [MomentTheory] [ArcTheory]
    [RibbonTheory] [WeaveTheory] [LeadingTheory] [ElemTheory] [Pack.PolarTheory]
    [AFTheory] [ThroughBoxTheory] [KIPTheory]
    [FourierTheory] [WarpTheory] [DispatchTheory] : VolleyTheory where
  reach p _ hw := p.estimates (polish _) hw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Zone.volley

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Zone
