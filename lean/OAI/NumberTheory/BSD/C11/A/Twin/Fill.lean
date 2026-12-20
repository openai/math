module

public import OAI.NumberTheory.BSD.C11.A.Bridge.LimitAPI
public import OAI.NumberTheory.BSD.C11.A.Center.Ready
public import OAI.NumberTheory.BSD.C11.A.Grade.API
public import OAI.NumberTheory.BSD.C11.A.Twin.Finish
public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.C03.Grid.Bundle
import OAI.NumberTheory.BSD.C03.Transport.Form
import OAI.NumberTheory.BSD.C03.Transport.Weak
import OAI.NumberTheory.BSD.C04.RLim.Joint
import OAI.NumberTheory.BSD.C09.Relax.Law
import OAI.NumberTheory.BSD.C09.Relax.Prefix
import OAI.NumberTheory.BSD.C10.Reactor.FormTransport
import OAI.NumberTheory.BSD.C11.A.Bridge.Neutral
import OAI.NumberTheory.BSD.C11.A.Center.Cost
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.C11.A.Twin.GoodAPI
import OAI.NumberTheory.BSD.C11.A.Twin.PadAPI
import OAI.NumberTheory.BSD.C12.Diag.Flat
import OAI.NumberTheory.BSD.C12.Diag.FlatEnv
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.Central.Nearest.Ultra

noncomputable section

/-!
## Easels through the outer transport square

### Padding

A square has links horizontally across transports `T`op and `B`ottom,
and vertically across functors `L`eft and `R`ight. Consider links
for vertical functors “padding followed by `L` (resp. `R`)”.
Given also a `T`-link on the padding objects, strip off the padding and
tensor with that link across the top, so that compatibility makes sense.
This file shows preservation by tensoring and pages; few properties of
the stages are needed for this (it is the padding coherence that matters).

Below, 'Compatible easels' applies these rules with Easel (square of the via-link,
and below it square of the generic link). Used when transporting
simultaneous realizations to the W limit.
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

open Obj BSD C11

variable {I : Type*} {C D : I → Stage} {C' D' : Stage}
variable {L : ∀ i, AddFun (C i) (D i)} {R : AddFun C' D'}
variable {T : Transport C C'} {B : Transport D D'}
variable (σ : Square (fun i => i) L R T B)
variable {X X' : ∀ i, (C i).Obj} {x x' : C'.Obj} {Y Y' : ∀ i, (D i).Obj} {y y' : D'.Obj}

variable [∀ i, (C i).Tensor] [C'.Tensor] [T.Monoidal]
variable {P Q : ∀ i, Padder (C i) true} {p q : Padder C' true}

/-- Square compatibility after peeling off the padding. -/
def PadCompat (l : ∀ i, ((L i).comp (P i).functor).Link (X i) (Y i))
    (r : (R.comp p.functor).Link x y)
    (t : T.Link X x) (k : T.Link (fun i => (P i).1) p.1) (b : B.Link Y y) : Prop :=
  σ.Compat (fun i => (l i).padRaw) r.padRaw (t.tens k) b

namespace PadCompat

variable {σ}
  {l : ∀ i, ((L i).comp (P i).functor).Link (X i) (Y i)}
  {r : (R.comp p.functor).Link x y}
  {t : T.Link X x} {k : T.Link (fun i => (P i).1) p.1} {b : B.Link Y y}

theorem page (h : σ.PadCompat l r t k b) (s : Page X x) :
    σ.PadCompat (fun i => (l i).copy (s.hi i)) (r.copy s.lo)
      (t.page s) k (.pi (fun _ : s.idx => b)) := by
  rw [PadCompat, compat_iff_mismatch]
  refine Iso.ext fun a => funext fun j => ?_
  exact mismatch_test ((t.rel_page_coord s j).tens k.rel_id)
    (Link.rel_eval (fun _ : s.idx => b) j)
    (fun i => ((l i).rel_copy_coord (s.hi i) j).padRaw_true)
    ((r.rel_copy_coord s.lo j).padRaw_true) h a

section Tensor

-- As in AddFun.Link.rel_interchange.
private theorem swap {Z W : ∀ i, (C i).Obj} {z w : C'.Obj}
    (a : T.Link X x) (b : T.Link X' x') (c : T.Link Z z) (d : T.Link W w) :
    ((a.tens b).tens (c.tens d)).relIso ((a.tens c).tens (b.tens d))
      (fun i => interchange (X i) (X' i) (Z i) (W i)) (interchange x x' z w) := by
  have mid := (b.rel_assoc c d).symm.trans
    (((b.rel_braid c).tens d.rel_refl).trans (c.rel_assoc b d))
  have h := (a.rel_assoc b (c.tens d)).trans
    ((a.rel_refl.tens mid).trans (a.rel_assoc c (b.tens d)).symm)
  exact h

variable [∀ i, (C i).TensorVol] [C'.TensorVol]
variable [∀ i, (D i).Tensor] [D'.Tensor]
variable [∀ i, (L i).Monoidal] [R.Monoidal] [B.Monoidal]
variable {l' : ∀ i, ((L i).comp (Q i).functor).Link (X' i) (Y' i)}
variable {r' : (R.comp q.functor).Link x' y'}
variable {t' : T.Link X' x'} {k' : T.Link (fun i => (Q i).1) q.1} {b' : B.Link Y' y'}

theorem tens (hs : σ.IsMonoidal) (h : σ.PadCompat l r t k b)
    (h' : σ.PadCompat l' r' t' k' b') :
    σ.PadCompat (fun i => (l i).padTens (l' i)) (r.padTens r')
      (t.tens t') (k.tens k') (b.tens b') :=
  (hs.tens h h').of_injective (swap t t' k k').hom (b.tens b').rel_id
    (fun i => ((l i).rel_padTens_interchange (l' i)).hom)
    (r.rel_padTens_interchange r').hom Function.injective_id

end Tensor

variable [T.Exact] [B.Exact] [∀ i, (L i).Exact] [R.Exact]

theorem cut (h : σ.PadCompat l r t k b) (U : ∀ i, (X i).Cut) :
    r.cut (t.cut U) = b.cut (fun i => (l i).cut (U i)) :=
  ((Compat.relCut h ((t.rel_cut U).tens k.rel_top)
    (fun i => ((l i).rel_cut (U i)).padRaw_true)).mp
      ((r.rel_cut _).padRaw_true)).eq.symm

end PadCompat
end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

namespace OAI.NumberTheory.BSD.C11.Padder

open ShaFiniteness Stage Filter

theorem hasLim {I : Type*} {C : I → Stage} {C' : Stage}
    {T : Transport C C'} [T.Exact] {u : Ultrafilter I}
    (h : T.Ultra u) (P : ∀ i, Padder (C i) true) :
    ∃ p : Padder C' true, Nonempty (T.Link (fun i => (P i).1) p.1) := by
  have e (i) : (1 : I → ℝ) i * (P i).1.vol = 1 := by rw [(P i).2, mul_one]; rfl
  obtain ⟨S, ⟨k⟩⟩ := T.has (h.adm ⟨1, .of_forall (fun i => (e i).le)⟩)
  refine ⟨⟨S, ?_⟩, ⟨k⟩⟩
  apply tendsto_nhds_unique (h.tendsto_vol k)
  rw [funext e]
  exact tendsto_const_nhds

end OAI.NumberTheory.BSD.C11.Padder

/-! ### Compatible easels -/

namespace OAI.NumberTheory.BSD.C11.Easel

open ShaFiniteness Stage Filter Topology

variable {G : PhaseGroup} {D : Deck G} {I : Type} {J : I → Type}
variable {u : Ultrafilter I} {E : ∀ i, D.Shop (J i)}
variable (S : Deck.Shop.Sum u E)
variable {X X' : ∀ i, (E i).M.Obj} {x x' : S.shop.M.Obj}

/-- Transport through the sum diagram. -/
structure Frame (e : ∀ i, Easel true (E i) (X i)) (f : Easel true S.shop x) where
  carrier : S.PM.Link X x
  pad : S.PM.Link (fun i => (e i).pad.1) f.pad.1
  middle : S.PN.Link (fun i => (e i).n) f.n
  out : S.outer.G.Link (fun i => (e i).y) f.y
  sqVia : S.sqm.PadCompat (fun i => (e i).via) f.via carrier pad middle
  sqGen : S.sqn.Compat (fun i => (e i).gen) f.gen middle out

theorem exists_frame
    (e : ∀ i, Easel true (E i) (X i)) (t : S.PM.Link X x) :
    ∃ f, ∃ k : Frame S e f, k.carrier = t := by
  obtain ⟨p, ⟨pad⟩⟩ := Padder.hasLim S.ultra_PM (fun i => (e i).pad)
  let f := Easel.root S.shop x p
  let b := S.sqm.bottom (fun i => (e i).viaRaw) f.viaRaw (t.tens pad)
  let g := S.sqn.bottom (fun i => (e i).gen) f.gen b
  exact ⟨f, ⟨t, pad, b, g, S.sqm.compat_bottom .., S.sqn.compat_bottom ..⟩, rfl⟩

namespace Frame

variable {S}
variable {e : ∀ i, Easel true (E i) (X i)} {f : Easel true S.shop x}
variable {e' : ∀ i, Easel true (E i) (X' i)} {f' : Easel true S.shop x'}
variable (k : Frame S e f)

def page (s : Page X x) :
    Frame S (fun i => (e i).sheet (s.hi i)) (f.sheet s.lo) where
  carrier := k.carrier.page s
  pad := k.pad
  middle := .pi (fun _ : s.idx => k.middle)
  out := .pi (fun _ : s.idx => k.out)
  sqVia := k.sqVia.page s
  sqGen := Transport.Square.Compat.pi (fun _ : s.idx => k.sqGen)

def tens (k' : Frame S e' f') :
    Frame S (fun i => (e i).tens (e' i)) (f.tens f') where
  carrier := k.carrier.tens k'.carrier
  pad := k.pad.tens k'.pad
  middle := k.middle.tens k'.middle
  out := k.out.tens k'.out
  sqVia := k.sqVia.tens S.monoidal_sqm k'.sqVia
  sqGen := S.monoidal_sqn.tens k.sqGen k'.sqGen

theorem image (U : ∀ i, (X i).Cut) :
    k.out.cut (fun i => (e i).image (U i)) = f.image (k.carrier.cut U) := by
  simp only [Easel.image_apply, k.sqVia.cut, k.sqGen.cut]

theorem defect (V : ∀ i, (e i).y.Cut) :
    Tendsto (fun i => (e i).gen.defect (V i)) u (𝓝 (f.gen.defect (k.out.cut V))) :=
  k.sqGen.tendsto_defect S.ultra_PN S.outer.ultra.toLimit (k.out.rel_cut V)

end Frame
end OAI.NumberTheory.BSD.C11.Easel

/-!
## Simultaneous chart/bundle degrees through the W limit

`Path` applies to the W limit at a fixed word and column. It tracks
the limit of the QDegrees and the lattice correspondence with
a second, horizontal-side lot of degrees (realized on bundles).
For this lot consider varying probes and any realized degrees matching
the chart degrees at these probes through the stage realizations,
i.e., with Matches and Bridge.

We show

* Law convergence on stage bundles (hence can actually take their limit);
* Preservation of Matches, the neutral condition in the limit,
  recovery transport, by the scalar Bridge API;
* Prefix recognition in this setting.
-/

namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR Filter
open scoped Topology

variable {I : Type*} {U : Ultrafilter I} {L M : I → Type*} {L' M' : Type*}
variable [∀ j, RankLat (L j)] [∀ j, RankLat (M j)] [RankLat L'] [RankLat M']
variable (r : RLim U 1 L L') (s : RLim U 1 M M')
variable (i : ∀ j, L j → M j) (i' : L' → M')
variable (d : ∀ j, Degree (L j)) (d' : Degree L')
variable (h v : ∀ j, Degree (M j)) (h' v' : Degree M')

/-- Agreement along an ultralimit. -/
structure TracksLimit : Prop where
  weak : Degree.WeakLim U 1 h h' s.lim
  closed (j : I) : (h j).Closed
  match_stage (j : I) : Matches (i j) (d j) (h j)
  match_lim : Matches i' d' h'
  bounds : Bounds (Seen r (fun j => (d j).reg)) i' d' h'

variable {r s i i' d d' h h' v v'}
variable (comm : ∀ a : ∀ j, L j, s.lim (fun j => i j (a j)) = i' (r.lim a))
variable (mon : ∀ j, Monotone (i j))

namespace TracksLimit
variable (t : TracksLimit r s i i' d d' h h')
include comm t

/-- Numerical recovery transports from chart to bundle. -/
theorem rec_map {a} (ha : r.Rec d d' a) :
    s.Rec h h' (fun j => i j (a j)) := by
  unfold RLim.Rec
  rw [comm]
  obtain ⟨reg,deg⟩ := t.match_lim _ ha.reg
  refine ⟨ha.eventually_reg.mono (fun j hj => (t.match_stage j _ hj).1), reg, ?_⟩
  rw [deg]
  refine ha.tendsto.congr' (ha.eventually_reg.mono fun j hj => ?_)
  rw [← (t.match_stage j _ hj).2]

include mon in
theorem strict {a b} (ha : r.Rec d d' a) (hb : r.Rec d d' b) (ab : a ≤ b)
    (x : ℝ) (p : M')
    (hp : p = h'.strictBetween (i' (r.lim a)) (i' (r.lim b)) x)
    (hp' : p = h'.weakBetween (i' (r.lim a)) (i' (r.lim b)) x) :
    s.lim (fun j => (h j).strictBetween (i j (a j)) (i j (b j)) x) = p ∧
      h'.OptBetween (i' (r.lim a)) (i' (r.lim b)) x p := by
  have ra := t.rec_map comm ha
  have rb := t.rec_map comm hb
  rw [← comm, ← comm] at hp hp' ⊢
  subst p
  exact ⟨t.weak.lim_strictBetween ra rb (.of_forall fun j => mon j (ab j))
    tendsto_const_nhds (.of_forall t.closed) hp',
    t.weak.closed.opt_strictBetween ra.reg (s.monotone (fun j => mon j (ab j))) x⟩

end TracksLimit

variable [UFree U]
variable {defect : ∀ j, M j → ℝ} {defect' : M' → ℝ}

include comm mon in
/-- If chart endpoints jointly recover and both degrees are tracked,
the prefix estimate (`Sketch`) on stages yields `Recognize`. -/
theorem recognize_limit (th : TracksLimit r s i i' d d' h h')
    (tv : TracksLimit r s i i' d d' v v')
    (sketch : ∀ j, Sketch (d j).reg (i j) (defect j) (h j) (v j))
    (defects : ∀ y : ∀ j, M j, Tendsto (fun j => defect j (y j)) U (𝓝 (defect' (s.lim y))))
    (ends : ∀ A B, d'.reg A → d'.reg B → A ≤ B →
      ∃ a b, r.lim a = A ∧ r.lim b = B ∧ r.Rec d d' a ∧ r.Rec d d' b ∧
        a ≤ b ∧ (∀ j, (d j).reg (a j)) ∧ (∀ j, (d j).reg (b j))) :
    Recognize d' i' defect' h' v' := by
  intro A B hA hB hAB x
  obtain ⟨a, b, rfl, rfl, ha, hb, ab, ag, bg⟩ := ends _ _ hA hB hAB
  intro p eh ev ev' defp
  let P j := (h j).strictBetween (i j (a j)) (i j (b j)) x
  let Q j := (v j).strictBetween (i j (a j)) (i j (b j)) x
  obtain ⟨(lp : s.lim P = p), opt⟩ := th.strict comm mon ha hb ab x p rfl eh
  have lq : s.lim Q = p := (tv.strict comm mon ha hb ab x p ev ev').1

  obtain ⟨e, -, ep, et⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨n, nt⟩ := UFree.exists_tendsto (U := U)
  choose c vis ac cb bound using fun j =>
    sketch j _ _ (ag j) (bg j) (ab j) x _ (ep (n j))
  have td (x y : ∀ j, M j) : Tendsto (fun j => dist (x j) (y j)) U
      (𝓝 (dist (s.lim x) (s.lim y))) := by
    simpa only [Pi.one_apply, one_mul, ← dist_eq_d1] using s.tendsto_d1 x y
  have hit : i' (r.lim c) = p := by
    have le := le_of_tendsto_of_tendsto' (td (fun j => i j (c j)) P)
      (((td P Q).add ((defects Q).const_mul 2)).add (et.comp nt)) bound
    rw [comm, lp, lq, dist_self, defp, mul_zero, add_zero, add_zero] at le
    exact dist_le_zero.mp le
  rw [← opt.eqBetween]
  exact hit ▸ th.bounds _ _ hA hB x (r.lim c) (r.monotone ac) (r.monotone cb)
    ⟨c,rfl,.of_forall vis⟩ (hit.symm ▸ opt.reg)

end OAI.NumberTheory.BSD.C11

/-! ### Test paths and preservation -/

namespace OAI.NumberTheory.BSD.C11.Twin

open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

variable {I : Type} {U : Ultrafilter I}
variable {L M : I → Type 1} {L' M' : Type 1}
variable [∀ j, RankLat (L j)] [∀ j, RankLat (M j)] [RankLat L'] [RankLat M']
variable {κ : Type} [Fintype κ]

structure Thin (r : RLim U 1 L L')
    (D : ∀ j, QDegree κ (L j)) (D' : QDegree κ L')
    (β : Set.Ioc (0 : ℝ) 1) (fee : I → QCol κ → ℝ) : Prop where
  lim : QDegree.IsLimit r D D' β
  small {x x'} : Tendsto x U (𝓝 x') →
    Tendsto (fun j => fee j (x j)) U (𝓝 0) ∧
      Tendsto (fun j => ((D j).probe (x j)).energy) U (𝓝 0) ∧
      ∀ j, ((D j).probe (x j)).Finite

variable (U L M L' M' κ) in
structure Path where
  r : RLim U 1 L L'
  D : ∀ j, QDegree κ (L j)
  D' : QDegree κ L'
  β : Set.Ioc (0 : ℝ) 1
  fee : I → QCol κ → ℝ
  thin : Thin r D D' β fee

  s : RLim U 1 M M'
  i : ∀ j, L j → M j
  i' : L' → M'
  embed : ∀ j, Embed 1 (i j)
  embed' : Embed 1 i'
  comm (a : ∀ j, L j) : s.lim (fun j => i j (a j)) = i' (r.lim a)

namespace Path

variable (p : Path U L M L' M' κ)
variable (x : I → QCol κ) (x' : QCol κ)
variable (h : ∀ j, Degree (M j)) (h' : Degree M')

structure Seed : Prop where
  lim : Tendsto x U (𝓝 x')
  closed (j) : (h j).Closed
  agrees (j) : Matches (p.i j) ((p.D j).probe (x j)) (h j)
  bridge (j) : Bridge (p.i j) (p.D j).reg ((p.D j).probe (x j)) (h j) p.β (p.fee j (x j))

structure Test : Prop extends Seed p x x' h where
  relax : p.s.Relax h h'

variable {p x x' h h'}

private theorem Seed.tendsto (a : Seed p x x' h) :
    Tendsto (fun j => (h j).law) U (𝓝 ((1 : Law).amp (total L'))) := by
  obtain ⟨hc, he, hd⟩ := p.thin.small a.lim
  have m : Tendsto (fun j => total (L j)) U (𝓝 (total L')) := by
    simpa only [Pi.one_apply, one_mul] using p.r.tendsto_total
  exact Bridge.tendsto p.β.2.1 a.bridge p.embed hd m hc he

theorem Seed.ui (a : Seed p x x' h) : Law.UI U (fun j => (h j).law) :=
  (Seed.tendsto a).law_ui

namespace Test
variable (t : Test p x x' h h')
include t

theorem neutral : h'.Neutral := by
  have law : h'.law = (1 : Law).amp (total L') := by
    apply tendsto_nhds_unique _ (Seed.tendsto t.toSeed)
    simpa [Law.amp] using
      t.relax.weakLim.law (.of_forall fun j => (t.closed j).regularUSC)
  rw [Degree.neutral_iff_call_put, ← t.relax.closed.call_law, ← t.relax.closed.put_law,
    law, Law.call_amp _ (total_nonneg _), Law.put_amp _ (total_nonneg _)]
  simp

variable [BridgeLimit]

private theorem tracked :
    TracksLimit p.r p.s p.i p.i' (fun j => (p.D j).probe (x j)) (p.D'.probe x') h h' := by
  obtain ⟨hc, he, _⟩ := p.thin.small t.lim
  obtain ⟨fit, bounds, _⟩ := BridgeLimit.pass p.thin.lim t.relax p.embed p.embed' p.comm
    t.agrees t.bridge t.lim hc he
  exact ⟨t.relax.weakLim, t.closed, t.agrees, fit, bounds⟩

theorem fit : Matches p.i' (p.D'.probe x') h' :=
  (tracked t).match_lim

theorem recover {a a'} (ha : QDegree.Rec p.r p.D p.D' a a')
    (hall : ∀ j, (p.D j).reg (a j)) :
    (∀ j, (h j).reg (p.i j (a j))) ∧
    Degree.Recovers U 1 h h' (fun j => p.i j (a j)) (p.i' a') := by
  refine ⟨fun j => (t.agrees j _ (hall j)).1, ?_⟩
  rw [← ha.lim, ← p.comm]
  exact (tracked t).rec_map p.comm (ha.probe_moving t.lim)

theorem recognize [UFree U] {v v'} {defect : ∀ j, M j → ℝ} {defect'}
    (tv : Test p x x' v v')
    (sketch : ∀ j, Sketch (p.D j).reg (p.i j) (defect j) (h j) (v j))
    (defects : ∀ y : ∀ j, M j, Tendsto (fun j => defect j (y j)) U (𝓝 (defect' (p.s.lim y)))) :
    Recognize (p.D'.probe x') p.i' defect' h' v' := by
  refine recognize_limit p.comm (fun j => (p.embed j).mono) (tracked t) (tracked tv)
    sketch defects fun A B hA hB le => ?_
  obtain ⟨a, ha, ga⟩ := p.thin.lim.recover_all hA
  obtain ⟨b, hb, gb⟩ := p.thin.lim.recover_all hB
  obtain ⟨ha', hb'⟩ := p.thin.lim.sort ha hb le
  exact ⟨_, _, ha'.lim, hb'.lim, ha'.probe_moving t.lim, hb'.probe_moving t.lim,
    inf_le_sup, fun j => (p.D j).reg_inf (ga j) (gb j), fun j => (p.D j).reg_sup (ga j) (gb j)⟩

end Test
end Path
end OAI.NumberTheory.BSD.C11.Twin

/-!
## Flattening as used for simultaneous realizations

A diagram lifts through the screen limit if GoodIso to
some linked representative. This notion is useful because
the neutral diagrams only commute with limit up to such isomorphism.

Here we prove basic operations on lifts and some related lemmas
e.g. on probing.

See also `Path`, `Frame`.
-/

namespace OAI.NumberTheory.BSD.AC.Transport

open ShaFiniteness Stage Obj
variable {I : Type*} {u : Ultrafilter I}
variable {A : I → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {P : Transport u A B}

theorem relForm.pi {J : Type} [Finite J]
    {V : J → ∀ i, (A i).G.Obj} {v : J → B.G.Obj}
    {g : ∀ j, P.G.Link (V j) (v j)}
    {F : ∀ j i, (A i).Form (V j i)} {f : ∀ j, B.Form (v j)}
    (h : ∀ j, P.relForm (g j) (F j) (f j)) :
    P.relForm (.pi g) (fun i => Form.pi (fun j => F j i)) (Form.pi f) := by
  have H := (Link.pi (fun j => (h j).link)).form
  simp only [Link.pi_fiber, relForm.link_fiber, Bundle.pi_form, Form.bundle_form] at H
  exact H

end OAI.NumberTheory.BSD.AC.Transport

namespace OAI.NumberTheory.BSD.AC

/-- Recovering the bundle UI condition from UI in the one-column test. -/
theorem ui_of_form_copies {I : Type*} {u : Ultrafilter I} {A : I → AC}
    {x : ∀ i, (A i).Bundle}
    (h : Law.UI u (fun i => ((x i).form.copies Unit).D.law)) :
    UI u x := by
  have eq (i) : ((x i).form.copies Unit).D.law = (x i).law := by
    rw [← Form.law_transport _ (ShaFiniteness.Stage.Obj.piOne _), Form.transport_piOne,
      Bundle.form_D]; rfl
  rw [funext eq] at h
  exact h

end OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.BSD.AC.Transport

open ShaFiniteness Stage Obj

variable {I : Type*} {u : Ultrafilter I}
variable {A : I → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {P : Transport u A B}

theorem relForm.relax [P.IsOnto]
    {V : ∀ i, (A i).G.Obj} {v : B.G.Obj} {g : P.G.Link V v}
    {F : ∀ i, (A i).Form (V i)} {f : B.Form v}
    (h : P.relForm g F f) :
    (g.rLim P.ultra).Relax (fun i => (F i).D) f.D :=
  h.link.relax

theorem Link.recover_of_form {X : ∀ i, (A i).Bundle} {x : B.Bundle} (l : P.Link X x)
    {U : ∀ i, (X i).Cut} {W : x.Cut} (hw : l.fiber.relCut U W)
    (h : (∀ i, (X i).form.D.reg (U i)) ∧
      Degree.Recovers u 1 (fun i => (X i).form.D) x.form.D U W) :
    l.Recover U W := by
  simp only [Bundle.form_D] at h
  exact (l.recover_iff_recovers h.1 hw).mpr h.2

end OAI.NumberTheory.BSD.AC.Transport

namespace OAI.NumberTheory.BSD.C11.Twin

variable {G : PhaseGroup} {I : Type} {f : Facet} {ι : Type}
variable (u : Ultrafilter I)

open scoped Quaternion

open Filter Topology

variable {J : I → Type} (v : ∀ i, Ultrafilter (J i))

theorem tendsto_probe (x : Option (QCol ι)) (z : f.Zs (Σ i, J i) G) :
    Tendsto (fun i => probe (v i) x (z.row i)) u
      (𝓝 (probe (uSum u v) x z)) :=
  have h : Continuous (fun w : Z G => QCol.mulRight (x.getD 0) w.mark) := by fun_prop
  (h.tendsto _).comp (z.tendsto_row_lim u v)

theorem tendsto_probe_pair {κ : Type} {f' : Facet}
    (x : Option (QCol ι)) (z : f.Zs (Σ i, J i) G)
    (x' : Option (QCol κ)) (z' : f'.Zs (Σ i, J i) G) :
    Tendsto (fun i => Matrix.fromRows (probe (v i) x (z.row i)) (probe (v i) x' (z'.row i))) u
      (𝓝 (Matrix.fromRows (probe (uSum u v) x z) (probe (uSum u v) x' z'))) := by
  have h : Continuous (fun p : QCol ι × QCol κ => Matrix.fromRows p.1 p.2) := by
    refine continuous_matrix ?_
    rintro (j | j) k
    · exact continuous_fst.matrix_elem _ _
    · exact continuous_snd.matrix_elem _ _
  exact (h.tendsto _).comp ((tendsto_probe u v x z).prodMk_nhds (tendsto_probe u v x' z'))

end OAI.NumberTheory.BSD.C11.Twin

namespace OAI.NumberTheory.BSD.Deck.Screen.Sum

open ShaFiniteness Stage Obj
variable {G : PhaseGroup} {D : Deck G} {f : Facet}
variable {I : Type} {J : I → Type} {u : Ultrafilter I} {s : ∀ i, D.Screen (J i)}
variable {S : Sum u s}
variable {X Y : ∀ i, (s i).B.G.Obj} {x y : S.B.G.Obj}

variable (S) in
def Lifts (g : S.outer.G.Link X x) (r : ∀ i, (s i).Rep f (X i)) (r' : S.screen.Rep f x) : Prop :=
  ∃ l : S.Link r x, l.fiber = g ∧ l.rep.GoodIso r' (.refl _)

namespace Lifts

variable {g : S.outer.G.Link X x} {k : S.outer.G.Link Y y}
variable {r : ∀ i, (s i).Rep f (X i)} {t : ∀ i, (s i).Rep f (Y i)}
variable {r' : S.screen.Rep f x} {t' : S.screen.Rep f y}

theorem relForm (h : S.Lifts g r r') (z : f.Zs (Sigma J) G) :
    S.outer.relForm g (fun i => (r i).form (z.row i)) (r'.form z) := by
  obtain ⟨l, rfl, eq⟩ := h
  rw [← eq.form, AC.Form.transport_refl]
  exact (l.link z).form

variable [DiagramAPI]

theorem tens (h : S.Lifts g r r') (h' : S.Lifts k t t') :
    S.Lifts (g.tens k) (fun i => (r i).tens (t i)) (r'.tens t') := by
  obtain ⟨l, rfl, e⟩ := h
  obtain ⟨m, rfl, d⟩ := h'
  refine ⟨l.tens m, rfl, ?_⟩
  rw [Link.tens_rep]
  simpa only [Iso.refl_tens_refl] using e.tens d

theorem copies (h : S.Lifts g r r') (α : Type) [Finite α] :
    S.Lifts (.pi fun _ : α => g) (fun i => Rep.pi (fun _ => r i)) (Rep.pi fun _ => r') := by
  obtain ⟨l, rfl, e⟩ := h
  refine ⟨.pi (fun _ => l), rfl, ?_⟩
  rw [Link.pi_rep]
  exact Rep.GoodIso.pi (fun _ : α => e)

theorem witness {U : ∀ i, (X i).Cut} {a : x.Cut}
    (h : S.Lifts g r r') (hw : ∀ i, (r i).Witness (U i)) (rel : g.relCut U a)
    (hr : ∀ z : f.Zs (Sigma J) G, (∀ i, ((r i).form (z.row i)).D.reg (U i)) ∧
      Degree.Recovers u 1 (fun i => ((r i).form (z.row i)).D) (r'.form z).D U a) :
    r'.Witness a := by
  obtain ⟨l, rfl, e⟩ := h
  refine (e.witness_iff a).mpr (l.witness_all hw fun z => (l.link z).recover_of_form rel ?_)
  have hrec := hr z
  rw [← e.form, AC.Form.transport_refl] at hrec
  exact hrec

open C11 Twin HeckeWeil.AR

variable {L : I → Type 1} {L' : Type 1}
variable [∀ i, RankLat (L i)] [RankLat L'] {κ : Type} [Fintype κ]
variable (p : Path u L (fun i => (X i).Cut) L' x.Cut κ)

/-- Lifts with stage witnesses yield witnesses at all regular cuts,
if there are tests at all rotations. -/
theorem witness_of_test [BridgeLimit]
    (h : S.Lifts g r r') (hp : p.s = g.rLim S.outer.ultra)
    (stage : ∀ i a, (p.D i).reg a → (r i).Witness (p.i i a))
    (test : ∀ z : f.Zs (Sigma J) G, ∃ v v', p.Test v v'
      (fun i => ((r i).form (z.row i)).D) (r'.form z).D)
    (a' : L') (ha' : p.D'.reg a') :
    r'.Witness (p.i' a') := by
  obtain ⟨a, ha, reg⟩ := p.thin.lim.recover_all ha'
  refine h.witness (fun i => stage i _ (reg i)) ?_ fun z => ?_
  · rw [← ha.lim, ← p.comm, hp]
    exact g.rel_cut _
  · obtain ⟨_,_,t⟩ := test z
    exact t.recover ha reg

end Lifts

end OAI.NumberTheory.BSD.Deck.Screen.Sum

namespace OAI.NumberTheory.BSD.C11.Twin

open ShaFiniteness Stage Deck Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {J : I → Type}
variable {u : Ultrafilter I} {E : ∀ i, D.Shop (J i)}
variable (S : Shop.Sum u E)
variable (X : ∀ i, (E i).M.Obj) (x : S.shop.M.Obj) (ι : Type)

/-- Script limit situation with Thin hypothesis. -/
structure Journey where
  letter : S.PM.Link X x
  scripts : ∀ i, Script (X i) ι
  low : Script x ι
  β : Set.Ioc (0 : ℝ) 1
  fee : ∀ i, (w : Word (X i) ι) → Sheet w.obj → QCol w.axis → ℝ
  thin (w : AirWord X x ι) (s : Page w.hiObj w.loObj) :
    Thin (((letter.air w).page s).rLim S.ultra_PM)
      (fun i => ((scripts i).col (w.hi i)).d (s.hi i)) ((low.col w.lo).d s.lo)
      β (fun i => fee i (w.hi i) (s.hi i))
  twins : ∀ i, Twins true (E i) ι (X i)
  good : ∀ i, (twins i).Good (scripts i)
  claims : ∀ i, (twins i).Claims (scripts i)
  weaves : ∀ i, (twins i).Weaves (scripts i) β (fee i)

namespace Journey

variable {S X x ι} (j : Journey S X x ι)
variable (w v : AirWord X x ι)

/-! ### Path from frame -/

def path
    {e : ∀ i, Easel true (E i) (w.hiObj i)} {e' : Easel true S.shop w.loObj}
    (k : Easel.Frame S e e') (hk : k.carrier = j.letter.air w)
    (s : Page w.hiObj w.loObj) :
    Path u (fun i => (s.hiObj i).Cut) (fun i => ((e i).sheet (s.hi i)).y.Cut)
      s.loObj.Cut (e'.sheet s.lo).y.Cut w.axis where
  r := ((j.letter.air w).page s).rLim S.ultra_PM
  D i := ((j.scripts i).col (w.hi i)).d (s.hi i)
  D' := (j.low.col w.lo).d s.lo
  β := j.β
  fee i := j.fee i (w.hi i) (s.hi i)
  thin := j.thin w s
  s := (k.page s).out.rLim S.outer.ultra
  i i := ((e i).sheet (s.hi i)).image
  i' := (e'.sheet s.lo).image
  embed _ := Easel.embed_image _
  embed' := Easel.embed_image _
  comm a := by rw [← hk]; exact (k.page s).image a

/-! ### Lifting at one word -/

abbrev high (i) : Twin true (E i) w.axis (w.hiObj i) :=
  (j.twins i).atWord (w.hi i)

/-- Lift of realizations over the air word. -/
structure Row where
  twin : Twin true S.shop w.axis w.loObj
  frame : Easel.Frame S (fun i => (j.high w i).toEasel) twin.toEasel
  carrier : frame.carrier = j.letter.air w
  valid (f a) : ∃ b, (twin.rep f a).Valid b
  lifts (f a) : S.toScreenSum.Lifts frame.out (fun i => (j.high w i).rep f a) (twin.rep f a)

theorem seed
    {e' : Easel true S.shop w.loObj}
    (k : Easel.Frame S (fun i => (j.high w i).toEasel) e')
    (hk : k.carrier = j.letter.air w) (s : Page w.hiObj w.loObj)
    (f : Facet) (a) (z : f.Zs (Sigma J) G) :
    (j.path w k hk s).Seed
      (fun i => probe (E i).u a (z.row i)) (probe S.shop.u a z)
      (fun i => ((j.high w i).rep f a).form (z.row i) |>.copies s.idx |>.D) where
  lim := tendsto_probe u (fun i => (E i).u) a z
  closed _ := AC.Form.closed_D _
  agrees i := (j.good i).fit.unary (w.hi i) (s.hi i) f a (z.row i)
  bridge i := (j.weaves i).unary (w.hi i) (s.hi i) f a (z.row i)

theorem exists_row [DiagramAPI] : Nonempty (j.Row w) := by
  obtain ⟨e', k, hk⟩ := Easel.exists_frame S (fun i => (j.high w i).toEasel) (j.letter.air w)
  let link (f : Facet) (a : QCol w.axis) :=
    S.toScreenSum.imageLink (fun i => (j.high w i).pic f a)
      (fun z => AC.ui_of_form_copies ((j.seed w k hk (.one ..) f (some a) z).ui)) k.out
  refine ⟨⟨⟨e', fun f a => (link f a).rep⟩, k, hk, ?_, ?_⟩⟩
  · rintro f (_|a)
    · exact ⟨_, e'.neut_valid f⟩
    choose b hb using fun i => (j.good i).valid (w.hi i) f (some a)
    exact ⟨_, (link f a).valid hb⟩
  · rintro f (_|a)
    · exact ⟨S.neutRebaseLink f k.sqGen, rfl, S.neutRebaseLink_goodIso f k.sqGen⟩
    exact ⟨link f a, rfl, .refl _⟩

/-! ### Tests at a row -/

namespace Row

variable {j w v}
variable (r : j.Row w)

section Unary
variable (s : Page w.hiObj w.loObj)

theorem test (f : Facet) (a) (z : f.Zs (Sigma J) G) :
    (j.path w r.frame r.carrier s).Test
      (fun i => probe (E i).u a (z.row i)) (probe S.shop.u a z)
      (fun i => ((j.high w i).rep f a).form (z.row i) |>.copies s.idx |>.D)
      ((r.twin.rep f a).form z |>.copies s.idx |>.D) :=
  ⟨j.seed w r.frame r.carrier s f a z,
    (AC.Transport.relForm.pi (fun _ : s.idx => (r.lifts f a).relForm z)).relax⟩

variable [BridgeLimit]

theorem witness [DiagramAPI] (f a U) (h : ((j.low.col w.lo).d s.lo).reg U) :
    (Rep.pi (fun _ : s.idx => r.twin.rep f a)).Witness
      ((r.twin.sheet s.lo).image U) := by
  refine ((r.lifts f a).copies s.idx).witness_of_test (j.path w r.frame r.carrier s) rfl
    (fun i => (j.good i).wit (w.hi i) (s.hi i) f a) (fun z => ?_) U h
  simp only [Rep.pi_form]
  exact ⟨_, _, r.test s f a z⟩

theorem recognize (a : QCol w.axis) :
    Recognize (((j.low.col w.lo).d s.lo).probe a)
      (r.twin.sheet s.lo).image (r.twin.sheet s.lo).gen.defect
      ((r.twin.pic .hor a).form 1 |>.copies s.idx |>.D)
      ((r.twin.pic .ver a).form 1 |>.copies s.idx |>.D) := by
  have h (f : Facet) := r.test s f (some a) 1
  simp only [Facet.Zs.row_one, probe_some_one] at h
  let := S.toScreenSum.ufree
  exact (h .hor).recognize (h .ver)
    (fun i => j.claims i (w.hi i) (s.hi i) a) (r.frame.page s).defect

end Unary

/-! ### Tests at a pair of rows -/

variable (t : j.Row v) (s : Page (w.add v).hiObj (w.add v).loObj)

theorem pair_carrier : (r.frame.tens t.frame).carrier = j.letter.air (w.add v) := by
  rw [Transport.Link.air_add, ← r.carrier, ← t.carrier]
  rfl

theorem pair_test (f : Facet) (a) (z : f.Zs (Sigma J) G) (g : Facet) (b) (z' : g.Zs (Sigma J) G) :
    (j.path (w.add v) (r.frame.tens t.frame) (r.pair_carrier t) s).Test
      (fun i => Matrix.fromRows (probe (E i).u a (z.row i)) (probe (E i).u b (z'.row i)))
      (Matrix.fromRows (probe S.shop.u a z) (probe S.shop.u b z'))
      (fun i => (((j.high w i).rep f a).form (z.row i)).tens
        (((j.high v i).rep g b).form (z'.row i)) |>.copies s.idx |>.D)
      (((r.twin.rep f a).form z).tens ((t.twin.rep g b).form z') |>.copies s.idx |>.D) where
  lim := tendsto_probe_pair u (fun i => (E i).u) a z b z'
  closed _ := AC.Form.closed_D _
  agrees i := (j.good i).fit.binary (w.hi i) (v.hi i) (s.hi i) f a (z.row i) g b (z'.row i)
  bridge i := (j.weaves i).binary (w.hi i) (v.hi i) (s.hi i) f a (z.row i) g b (z'.row i)
  relax := (AC.Transport.relForm.pi fun _ : s.idx =>
    ((r.lifts f a).relForm z).tens ((t.lifts g b).relForm z')).relax

theorem pair_witness [DiagramAPI] [BridgeLimit] (f a b U)
    (h : ((j.low.col (w.add v).lo).d s.lo).reg U) :
    (Rep.pi (fun _ : s.idx => (r.twin.rep f a).tens (t.twin.rep f b))).Witness
      (((r.twin.tens t.twin.toEasel).sheet s.lo).image U) := by
  refine (((r.lifts f a).tens (t.lifts f b)).copies s.idx).witness_of_test
    (j.path (w.add v) (r.frame.tens t.frame) (r.pair_carrier t) s) rfl
    (fun i => (j.good i).pairWit (w.hi i) (v.hi i) (s.hi i) f a b) (fun z => ?_) U h
  simp only [Rep.pi_form, Rep.tens_form]
  exact ⟨_, _, r.pair_test t s f a z f b z⟩

end Row

theorem finish [DiagramAPI] [BridgeLimit] : ∃ T : Twins true S.shop ι x, T.Final j.low :=
  let r (w : Word x ι) := Classical.choice (j.exists_row (w.air X))
  ⟨⟨fun w => (r w).twin⟩, {
    valid w := (r w).valid
    fit := {
      unary w s f a z := ((r w).test (s.page _) f a z).fit
      binary w v s f a z g b z' := ((r w).pair_test (r v) (s.page _) f a z g b z').fit
    }
    wit w s := (r w).witness (s.page _)
    pairWit w v s := (r w).pair_witness (r v) (s.page _)
    neutral := {
      unary w s f a z := ((r w).test (s.page _) f a z).neutral
      binary w v s f a z g b z' := ((r w).pair_test (r v) (s.page _) f a z g b z').neutral
    }
    prefixBound w s := (r w).recognize (s.page _)
  }⟩

end Journey
end OAI.NumberTheory.BSD.C11.Twin

/-!
## TwinFinish

Here we assemble the journey through grading (TwinGrading), energy/fee
estimates (Ready), limit (BridgeLimit, Journey), and warp conclusion.

### The product-grid rule from matches

We can transport the rule along agreement of degrees, given regularity
of boxes.
-/

namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR ShaFiniteness

variable {L M N L' M' N' : Type*}
variable [RankLat L] [RankLat M] [RankLat N] [RankLat L'] [RankLat M'] [RankLat N']

theorem grid_of_matches {R : Rect L M N} {R' : Rect L' M' N'}
    {D : Degree L} {E : Degree M} {F : Degree N}
    {D' : Degree L'} {E' : Degree M'} {F' : Degree N'}
    {i : L → L'} {j : M → M'} {k : N → N'}
    (hi : Embed 1 i) (hj : Embed 1 j) (hk : Embed 1 k)
    (box : ∀ x y, k (R.box x y) = R'.box (i x) (j y))
    (hd : Matches i D D') (he : Matches j E E') (hf : Matches k F F')
    (reg : ∀ {x y}, D.reg x → E.reg y → F.reg (R.box x y))
    (grid : R'.Grid D' E' F') : R.Grid D E F where
  reg_box := reg
  d_box hx hy := by
    rw [← (hf _ (reg hx hy)).2, box,
      grid.d_box (hd _ hx).1 (he _ hy).1,
      (hd _ hx).2, (he _ hy).2, hi.len_eq, hj.len_eq, one_mul, one_mul]
  d_cross hx hy := by
    rw [R.cross_eq_sup, ← R.box_top_left, ← R.box_top_right]
    have hl := reg hx E.reg_top
    have hr := reg D.reg_top hy
    rw [← (hf _ (F.reg_sup hl hr)).2, ← (hf _ hl).2, ← (hf _ hr).2,
      ← (hf _ (reg hx hy)).2, hk.sup, box, box, box, hj.top, hi.top, R'.box_top_left,
      R'.box_top_right, ← R'.cross_eq_sup]
    exact grid.d_cross (hd _ hx).1 (he _ hy).1

section Column

open Stage Obj
variable {C : Stage} [C.Full] {A : AC}
variable {F : AddFun C A.G} {X Y : C.Obj} {x y : A.G.Obj}

variable [C.Tensor] [C.TensorVol] [A.Tensor]
variable [F.Monoidal] {b : Bool} {p q : Padder C b}
variable (l : (F.comp p.functor).Link X x) (m : (F.comp q.functor).Link Y y)
variable (s : Sheet X) (t : Sheet Y)
variable {d : Degree s.obj.Cut} {e : Degree t.obj.Cut}
variable {f : Degree (s.obj ⊗ₒ t.obj).Cut} {h : A.Form x} {k : A.Form y}

theorem matches_copy_tens :
    Matches ((l.copy s).padTens (m.copy t)).cut f
      ((h.copies s.idx).tens (k.copies t.idx)).D ↔
    Matches ((l.padTens m).copy (s.tens t (.refl _))).cut f
      ((h.tens k).copies (s.idx × t.idx)).D :=
  matches_transport_iff (l.rel_pad_copy_tens m s t)
    (AC.Form.transport_piTensPi (fun _ : s.idx => h) (fun _ : t.idx => k))

variable [C.TensorFlat] [F.Exact] [F.Vol]

theorem grid_of_column_matches
    (hs : Matches (l.copy s).cut d (h.copies s.idx).D)
    (ht : Matches (m.copy t).cut e (k.copies t.idx).D)
    (hpair : Matches ((l.padTens m).copy (s.tens t (.refl _))).cut f
      ((h.tens k).copies (s.idx × t.idx)).D)
    (reg : ∀ {u v}, d.reg u → e.reg v → f.reg (u ⊗ₛ v)) :
    (s.obj.rect t.obj).Grid d e f :=
  grid_of_matches (R' := rect (A.G.copies s.idx x) (A.G.copies t.idx y))
    (l.copy s).embed (m.copy t).embed ((l.copy s).padTens (m.copy t)).embed
    ((l.copy s).cut_padTens (m.copy t)) hs ht ((matches_copy_tens l m s t).mpr hpair)
    reg (by
      rw [AC.Form.tens, AC.Bundle.form_D]
      exact AC.Bundle.grid (h.copies s.idx).bundle (k.copies t.idx).bundle)

end Column

variable {G : PhaseGroup} {D : Deck G} {I : Type}
variable {E : D.Shop I} {b : Bool} {X : E.M.Obj} {ι : Type}
variable {T : Twins b E ι X} {S : Script X ι}

private theorem warps_of_twins (g : T.Good S)
    (cov : S.Covariant) (pre : S.Prewarp) : S.Warps where
  toCovariant := cov
  warp w v x y s t := by
    have hs := g.fit.unary w s .hor (some x) 1
    have ht := g.fit.unary v t .hor (some y) 1
    have hpair := g.fit.binary w v (s.tens t (.refl _)) .hor (some x) 1 .hor (some y) 1
    simp only [Twin.probe_some_one, Easel.image, Easel.all_sheet, Easel.all_tens] at hs ht hpair
    exact grid_of_column_matches (T.atWord w).all (T.atWord v).all s t hs ht hpair
      (fun {a b} => pre w v s t a b)

end OAI.NumberTheory.BSD.C11

/-! ### Assembly -/

namespace OAI.NumberTheory.BSD.C11

variable {G : PhaseGroup} {D : Deck G} {β : Set.Ioc (0 : ℝ) 1}

variable [Word.Coherence] [TwinGrading]

private theorem at_pick
    {J : Type} {E : D.Shop J} {ℓ : Type} {P : Pick E.M ℓ}
    (pad : ∃ s : D.Story, CanPad s ∧ Nonempty (E.Flashback s))
    (av : Twins.Available E β P.S)
    (g : P.Good β)
    {b : Book P.mural} {ctr : Script P.Y (Fin 2)}
    (gr : P.initial.Grading ctr b P.shift) :
    ∃ T : Twins true E (Fin 2) P.Y,
      T.Good ctr ∧ T.Claims ctr ∧ T.Weaves ctr β (P.lightFee β) := by
  obtain ⟨t, good, claims, weaves⟩ := av.rebased g.blue P.m
  have cf : FeeUpdate P.initial b P.shift β P.initialFee (P.lightFee β) :=
    fun w _ x _ hc => g.cost_eq_lightFee b w hc x
  obtain ⟨_, pad, ⟨back⟩⟩ := pad
  exact TwinGrading.grade pad back gr β.2.1 cf good claims weaves

variable [ReadyAPI] [DiagramAPI] [BridgeLimit]

public theorem twinFinish : TwinFinish where
  finish {_ _ _} e S pad {a β R} av {p} lim := by
    have h := lim.good.ready p.gr lim.grades
    choose T g c w using fun n =>
      at_pick (pad n) (av n) (lim.good.stage n) (lim.grades.ctr n)
    let j : Twin.Journey S (fun n => (R.P n).Y) p.Y (Fin 2) := {
      letter := p.link
      scripts := p.gr.ctr
      low := p.ctr
      β := β
      fee := fun n => (R.P n).lightFee β
      thin v s := ⟨lim.ctr v s, h.light v s⟩
      twins := T
      good := g
      claims := c
      weaves := w
    }
    obtain ⟨t, ht⟩ := j.finish
    exact ⟨⟨t, ht⟩, warps_of_twins ht.toGood lim.ctr_cov lim.ctr_prewarp⟩

end OAI.NumberTheory.BSD.C11
