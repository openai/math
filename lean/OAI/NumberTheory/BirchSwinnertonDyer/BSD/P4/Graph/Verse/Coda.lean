module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Verse.Stanza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Rings

/-!
# Arithmetic and local comparison after augmentation

* Given good marks in the rational category we have a `Route U J` via
  the folded marked complex, by `Verse.stanza`.
* Given also a path (local frames U → J), compare this arithmetic route
  to the augmentations of the respective realizations in `Verse.send`.
  By closing the ladder the placewise shifts are precisely
  route.shift + path.shift.
* If the input also carries suitable resonance under tensoring, the
  same route works as a `Reel`, witnessing `Tether W U J`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph.Verse
open P3.Vol P3.Paired Probe SharedCat EchoChamber Fold

variable {P : Probe.{0}} [P.Saturated]

variable {J U : Lat P} (v : Verse J U) (h : v.Sonorous)

@[instance_reducible]
def route (h : v.Sonorous) : Route U.toQ J.toQ :=
  Route.ofSplit v.couple' v.couple v.d v.e (v.stanza h).1 (v.stanza h).2

variable (r : Place ℚ) (f : U.realize r ≅ J.realize r)

/-- Acyclicity of the reply and its relative shift: placewise the route's
shift plus the frame's shift. -/
theorem listen :
    (v.send (Lat.realizeFunctor P r) f).Returned ∧
    (v.send (Lat.realizeFunctor P r) f).shift =
      (v.route h).shift r +
        ((haarDet P).iso f.hom + QForm.origin r J.toQ - QForm.origin r U.toQ) := by
  let F := Lat.realizeFunctor P r
  let a := v.close F f
  have hc := (v.route h).close r f a (by
    change QForm.realizeMap r v.couple'.inl.toQ ≫ a.hom =
      QForm.realizeMap r v.couple.inl.toQ
    rw [Lat.realizeMap_toQ, Lat.realizeMap_toQ]
    exact v.inl_close F f) (by
    change a.hom ≫ QForm.realizeMap r v.couple.snd.toQ =
      QForm.realizeMap r v.couple'.snd.toQ ≫ f.hom
    rw [Lat.realizeMap_toQ, Lat.realizeMap_toQ]
    exact v.close_snd F f)
  let Y := (v.send F f).reply
  let K := Y.complex' (v.desk F)
  have kd (i : ZMod 2) : K.d i (i+1) = v.echoBack F f i :=
    (Y.complex'_d _ _).trans (v.sent_reply F f i)
  obtain ⟨hK, shift⟩ := (v.route h).ladder r K a (.refl _) (by
    change a.hom ≫ K.d 0 (0+1) = QForm.realizeMap r v.d.toQ ≫ 𝟙 _
    rw [kd, Lat.realizeMap_toQ, Category.comp_id]
    exact v.close_echo F f) (by
    change 𝟙 _ ≫ K.d 1 (1+1) = QForm.realizeMap r v.e.toQ ≫ a.hom
    rw [kd, Lat.realizeMap_toQ, Category.id_comp]
    exact (v.e_close F f).symm)
  have hY := hK.of_iso (Y.changeSums (v.desk F) (std _))
  refine ⟨hY.acyclic, ?_⟩
  have swap : slotSwap (v.desk F) = 𝟙 (F.obj v.B) := (v.desk F 1).lift_id
  have zero : (haarDet P).iso (𝟙 (F.obj v.B)) = 0 :=
    (haarDet P).toPreDet.iso_id (hK.term 1)
  erw [Iso.refl_hom, zero, sub_zero] at shift
  rw [hc]
  change (haarDet P).rel Y = _
  erw [(haarDet P).rel_eq Y hY (v.desk F), swap, zero, add_zero]
  exact sub_eq_iff_eq_add'.mp shift

include h in
theorem returned : (v.send (Lat.realizeFunctor P r) f).Returned := (v.listen h r f).1

include h in
/-- The family of local shifts before integrating: a representative
of the frame key itself (not only of its numerical class). -/
theorem frequency_key (p : Lambda.Path U.toQ J.toQ) :
    Lambda.Key.entry (fun r => (v.send (Lat.realizeFunctor P r) (p r)).shift) = p.key := by
  have hs : (fun r => (v.send (Lat.realizeFunctor P r) (p r)).shift) =
      (v.route h).shift + p.shift := funext fun r => (v.listen h r (p r)).2
  rw [hs, map_add, Lambda.Path.key]
  linear_combination (norm := abel) (v.route h).shift_key

/-! ### Resonance -/

/-- The expected resonance properties of the input data under tensoring. -/
structure Ringers (W : Lat P) : Prop where
  lane : Resonates W (↑) v.x.R
  ringJ : CanRing W J
  ringU : CanRing W U
  slot (n : ℤ) : Duet W (v.s n).fixed
  seat : Natural W v.seat.hom
  note : Natural W v.note
  a (n : ℤ) : Natural W (v.x.blocks.a n)
  b (n : ℤ) : Natural W (v.x.blocks.b n)
  c (n : ℤ) : Natural W (v.x.blocks.c n)
  p (n : ℤ) : Natural W (v.x.blocks.p n)

attribute [local irreducible] Resonates Natural

variable {W : Lat P}

private lemma nat_mat {X Y L M : Lat P} {s : BinSum X Y} {t : BinSum L M}
    (hs : Duet W s.fixed) (ht : Duet W t.fixed)
    {a : X ⟶ L} {b : Y ⟶ L} {c : X ⟶ M} {d : Y ⟶ M}
    (ha : Natural W a) (hb : Natural W b) (hc : Natural W c) (hd : Natural W d) :
    Natural W (s.mat t a b c d) :=
  (((hs.fst.comp ha).add (hs.snd.comp hb)).comp ht.inl).add
    (((hs.fst.comp hc).add (hs.snd.comp hd)).comp ht.inr)

private lemma nat_cast {X Y : Lat P} (e : X = Y) : Natural W (eqToHom e) := by
  cases e; exact .id _

namespace Ringers

variable {v} (hr : v.Ringers W)
include hr

lemma ring_roll (i : ZMod 2) : CanRing W (v.slim.rolls i) := by
  have k := (hr.lane.reindex (fun p : Sigma Slice => p.2.val)).mono grading_poly
  exact (k.box v.slim.goodBox).single i

lemma ringB : CanRing W v.B := (hr.ring_roll 1).stereo (hr.ring_roll 0)

lemma ringT : CanRing W v.T :=
  CanRing.image _ hr.ringB hr.ringB v.integral_clip

lemma ringA : CanRing W v.A := hr.ringT.stereo hr.ringU

lemma duet_t (i : ZMod 2) : Duet W (v.t i).fixed := by
  have g := duet_soundstage (hr.ring_roll 1) (hr.ring_roll 0)
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hi with rfl|rfl
  · exact g
  · exact ⟨g.inr, g.inl, g.snd, g.fst⟩

lemma nat_ι (n : ℤ) (i : ZMod 2) (e : (n : ZMod 2) = i) :
    Natural W (v.ι n i e) :=
  nat_mat (hr.slot n) (hr.duet_t i)
    (.of_integral (hr.lane.single _) (hr.ring_roll _) (v.integral_feed _ _ (Offset.pred.follows e)))
    .zero .zero
    (.of_integral (hr.lane.single _) (hr.ring_roll _) (v.integral_feed _ _ e))

lemma odd : Duet W v.couple :=
  Duet.ingress _ (.of_integral hr.ringT hr.ringB v.clip.image.integral_incl)
    (hr.seat.comp (hr.nat_ι 0 0 rfl))

lemma even : Duet W v.couple' := duet_soundstage hr.ringT hr.ringU

private lemma step_nat {k : Offset} {a b}
    (hs : Step v.slim.π v.slim.π k a b)
    (ha : ∀ n, Natural W (a n)) (i : ZMod 2) : Natural W (b i) := by
  have proj (n i e) : Natural W (v.slim.π n i e) :=
    .of_integral (hr.ring_roll i) (hr.lane.single n) (v.integral_leg ..)
  refine Natural.target_box (fun m => proj _ _ m.2) ?_
  intro m
  obtain ⟨n, rfl⟩ := (k.slice i).surjective m
  change Natural W (_ ≫ v.slim.π _ _ (k.follows n.2))
  rw [hs.comm _ _ n.2]
  exact (proj _ _ _).comp (ha _)

lemma nat_δ (i : ZMod 2) : Natural W (v.δ i) :=
  nat_mat (hr.duet_t i) (hr.duet_t (i+1))
    ((hr.step_nat v.slim.steps.a hr.a _).comp (nat_cast _))
    ((hr.step_nat v.slim.steps.p hr.p _).comp (nat_cast _))
    ((hr.step_nat v.slim.steps.b hr.b _).comp (nat_cast _))
    ((hr.step_nat v.slim.steps.c hr.c _).comp (nat_cast _))

lemma nat_d : Natural W v.d :=
  (hr.even.fst.comp (hr.odd.inl.comp (hr.nat_δ 0))).add
    (hr.even.snd.comp (hr.note.comp (hr.nat_ι 1 1 rfl)))

lemma nat_e : Natural W v.e :=
  ((hr.nat_δ 1).comp hr.odd.fst).comp hr.even.inl

end Ringers

@[instance_reducible]
def reel (h : v.Sonorous) (hr : v.Ringers W) : Reel W U J where
  T := v.T
  A := v.A
  B := v.B
  ringT := hr.ringT
  ringU := hr.ringU
  ringJ := hr.ringJ
  ringA := hr.ringA
  ringB := hr.ringB
  even := v.couple'
  odd := v.couple
  even_duet := hr.even
  odd_duet := hr.odd
  d := v.d
  e := v.e
  natD := hr.nat_d
  natE := hr.nat_e
  de := (v.stanza h).1
  ed := (v.stanza h).2

lemma reel_route (hr : v.Ringers W) : (v.reel h hr).route = v.route h := rfl

include h in
theorem tether (hr : v.Ringers W) : Tether W U J := ⟨v.reel h hr⟩

end BSD.P4.Graph.Verse

end OAI.NumberTheory.BirchSwinnertonDyer
