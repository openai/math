module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Prelude
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Braid
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Forge

/-! Move agreement after paying. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Lab

section
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D]
  {X : Type} [AddCommGroup X] [Module R X]
    {Y : Type} [AddCommGroup Y] [Module R Y]
    {Z : Type} [AddCommGroup Z] [Module R Z]
    {W : Type} [AddCommGroup W] [Module R W]
  {U V : Warp R D} {L : Set D} {S : List (ℝ →+o D)} {a b d e r s : D}
  {p : ℕ}

def Swaps (f : X →ₗ[R] Y) (g : Z →ₗ[R] W) (h : X →ₗ[R] Z) (k : Y →ₗ[R] W) : Prop :=
  ∀ x, g (h x) = k (f x)

private lemma coupon {α : U.CoOp V L r} {β : U.CoOp V L s}
    {ha : a+r ≤ b} {hb : d+s ≤ e} (h : a ≤ d) (k : b ≤ e)
    (m : ∀ n, (α.op n).Matches (β.op n))
    {x : node p (U.cap S L a) ≃ₗ[R] X} {y : node p (V.cap S L b) ≃ₗ[R] Y}
    {z : node p (U.cap S L d) ≃ₗ[R] Z} {w : node p (V.cap S L e) ≃ₗ[R] W}
    {F G H K}
    (f : Frames x y (port p (α.cap S ha)) F)
    (g : Frames z w (port p (β.cap S hb)) G)
    (u : Frames x z (port p (U.capUp S L h)) H)
    (v : Frames y w (port p (V.capUp S L k)) K) :
    Swaps F G H K := by

  intro X'
  obtain ⟨t,rfl⟩ := x.surjective X'
  rw [←f t,←u t,←v _,←g _]
  apply congrArg w
  symm
  apply port_square
  rw [α.cap_post,β.cap_pre]
  refine LiftChain.Hom.ext (funext fun n => ?_)
  exact (m n).capMap_eq ..

end

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Lab

local notation "ice" => Route.cold (Bench.toRoute (F.bench b D))
local notation "𝕧" => g.near

variable (o : F.Opus b)

local notation "T" => h.trio g o
local notation "G" => Trio.pilot (h.trio g o)

def ticket (F : Festival A p I) (b : Board) : Holes :=
  -blanket F.S (F.coat.c*b.maxRoot)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma ticket_pay (F : Festival A p I) (b : Board) (x) :
    -drip K x (ticket F b) = tariff K F.S F.coat.c x b.maxRoot := by
  rw [ticket,map_neg,neg_neg,drip_tariff]

include h in
lemma ticket_small (n : b.Fine) : ticket F b ≤ 0 :=
  neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr
    (mul_pos h.seated.pos n.maxRoot_pos).le)

open scoped LiftChain

private lemma pays (n : b.Fine) (e : Edge F.J)
    (pay : 0 + tariff K F.S F.coat.c e.x b.maxRoot ≤ (T).price e)
    {M : Matrix I I ((F.band.edge b e 0).line ⟶l ((T).paid e).line)}
    (w : (Shader.ofKit F.kit).Hop (F.band.house b e) b.B b.C b.C b.C M) :
    let tx := (𝕧).u.trig K e.x
    let mv := F.tier.move e.x e.y (b.ribbon K e) b.B b.C b.C b.C
      (tariff K F.S F.coat.c e.x b.maxRoot)
    Frames ((h.cans (h.cue b e) b.C 0).ear p)
      ((h.cans (front F b e.x (b.rim K e)) b.B ((T).price e)).ear p)
      (port p (mv.cap [tx] pay)) (duct p M) := by

  intro _ _
  apply Ears.frames_play
  intro m x
  rw [hears,hears]
  exact h.seated.move_cap (h.priced n g.access.cold e).tariff pay w m
    ((h.cue b e).scalar m) x


lemma frame_up {x y L a d} (q : Cue F b x y L) (r : ℝ) (i : a ≤ d) :
    Frames ((h.cans q r a).ear p) ((h.cans q r d).ear p)
      (port p ((F.tier.patch y r b.C).capUp _ L i))
      (Lab.across (port p ((A.spools.warp p).capUp _ L i))) :=
  h.frame_cap q q r (fun _ => Fabric.capUpTo _ _ _ i) (fun _ => Fabric.capUpTo _ _ _ i)

lemma agrees (n : b.Fine) (e : Edge F.J)
    (pay : 0 + tariff K F.S F.coat.c e.x b.maxRoot ≤ (T).price e)
    {M : Matrix I I ((F.band.edge b e 0).line ⟶l ((T).paid e).line)}
    (w : (Shader.ofKit F.kit).Hop (F.band.house b e) b.B b.C b.C b.C M) :
    Swaps ((T).move e) (duct p M)
      (Lab.across (Channel.wire ((T).pass e)))
      (Lab.across (Channel.wire ((T).pay e))) := by
  have sh := h.priced n g.access.cold e
  have cp := coupon (ha := fare_le (K := K) e.x e.y ice ice) (hb := pay)
    ((T).free e.y) ((T).cost e e.x)
    (h.seated.toCrew.move_matches h.orchestra sh sh.tariff)
    (h.frame_move g o e) (h.pays g o n e pay w)
    (h.frame_up (h.cue b e) _ ((T).free e.y))
    (h.frame_up (front F b e.x (b.rim K e)) _ ((T).cost e e.x))
  exact cp


lemma valid (n : b.Fine)
    (pay : ∀ e : Edge F.J, 0 + tariff K F.S F.coat.c e.x b.maxRoot ≤ (T).price e)
    (flap : ∀ e, (Shader.ofKit F.wing.over).Hop (F.band.house b e)
      b.B b.C b.C b.C ((T).flap e)) :
    (T).Valid where
  flapHop := flap
  agrees e := by
    have sh := h.priced n g.access.cold e
    obtain ⟨_,w⟩ := h.seated.table sh.ne sh.sash sh.pos sh.eligible (pay e)
    exact ⟨_,w,h.agrees g o n e (pay e) w⟩

include h g in
lemma letters (n : b.Fine) (e : Edge F.J) :
    ∃ P : Matrix F.kit.Wide F.kit.Wide
      ((F.band.edge b e 0).line ⟶l (F.band.root b (ticket F b) e).line),
      (Shader.ofKit F.wing.over).Hop (F.band.house b e) b.B b.C b.C b.C P := by
  have sh := h.priced n g.access.cold e
  apply h.warren.table sh.ne sh.sash sh.pos
  · rcases sh.eligible with h'|h'|h'
    · exact .inl h'
    · exact .inr (.inl ⟨h.wing.n.trans h'.1,h'.2⟩)
    · exact .inr (.inr h')
  · exact ((zero_add _).trans (ticket_pay F b e.x).symm).le


theorem letter (n : b.Fine) :
    ∃ r : F.Opus b, (∀ e, r.fee e = ticket F b) ∧ (h.trio g r).Valid := by
  choose P w using h.letters g n
  exact ⟨⟨fun _ => ticket F b, fun _ => h.ticket_small n,P⟩,fun _ => rfl,
    h.valid g _ n (fun e => ((zero_add _).trans (ticket_pay F b e.x).symm).le) w⟩

end Festival.Hyp


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
