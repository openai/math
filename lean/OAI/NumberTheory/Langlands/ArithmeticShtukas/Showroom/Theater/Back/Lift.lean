module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Banner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater.Back.Generator
import OAI.NumberTheory.Langlands.Unfurl
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Station
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Rail
import OAI.NumberTheory.Langlands.Wires.Running.Swap

/-!
# Fly a passive banner on any recognized cut

A generating banner starts out active, with countable range on
each cell. Choose a battery releasing the cell arrows throughout,
that also releases the generator on stage. Static import of the
battery's handle is itself a handle (`Rail`), so no approximation
is needed here. And the static arrow is seen by each visit
(`Station`), so robust matching is retained (`Unfurl`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low Display

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  {R : Stage B}

namespace Theater.Back

variable [U.CI] {T : Theater L R} (k : T.Back)
  {X Y : (L.rig U).actor.op.N}
  (h : L.Valid P)

private lemma supply (t : I → B.S.Region) (ht : ∀ i, B.S.Tiny (t i)) :
    ∃ (E : (L.rig U).actor.op.N) (s : FloorMat B U E E),
      (∀ i, B.op.W.rank (room B U i E) = 1) ∧
      (∀ i, B.op.R.stored.IsHandle (t i) (s i)) ∧
      (L.rig U).actor.op.R.stored.IsHandle (U.cls t)
        (((k.scene U).static (h.holds U)).e.mat (sendMat B U E E s)) := by
  choose F rk s hs using fun i => B.handles _ (ht i)
  let G := U.feed (fun _ => B) F ⟨1,.of_forall fun i => (rk i).le⟩
  exact ⟨G.op,fun i => B.W.mop (s i),rk,
    fun i => B.R.isHandle_of_outOp (hs i).op,
    (L.rig U).actor.R.isHandle_of_outOp (static_handle (h.holds U) t (X := G) s hs).op⟩

open Filter Topology in
omit [Wires.ExtensionKit] in
private lemma rank (E : (L.rig U).actor.op.N)
    (h : ∀ i, B.op.W.rank (room B U i E) = 1) :
    (L.rig U).actor.op.W.rank E = 1 :=
  tendsto_nhds_unique (U.tendsto_brew_rank (fun _ => B) E.unop)
    (tendsto_const_nhds.congr (fun i => (h i).symm))

set_option backward.isDefEq.respectTransparency.types false in
/-- A centered lift with a unit spectator everywhere. -/
public theorem lift (sep : Display.Separable a P)
    {d} {hd : 0 < d} {u : (k.scene U).act.minus.Cut d X}
    (hu : (k.scene U).act.minus.door.On hd u) :
    ∃ (E : (L.rig U).actor.op.N) (f : Mid (L.rig U).actor.op (X ⊗ₒ E) (X ⊗ₒ E))
      (fs : Pennant B U D (X ⊗ₒ E) (X ⊗ₒ E)),
      (L.rig U).actor.op.W.rank E = 1 ∧
      (∀ i, B.op.W.rank (room B U i E) = 1) ∧
      ((k.scene U).act.minus.edge d f).range =
        (port (k.scene U).act.minus.F hd).cyl E u ∧
      k.BannerMid h d f fs := by
  let A := (L.rig U).actor.op
  obtain ⟨p,hp⟩ := hu
  obtain ⟨f,fs,rfl,b,c⟩ := k.generator h sep p
  obtain ⟨t,ht,m,n⟩ := rail_tiny (A := L.rig U) (X := X.unop) (Y := X.unop) f fs c
  obtain ⟨E,s,rk,raw,hs⟩ := k.supply (U := U) h t ht
  let g := ((k.scene U).static (h.holds U)).e.mat (sendMat B U E E s)
  have hs' : A.R.stored.IsHandle (U.cls t ⊓ (⊥ : A.S.Region)ᶜ) g := by
    simpa only [compl_bot, inf_top_eq] using hs
  obtain ⟨empty,rng⟩ := A.R.cleared_column hs' m hp.free
  let l : Mid A (X ⊗ₒ E) (X ⊗ₒ E) :=
    A.R.stored.centerMk (unroll A f g) empty
  let ls : Pennant B U D (X ⊗ₒ E) (X ⊗ₒ E) :=
    fun i y => B.op.R.stored.centerMk (unroll B.op (fs i y) (s i))
      ((raw i).release_free (n i y))
  have last := b.by_cc g (fun i _ => s i) hs.invol (fun r z => k.match_static h r z s d)
  exact ⟨E,l,ls,rank (L := L) E rk,rk,
    (((k.scene U).act.minus.range_pair hd l).eq ((k.scene U).act.minus.door.cyl E hp)).mp rng,
    last⟩

end Theater.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
