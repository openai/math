module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Bridgehead
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Reception
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Floodgate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg snapshot sceneOf

namespace Run
open Filter
variable [PrismAPI] (z : Run)
    {R U : z.feed.sig.Wire} {p : HPrime} {x : z.Pool R} {r : z.Horn R}

@[internal] def specimen (p : HPrime) (x : z.Pool R) :=
  ℙᵃ(P.Trial A x F.Seats)

@[internal] def cell (D : z.specimen p x) : z.cfg.Cell p := ★(D.c)

@[internal] def Sees (D : z.specimen p x) (t : z.Call r) := ★(D.Sees t)

lemma sees_add (D : z.specimen p x) (a b : z.Call r) :
    z.Sees D (a+b) ↔ z.Sees D a ∧ z.Sees D b := by
  standardize; exact D.sees_add ..

variable {I : NSA.Obj.{0}} {s : z.Horn U}

@[internal] def pigment (D : z.specimen p x) (g : z.Via R U)
    (f : z.Lineup I s) : z.cfg.vec (z.cell D) I :=
  ℙᵃ(D.val (P.audibleTapes x g f))

section
variable [z.toPlayhouse.OffBook] [fin : HFinite I] (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {a : z.Call r} {f : z.Lineup I s} {g : z.Via R U}
    (e : z.Relay g a (z.siren f X))
include hp h e

lemma relay_sees (D : z.specimen p x) (saw : z.Sees D a) :
    z.pigment D g f ∈ₗ X := by
  have q := z.score
  dstd with fin hp h e saw q
  let := @Fintype.ofFinite _ fin
  let := q.laws
  exact e.sees hp h D saw

lemma relay_free (b : z.Call r)
    (read : ∀ D : z.specimen p x, z.Sees D b → z.pigment D g f ∈ₗ X) :
    z.Bonus p x b a := by
  have q := z.score
  dstd with fin hp h e read q
  let := @Fintype.ofFinite _ fin
  let := q.laws
  exact e.free hp h b read

end

variable {z} {o : Obs z.G}

namespace Session
variable (b : z.Session p o)

/-- Trials through silent calls. No need to assume non-bottom. -/
def filter : Filter (z.specimen p b.load) where
  sets := {U | ∃ a, z.Valid a ∧ b.Silent a ∧
    ∀ D, z.Sees D a → D ∈ U}
  univ_sets := ⟨0,FQ.Input.valid_zero,b.silent_zero,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨a,v,s,h⟩ l
    exact ⟨a,v,s,fun D hd => l (h D hd)⟩
  inter_sets := by
    rintro _ _ ⟨a,v,s,h⟩ ⟨u,w,t,k⟩
    refine ⟨a+u,v.add w,(b.silent_add v w).mpr ⟨s,t⟩, fun D hd => ?_⟩
    rw [sees_add] at hd
    exact ⟨h D hd.1,k D hd.2⟩

lemma sees_silent {a} (v : z.Valid a) (s : b.Silent a) :
    ∀ᶠ D in b.filter, z.Sees D a :=
  ⟨a,v,s,fun _ => id⟩

variable {b} [z.toPlayhouse.OffBook]

lemma Access.truth [HFinite I] (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    {d : z.Session p o} {g} (k : b.Access d g)
    (f : z.Lineup I d.horn) :
    d.pin ∈ₕ z.lock d.load f X ↔
      ∀ᶠ D in b.filter, z.pigment D g f ∈ₗ X := by
  obtain ⟨a,v,e,s⟩ := k.listen (z.valid_siren f X)
  change d.Silent _ ↔ _
  rw [← s]
  refine ⟨fun quiet => (b.sees_silent v quiet).mono (z.relay_sees hp h e),?_⟩
  rintro ⟨u,w,t,read⟩
  exact z.bonus hp b.cued w v (z.relay_free hp h e u read) t

end Session
end Run

end OAI.NumberTheory.EllipticRank.Casting
