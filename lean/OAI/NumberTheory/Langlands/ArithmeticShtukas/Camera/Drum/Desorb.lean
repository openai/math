module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.WireInk.LeesFree
public import OAI.NumberTheory.Langlands.LeesRect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo

/-!
# Desorbing readings from passive warrants

From split one-sided pose fleets and promo gluing, get wires that pay.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory _root_.Filter
open LatticeModifications PIT Supply Cuisine Anchor UV Galley UV.Origin
open scoped Ac _root_.Topology

variable {K : Ac.{0}} [Tensor K] {σ : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K σ U} {z : Galley.Bow x} {X Y : x.Spool}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {a : S.QuakeShape} {o : Origin l a} {Ω : Plaque S}
    {r s : Fleet l U z.v.lamp} {t : Recipe U z.v.lamp (Plaque S)}

structure Drum (z : Galley.Bow x) (X : x.Spool) where
  width : Qty
  a : Batch z.M.N
  pen : WireInk z a X

namespace Drum

variable (d : Drum z X)

def stop (r : Fleet l U z.v.lamp) (f : Pose l) : Sb (x.Ws.F X) :=
  d.pen.cut (cut r d.width d.a f)

structure Ripe (o : Origin l a) (r : Fleet l U z.v.lamp) : Prop where
  split : UV.Split o r d.width d.a
  free {f} : o.Valid f → x.Ws.ctrl.Supports ⊥ (d.stop r f)

lemma rake {f} (ok : o.Valid f)
    (split : UV.Split o r d.width d.a) (π : Finpartition f.u) :
    π.parts.inf (fun u => d.stop r (f.shrink u)) = d.stop r f := by
  simp only [stop, WireInk.cut]
  rw [split.tiles ok π]
  apply le_antisymm
  · rw [← Mor.push_le_iff]
    exact Finset.le_inf fun u hu => Mor.push_le_iff.mpr (Finset.inf_le hu)
  · exact Finset.le_inf fun u hu => Mor.pull_mono _ (Finset.inf_le hu)

def foil (h : d.Ripe o r) : Foil o x.Ws X where
  cut := d.stop r
  price f := len _ (d.stop r f).quot
  free := h.free
  glue ok := d.rake ok h.split
  account ok π := by
    simp only [stop,WireInk.cut,quot_pull_iso]
    exact (h.split.length ok π).le

variable (e : Drum z Y)

def Mult : Prop := ∀ᶠ i in U.f, (z.M.mult i (d.a i) (e.a i)).IsIso

def mul (h : d.Mult e) : Drum z (X ⊗ₒ Y) where
  width := d.width + e.width
  a := d.a.mul e.a
  pen := d.pen.mul e.pen h

def block (t : Recipe U z.v.lamp (Plaque S)) :=
  t.k d.width d.a


private lemma vote_surj : Function.Surjective
    (WireInk.vote (z := z) (a := d.a)) :=
  (plank _ _).totalSub_surjective _

lemma stop_glb (m : Plaque S)
    (mult : d.Mult e)
    (promo : Promo o r s t d.width e.width d.a e.a) :
    IsGLB (Set.range fun j : Ticket o m => x.Ws.rect (d.stop r j.f) (e.stop s j.g))
      ((d.mul e mult).pen.cut ((d.mul e mult).block t m)) := by
  choose dx hx using fun f => d.vote_surj (cut r d.width d.a f)
  choose ey hy using fun g => e.vote_surj (cut s e.width e.a g)
  have glb := promo m dx ey (fun f _ => hx f) (fun g _ => hy g)
  have pair (f g) :
      x.Ws.rect (d.stop r f) (e.stop s g) = (d.mul e mult).pen.cut
        (WireInk.vote (rect _ _ _ (dx f) (ey g))) := by
    rw [stop,stop,← hx f,← hy g]
    exact (d.pen.rect_vote e.pen _ _ mult).symm
  constructor
  · rintro _ ⟨j,rfl⟩
    change _ ≤ x.Ws.rect _ _
    rw [pair]
    exact Mor.pull_mono _ (glb.1 ⟨_,_,j.ok,rfl⟩)
  · intro k hk
    rw [WireInk.cut, ← Mor.push_le_iff]
    refine glb.2 ?_
    rintro _ ⟨f,g,ok,rfl⟩
    have h := hk (Set.mem_range_self (Ticket.mk f g ok))
    change k ≤ x.Ws.rect (d.stop r f) (e.stop s g) at h
    rw [pair] at h
    exact Mor.push_le_iff.mpr h

end Drum
