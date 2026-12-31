module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Pennant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Bridges
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Pose.Reberth

/-!
# Replay posting from a ketch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

variable {J : Type} {V : UFrame J}
variable {π : V.Reindex U}
variable {j' : (x.pre π).Season}
variable {w : (x.pre π).Pose v}
open Pennant

namespace Season.Vase

variable {a : j.Vase s r U f D ι}
variable {b : j'.Vase s (fun i => r (π i)) V f D ι}
variable {d : j.Sounding s r D} {d' : j'.Sounding s (fun i => r (π i)) D}

variable {rd z}
variable (k : Ketch rd π j.pennant j'.pennant z w d d')

lemma Couple.replayBox {p p'} (h : Couple a b (x.replayBridge s r π) p p') :
    ∀ᶠ i in V.f, p.box (π i) = p'.box i :=
  h.wrapped.mono fun _ hi => (Cart.mirror.eq hi).symm

set_option backward.isDefEq.respectTransparency.types false in
abbrev mastL : Mast z j U k.C := ⟨k.l,k.exactL,k.costL⟩
set_option backward.isDefEq.respectTransparency.types false in
abbrev mastR : Mast w j' V k.C := ⟨k.r,k.exactR,k.costR⟩

variable (sd : a.Sound d) (s' : b.Sound d')

set_option backward.isDefEq.respectTransparency.types false in
abbrev swiv {p p'} (h : Couple a b (x.replayBridge _ _ π) p p') :
    IsoA ((mastL k).AF (z.berth j U rd p.box))
      ((mastR k).AF (w.berth j' V (rd.sample π) p'.box)) :=
  (k.iso p.box).trans ((mastR k).AF.iso (w.reberth (rd.sample π) j' h.replayBox))


omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma via {A B C : Ac} [Abel A] [Abel B] [Abel C]
    {X Y : A} {X' Y' Z : B} {F : AF A C} {G : AF B C}
    (hf : F.Exact) (hg : G.Exact)
    {q : Sq X Y} {q' : Sq X' Y'} {b} {p : Sb X} {p' : Sb Z}
    {f : Mor (F X) (G Z)} {u : Mor Z X'}
    (l : q.rim b = p) (h : f.push (F.sub p) = G.sub p') (r : u.push p' = q'.rim b) :
    (f ≫ₐ G.map u).push ((hf.sq q).rim b) = (hg.sq q').rim b := by
  rw [hf.rim,l,Mor.seq_push,h,← hg.sub_push,r,hg.rim]

set_option backward.isDefEq.respectTransparency.types false in
include sd s' in
lemma swivel_hinge {p p'} (h : Couple a b (x.replayBridge _ _ π) p p') :
    ((mastL k).win a rd p).Hinge ((mastR k).win b (rd.sample π) p') (swiv k h).hom := by
  apply Sq.MatchesOver.hinge
  intro t
  obtain ⟨c,hc⟩ := stitchAE (sd.has h.left t)
  obtain ⟨c',hc',e⟩ := k.price p.box c p.tag.yaw t hc
  rw [h.yaw] at hc'
  exact via k.exactL k.exactR (sd.rim rd z h.left c hc) e
    (w.reberth_field (rd.sample π) s' h.right h.replayBox c' hc')

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma route {C D : Ac} (F : AF C D) {X Y X' Y' : C} {U V : D}
    {f : Mor U V} {g : Mor X Y} {g' : Mor X' Y'} {m n} {i j}
    (l : f ≫ₐ n = m ≫ₐ F.map g) (r : g ≫ₐ j = i ≫ₐ g') :
    f ≫ₐ n ≫ₐ F.map j = (m ≫ₐ F.map i) ≫ₐ F.map g' := by
  rw [← Mor.seq_assoc,l,Mor.seq_assoc, ← AF.map_seq,r,F.map_seq,Mor.seq_assoc]


set_option backward.isDefEq.respectTransparency.types false in
def ketchJetty :
    Jetty a b (x.replayBridge _ _ π) rd (rd.sample π) (mastL k) (mastR k) where
  link h := (swiv k h).hom
  hinge h := swivel_hinge k sd s' h
  rig {_ _ _ _} hp hq {f f' _} e h := by
    obtain ⟨m,n⟩ := k.natural h
    obtain ⟨g',hg',r⟩ := w.reberth_cast (rd.sample π)
      (j := j') hp.replayBox hq.replayBox (f := repeatMap π f) (f' := f') e m
    exact ⟨g',hg', route k.r n r⟩

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
