module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Slide.Film
public import OAI.NumberTheory.Langlands.Cloud.Spree.Whole.SpreeWhole
public import OAI.NumberTheory.Langlands.UFrame.BlendWindow
import OAI.NumberTheory.Langlands.Propagation
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Flat Gauss realization embedding

`h.paid U` maps into a *single* brew over the product with the Gauss sampler.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires Filter
open scoped Topology

namespace Band

variable {D : DiskChart} (a : Band D)

open Classical in
def trim (z : D.Pt) : a.End :=
  if h : D.val z ∈ Set.Ioc a.c a.C then ⟨z, h⟩ else Classical.ofNonempty

lemma trim_ae : ∀ᶠ z in a.g.f, (a.trim z).val = z := a.ae.mono fun z h => by rw [trim, dite_eq_left h]

def price (I : Type) : a.Ends (I × D.Pt) :=
  fun i => a.trim i.2

end Band

namespace Slide.Valid

variable [Serre.Available.{0}] [Brew] [Blend] [ExtensionKit.{0,0}]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {P : Pod B D} {Lid : Slide S a}
variable (h : Lid.Valid P) (U : UFrame I) [U.CI]

local notation "G" => U.prod a.g
local notation "fstP" => U.prodFst a.g
local notation "broker" => UFrame.Reindex.brook fstP (fun _ => B)
local notation "R" => Lid.rig U
local notation "rise" => Lid.incl fstP
local notation "epi" => Rig.ep (Lid.rig G) (a.price I)
local notation "Low" => U.brew fun _ => B
local notation "Gold" => UFrame.brew G fun _ => B

include h

lemma price_gap (t : (R).actor.Test) : ((t.map rise).sp epi).gap = t.gap := by
  obtain ⟨w, hw⟩ := h.cert U t
  refine tendsto_nhds_unique (hw.ep fstP (a.price I)) ?_
  intro s hs
  obtain ⟨s', sub, ho, hm⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ k in (G).f, (w k.1).read (a.trim k.2) ∈ s
  change ∀ᶠ i in U.f, ∀ᶠ z in a.g.f, (w i).read (a.trim z) ∈ s
  filter_upwards [hw.gauss.eventually (ho.eventually_mem hm)] with i hi
  have tj : Tendsto (w i).read a.g.f (𝓝 ((w i).gauss a.c)) :=
    tendsto_const_nhds.add (h.slots.law.lim (w i).poly a.pos (w i).d)
  filter_upwards [a.trim_ae, tj.eventually (ho.eventually_mem hi)] with z hz hz'
  rw [hz]
  exact sub hz'

lemma price_whole : Spree.Whole (A := (R).actor) (broker).F ((rise).spree.seq epi) where
  scale := by rw [Spree.seq_scale, (h.holds G).ep_scale, Emb.spree_scale, mul_one]
  whisk Z := by
    intro d X p
    rw [Spree.seq_sp, Spree.seq_sp, (rise).spree_whisk Z]
    have e (X Y) : ((rise).F.mul X Y).hom = aid _ := rfl
    rw [e, AF.map_aid, Mor.aid_push]
    exact (h.holds G).ep_whisk _ _ _
  clean {d X} p q := by
    let t : (R).actor.Test := ⟨d, X, p, q⟩
    apply (t.clean_iff _).mpr
    rw [Spree.seq_scale, (h.holds G).ep_scale, Emb.spree_scale, mul_one, one_mul]
    exact h.price_gap U t

@[instance_reducible]
def paid : (R).actor.Emb Gold :=
  (h.price_whole U).over.emb

lemma paid_F : (h.paid U).F = (broker).F := rfl

lemma paid_central : (h.paid U).Central :=
  (h.price_whole U).central
    ((h.incl_central fstP).spree_scalar.seq ((h.holds G).ep_scalar _))

lemma paid_move (m : I → B.S.Move) :
    (h.paid U).Move (U.bmove _ m) ((G).bmove _ fun k => m k.1) :=
  (h.price_whole U).move
    ((h.incl_move fstP m).spree_move.seq ((h.holds G).ep_move ..))

lemma paid_arr {d X Y} (f : Mor ((R).actor.W.eval d X) ((R).actor.W.eval d Y)) :
    (epi).Rel d ((rise).arr f) ((h.paid U).arr f) :=
  ((rise).rel_arr f).then_iff.mp ((h.price_whole U).rel_arr f)

lemma paid_sub {d X} (p : Sb ((R).actor.W.eval d X)) :
    (h.paid U).sub p = (epi).sp ((rise).sub p) :=
  (h.price_whole U).sub p

lemma paid_static {X Y} (f : (Low).W.Mat X Y) :
    (h.paid U).mat ((R).static.mat f) = (broker).mat f := by
  apply (Gold).W.coeff_ext
  intro d
  rw [← Emb.arr_coeff, ← Emb.arr_coeff]
  refine (h.paid_arr U _).unique ?_
  rw [h.static_arr, Emb.arr_coeff, Emb.arr_coeff]
  exact (h.holds G).ep_static ..

lemma paid_carries (t : I → B.S.Region) :
    (h.paid U).Carries (U.cls t) ((G).cls fun k => t k.1) := by
  choose m n hm using fun i => B.S.exists_twins (t i)
  exact ⟨_, _, _, _, (U.twins_store_of_forall _ hm).agree,
    (G).twins_store_of_forall _ (fun k => hm k.1), h.paid_move U m, h.paid_move U n⟩

lemma paid_acts {X Y} (f : Script B D U X Y) (hf : ∀ i, P.Poly (f i))
    {x} (hx : (R).Acts f x) :
    (h.paid U).mat x = (G).bmat _ ((broker).F X) ((broker).F Y) (fun k => f k.1 k.2) := by
  let f' : Script B D G ((broker).F X) ((broker).F Y) := fun k => f k.1
  trans f'.endpoint (a.price I)
  · apply (Gold).W.coeff_ext
    intro d
    rw [← Emb.arr_coeff]
    refine (h.paid_arr U _).unique ?_
    rw [Emb.arr_coeff]
    exact (h.acts_incl fstP f hf hx).endpoint _ _
  · apply UFrame.bmat_congr_ae
    change ∀ᶠ i in U.f, ∀ᶠ z in a.g.f, f i (a.trim z) = f i z
    exact Eventually.of_forall fun _ => a.trim_ae.mono fun z hz => congrArg _ hz

variable {U} {J : Type} {W : UFrame J} [W.CI]

lemma paid_represents
    {d X} {p : Sb ((R).actor.W.eval d X)}
    {f} (hp : Lid.Represents p f) :
    (h.paid U).sub p = (G).bsub _ d ((broker).F X) (fun k => f k.1 k.2) := by
  rw [h.paid_sub, (h.repr_reindex hp fstP).ep]
  exact (G).bsub_congr_ae _ d ((broker).F X)
    (show ∀ᶠ i in U.f, ∀ᶠ z in a.g.f, f i (a.trim z) = f i z from
      Eventually.of_forall fun _ => a.trim_ae.mono fun _ hz => congrArg _ hz)

omit h [U.CI] [W.CI] in
@[instance_reducible] def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Band.expand
    (b : Band D) (r : W.Reindex U) : (W.prod b.g).Reindex (U.prod b.g) where
  toFun k := (r k.1, k.2)
  tendsto' := by
    intro s hs
    change ∀ᶠ i in U.f, ∀ᶠ z in b.g.f, (i,z) ∈ s at hs
    exact r.tendsto.eventually hs

lemma paid_incl (r : W.Reindex U) {X Y} (x : (R).actor.W.Mat X Y) :
    (h.paid W).mat ((Lid.incl r).mat x) =
      ((a.expand r).brook fun _ => B).mat ((h.paid U).mat x) := by
  apply coeff_ext
  intro d
  rw [← Emb.arr_coeff, ← Emb.arr_coeff (e := ((a.expand r).brook fun _ => B)),
    ← Emb.arr_coeff (e := h.paid U)]
  refine (h.paid_arr W _).unique ?_
  have he := (h.reindex (a.expand r)).ep_rel _ (h.paid_arr U ((R).actor.W.coeff x d))
  rw [Emb.arr_coeff (e := rise), Emb.arr_coeff (e := Lid.incl (a.expand r)),
    ← h.incl_comp] at he
  rw [Emb.arr_coeff, ← h.incl_comp]
  exact he

lemma paid_incl_sub (r : W.Reindex U) {d X} (p : Sb ((R).actor.W.eval d X)) :
    (h.paid W).sub ((Lid.incl r).sub p) =
      ((a.expand r).brook fun _ => B).sub ((h.paid U).sub p) := by
  obtain ⟨m, hm⟩ := h.saturation
  obtain ⟨f, hp, _⟩ := hm.of_cut p
  rw [h.paid_represents hp,
    h.paid_represents (h.repr_reindex hp r)]
  exact ((a.expand r).brook_bsub (fun _ => B) d ((broker).F X) (fun k => f k.1 k.2)).symm

end Slide.Valid
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
