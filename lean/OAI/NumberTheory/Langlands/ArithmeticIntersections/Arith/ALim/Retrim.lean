module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.BundleEquiv
public import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.TFun.TIso
import OAI.NumberTheory.Langlands.TFun.EquivBack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Changing the possibly trimmed companion of an arithmetic limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


variable {T L : Arith} {s : Map T L}

namespace ALim

open TFun.TIso

@[instance_reducible]
def wideBundle (l : ALim U R s) : TFun (UISeq l.closed) L.B :=
  l.b.seq s.bundleT

def attach {B : Ac.{0}} [Tensor B] (b : TFun B T.B) (s : Map T L) :
    TI ((b.seq s.bundleT).seq L.genT) ((b.seq T.genT).seq s.gT) :=
  (assoc ..).trans ((s.bundleGenTI.pre b).trans (assoc ..).symm)

@[simp] theorem attach_app {B : Ac.{0}} [Tensor B] (b : TFun B T.B) (s : Map T L) (X : B) :
    (attach b s).app X = .refl _ := by
  simp [attach,TMap.bundleGenTI]
  rfl

variable (l : ALim U R s)

/-- A change of trim, via the same unrestricted bundle functor. -/
structure Retune {S : Arith} (r : Map S L) where
  strong : r.Strong
  same : r.c.IsEquiv
  reg : S.Reg
  b : TFun (UISeq l.closed) S.B
  iso : TI (b.seq r.bundleT) l.wideBundle

namespace Retune

variable {S : Arith} {r : Map S L}

theorem exists_retune (str : r.Strong) (same : r.c.IsEquiv) (reg : S.Reg) :
    Nonempty (Retune l r) :=
  let eq := r.bundle_equiv same
  ⟨⟨str,same,reg,l.wideBundle.seq (r.bundleT.inverse eq),
    (assoc ..).trans (((r.bundleT.ε eq).pre _).trans (seqId ..))⟩⟩

variable {l} (d : Retune l r)

theorem cover : d.b.EssSurj := by
  have eq := r.bundle_equiv d.same
  have h : l.wideBundle.EssSurj := l.cover.seq (s.bundle_equiv l.same).essSurj
  intro B
  obtain ⟨A,⟨e⟩⟩ := h (r.bundleT B)
  exact ⟨A,⟨eq.full.preimageIso eq.faithful ((d.iso.app A).trans e)⟩⟩

@[instance_reducible]
def data : ALimData U R r where
  closed := l.closed
  g := l.g
  b := d.b
  fiber := (attach ..).symm.trans ((d.iso.post L.genT).trans
    ((attach ..).trans l.fiber))

variable {A : ∀ i, (R i).Bundle} (u : UI U A)

def cmp : IsoA (r.bundle (d.data.bundle u)).obj (s.bundle (l.bundle u)).obj :=
  L.obj.iso (d.iso.app (UISeq.of _ u))

def cmpG : IsoA (r.bundle (d.data.bundle u)).gen (s.bundle (l.bundle u)).gen :=
  L.gen.iso (d.iso.app (UISeq.of _ u))

theorem iso_eq : d.data.iso u = (d.cmpG u).trans (l.iso u) := by
  simp [data, ALimData.iso]
  change (IsoA.refl _).trans ((d.cmpG u).trans ((IsoA.refl _).trans (l.iso u))) = _
  rw [IsoA.refl_trans,IsoA.refl_trans]; rfl

theorem wide (X) :
    (d.cmpG u).hom.push (d.data.wideCut u X) = l.wideCut u X := by
  rw [ALimData.wideCut,d.iso_eq,IsoA.trans_hom,Mor.seq_pull,(d.cmpG u).hom_epic.push_pull]
  rfl

theorem push (Y) :
    (s.bundle (l.bundle u)).d ((d.cmpG u).hom.push Y) = (r.bundle (d.data.bundle u)).d Y :=
  Bundle.d_iso _ _ (d.cmp u) Y

theorem deg : (d.data.bundle u).deg = (l.bundle u).deg :=
  (r.deg_eq _).symm.trans ((L.deg_iso (d.cmp u)).trans (s.deg_eq _))

theorem upper (X) : d.data.Upper u X := by
  intro c h
  rw [← d.push, d.wide]
  exact l.upper u X c h

theorem lower (Y) : d.data.Lower u Y := by
  obtain ⟨X,h,t⟩ := l.lower u ((d.cmpG u).hom.push Y)
  refine ⟨X, (d.cmpG u).sub.injective ((d.wide u X).trans h), ?_⟩
  rwa [← d.push]

@[instance_reducible]
def lim : ALim U R r where
  toALimData := d.data
  reg_src := l.reg_src
  reg := d.reg
  reg_wide := l.reg_wide
  exact := l.exact
  rank := l.rank
  eso := l.eso
  cuts := l.cuts
  strong := d.strong
  same := d.same
  deg u := by rw [d.deg]; exact l.deg u
  upper := d.upper
  lower := d.lower
  cover := d.cover

end Retune

theorem retrim {S : Arith} {r : Map S L} (str : r.Strong) (same : r.c.IsEquiv) (reg : S.Reg) :
    ALim U R s → Nonempty (ALim U R r) := by
  intro x
  obtain ⟨d⟩ := Retune.exists_retune x str same reg
  exact ⟨d.lim⟩


@[instance_reducible]
def widenStep : Retune l (Map.id L) where
  strong := Map.id_strong L
  same := AF.IsEquiv.id _
  reg := l.reg_wide
  b := l.wideBundle
  iso := ((Map.idBundleTI L).pre _).trans (seqId ..)

/-- Forget the trimming. -/
@[instance_reducible]
def widen : ALim U R (Map.id L) := l.widenStep.lim

theorem widen_iso {A : ∀ i, (R i).Bundle} (u : UI U A) :
    l.widen.iso u = l.iso u := by
  rw [show l.widen.iso u = _ from l.widenStep.iso_eq u]
  have e : l.widenStep.cmpG u = .refl _ := by
    apply IsoA.ext
    let B := s.bundle (l.bundle u)
    change ((Map.id L).bundle B).map B (aid B.obj ≫ₐ aid B.obj) = aid _
    erw [Mor.aid_seq,Bundle.map, Map.id_bundle_iso,L.η.map_aid,Mor.aid_seq,IsoA.inv_hom]
  rw [e,IsoA.refl_trans]

end ALim
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
