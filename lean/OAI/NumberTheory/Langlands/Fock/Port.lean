module

public import OAI.NumberTheory.Langlands.Fock.Basin
public import OAI.NumberTheory.Langlands.Fock.Booth.WalletHeart

import OAI.NumberTheory.Langlands.PriceCuts

/-!
# From ports to wallets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open DG Probe _root_.CategoryTheory

abbrev ringCat (C : DGCat.{0}) [Stable C] : Ac := C.triCat.ac

variable {I : Type} {U : UFrame I} {C D E : DGCat.{0}}
    [Stable C] [Stable D] [Stable E]

@[instance_reducible]
def basin {K : BUP U (fun _ => C)} (v : K.Valid) :
    Pool I C.triCat K.cat.triCat where
  bulk := K.Bulk
  T := @DGCat.triCat K.pre v.pre_stable
  rep := rfl
  q := TriCat.af (C:=@DGCat.triCat K.pre v.pre_stable) K.q.h
  eval i := TriCat.af (C:=@DGCat.triCat K.pre v.pre_stable) (K.eval i).h
  eval_obj _ := rfl

/-- DG complements for port application. -/
class PortLaw : Prop where
  valid {I : Type} {U : UFrame I} {C : DGCat.{0}} [Stable C]
      {K : BUP U (fun _ => C)} (v : K.Valid) : (basin v).Valid
  linear {C : DGCat.{0}} [Stable C] (P : Price C.triCat) : QLinear (ch P)
  tri {C D : DGCat.{0}} [Stable C] [Stable D]
      {F : C.triCat ⥤ D.triCat} : Enhances F → TriCat.Exact F

lemma basin_null {K : BUP U (fun _ => C)} (v : K.Valid)
    (x : (basin v).pre) :
    (basin v).q.Null x ↔ K.Neg x.1 :=
  @v.verdier.isZero_iff x

namespace Port

variable {A B : TriCat.{0}} {P : Price A} {Q : Price B} [BUP.Law] [U.CI]

abbrev pool (p : Port U P C) := basin p.matchesSeries.valid

@[instance_reducible]
def booth (p : Port U P C) : Booth I P C.triCat p.K.cat.triCat where
  price := p.price
  ticket := (pool p).ticket
  log := p.log

def wallet (p : Port U P C) := (booth p).wallet

variable [PortLaw]

lemma valid (p : Port U P C) (h : p.Valid) : (wallet p).Valid :=
  (booth p).valid (PortLaw.valid _).law (PortLaw.linear p.price) (fun e => h.reading e)

lemma start {P : Price C.triCat} (p : Port U P C) (h : p.Valid) (e : p.Begins) :
    ∃ g, (wallet p).Starts g := by
  have vp : (pool p).Valid := PortLaw.valid _
  obtain ⟨G,t,d,a⟩ := vp.diagonal (fun x => (p.anchor (C.triCat.unpack x)).2)
  have i : p.IsDiag G.trio :=
    fun X => ⟨(d (C.triCat.pack X)).token.via.untri⟩
  exact (booth p).start G (e.display i t) ⟨d,a⟩
    (fun r X => ((h.reading r).charge.iso (i X).some).trans (e.log_eq r X))

lemma shows (p : Port U P C) (q : Port U Q D)
    (f : AF (ringCat C) (ringCat D)) (t : f.Tri) (e : p.Projects q f.trio) :
    ∃ g, (wallet p).Shows (wallet q) f g := by
  have vp : (pool p).Valid := PortLaw.valid _
  have vq : (pool q).Valid := PortLaw.valid _
  obtain ⟨F,u,⟨a⟩⟩ := vp.desc vq f t
    (fun x => e.bulk x.2)
    (fun x h => (basin_null _ _).mpr (e.neg x.2 ((basin_null _ x).mp h)))
  have i : p.IsMap q f.trio F.trio := by
    intro x _
    let x' : (pool p).pre := x
    exact ⟨(a.put (Pool.Tag.plain x')).token.via.untri⟩
  exact (booth p).shows (booth q) f F
    ⟨u,e.center i,fun X => (e.real i X).trans (one_mul _).symm⟩ a

lemma mult [LobbyLaw] (p : Port U P C) (q : Port U Q D) (r : Port U Q E)
    (a : BiAF A.ac B.ac B.ac) (f : BiAF (ringCat C) (ringCat D) (ringCat E))
    (t : f.Tri) (e : p.Tensors q r a.trio f.trio) (v : p.Valid) (ps : P.Passive) :
    ∃ g, (wallet p).Mult (wallet q) (wallet r) a f g := by
  have vp : (pool p).Valid := PortLaw.valid _
  have vq : (pool q).Valid := PortLaw.valid _
  have vr : (pool r).Valid := PortLaw.valid _
  obtain ⟨F,u,⟨b⟩⟩ := vp.desc₂ vq vr f t
    (fun x y => e.bulk x.2 y.2)
    (fun x y h => (basin_null _ _).mpr (e.neg x.2 y.2
      (h.imp (basin_null _ x).mp (basin_null _ y).mp)))
  have i : p.IsMap₂ q r f.trio F.trio := by
    intro x y _
    let x' : (pool p).pre := x
    let y' : (pool q).pre := y
    exact ⟨(b.put (Pool.Tag.plain x') (Pool.Tag.plain y')).token.via.untri⟩
  have roll : Roll p.price q.price r.price F :=
    LobbyLaw.roll (v.integral ps) q.matchesSeries.complete (e.product i u.exact_flip u.exact_obj)
  exact (booth p).mult (booth q) (booth r) a f F roll b (fun h => e.scales ps i h h)

end Port
end OAI.NumberTheory.Langlands.Fock
