module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Captain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Permute
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Route

/-!
# Validity of the hub realization

Lift permutations via ultralimits of spot permutations, and split
the hub into factors along a zone by taking ultralimits of spot
splittings.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Arith Filter
open scoped Ac

variable {R S : Arith} {I : Type} {U : UFrame I}
  {l : ALim (frame U) (fun _ => R) (Map.id S)} {m : Map R S}

namespace Captain

variable [R.Ambient] [U.CI] {d : Diagonal l.pass m} {W : Wires R}
  (c : Captain d W)
  (O : Outcome W) {T : Space} (Q : Space.UL U (fun _ => O.space) T)
  (hw : ∀ t, (W.bundle t).rank = 1)

def Carries (g : Sym) (u : IsoA c.hub.inB c.hub.inB) : Prop :=
  c.br.Sails c.br (fun k => (Spot.lift W g k.2).hom) u.hom

theorem lifts (g : Sym) (u : IsoA c.hub.inB c.hub.inB) (h : c.Carries g u) :
    (c.model O Q hw).Lifts g u := by
  have v := Bridge.Sails.voyage_iso (a := c.br) (b := c.br)
    (r := fun k => Spot.lift W g k.2) h
  constructor
  · intro a p
    obtain ⟨f,rfl⟩ := exists_chip O Q p
    obtain ⟨y,t⟩ := exists_bears U f
    have eq : g • Q.cls (fun i => (f i).put O) = Q.cls (fun i => ((f i).rename g).put O) := by
      rw [← Q.cls_smul]
      exact congrArg Q.cls (funext fun i => O.smul_put g _ _)
    erw [eq, c.read_chip O Q hw t, c.read_chip O Q hw (t.rename g)]
    exact v.array_cls (Eventually.of_forall (by rintro _ _ rfl; rfl))
  · intro X e
    refine ((c.voyage ⟨_,e⟩).trans v).unique (c.voyage ⟨_,g • e⟩) ?_
    refine Eventually.of_forall ?_
    rintro k _ _ ⟨_,_,⟨h₁,rfl⟩,rfl,rfl⟩ ⟨h₂,rfl⟩
    exact Spot.lift_line W g h₁ h₂

omit [R.Ambient] [U.CI] in
theorem carries_exists (g : Sym) : ∃ u, c.Carries g u :=
  Bridge.sails_of_iso c.br c.br (fun k => Spot.lift W g k.2)

theorem finiteLift (s : Spot) (i : Spot.Auto s) (g : Sym)
    (hg : g • s.e = s.e.pull i.emb) (hs : ∀ w ∉ s.e.range, g • w = w) :
    (c.model O Q hw).Lifts g
      ((c.land s).insertIso (m.bundleT.iso (i.coh W.label))) := by
  obtain ⟨u,h⟩ := c.carries_exists g
  suffices (c.land s).insertIso (m.bundleT.iso (i.coh W.label)) = u from
    this.symm ▸ c.lifts O Q hw g u h
  apply IsoA.ext
  refine (c.voyage s).insert (d.sails (i.coh W.label).hom) h (Eventually.of_forall ?_)
  rintro k _ ⟨hst,rfl⟩
  exact congrArg IsoA.hom (Spot.lift_finite W g i hst hg hs).symm

variable {z : Set Wire}

theorem inhabited_zone (h : Zone z) : z.Nonempty := by
  obtain ⟨⟨_,p⟩⟩ := Cardinal.mk_ne_zero_iff.mp (zero_le.trans_lt (h (.inl 0))).ne'
  exact ⟨_,p⟩

open Spot

theorem side (hz : Zone z) {X : S.Bundle}
    (a : Bridge l.pass (sideObj W z) X) (u : BPort X c.hub)
    (h : a.Voyage c.br (fun k => Line W (piece z k.2) k.2) u) :
    (c.model O Q hw).Side z X u := by
  obtain ⟨hn,hr⟩ := a.unit_properties (fun _ => unit_obj hw _)
  have hz' := inhabited_zone hz
  refine ⟨hr, hn, ?_, ?_⟩
  · intro t p _ hs hsz hp
    obtain ⟨f,rfl,hf⟩ := exists_chip_in O Q p hz hs hsz hp
    obtain ⟨y,hy⟩ := exists_bears U f
    have hle := eventually_subpiece U hz' _ hf
    classical
    let y' (k : Idx I) : (sideObj W z k).arrayPP.pred t :=
      if h : (f k.1).spot ≤ piece z k.2 then (f k.1).send h else ⊥
    refine ⟨a.arrayUL.cls y', Eq.trans (h.array_cls ?_) (c.read_chip O Q hw hy).symm⟩
    filter_upwards [hle,hy] with k hk hk'
    obtain ⟨_,r⟩ := hk'
    intro _ hh
    rw [r, show y' k = (f k.1).send hk from dite_eq_left hk]
    exact Chip.send_seq _ hh _ _
  · intro _ e he
    let s : Spot := ⟨_,e⟩
    obtain ⟨_,t⟩ := exists_voyage (P := fun k => Line W s (piece z k.2)) (d.bridge _) a
      (fun _ => unit_obj hw _) (fun _ => unit_obj hw _)
      ((eventually_subpiece U hz' (fun _ => s) (fun _ => he)).mono fun _ hs => ⟨_, hs,rfl⟩)
    refine ⟨_, (t.trans h).unique (c.voyage s) (Eventually.of_forall ?_)⟩
    rintro _ _ _ ⟨_,_,h₁,h₂,rfl⟩ h₃
    exact (h₁.trans h₂).unique h₃

theorem split (hz : Zone z) (hc : Zone zᶜ) :
    Nonempty ((c.model O Q hw).Split z) := by
  obtain ⟨X,⟨a⟩⟩ := bridge_exists_neutral_one (A := sideObj W z) l.pass
    (fun _ => unit_obj hw _)
  obtain ⟨Y,⟨b⟩⟩ := bridge_exists_neutral_one (A := sideObj W zᶜ) l.pass
    (fun _ => unit_obj hw _)
  obtain ⟨e,f,s,h⟩ := Bridge.sails_iso (a.tensor b) c.br _ (eventually_pair W U
    (inhabited_zone hz) (inhabited_zone hc))
  refine ⟨⟨_,_,e,c.side O Q hw hz a _ ?_, c.side O Q hw hc b _ ?_⟩⟩
  · refine ⟨_,_,b,e,f,rfl,s,?_⟩
    filter_upwards [h] with k hk
    obtain ⟨_,⟨p,_⟩,r⟩ := hk
    exact ⟨_,p,r⟩
  · refine ⟨_,_,a,_,_,rfl,(b.sails_braid a).seq s,?_⟩
    filter_upwards [h] with k hk
    obtain ⟨_,⟨_,p⟩,r⟩ := hk
    rw [← r]
    exact ⟨_,p,rfl⟩

public theorem valid : (c.model O Q hw).Valid where
  rank_bundle := hw
  rank := (c.props hw).2
  neutral := (c.props hw).1
  len_rep p := rank_rep O Q hw _ p
  rep_put e _ x := c.rep_put O Q hw e x
  land_pull := c.land_pull
  lifts g := by
    obtain ⟨_,h⟩ := c.carries_exists g
    exact ⟨_, c.lifts O Q hw g _ h⟩
  lifts_finite e i g hg hs _ _ hu := by
    have h := c.finiteLift O Q hw ⟨_,e⟩ i g hg hs
    change c.land _ = _ at hu
    erw [hu, insertIso_mk] at h
    exact h
  split := c.split O Q hw

end Captain
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
