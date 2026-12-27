module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Sensor coherence of comparisons

Squares on points, checked one sonde at a time. `Push` for Txns;
`Stacks` for Stack. Include ray compatibility of both horizontal sides,
for flowing on points. Include `Red` as the special case of sensor
power transition.

In each case it suffices to check high (plus commutation of the twist maps);
and the condition descends automatically under regular slot comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

namespace Scan

open Filter

variable {R : Realization} [R.World]
variable {α β γ I J K : Type}
variable [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α} {b : Budget β} {c : Budget γ}
variable {A : α → AxBlock ℝ I} {B : β → AxBlock ℝ J} {C : γ → AxBlock ℝ K}
variable {T U V : Type}
variable [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D : Dial a I T} {E : Dial b J U} {F : Dial c K V}
variable {X : Room R A D} {Y : Room R B E} {Z : Room R C F}
variable {X' : ∀ s : Sonde R a A, s.Room} {Y' : ∀ t : Sonde R b B, t.Room}
    {Z' : ∀ u : Sonde R c C, u.Room}
variable {S : Scan D X X'} {H : Scan E Y Y'} {G : Scan F Z Z'}
variable {s : Sonde R a A} {t : Sonde R b B} {u : Sonde R c C}

private lemma flow_test (S : Scan D X X') (s : Sonde R a A) :
    Pt.Flow D.rays s.sense.rays (S.test s).pt :=
  (S.test s).flow (s.rays_tw D)

variable {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}
variable (hx : QSlot.Regular X ps) (hx' : ∀ s, QSlot.Regular (X' s) (s.cuts D ps))
    (hy : QSlot.Regular Y qs) (hy' : ∀ t, QSlot.Regular (Y' t) (t.cuts E qs))
    (hz : QSlot.Regular Z ls) (hz' : ∀ u, QSlot.Regular (Z' u) (u.cuts F ls))

section Push

variable {L : Obj (House R a A) ⥤ Obj (House R b B)} [Vec.Push L] {τ : TMap T U}

structure Push (S : Scan D X X') (H : Scan E Y Y') (f : Txn L τ X Y)
    (s : Sonde R a A) (t : Sonde R b B)
    {L' : Obj s.sense.P ⥤ Obj t.sense.P} [Vec.Push L']
    {τ' : TMap (STw s.p I) (STw t.p J)}
    (g : Txn L' τ' (X' s) (Y' t)) : Prop where
  rays : τ.Rays D.rays E.rays
  rays' : τ'.Rays s.sense.rays t.sense.rays
  pt (x : Pt X) : (H.test t).pt (f.pt x) = g.pt ((S.test s).pt x)

namespace Push

variable {L' : Obj s.sense.P ⥤ Obj t.sense.P} [Vec.Push L']
variable {τ' : TMap (STw s.p I) (STw t.p J)}
variable {f : Txn L τ X Y} {g : Txn L' τ' (X' s) (Y' t)}

lemma degree (p : S.Push H f s t g) (d) :
    t.tw E (τ d) = τ' (s.tw D d) :=
  congrArg Pt.deg (p.pt ⟨d,0⟩)

lemma of_high (rays : τ.Rays D.rays E.rays) (rays' : τ'.Rays s.sense.rays t.sense.rays)
    (deg : ∀ d, t.tw E (τ d) = τ' (s.tw D d))
    (high : ∀ᶠ d in D.rays.high, ∀ x,
      (H.test t).pt (f.pt ⟨d,x⟩) = g.pt ((S.test s).pt ⟨d,x⟩)) :
    S.Push H f s t g :=
  ⟨rays, rays', fun x =>
    Pt.eq_high (H.pmSense t).toIsWeak ((f.flow rays).trans (H.flow_test t))
      ((S.flow_test s).trans (g.flow rays')) x (deg _) high⟩

lemma qslot_of (p : S.Push H f s t g)
    {f₁ : Txn L τ (QSlot X ps) (QSlot Y qs)}
    {g₁ : Txn L' τ' (QSlot (X' s) (s.cuts D ps)) (QSlot (Y' t) (t.cuts E qs))}
    (hf : f.NatRel f₁ (QSlot.π ..) (QSlot.π ..))
    (hg : g.NatRel g₁ (QSlot.π ..) (QSlot.π ..)) :
    (S.qslot hx hx').Push (H.qslot hy hy') f₁ s t g₁ := by
  refine ⟨p.rays, p.rays', Pt.eq_slot S.pm hx ((H.qslot hy hy').pmSense t).toIsWeak
    ((f₁.flow p.rays).trans ((H.qslot hy hy').flow_test t))
    (((S.qslot hx hx').flow_test s).trans (g₁.flow p.rays')) ?_⟩
  intro x
  rw [← hf.pt, ← (S.natRel_π hx hx' s).pt, ← (H.natRel_π hy hy' t).pt, ← hg.pt, p.pt]

lemma qslot (p : S.Push H f s t g)
    (hf : f.Descends ps qs)
    (hg : g.Descends (s.cuts D ps) (t.cuts E qs)) :
    (S.qslot hx hx').Push (H.qslot hy hy') (f.qslot hf) s t (g.qslot hg) :=
  p.qslot_of hx hx' hy hy' (f.natRel_π hf) (g.natRel_π hg)

end Push
end Push

section Stacks

variable {μ : BiAdd (Obj (House R a A)) (Obj (House R b B)) (Obj (House R c C))}
    [Vec.Prod μ] {τ : TMap₂ T U V}

structure Stacks (S : Scan D X X') (H : Scan E Y Y') (G : Scan F Z Z')
    (f : Stack μ τ X Y Z)
    (s : Sonde R a A) (t : Sonde R b B) (u : Sonde R c C)
    {ν : BiAdd (Obj s.sense.P) (Obj t.sense.P) (Obj u.sense.P)}
    [Vec.Prod ν] {τ' : TMap₂ (STw s.p I) (STw t.p J) (STw u.p K)}
    (g : Stack ν τ' (X' s) (Y' t) (Z' u)) : Prop where
  rays_left (d) : (τ.left d).Rays E.rays F.rays
  rays_right (d) : (τ.right d).Rays D.rays F.rays
  rays_left' (d) : (τ'.left d).Rays t.sense.rays u.sense.rays
  rays_right' (d) : (τ'.right d).Rays s.sense.rays u.sense.rays
  pt (x : Pt X) (y : Pt Y) : (G.test u).pt (f.pt x y) = g.pt ((S.test s).pt x) ((H.test t).pt y)

namespace Stacks

variable {ν : BiAdd (Obj s.sense.P) (Obj t.sense.P) (Obj u.sense.P)}
    [Vec.Prod ν] {τ' : TMap₂ (STw s.p I) (STw t.p J) (STw u.p K)}
variable {f : Stack μ τ X Y Z} {g : Stack ν τ' (X' s) (Y' t) (Z' u)}

lemma degree (p : S.Stacks H G f s t u g) (d e) :
    u.tw F (τ d e) = τ' (s.tw D d) (t.tw E e) :=
  congrArg Pt.deg (p.pt ⟨d,0⟩ ⟨e,0⟩)

lemma of_high
    (l : ∀ d, (τ.left d).Rays E.rays F.rays)
    (r : ∀ d, (τ.right d).Rays D.rays F.rays)
    (l' : ∀ d, (τ'.left d).Rays t.sense.rays u.sense.rays)
    (r' : ∀ d, (τ'.right d).Rays s.sense.rays u.sense.rays)
    (deg : ∀ d e, u.tw F (τ d e) = τ' (s.tw D d) (t.tw E e))
    (high : ∀ᶠ d in D.rays.high, ∀ᶠ e in E.rays.high, ∀ x y,
      (G.test u).pt (f.pt ⟨d,x⟩ ⟨e,y⟩) = g.pt ((S.test s).pt ⟨d,x⟩) ((H.test t).pt ⟨e,y⟩)) :
    S.Stacks H G f s t u g := by
  refine ⟨l,r,l',r', fun x y => ?_⟩
  refine Pt.eq_high (G.pmSense u).toIsWeak ((f.flow_right y (r _)).trans (G.flow_test u))
    ((S.flow_test s).trans (g.flow_right _ (r' _))) x (deg _ _) ?_
  filter_upwards [high] with d hd
  intro v
  refine Pt.eq_high (G.pmSense u).toIsWeak ((f.flow_left _ (l _)).trans (G.flow_test u))
    ((H.flow_test t).trans (g.flow_left _ (l' _))) y (deg _ _) ?_
  filter_upwards [hd] with e he using he v

lemma qslot_of (p : S.Stacks H G f s t u g)
    {f₁ : Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z ls)}
    {g₁ : Stack ν τ' (QSlot (X' s) (s.cuts D ps)) (QSlot (Y' t) (t.cuts E qs))
      (QSlot (Z' u) (u.cuts F ls))}
    (hf : f.NatRel f₁ (QSlot.π ..) (QSlot.π ..) (QSlot.π ..))
    (hg : g.NatRel g₁ (QSlot.π ..) (QSlot.π ..) (QSlot.π ..)) :
    (S.qslot hx hx').Stacks (H.qslot hy hy') (G.qslot hz hz') f₁ s t u g₁ := by
  refine of_high p.rays_left p.rays_right p.rays_left' p.rays_right' p.degree ?_
  filter_upwards [S.pm.pt_slot hx] with d hd
  filter_upwards [H.pm.pt_slot hy] with e he
  intro v w
  obtain ⟨x,ex⟩ := hd v
  obtain ⟨y,ey⟩ := he w
  rw [← ex, ← ey, ← hf.pt, ← (S.natRel_π hx hx' s).pt, ← (H.natRel_π hy hy' t).pt,
    ← (G.natRel_π hz hz' u).pt, ← hg.pt, p.pt]

lemma qslot (p : S.Stacks H G f s t u g)
    (hf : f.Descends ps qs ls)
    (hg : g.Descends (s.cuts D ps) (t.cuts E qs) (u.cuts F ls)) :
    (S.qslot hx hx').Stacks (H.qslot hy hy') (G.qslot hz hz') (f.qslot hf) s t u (g.qslot hg) :=
  p.qslot_of hx hx' hy hy' hz hz' (f.natRel_π hf) (g.natRel_π hg)

end Stacks
end Stacks

section Red

/-- Sensor at a different exponent. -/
abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.power (s : Sonde R a A) (m : ℕ) : Sonde R a A :=
  ⟨s.i,s.p,m⟩

/-- Compatibility at sensor power reduction. -/
structure Red (S : Scan D X X') (s : Sonde R a A) {m : ℕ} (hm : m ≤ s.n)
    (g : Txn (Obj.change (s.sense.redOver hm)) (.id _) (X' s) (X' (s.power m))) : Prop where
  pt (x : Pt X) : (S.test (s.power m)).pt x = g.pt ((S.test s).pt x)

namespace Red

variable {m : ℕ} {hm : m ≤ s.n}
    {g : Txn (Obj.change (s.sense.redOver hm)) (.id _) (X' s) (X' (s.power m))}

lemma of_high
    (high : ∀ᶠ d in D.rays.high, ∀ x,
      (S.test (s.power m)).pt ⟨d,x⟩ = g.pt ((S.test s).pt ⟨d,x⟩)) :
    S.Red s hm g :=
  ⟨fun x =>
    Pt.eq_high (S.pmSense _).toIsWeak (S.flow_test _)
      ((S.flow_test s).trans (g.flow (.id _))) x (Eq.refl (s.tw D x.deg)) high⟩

lemma qslot_of (p : S.Red s hm g)
    {g₁ : Txn (Obj.change (s.sense.redOver hm)) (.id _)
      (QSlot (X' s) (s.cuts D ps))
      (QSlot (X' (s.power m)) (s.cuts D ps))}
    (hg : g.NatRel g₁ (QSlot.π ..) (QSlot.π ..)) :
    (S.qslot hx hx').Red s hm g₁ := by
  refine of_high ?_
  filter_upwards [S.pm.pt_slot hx] with d hd
  intro v
  obtain ⟨x,ex⟩ := hd v
  rw [← ex, ← (S.natRel_π hx hx' s).pt, ← (S.natRel_π hx hx' (s.power m)).pt, p.pt]
  exact hg.pt _

lemma qslot (p : S.Red s hm g) (hg : g.Descends (s.cuts D ps) (s.cuts D ps)) :
    (S.qslot hx hx').Red s hm (g.qslot hg) :=
  p.qslot_of hx hx' (g.natRel_π hg)

end Red
end Red
end Scan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
