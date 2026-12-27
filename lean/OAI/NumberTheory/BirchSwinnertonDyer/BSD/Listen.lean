module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Skip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Transaction coherence through quotient slots

Restriction arrows and reductions to marks commute with the Steps.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Txn

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat QSlot

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D]
variable [Abelian C] [Abelian D]

variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A T} {s : RayData J B U}

variable {F : C ⥤ D} {τ σ : TMap T U}
variable {X X' : Sh I T C} {Y Y' : Sh J U D}
variable {S : Txn F τ X Y} {R : Txn F σ X' Y'}
variable {d : T} {e : U}

open Skip

lemma Rel.comm_skip {f : Sat X X' d} {g : Sat Y Y' e}
    (h : S.Rel R f g)
    {x z : T} {y w : U} (i : τ x = y) (j : σ z = w) (a b) :
    here (f.Γ.app x z a) ≫ₛ R.skip j = S.skip i ≫ₛ here (g.Γ.app y w b) := by
  subst y w
  rw [skip_rfl,skip_rfl,Skip.square_iff]
  exact h.comm x z a

lemma NatRel.comm_skip {R : Txn F τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.NatRel R f g) {x y} (i : τ x = y) :
    here ((Γmap f).app x) ≫ₛ R.skip i = S.skip i ≫ₛ here ((Γmap g).app y) := by
  subst y
  rw [skip_rfl,skip_rfl,Skip.square_iff]
  exact h.comm x

variable [F.PreservesEpimorphisms]

lemma rel_cancel
    {M : Sh I T C} {N : Sh J U D} {P : Txn F τ M N}
    {i : M ⟶ X} {j : N ⟶ Y}
    (rays : σ.Rays r s) (hY : s.IsWeak Y')
    (high : ∀ᶠ a in r.high, Epi ((Γmap i).app a))
    (ij : P.NatRel S i j)
    {f : Sat X X' d} {g : Sat Y Y' e}
    (h : P.Rel R (f.prepend i) (g.prepend j)) :
    S.Rel R f g := by
  apply rel_high rays hY h.fee
  filter_upwards [high] with a ha
  rw [← cancel_epi (F.map ((Γmap i).app a)), ← F.map_comp_assoc, ij.comm_assoc]
  simpa only [Sat.Γ_prepend,Sat.prepend_app] using h.comm a _ le_rfl

lemma natRel_cancel
    {M : Sh I T C} {N : Sh J U D} {P : Txn F τ M N}
    {R : Txn F τ X' Y'}
    {i : M ⟶ X} {j : N ⟶ Y}
    (rays : τ.Rays r s) (hY : s.IsWeak Y')
    (high : ∀ᶠ a in r.high, Epi ((Γmap i).app a))
    (ij : P.NatRel S i j)
    {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : P.NatRel R (i ≫ f) (j ≫ g)) :
    S.NatRel R f g := by
  rw [← rel_ofNat]
  apply rel_cancel rays hY high ij
  have e : (Sat.ofNat f).prepend i = Sat.ofNat (i ≫ f) :=
    Sat.ext (by intros; rw [Sat.prepend_app,Sat.ofNat_app,Sat.ofNat_app,
      NatTrans.comp_app,Category.assoc])
  have e' : (Sat.ofNat g).prepend j = Sat.ofNat (j ≫ g) :=
    Sat.ext (by intros; rw [Sat.prepend_app,Sat.ofNat_app,Sat.ofNat_app,
      NatTrans.comp_app,Category.assoc])
  rw [e,e']; exact h.ofNat

variable {ps ps' : List (Cut T)} {qs qs' : List (Cut U)}
variable {S₀ : Txn F τ (QSlot X ps) (QSlot Y qs)}

lemma rel_cancel_π
    (rays : σ.Rays r s) (hY : s.IsWeak Y')
    (high : r.ConcentratedHigh (RΓ X)) (hp : Regular X ps)
    (π₀ : S.NatRel S₀ (π X ps) (π Y qs))
    {f : Sat (QSlot X ps) X' d} {g : Sat (QSlot Y qs) Y' e}
    (h : S.Rel R (f.prepend (π X ps)) (g.prepend (π Y qs))) :
    S₀.Rel R f g :=
  rel_cancel rays hY (hp.epi_high high) π₀ h

lemma natRel_res_high {S₁ : Txn F τ (QSlot X ps') (QSlot Y qs')}
    (rays : τ.Rays r s) (hY : s.IsWeak (QSlot Y qs'))
    (high : r.ConcentratedHigh (RΓ X)) (hp : Regular X ps)
    (π₀ : S.NatRel S₀ (π X ps) (π Y qs))
    (π₁ : S.NatRel S₁ (π X ps') (π Y qs'))
    (u : Restr X ps ps') (v : Restr Y qs qs') :
    S₀.NatRel S₁ (res X ps ps' u) (res Y qs qs' v) := by
  apply natRel_cancel rays hY (hp.epi_high high) π₀
  rw [π_res,π_res]
  exact π₁

lemma Rel.snip {p p' : Cut T} {q q' : Cut U}
    {Sₙ : Txn F τ (QSlot X [p]) (QSlot Y [q])}
    {Rₙ : Txn F σ (QSlot X' [p']) (QSlot Y' [q'])}
    {f : Sat X X' d} {g : Sat Y Y' e}
    (h : S.Rel R f g)
    (rays : σ.Rays r s) (hY : s.IsWeak (QSlot Y' [q']))
    (high : r.ConcentratedHigh (RΓ X)) (hp : Regular X [p])
    (π₀ : S.NatRel Sₙ (π X [p]) (π Y [q]))
    (π₁ : R.NatRel Rₙ (π X' [p']) (π Y' [q']))
    (hf : f.Snips p p') (hg : g.Snips q q') :
    Sₙ.Rel Rₙ (f.snip p p') (g.snip q q') := by
  apply rel_cancel_π rays hY high hp π₀
  have e : (f.snip p p').prepend (π X [p]) = f.append (π X' [p']) :=
    Sat.ext (by intros; rw [Sat.prepend_app,Sat.append_app,hf.comm])
  have e' : (g.snip q q').prepend (π Y [q]) = g.append (π Y' [q']) :=
    Sat.ext (by intros; rw [Sat.prepend_app,Sat.append_app,hg.comm])
  rw [e,e']; exact h.append π₁

end BSD.P2.Txn

namespace BSD.P4.WX.Step
open P2 SharedCat _root_.CategoryTheory CategoryTheory QSlot

variable {C : Context} {W V : WX C} (s : W.Step V) {g : Glass C.R}
variable {x : W.Tray} {y : V.Tray} (hx : x.BlankG g) (hy : y.BlankG g)
variable (e : s.MatchTray x y)

lemma natRel_res {ps qs}
    (hx' : (Tray.mk x.w ps).BlankG g) (hy' : (Tray.mk y.w qs).BlankG g)
    (e' : s.MatchTray ⟨x.w,ps⟩ ⟨y.w,qs⟩)
    (u : Restr (W.XG g x.w) x.ps ps) (v : Restr (V.XG g y.w) y.ps qs) :
    (s.slotTxnG hx hy e).NatRel (s.slotTxnG hx' hy' e') (res _ _ _ u) (res _ _ _ v) :=
  Txn.natRel_res_high s.rays hy'.pm.toIsWeak hx.ambient.conc_high hx.regular
    (s.slotTxnG_π hx hy e) (s.slotTxnG_π hx' hy' e') _ _

attribute [local instance_reducible] QSlot

private lemma cut_π (t : W.Tray) (p) :
    t.πG g ≫ π (t.slotG g) [p] = (t.cut p).πG g := by
  have hp : π (t.slotG g) [p] = singleπ _ p := Category.id_comp _
  rw [hp]
  rfl

lemma natRel_cut {p q}
    (hx' : (x.cut p).BlankG g) (hy' : (y.cut q).BlankG g)
    (e' : s.MatchTray (x.cut p) (y.cut q)) :
    (s.slotTxnG hx hy e).NatRel (s.slotTxnG hx' hy' e')
      (π (x.slotG g) [p]) (π (y.slotG g) [q]) := by
  apply Txn.natRel_cancel s.rays hy'.pm.toIsWeak (hx.regular.epi_high hx.ambient.conc_high)
    (s.slotTxnG_π hx hy e)
  rw [cut_π,cut_π]
  exact s.slotTxnG_π hx' hy' e'

variable {z : W.Tray} {t : V.Tray} {hz : z.BlankG g} {ht : t.BlankG g}
variable {e' : s.MatchTray z t}
variable {d d' : W.T} {b b' : V.T}
variable {f : Sat (x.slotG g) (z.slotG g) d} {k : Sat (y.slotG g) (t.slotG g) b}

variable {hx hy e}

lemma rel_snip
    (h : (s.slotTxnG hx hy e).Rel (s.slotTxnG hz ht e') f k)
    {p q r v} (hx' : (x.cut p).BlankG g) (hy' : (y.cut q).BlankG g)
    (hz' : (z.cut r).BlankG g) (ht' : (t.cut v).BlankG g)
    (u : s.MatchTray (x.cut p) (y.cut q))
    (w : s.MatchTray (z.cut r) (t.cut v))
    (hf : f.Snips p r) (hk : k.Snips q v) :
    (s.slotTxnG hx' hy' u).Rel (s.slotTxnG hz' ht' w) (f.snip p r) (k.snip q v) :=
  h.snip s.rays ht'.pm.toIsWeak hx.pm.conc_high
    (regular_singleton.mpr hx'.head)
    (s.natRel_cut hx hy e hx' hy' u)
    (s.natRel_cut hz ht e' hz' ht' w)
    hf hk

lemma rel_advance
    (h : (s.slotTxnG hx hy e).Rel (s.slotTxnG hz ht e') f k)
    (c : Sat.Credit (z.slotG g) (d'-d))
    (l : Sat.Credit (t.slotG g) (b'-b))
    (w : b' ≤ s.tm.lin d') :
    (s.slotTxnG hx hy e).Rel (s.slotTxnG hz ht e') (f.advance d') (k.advance b') :=
  h.advance c l (Txn.fee_iff.mpr w)

end BSD.P4.WX.Step

end OAI.NumberTheory.BirchSwinnertonDyer
