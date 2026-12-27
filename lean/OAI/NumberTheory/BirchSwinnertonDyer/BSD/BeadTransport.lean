module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Transport of ambient and slot arrows

We use skips to express compatibility of section arrows, so that
changes of coefficients or of layouts need not be rewritten
definitionally.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits Filter P2 Skip SharedCat

@[expose] public noncomputable section

namespace P2.Txn

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {F : C ⥤ D} {τ σ : TMap T U}
variable {X X₁ X' : Sh I T C} {Y Y₁ Y' : Sh J U D}
variable {d : T} {e : U}
variable {S : Txn F τ X Y} {S₁ : Txn F τ X₁ Y₁}

lemma Rel.square_skip {R : Txn F σ X' Y'} {f : Sat X X' d} {g : Sat Y Y' e}
    (h : S.Rel R f g) {x x' y y'} (a : τ x = y) (b : σ x' = y')
    (c : x + d ≤ x') (c' : y + e ≤ y') :
    here (f.Γ.app x x' c) ≫ₛ R.skip b = S.skip a ≫ₛ here (g.Γ.app y y' c') := by
  subst y
  subst y'
  rw [skip_rfl, skip_rfl]
  exact Skip.square_iff.mpr (h.comm ..)

lemma NatRel.square_skip {f : X ⟶ X₁} {g : Y ⟶ Y₁}
    (h : S.NatRel S₁ f g) {x y} (a : τ x = y) :
    here ((Γmap f).app x) ≫ₛ S₁.skip a = S.skip a ≫ₛ here ((Γmap g).app y) := by
  subst y
  rw [skip_rfl, skip_rfl]
  exact Skip.square_iff.mpr (h.comm x)

variable {r : RayData I A T} {s : RayData J B U}

lemma Rel.of_prepend {R : Txn F σ X' Y'}
    (rays : σ.Rays r s) (weak : s.IsWeak Y')
    {i : X ⟶ X₁} {j : Y ⟶ Y₁} (sq : S.NatRel S₁ i j)
    (epi : ∀ᶠ x in r.high, Epi (F.map ((Γmap i).app x)))
    {f : Sat X₁ X' d} {g : Sat Y₁ Y' e}
    (h : S.Rel R (f.prepend i) (g.prepend j)) :
    S₁.Rel R f g := by
  apply rel_high rays weak h.fee
  filter_upwards [epi] with x hx
  have m := h.comm x _ le_rfl
  rw [Sat.Γ_prepend,Sat.Γ_prepend,Sat.prepend_app,Sat.prepend_app,
    F.map_comp, Category.assoc] at m
  rw [← cancel_epi (F.map ((Γmap i).app x)), m, ← Category.assoc (F.map _),
    sq.comm, Category.assoc]

omit [Finite I] [LinearOrder I] in
private lemma slot_square {f : Sat X X' d} (ps : List (Cut T)) :
    (f.qslot ps).prepend (QSlot.π X ps) = f.append (QSlot.π X' ps) :=
  Sat.ext fun _ _ _ => Sat.π_qslot ..

variable {ps : List (Cut T)} {qs : List (Cut U)}
variable {S' : Txn F τ (QSlot X ps) (QSlot Y qs)}

lemma Rel.after_π {R : Txn F σ X' Y'} {R' : Txn F σ (QSlot X' ps) (QSlot Y' qs)}
    {f : Sat X X' d} {g : Sat Y Y' e} (h : S.Rel R f g)
    (l : S.NatRel S' (QSlot.π _ _) (QSlot.π _ _))
    (k : R.NatRel R' (QSlot.π _ _) (QSlot.π _ _))
    (rays : σ.Rays r s) (weak : s.IsWeak (QSlot Y' qs))
    (epi : ∀ᶠ x in r.high, Epi (F.map ((Γmap (QSlot.π X ps)).app x))) :
    S'.Rel R' (f.qslot ps) (g.qslot qs) := by
  apply Rel.of_prepend rays weak l epi
  rw [slot_square,slot_square]
  exact h.append k

lemma NatRel.after_π {S₁' : Txn F τ (QSlot X₁ ps) (QSlot Y₁ qs)}
    {f : X ⟶ X₁} {g : Y ⟶ Y₁} (h : S.NatRel S₁ f g)
    (l : S.NatRel S' (QSlot.π _ _) (QSlot.π _ _))
    (k : S₁.NatRel S₁' (QSlot.π _ _) (QSlot.π _ _))
    (rays : τ.Rays r s) (weak : s.IsWeak (QSlot Y₁ qs))
    (epi : ∀ᶠ x in r.high, Epi (F.map ((Γmap (QSlot.π X ps)).app x))) :
    S'.NatRel S₁' (QSlot.map ps f) (QSlot.map qs g) := by
  have e := (h.ofNat.after_π l k rays weak epi).nat
  rwa [Sat.nat_qslot,Sat.nat_qslot,Sat.nat_ofNat,Sat.nat_ofNat] at e

variable {G : C ⥤ D} {τ' : TMap T U}
variable {L : Txn G τ' X Y} {L₁ : Txn G τ' X₁ Y₁}

lemma Rel.of_same {f : Sat X X₁ d} {g : Sat Y Y₁ e}
    (h : S.Rel S₁ f g) (l : S.Same L) (k : S₁.Same L₁) :
    L.Rel L₁ f g := by
  cases l
  exact k.eq ▸ h

lemma NatRel.of_same {f : X ⟶ X₁} {g : Y ⟶ Y₁}
    (h : S.NatRel S₁ f g) (l : S.Same L) (k : S₁.Same L₁) :
    L.NatRel L₁ f g := by
  cases l
  exact k.eq ▸ h

end P2.Txn

namespace P4.WX.Step

variable {C : Context} {W V : WX C} (s : W.Step V) (g : Glass C.R)

abbrev hopBase := g.change W ⋙ s.obsG g

section
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I}

abbrev hopX (hx : W.Valid x) (e : s.word x = y) :
    Txn (s.hopBase g) s.tm (W.XG (.clear _) x) (V.XG g y) :=
  (W.pushX g x).trans (s.txnToG g hx e)

/-- Or, equivalently: step first, change glass second. -/
lemma same_hopX (hx : W.Valid x) (e : s.word x = y) :
    ((s.txnToG (.clear _) hx e).trans (V.pushX g y)).Same
      (s.hopX g hx e) :=
  s.same_txnToG_more (.clear _) g hx e

end
variable {g}

abbrev hopSlot {x : W.Tray} {y : V.Tray}
    (hx : x.Blank) (hy : y.BlankG g) (e : s.MatchTray x y) :
    Txn (s.hopBase g) s.tm x.slot (y.slotG g) :=
  (x.pushSlot g).trans (s.slotTxnG (hx.push g) hy e)

lemma hopπ {x : W.Tray} {y : V.Tray}
    (hx : x.Blank) (hy : y.BlankG g) (e : s.MatchTray x y) :
    (s.hopX g hx.valid e.w).NatRel (s.hopSlot hx hy e) x.π (y.πG g) :=
  (x.moreSlot_π (.clear _) g).seq (s.slotTxnG_π (hx.push g) hy e)

lemma hop_eq {x : W.Box} {y : V.Box}
    (hx : x.Blank) (hy : y.BlankG g) (e : s.MatchBox x y) :
    s.hop hx hy e =
      (s.hopSlot hx hy e.toMatchTray).skip e.d := by
  unfold hop
  rw [Box.skip_def]
  exact (x.pushSlot g).skip_trans (s.slotTxnG (hx.push g) hy e.toMatchTray)
    (x := x.d) rfl e.d

attribute [local instance] comp_preservesFiniteColimits

lemma hop_epi_π {x : W.Tray} (hx : x.Blank) (g : Glass C.R) :
    ∀ᶠ d in W.rays.high, Epi ((s.hopBase g).map ((Γmap x.π).app d)) := by
  filter_upwards [hx.regular.epi_high hx.ambient.conc_high] with d hd
  infer_instance

lemma hop_nat
    {ps : List (Cut W.T)} {qs : List (Cut V.T)}
    {w w' : W.α → Wrd W.I} {v v' : V.α → Wrd V.I}
    (hw : (Tray.mk w ps).Blank) (hv : (Tray.mk v qs).BlankG g)
    (ew : s.MatchTray (Tray.mk w ps) (Tray.mk v qs))
    (hw' : (Tray.mk w' ps).Blank) (hv' : (Tray.mk v' qs).BlankG g)
    (ew' : s.MatchTray (Tray.mk w' ps) (Tray.mk v' qs))
    {a : W.XG (.clear _) w ⟶ W.XG (.clear _) w'}
    {b : V.XG g v ⟶ V.XG g v'}
    (h : (s.hopX g hw.valid ew.w).NatRel (s.hopX g hw'.valid ew'.w) a b)
    {d : W.T} {d' : V.T} (hd : s.tm d = d') :
    here ((Γmap (QSlot.map ps a)).app d) ≫ₛ s.hop hw' hv' (ew'.box hd) =
      s.hop hw hv (ew.box hd) ≫ₛ here ((Γmap (QSlot.map qs b)).app d') := by
  rw [hop_eq,hop_eq]
  exact (h.after_π (s.hopπ hw hv ew) (s.hopπ hw' hv' ew') s.rays
    hv'.pm.toIsWeak (s.hop_epi_π hw g)).square_skip hd

end P4.WX.Step
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
