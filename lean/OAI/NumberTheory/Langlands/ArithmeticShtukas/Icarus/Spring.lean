module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Chrome
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Chrome for the plain-page mint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply Dust

variable {K : Ac.{0}} [Tensor K]

/-- Ambient currency as page. -/
abbrev baseCoin (m : Mill K Badge) (a) :
    Mor (m.b.v a) (bipro fun _ : Bits (∅ : Finset Badges) => m.term a ∅) :=
  bipro.lift fun _ => (tRUnit _).inv ≫ₐ m.b.v a ◁ₐ m.r.book.unit

set_option backward.isDefEq.respectTransparency.types false in
lemma drop_baseCoin {N : Ac.{0}} [Tensor N] {m : Mill K Badge} {F : TFun K N}
    (g : Chart m F) (a) :
    F.map (baseCoin m a) ≫ₐ (g.col ⟨a,∅⟩).down =
      g.π a ≫ₐ baseCoin g.mill a := by
  change _ ≫ₐ g.termsπ ∅ (fun _ : Bits (∅ : Finset Badges) => a) = _
  refine bipro.ext_in fun i => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, g.termsπ_proj, ← Mor.seq_assoc, ← F.map_seq]
  erw [baseCoin, baseCoin, bipro.lift_proj, bipro.lift_proj]
  have u : F.Matches F.unit.inv (aid _) m.r.book.unit g.mill.r.book.unit := by
    change _ ≫ₐ aid _ = F.unit.inv ≫ₐ F.unit.hom ≫ₐ _
    simp
  exact ((TFun.Matches.runit F (g.π a)).inv.seq (u.wl (g.π a))).eq

omit [Tensor K] in
private lemma arrow_bip {X Y : K} {ι : Type} [Finite ι] {Z : ι → K}
    (e : X = Y) {f : Mor X (bipro Z)} {g : Mor Y (bipro Z)}
    (h : ∀ i, ArrowEq (f ≫ₐ bipro.proj _ i) (g ≫ₐ bipro.proj _ i)) :
    ArrowEq f g := by
  cases e; exact .ofEq (bipro.ext_in fun i => (h i).eq)

lemma inc_coin {B} (w : Weave K Badge) (p : w.Flat B) (a) (ha : a ⊆ B) :
    ArrowEq (w.inc ⟨a,∅⟩) (baseCoin w.toMill a) := by
  apply arrow_bip (p a ha (Bits.top _)).src
  intro i
  erw [baseCoin, bipro.lift_proj]
  exact p a ha i

variable {E : Costumer K} {S : Script} {x : Costume E S}

/-- K-static bill representative. -/
def coin (E : Costumer K) (T : Tray) (A : Tokens) :
    Mor (E.currency T A) ((sky E T).v (deg A)) := by
  classical
  exact if h : ((E.mill T).cell ⟨T.base A,∅⟩).col = (sky E T).v (deg A)
    then castArrow rfl h (baseCoin (E.mill T) _) else 0

lemma coin_eq [JacketKit] (e : E.On) {T A} (n : T.Names)
    (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    ArrowEq (coin E T A) (baseCoin (E.mill T) (T.base A)) := by
  have q := Book.grade_spec (JacketKit.cols n (e.mill n).valid)
  have z : (sky E T).v (deg A) = ((E.mill T).cell (T.cell A)).col :=
    q.2.obj h
  rw [Tray.cell, p.empty_dust T] at z
  rw [coin, dite_eq_left z.symm]
  exact castArrow_arrowEq ..

lemma baseCoin_iso {m : Mill K Badge} {B} (v : m.Valid B) (a) :
    (baseCoin m a).IsIso := by
  let i : Bits (∅ : Finset Badges) := Bits.top _
  let : Subsingleton (Bits (∅ : Finset Badges)) := by
    simp [Bits]; exact ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  have hw : (bipro.proj (fun _ => m.term a ∅) i).IsIso :=
    (bipro.singleton _ i).hom_isIso
  apply Mor.IsIso.of_seq_left _ hw
  rw [baseCoin, bipro.lift_proj]
  exact (tRUnit _).inv_isIso.seq
    (((IsoA.refl _).tensor v.rotor.strong.unit_iso.iso).hom_isIso)

lemma coin_iso [JacketKit] (e : E.On) {T A} (n : T.Names)
    (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    (coin E T A).IsIso :=
  (coin_eq e n h p).isIso (baseCoin_iso (e.mill n).valid _)

variable [JacketKit] [ChartKit]
variable {a : S.Record} {A : Tokens}

lemma coin_bill (e : E.On) (r : x.Ready) (s : a.Sound) (j : x.Jacket a a.tray)
    (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    x.wire.map (coin E a.tray A) ≫ₐ j.π.app (deg A) =
      x.bill a A ≫ₐ j.i.app (deg A) := by
  have i := j.i_deg h
  have d := j.π_deg h
  rw [Tray.cell, p.empty_dust _] at i d
  have t := ((coin_eq e s.names h p).map x.wire.toAF).seq d
  have q := (r.bill_arrowEq s h p).seq
    (i.trans (inc_coin _ (r.flat a s) _ (s.names.base_sub h)))
  erw [drop_baseCoin] at t
  exact (t.trans q.symm).eq

variable {T : Tray}

lemma coin_billAt (e : E.On) (r : x.Ready) (s : a.Sound) (m : a.tray = T)
    (j : x.Jacket a T) (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    x.wire.map (coin E T A) ≫ₐ j.π.app (deg A) =
      x.billAt a T A ≫ₐ j.i.app (deg A) := by
  subst T
  rw [x.billAt_self]
  exact coin_bill e r s j h p

abbrev spark (x : Costume E S) (a : S.Record) (v : Spigot (E.currency T A)) :
    (x.gear a).Mover A :=
  (v.map x.wire.toSTFun).post (x.billAt a T A)

abbrev wheel (v : Spigot (E.currency T A)) :
    Tile E T (deg A) v.carrier v.carrier :=
  .mk ((v.post (coin E T A)).val ≫ₐ (tBraid ..).hom)

abbrev flick {x : Costume E S} (v : (x.gear a).Mover A) :
    Car (x.gear a) x.B.A (deg A) v.carrier v.carrier :=
  .mk (x.B.F.map (v.val ≫ₐ (tBraid ..).hom))

open Tab

variable (v : Spigot (E.currency T A))

lemma Chrome.spark (e : E.On) (r : x.Ready) (s : a.Sound) (m : a.tray = T)
    (j : x.Jacket a T) (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    Chrome j (.pure x v.carrier) (.pure x v.carrier) (wheel v) (flick (spark x a v)) := by
  let u := Tab.pure x v.carrier
  let c := Tab.pure x (E.currency T A)
  let spend := (v.map x.wire.toSTFun).val
  have hw : u.Pull (c.pair u) v.val spend := by
    have hj : Pull (Tab.pure x _) (c.pair u) (aid _) (x.wire.mul _ _).inv :=
      Pull.inv (e := IsoA.refl _) (join x ..)
    have t := (wired x v.val).seq hj
    rw [Mor.seq_aid] at t
    exact t
  have drop : u.Pull (u.bed T (deg A)) (wheel v).arr
      ((spend ≫ₐ x.wire.map (coin E T A) ▷ₐ _) ≫ₐ (tBraid ..).hom) :=
    (hw.seq ((wired x (coin E T A)).wr u)).seq ((leaf _ _ _).braid u)
  change x.B.F.map ((spend ≫ₐ x.billAt a T A ▷ₐ _) ≫ₐ (tBraid ..).hom) ≫ₐ
    x.B.F.map (_ ◁ₐ j.i.app _) =
    u.metal (u.bed T (deg A)) (wheel v).arr ≫ₐ x.B.F.map (_ ◁ₐ j.π.app _)
  rw [drop.metal_eq, ← x.B.F.map_seq, ← x.B.F.map_seq]
  simp only [Mor.seq_assoc]
  erw [← tBraid_nat, ← tBraid_nat, ← Mor.seq_assoc (_ ▷ₐ _),
    ← Mor.seq_assoc (x.wire.map _ ▷ₐ _), ← wr_seq, ← wr_seq,
    coin_billAt e r s m j h p]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
