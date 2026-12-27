module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HardBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Slot calculus for hard restriction

Divide means that in hard precision, a leg cut implies an archimedean
pin. Here we do the bookkeeping of passing through such
precision-only restrictions.

We take slots `stone` to be the actual push from rational to our
precision category, so formulas on the rational side (slot operations,
representatives, and step and stack coherence) apply directly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C]
variable {F G H F' G' H' : T ⥤ C}
variable {ps qs : List (Cut T)} {d e : T}

namespace IsQuotient

section

variable {a : F ⟶ G} (ha : IsQuotient F ps a)

lemma kills_of (b : F ⟶ H) (h : ∀ p ∈ ps, Killed H p)
    (x : T) : Kills F ps (b.app x) := by
  intro p hp
  rw [b.naturality]
  change _ ≫ inc H p x = _
  rw [h p hp x, comp_zero]

def cut (ha : IsQuotient F ps a) (b : F ⟶ H) (h : ∀ p ∈ ps, Killed H p) : G ⟶ H :=
  ha.descNat b (kills_of b h)

lemma fac_cut (b : F ⟶ H) (h : ∀ p ∈ ps, Killed H p) :
    a ≫ ha.cut b h = b :=
  ha.fac_descNat ..

include ha in
lemma of_comp {g : G ⟶ H} (hg : IsQuotient F qs (a ≫ g)) :
    IsQuotient G qs g := by
  intro x
  refine ⟨kills_of g (fun _ hp => hg.killed hp) x, ?_, ?_⟩
  · have e : Epi (a.app x ≫ g.app x) := (hg x).epi
    exact epi_of_epi (a.app x) _
  intro B f hf
  have k : Kills F qs (a.app x ≫ f) := by
    intro p hp
    rw [a.naturality_assoc]
    change _ ≫ inc G p x ≫ _ = _
    rw [hf p hp, comp_zero]
  obtain ⟨u, hu⟩ := (hg x).factors _ k
  have := (ha x).epi
  rw [NatTrans.comp_app, Category.assoc, cancel_epi] at hu
  exact ⟨u, hu⟩

lemma cut_quotient {b : F ⟶ H} (hb : IsQuotient F qs b) (h : ∀ p ∈ ps, Killed H p) :
    IsQuotient G qs (ha.cut b h) :=
  ha.of_comp (by rwa [fac_cut])

end

variable {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'}
variable (ha : IsQuotient F ps a) (hb : IsQuotient G ps b)
variable (hc : IsQuotient H ps c)

include ha hb in
def across (f : Sat F G d) : Sat F' G' d :=
  ha.descSat (f.append b) fun _ _ _ _ hp => (hb.killed hp).comp_zero ..

@[reassoc]
lemma fac_across (f : Sat F G d) (x y h) :
    a.app x ≫ (ha.across hb f).app x y h =
      f.app x y h ≫ b.app y :=
  ha.fac_descSat (f.append b) _ _ _ _

lemma across_eq (f : Sat F G d) (g : Sat F' G' d)
    (h : ∀ x y l, a.app x ≫ g.app x y l = f.app x y l ≫ b.app y) :
    ha.across hb f = g := by
  ext x y l
  have := (ha x).epi
  rw [← cancel_epi (a.app x), fac_across, h]

lemma across_id : ha.across ha (.id _) = .id _ :=
  ha.across_eq _ _ _ (fun _ _ _ => (a.naturality _).symm)

lemma across_relax (f : Sat F G d) (h : d ≤ e) :
    ha.across hb (f.relax h) = (ha.across hb f).relax h :=
  ha.across_eq _ _ _ (fun _ _ _ => ha.fac_across hb f _ _ _)

lemma across_comp (f : Sat F G d) (g : Sat G H e) :
    ha.across hc (f.comp g) = (ha.across hb f).comp (hb.across hc g) := by
  apply across_eq
  intro x y l
  rw [Sat.comp_app', Sat.comp_app', fac_across_assoc, fac_across, Category.assoc]

lemma across_zero : ha.across hb (d := d) 0 = 0 := by
  apply across_eq
  intro x y l
  rw [Sat.zero_app, Sat.zero_app, comp_zero, zero_comp]

lemma across_add (f g : Sat F G d) :
    ha.across hb (f + g) = ha.across hb f + ha.across hb g := by
  apply across_eq
  intro x y l
  rw [Sat.add_app, Sat.add_app, Preadditive.comp_add, Preadditive.add_comp,
    fac_across, fac_across]

end IsQuotient
end BSD.SharedCat.QSlot

namespace BSD.P4.WX

open P2 SharedCat QSlot

variable {C : Context} (W : WX C)

/-- Hard realization of a slot. -/
abbrev stone (N : W.α → ℝ) (ps : List (Cut W.T)) (x : W.α → Wrd W.I) : W.PrecSh N :=
  (W.shelf ps x).slotPrec N

abbrev stoneπ (N : W.α → ℝ) (ps : List (Cut W.T)) (x : W.α → Wrd W.I) :
    W.XPrec N x ⟶ W.stone N ps x :=
  (W.shelf ps x).πPrec N

lemma stoneπ_quot (N : W.α → ℝ) (ps x) :
    IsQuotient _ ps (W.stoneπ N ps x) :=
  (W.shelf ps x).isQuot_prec N

/-- `ps` is killed in hard precision `N` on the slot `qs` (all words). -/
def Chisel (N : W.α → ℝ) (ps qs : List (Cut W.T)) : Prop :=
  ∀ ⦃x⦄, W.Valid x → ∀ p ∈ ps, Killed (W.stone N qs x) p

variable {W} {N : W.α → ℝ}
variable {ps qs rs : List (Cut W.T)}
variable {x y z : W.α → Wrd W.I}
variable {d e : W.T}

namespace Chisel

variable (h : W.Chisel N ps qs)

def edge (h : W.Chisel N ps qs) (hx : W.Valid x) :
    W.stone N ps x ⟶ W.stone N qs x :=
  (W.stoneπ_quot N ps x).cut (W.stoneπ N qs x) (h hx)

lemma stoneπ_edge (hx : W.Valid x) :
    W.stoneπ N ps x ≫ h.edge hx = W.stoneπ N qs x :=
  (W.stoneπ_quot N ps x).fac_cut ..

lemma quotient (hx : W.Valid x) :
    IsQuotient _ qs (h.edge hx) :=
  (W.stoneπ_quot N ps x).cut_quotient (W.stoneπ_quot N qs x) _

lemma edge_eq (hx : W.Valid x) (b : W.stone N ps x ⟶ W.stone N qs x)
    (hb : W.stoneπ N ps x ≫ b = W.stoneπ N qs x) :
    h.edge hx = b := by
  have := (W.stoneπ_quot N ps x).epi
  rw [← cancel_epi (W.stoneπ N ps x), stoneπ_edge, hb]

lemma refl (W : WX C) (N ps) : W.Chisel N ps ps :=
  fun _ _ _ hp => (W.stoneπ_quot N ps _).killed hp

include h in
lemma trans (k : W.Chisel N qs rs) : W.Chisel N ps rs := by
  intro x hx p hp
  have : ∀ t, Epi ((k.edge hx).app t) := fun t => (k.quotient hx t).epi
  exact (h hx p hp).of_epi (k.edge hx)

lemma nil (W : WX C) (N qs) : W.Chisel N [] qs :=
  fun _ _ _ hp => (List.not_mem_nil hp).elim

lemma mono (k : W.Chisel N qs rs)
    (le : ∀ p ∈ ps, ∃ q ∈ qs, q ≤ p) : W.Chisel N ps rs := by
  intro x hx p hp
  obtain ⟨q, hq, le⟩ := le p hp
  exact (k hx q hq).mono le

lemma edge_refl (j : W.Chisel N ps ps) (hx : W.Valid x) :
    j.edge hx = 𝟙 _ :=
  j.edge_eq _ _ (Category.comp_id _)

lemma edge_trans (k : W.Chisel N qs rs) (hx : W.Valid x) :
    (h.trans k).edge hx = h.edge hx ≫ k.edge hx :=
  edge_eq _ _ _ (by rw [← Category.assoc, stoneπ_edge, stoneπ_edge])

/-- Descend a Sat map along a hard restriction. -/
def carve (h : W.Chisel N ps qs) (hx : W.Valid x) (hy : W.Valid y)
    (f : Sat (W.stone N ps x) (W.stone N ps y) d) :
    Sat (W.stone N qs x) (W.stone N qs y) d :=
  (h.quotient hx).across (h.quotient hy) f

variable (hx : W.Valid x) (hy : W.Valid y)
variable (f : Sat (W.stone N ps x) (W.stone N ps y) d)

@[reassoc]
lemma edge_carve (a b hab) :
    (h.edge hx).app a ≫ (h.carve hx hy f).app a b hab =
      f.app a b hab ≫ (h.edge hy).app b :=
  (h.quotient hx).fac_across ..

lemma carve_eq (g : Sat (W.stone N qs x) (W.stone N qs y) d)
    (e : ∀ a b hab, (h.edge hx).app a ≫ g.app a b hab =
                      f.app a b hab ≫ (h.edge hy).app b) :
    h.carve hx hy f = g :=
  (h.quotient hx).across_eq (h.quotient hy) f g e

lemma carve_trans (k : W.Chisel N qs rs) :
    (h.trans k).carve hx hy f = k.carve hx hy (h.carve hx hy f) := by
  apply carve_eq
  intro a b hab
  rw [edge_trans h k, edge_trans h k, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, edge_carve, edge_carve_assoc]

lemma carve_refl (j : W.Chisel N ps ps) : j.carve hx hy f = f := by
  apply carve_eq
  intro a b hab
  rw [edge_refl, edge_refl, NatTrans.id_app, NatTrans.id_app,
      Category.id_comp, Category.comp_id]

lemma carve_id :
    h.carve hx hx (.id _) = .id _ :=
  (h.quotient hx).across_id

lemma carve_relax (le : d ≤ e) :
    h.carve hx hy (f.relax le) = (h.carve hx hy f).relax le :=
  (h.quotient hx).across_relax (h.quotient hy) f le

lemma carve_comp (hz : W.Valid z)
    (g : Sat (W.stone N ps y) (W.stone N ps z) e) :
    h.carve hx hz (f.comp g) =
      (h.carve hx hy f).comp (h.carve hy hz g) :=
  (h.quotient hx).across_comp (h.quotient hy) (h.quotient hz) f g

lemma carve_zero : h.carve hx hy (d := d) 0 = 0 :=
  (h.quotient hx).across_zero _

lemma carve_add (g : Sat (W.stone N ps x) (W.stone N ps y) d) :
    h.carve hx hy (f + g) = h.carve hx hy f + h.carve hx hy g :=
  (h.quotient hx).across_add _ _ _

end Chisel

/-! ## Through rational glass -/

abbrev precinct (W : WX C) (N : W.α → ℝ) :=
  (Functor.whiskeringRight (Chart W.I) _ _).obj W.changeArch ⋙
    (Functor.whiskeringRight (Chart W.I) _ _).obj (W.changeMist N)

section

variable (N) {X Y Z : W.RatSh}

/-- Application of `paidSat` is via the additive `precinct` functor. -/
lemma paid_app (f : Sat X Y d) (a b l) :
    (paidSat N f).app a b l = (W.precinct N).map (f.app a b l) := rfl

lemma paid_nat (f : Sat X Y 0) :
    (paidSat N f).nat = (W.shPrec N).map f.nat := rfl

lemma paid_id : paidSat N (.id X) = .id _ := rfl

lemma paid_relax (f : Sat X Y d) (le : d ≤ e) :
    paidSat N (f.relax le) = (paidSat N f).relax le := rfl

lemma paid_comp (f : Sat X Y d) (g : Sat Y Z e) :
    paidSat N (f.comp g) = (paidSat N f).comp (paidSat N g) := by
  apply Sat.ext
  exact fun a b l => (W.precinct N).map_comp (f.app a _ le_rfl)
    (g.app _ _ ((add_assoc ..).le.trans l))

lemma paid_zero : paidSat N (0 : Sat X Y d) = 0 := by
  apply Sat.ext
  exact fun a b _ => (W.precinct N).map_zero (X.obj a) (Y.obj b)

lemma paid_add (f g : Sat X Y d) :
    paidSat N (f + g) = paidSat N f + paidSat N g := by
  apply Sat.ext
  exact fun a b l => (W.precinct N).map_add (f := f.app a b l) (g := g.app a b l)

lemma paid_square {T : W.RatSh} (u : X ⟶ Y) (v : Z ⟶ T)
    (f : Sat X Z d) (g : Sat Y T d)
    (h : ∀ a b l, u.app a ≫ g.app a b l = f.app a b l ≫ v.app b)
    (a b l) :
    ((W.shPrec N).map u).app a ≫ (paidSat N g).app a b l =
      (paidSat N f).app a b l ≫ ((W.shPrec N).map v).app b :=
  ((W.precinct N).map_comp (u.app a) (g.app a b l)).symm.trans <|
    (congrArg (W.precinct N).map (h a b l)).trans <| (W.precinct N).map_comp _ _

end

abbrev slat (W : WX C) (ps x) := W.stage (.rat _) ps x

lemma chisel (N) (h : ∀ ⦃w⦄, W.Valid w → Restr (W.XQ w) ps qs) :
    W.Chisel N ps qs :=
  fun _ hw p hp => (h hw p hp).map (W.precinct N)

namespace Chisel

variable (h : W.Chisel N ps qs)
variable (hx : W.Valid x) (hy : W.Valid y)

lemma edge_rat (rx : Restr (W.XQ x) ps qs) :
    h.edge hx = (W.shPrec N).map (res _ _ _ rx) :=
  h.edge_eq _ _ <| ((W.shPrec N).map_comp (π _ _) _).symm.trans <|
    congrArg (W.shPrec N).map (π_res _ _ _ rx)

lemma carve_rat (rx : Restr (W.XQ x) ps qs) (ry : Restr (W.XQ y) ps qs)
    (f : Sat (W.slat ps x) (W.slat ps y) d) :
    h.carve hx hy (paidSat N f) = paidSat N (f.descend rx ry) := by
  apply carve_eq
  rw [edge_rat h hx rx, edge_rat h hy ry]
  exact paid_square N _ _ _ _ (f.res_descend rx ry)

end Chisel

/-! ## Combining: accessible on an auxiliary slot -/

lemma Tray.castSat_add (v u : W.Tray) (g : Glass C.R) (k : g.Over)
    (f j : Sat (v.slotG g) (u.slotG g) d) :
    v.castSat u g k (f + j) =
      v.castSat u g k f + v.castSat u g k j := by
  simp only [castSat_dab, Dab.sat_add]

abbrev Mould (W : WX C) (ps x y d) :=
  Sat (W.station.slot x ps) (W.station.slot y ps) d

abbrev Tablet (W : WX C) (N ps x y d) :=
  Sat (W.stone N ps x) (W.stone N ps y) d

namespace Chisel

def slip (f : W.Mould ps x y d) : Sat (W.slat ps x) (W.slat ps y) d :=
  castEval (.clear _) (Glass.rat _) f

lemma slip_id :
    slip (Sat.id (W.station.slot x ps)) = Sat.id _ :=
  (W.shelf ps x).castSat_id (.clear _) (Glass.rat _)

lemma slip_relax (f : W.Mould ps x y d) (le : d ≤ e) :
    slip (f.relax le) = (slip f).relax le :=
  (W.shelf ps x).castSat_relax (W.shelf ps y) (.clear _) (Glass.rat _) f le

lemma slip_comp (f : W.Mould ps x y d) (g : W.Mould ps y z e) :
    slip (f.comp g) = (slip f).comp (slip g) :=
  (W.shelf ps x).castSat_comp (W.shelf ps y) (W.shelf ps z) (.clear _) (Glass.rat _) f g

lemma slip_zero : slip (0 : W.Mould ps x y d) = 0 :=
  (W.shelf ps x).castSat_zero (W.shelf ps y) (.clear _) (Glass.rat _)

lemma slip_add (f g : W.Mould ps x y d) :
    slip (f + g) = slip f + slip g :=
  (W.shelf ps x).castSat_add (W.shelf ps y) (.clear _) (Glass.rat _) f g

/-- An integral arrow living on an auxiliary Slot can be engraved at
precision on the desired slot. No regularity is required in this construction. -/
def engrave (h : W.Chisel N ps qs) (hx : W.Valid x) (hy : W.Valid y)
    (f : W.Mould ps x y d) : W.Tablet N qs x y d :=
  h.carve hx hy (paidSat N (slip f))

variable (h : W.Chisel N ps qs)
variable (hx : W.Valid x) (hy : W.Valid y)
variable (f : W.Mould ps x y d)

lemma engrave_id : h.engrave hx hx (Sat.id _) = Sat.id _ := by
  rw [engrave, slip_id, paid_id, carve_id]

lemma engrave_relax (le : d ≤ e) :
    h.engrave hx hy (f.relax le) = (h.engrave hx hy f).relax le := by
  unfold engrave
  rw [slip_relax, paid_relax, carve_relax]

lemma engrave_comp (hz : W.Valid z) (g : W.Mould ps y z e) :
    h.engrave hx hz (f.comp g) = (h.engrave hx hy f).comp (h.engrave hy hz g) := by
  unfold engrave
  rw [slip_comp, paid_comp, carve_comp h hx hy]

lemma engrave_zero : h.engrave hx hy (d := d) 0 = 0 := by
  rw [engrave, slip_zero, paid_zero, carve_zero]

lemma engrave_add (g : W.Mould ps x y d) :
    h.engrave hx hy (f + g) = h.engrave hx hy f + h.engrave hx hy g := by
  unfold engrave
  rw [slip_add, paid_add, carve_add]

lemma carve_engrave (k : W.Chisel N qs rs) :
    k.carve hx hy (h.engrave hx hy f) = (h.trans k).engrave hx hy f :=
  (h.carve_trans hx hy _ k).symm

lemma engrave_rat (rx : Restr (W.XQ x) ps qs) (ry : Restr (W.XQ y) ps qs) :
    h.engrave hx hy f = paidSat N ((slip f).descend rx ry) :=
  h.carve_rat _ _ rx ry _

lemma wedge (r : Restr (W.station.X x) ps qs) :
    Restr (W.XQ x) ps qs :=
  castRestr (.clear _) (Glass.rat _) r

lemma slip_descend (rx : Restr (W.station.X x) ps qs)
    (ry : Restr (W.station.X y) ps qs) :
    slip (f.descend rx ry) = (slip f).descend (wedge rx) (wedge ry) :=
  castEval_descend (.clear _) (Glass.rat _) f rx ry

lemma engrave_descend (k : W.Chisel N qs rs)
    (rx : Restr (W.station.X x) ps qs) (ry : Restr (W.station.X y) ps qs) :
    k.engrave hx hy (f.descend rx ry) = (h.trans k).engrave hx hy f := by
  rw [← h.carve_engrave, h.engrave_rat _ _ _ (wedge rx) (wedge ry),
      engrave, slip_descend]

lemma engrave_refl (k : W.Chisel N ps ps) :
    k.engrave hx hy f = paidSat N (slip f) :=
  carve_refl ..

lemma engrave_eval (op : ∀ i, WOp (x i) (y i)) :
    h.engrave hx hy (W.station.eval ps d op) =
      h.carve hx hy (paidSat N (W.evalG (.rat _) ps d op)) :=
  rfl

lemma carve_qslot (g : Sat (W.XQ x) (W.XQ y) d) :
    h.carve hx hy (paidSat N (g.qslot ps)) = paidSat N (g.qslot qs) := by
  have l (rs) :
      (nil W N rs).carve hx hy (paidSat N (g.qslot [])) = paidSat N (g.qslot rs) := by
    have r (w) : Restr (W.XQ w) [] rs := fun _ hp => (List.not_mem_nil hp).elim
    rw [carve_rat _ _ _ (r x) (r y), Sat.descend_qslot]
  rw [← l ps, ← carve_trans, l qs]

abbrev slipX (g : Sat (W.station.X x) (W.station.X y) d) :
    Sat (W.XQ x) (W.XQ y) d :=
  slip (ps := []) g

lemma slip_qslot (g : Sat (W.station.X x) (W.station.X y) d) :
    slip (g.qslot ps) = (slipX g).qslot ps :=
  castEval_qslot (.clear _) (Glass.rat _) g ps

lemma engrave_qslot (g : Sat (W.station.X x) (W.station.X y) d) :
    h.engrave hx hy (g.qslot ps) = paidSat N ((slipX g).qslot qs) := by
  rw [engrave, slip_qslot, carve_qslot]

lemma engrave_global {op : ∀ i, WOp (x i) (y i)}
    (hf : W.station.Has [] d op)
    (sx : W.station.Slot ps x) (sy : W.station.Slot ps y) :
    h.engrave hx hy (W.station.eval ps d op) =
      paidSat N (W.runG (.rat _) qs d op) := by
  rw [engrave_eval, ← bareG_qslot _ hf sx sy, carve_qslot]

end Chisel
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
