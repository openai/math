module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Courier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Skiff

/-!
# Carrier landing

In singleton, at horizontal glass, applying a carrier operation then a
jet row agrees with applying the row at the source. Also when the leg
is merely **imposed** after some later restriction. Thus both for
carrier on leg slots, and at ordinary ribbon switches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open Rect P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {x y : W.I} {c d : ℝ} {w : Spoke}
variable {ps qs rs : List (Cut W.T)}



variable (Y : Primary) (p : Nat.Primes)

open scoped ObjLinear
local notation "g" => Glass.towerPlus C.R p

namespace Courier
variable (f : W.Courier x y c d w)

theorem carry_row [Subsingleton W.α] (hx : W.Ward ps x c) (hy : W.Ward ps y d)
    (k : W.station.Restr f.cuts ps) (l : Module.Dual ℚ_[p] (Y.dR p)) :
    (f.carry Y g ps).append ((hy.jet Y p).row l) =
      (Sat.ofNat ((hx.jet Y p).row l)).relax (f.nonneg Y) := by
  by_cases n : x = y
  · subst y
    unfold carry
    rw [f.payload_same]
    generalize f.nonneg Y = hn
    revert hn
    rw [f.fee_same]
    intro _
    rw [← hx.cutoff_row Y p (f.same rfl).2 l]
    apply Sat.ext
    intro a b h
    rw [Sat.append_app, Sat.relax_app, Sat.ofNat_app, NatTrans.comp_app, Category.assoc,
      ← NatTrans.naturality, ← Category.assoc]
    exact congrArg (· ≫ _) ((W.evalG ..).post ..).symm
  have hg := (f.works Y).rev
  have kk : W.station.Restr (f.gate.rev.cuts W.dial) ps := by rw [Gate.cuts_rev]; exact k
  rw [f.gate_move n,Gate.rev_edge] at hg kk
  exact hx.transport_row Y p hy _ hg.wf kk _ (f.nonneg Y)
    _ (f.has Y hx.orderly k) hg.single (fun i _ _ => f.mat Y i _ _) l


end Courier

namespace Orderly

variable (gg : Glass C.R)

abbrev drop (k : W.Orderly qs) (r : W.station.Restr ps qs) {v} (hv : W.Valid v) :
    W.stage gg ps v ⟶ W.stage gg qs v :=
  QSlot.res _ _ _ (k.restrG r hv gg)

theorem drop_self (k : W.Orderly ps) {v} (hv : W.Valid v) :
    k.drop gg W.station.restr_self hv = 𝟙 _ :=
  QSlot.res_self ..

@[reassoc] theorem drop_drop (h : W.Orderly qs) (k : W.Orderly rs)
    (s : W.station.Restr ps qs) (r : W.station.Restr qs rs) {v} (hv : W.Valid v) :
    h.drop gg s hv ≫ k.drop gg r hv = k.drop gg (s.trans r) hv :=
  QSlot.res_comp ..

@[reassoc] theorem eval_drop_app {u v : W.α → Wrd W.I} {z} {op : ∀ i, WOp (u i) (v i)}
    (k : W.Orderly qs) (r : W.station.Restr ps qs) (o : W.station.Has ps z op)
    (a b h) :
    (W.evalG gg ps z op).app a b h ≫ (k.drop gg r o.tgt.valid).app b =
      (k.drop gg r o.src.valid).app a ≫ (W.evalG gg qs z op).app a b h := by
  rw [← evalG_descend gg o (k o.src.valid) (k o.tgt.valid) r]
  exact (Sat.res_descend ..).symm

end Orderly


namespace Ward

/-- End the story by applying a jet row (possibly after restriction). -/
def endRow (h : W.Ward rs x c) (r : W.station.Restr ps rs)
    (l : Module.Dual ℚ_[p] (Y.dR p)) :
    W.stage g ps (W.voice Y x c) ⟶ W.stage g rs 1 :=
  h.orderly.drop g r (h.voice_ok Y) ≫ (h.jet Y p).row l

variable (h : W.Ward rs x c) (l : Module.Dual ℚ_[p] (Y.dR p))

theorem endRow_self :
    h.endRow Y p W.station.restr_self l = (h.jet Y p).row l := by
  rw [endRow, Orderly.drop_self,Category.id_comp]

@[reassoc] theorem drop_endRow (k : W.Orderly qs)
    (s : W.station.Restr ps qs) (r : W.station.Restr qs rs) :
    k.drop g s (h.voice_ok Y) ≫ h.endRow Y p r l = h.endRow Y p (s.trans r) l := by
  rw [endRow,endRow,k.drop_drop_assoc]

theorem endRow_of_src (k : W.Ward ps x c) (r : W.station.Restr ps rs) :
    h.endRow Y p r l = (k.jet Y p).row l ≫ h.orderly.drop g r W.one_ok :=
  (k.row_res Y p h r l).symm

end Ward

namespace Courier
variable (f : W.Courier x y c d w)
variable (gg : Glass C.R)

theorem ship_drop (h : W.Orderly qs) (k : W.Orderly rs)
    (s : W.station.Restr ps qs) (r : W.station.Restr qs rs)
    (e : W.station.Restr f.cuts qs) :
    (f.ship Y gg h s).append (k.drop gg r (f.tgt Y)) =
      f.ship Y gg k (s.trans r) := by
  apply Sat.ext
  intro a b l

  rw [Sat.append_app, ship, ship, Sat.prepend_app, Sat.prepend_app, Category.assoc]
  unfold carry
  rw [k.eval_drop_app gg r (f.has Y h e), ← Category.assoc,
    ← NatTrans.comp_app]
  exact congrArg (fun t => NatTrans.app t a ≫ _) (h.drop_drop gg k s r _)


theorem ship_end [Subsingleton W.α]
    (hx : W.Ward rs x c) (hy : W.Ward rs y d) (h : W.Orderly qs)
    (s : W.station.Restr ps qs) (r : W.station.Restr qs rs)
    (e : W.station.Restr f.cuts qs)
    (l : Module.Dual ℚ_[p] (Y.dR p)) :
    (f.ship Y g h s).append (hy.endRow Y p r l) =
      (Sat.ofNat (hx.endRow Y p (s.trans r) l)).relax (f.nonneg Y) := by
  apply Sat.ext
  intro a b g'
  rw [Sat.append_app, Ward.endRow, NatTrans.comp_app, ← Category.assoc, ← Sat.append_app,
    f.ship_drop Y g h hy.orderly s r e, ship, Sat.prepend_app, Category.assoc,
    ← Sat.append_app, f.carry_row Y p hx hy (e.trans r)]
  simp only [Sat.relax_app, Sat.ofNat_app, Ward.endRow, NatTrans.comp_app, Category.assoc]

end Courier


@[reassoc] theorem Orderly.eval0_drop (gg : Glass C.R) {u v : W.α → Wrd W.I}
    {op : ∀ i, WOp (u i) (v i)}
    (k : W.Orderly qs) (r : W.station.Restr ps qs) (o : W.station.Has ps 0 op) :
    W.evalG0 gg ps op ≫ k.drop gg r o.tgt.valid =
      k.drop gg r o.src.valid ≫ W.evalG0 gg qs op :=
  NatTrans.ext (funext fun _ => k.eval_drop_app gg r o ..)

@[reassoc] theorem Ward.flex_end (hx : W.Ward rs x c) (hy : W.Ward rs x d)
    (r : W.station.Restr ps rs) (le : c ≤ d)
    (o : W.station.Has ps 0 (W.flexOp Y x c d))
    (l : Module.Dual ℚ_[p] (Y.dR p)) :
    W.flex g ps Y x c d ≫ hy.endRow Y p r l = hx.endRow Y p r l := by
  rw [Ward.endRow,Ward.endRow,flex,hx.orderly.eval0_drop_assoc g r o,← hx.cutoff_row Y p le]


variable {Y} {Z : Primary}

abbrev amplitude (W : WX C) (x : W.I) (c : ℝ) (f : Y ⟶ Z) (i : W.α) :
    WOp (W.voice Y x c i) (W.voice Z x c i) :=
  WOp.mapPlus Y Z f.hom x c

abbrev amp (W : WX C) (gg : Glass C.R) (ps) (x) (c) (f : Y ⟶ Z) :=
  W.evalG0 gg ps (W.amplitude x c f)


namespace Ward

variable (h : W.Ward rs x c)
variable (f : Y ⟶ Z) (l : Module.Dual ℚ_[p] (Z.dR p))

@[reassoc] theorem amp_row :
    W.amp g rs x c f ≫ (h.jet Z p).row l = (h.jet Y p).row (l.comp (Primary.dRMap p f)) := by
  refine (h.jet Y p).col_ext (fun v => ?_)
  rw [← Category.assoc,amp,h.col_mapPlus,
    (h.jet Y p).col_row,(h.jet Z p).col_row]
  rfl

@[reassoc] theorem amp_end (r : W.station.Restr ps rs)
    (o : W.station.Has ps 0 (W.amplitude x c f)) :
    W.amp g ps x c f ≫ h.endRow Z p r l = h.endRow Y p r (l.comp (Primary.dRMap p f)) := by
  rw [Ward.endRow,Ward.endRow,amp,h.orderly.eval0_drop_assoc g r o,← h.amp_row]

end Ward

end BSD.P4.WX

namespace BSD.P2

open SharedCat _root_.CategoryTheory CategoryTheory

variable {I T C : Type*} [Finite I] [Preorder T]
variable [Category* C] [Abelian C]
variable {X Y Z : Sh I T C} {a b c d : T}

/-- Sections on a comparable pair. -/
def Gspan (f : X ⟶ Y) (h : a ≤ b) :
    (Γ X).obj a ⟶ (Γ Y).obj b :=
  (Γmap f).app a ≫ (Γ Y).map (homOfLE h)

@[reassoc] theorem rise_Gspan (f : X ⟶ Y) (h : a ≤ b) (k : b ≤ c) :
    (Γ X).map (homOfLE h) ≫ Gspan f k = Gspan f (h.trans k) := by
  rw [Gspan, NatTrans.naturality_assoc, ← Functor.map_comp]
  rfl

theorem Gspan_same (f : X ⟶ Y) (a : T) : Gspan f (le_refl a) = (Γmap f).app a := by
  rw [Gspan, show homOfLE (le_refl a) = 𝟙 a from rfl,(Γ Y).map_id,Category.comp_id]

@[reassoc] theorem before_Gspan (f : X ⟶ Y) (g : Y ⟶ Z) (h : a ≤ b) :
    (Γmap f).app a ≫ Gspan g h = Gspan (f ≫ g) h := by
  rw [Gspan, ← Category.assoc, ← NatTrans.comp_app, ← Γmap_comp]
  rfl


@[reassoc] theorem Gspan_Gspan (f : X ⟶ Y) (g : Y ⟶ Z) (h : a ≤ b) (k : b ≤ c) :
    Gspan f h ≫ Gspan g k = Gspan (f ≫ g) (h.trans k) := by
  rw [Gspan, Category.assoc, rise_Gspan, before_Gspan]


variable [AddCommGroup T] [IsOrderedAddMonoid T]

@[reassoc] theorem sat_Gspan (f : Sat X Y d) (g : Y ⟶ Z) (j : X ⟶ Z) (hn : 0 ≤ d)
    (e : f.append g = (Sat.ofNat j).relax hn)
    (h : a + d ≤ b) (k : b ≤ c) (t : a ≤ c) :
    f.Γ.app a b h ≫ Gspan g k = Gspan j t := by
  have aux : f.app a c (h.trans k) ≫ g.app c = j.app a ≫ Z.map (homOfLE t) :=
    Sat.ext_iff.mp e a c _
  have aux' := congrArg (sections I C).map aux
  rw [Functor.map_comp,Functor.map_comp] at aux'
  rw [Gspan,← NatTrans.naturality,← Category.assoc, Sat.post]
  exact aux'

end BSD.P2

namespace BSD.P4.WX

open Rect P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {x y : W.I} {c d : ℝ} {w : Spoke}
variable {ps qs : List (Cut W.T)}

theorem Courier.cast_ship_rel
    (f : W.Courier x y c d w) (Y : Primary) (g : Glass C.R) (k : g.Over)
    (h : W.Orderly qs) (r : W.station.Restr ps qs) :
    (W.castWindow g k ps (W.voice Y x c)).Rel (W.castWindow g k qs (W.voice Y y d))
      (f.ship Y g h r) (f.ship Y (g.trans k) h r) :=
  (castEval_rel g k).prepend (castRes_rel g k _)

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
