module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Landing

/-!
After landing on an extended scalar, the two VP splitting laws via
slot readings after recovery; descend from error quotients by repetition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}

variable {W : Bench r L M F d e}


namespace Landing
variable (P : Landing W) (k : ι → I ↪ A) (s : e.RowV I b)

theorem pane_zero (i) (B) (a : Pv b) (w : mass a + rent s.val i ≤ 0) :
    IsZero ((pane P.fresh k s).obj (put i B a)) := by
  refine zero_heft W.sound (fun j z => ?_)
  rw [(P.gauge k s).heft_pane,target]
  cases nonempty_fintype I
  rw [finprod_eq_prod_of_fintype,Finset.prod_eq_zero (Finset.mem_univ i) ?_, mul_zero]
  rw [widths,put_self]; exact posPart_eq_zero.mpr (w j)

theorem pane_same (i) (B) {a c : Pv b} (l : a ≤ c)
    (w : (mass a + rent s.val i)⁺ = (mass c + rent s.val i)⁺) :
    IsIso ((pane P.fresh k s).go (put_mono i B l)) := by
  refine full_of_eq W.sound _ (P.pane_split ..) (fun j z => ?_)
  rw [(P.gauge k s).heft_pane,(P.gauge k s).heft_pane,target,target]
  apply congrArg
  refine finprod_congr (fun u => ?_)
  by_cases h : u = i
  · rw [h,widths,widths,put_self,put_self]
    exact congrArg (fun v => v.val j) w
  · rw [widths,widths,put_ne _ _ _ h,put_ne _ _ _ h]

variable {ρ : ErrorRate ι} (hρ : ErrorRate.near b.u ≤ ρ)
include hρ

theorem pane_duo_near (i) (B) {a c z u : Pv b}
    (v : Tile a c z u) (w : mass a + rent s.val i = 0) :
    Duo ((W.rank.Q ρ).map ((pane P.fresh k s).go (put_mono i B v.bd)))
      ((W.rank.Q ρ).map ((pane P.fresh k s).go (put_mono i B v.cd))) := by
  obtain ⟨t,h⟩ := W.g.highV s
  have m {y} (l : a ≤ y) : mass (y-a) = (widths s.val (put i B y) i)⁺ := by
    rw [widths,put_self,
      show mass y + rent s.val i = mass (y-a) by
        rw [map_sub,eq_sub_iff_add_eq,add_right_comm,add_assoc,w,add_zero],
      posPart_eq_self.mpr (map_nonneg _ (sub_nonneg.mpr l))]
  obtain ⟨g,e⟩ := tape_special _ (sub_nonneg.mpr h) i _ (sub_nonneg.mpr v.ad) (m v.ad)
  let r := reading (put i B u) g.nn
  let x {y} (l : a ≤ y) := put i r (slot a y l)
  have endx : x v.ad = r := by
    have q : r i = slot a u v.ad := Arc.slot_eq (by
      rw [Pi.sub_apply,put_self,e,sub_sub_cancel]) (put_self ..)
    exact (congrArg (put i r) q.symm).trans (put_rfl ..)
  have port {y} (l : a ≤ y) : sections (put i B y) ≤ x l := by
    intro j
    change sec _ ≤ put i r _ j
    by_cases h : j = i
    · rw [h,put_self,put_self]; exact evalLE _
    · rw [put_ne _ r _ h]
      apply sec_le_slot.mpr
      rw [put_ne _ _ _ h,put_ne _ _ _ h]
  have step {y} (l : a ≤ y) (m : y ≤ u) : x l ≤ x v.ad :=
    put_mono i r (incLE l m)
  have size {y} (l : a ≤ y) (j) :
      (x l j).span (rent t.val j) = (widths s.val (put i B y) j)⁺ := by
    by_cases h : j = i
    · rw [h,← m l]; simp only [x,put_self]; rfl
    · rw [show x l j = r j from put_ne _ _ _ h,span_reading,g.size,widths,widths,
        put_ne _ _ _ h,put_ne _ _ _ h]
  have top := P.flash_iso k s t h hρ g rfl (port v.ad) endx
  have := P.flash_lower k s t h hρ (port v.ab) _ (put_mono i B v.bd) (step _ v.bd) (size _) top
  have := P.flash_lower k s t h hρ (port v.ac) _ (put_mono i B v.cd) (step _ v.cd) (size _) top
  have d : Duo ((W.H.ink k t).go (step v.ab v.bd)) ((W.H.ink k t).go (step v.ac v.cd)) :=
    (W.H.ink_arc k t i r).duo v
  refine (d.map (W.rank.Q ρ)).of_iso
    ((W.rank.Q ρ).map (P.flash k s t h (port v.ab)))
    ((W.rank.Q ρ).map (P.flash k s t h (port v.ac)))
    ((W.rank.Q ρ).map (P.flash k s t h (port v.ad))) ?_ ?_
  · rw [← Functor.map_comp,← Functor.map_comp,P.flash_square k s t h (port v.ab) _ _ (step _ v.bd)]
  · rw [← Functor.map_comp,← Functor.map_comp,P.flash_square k s t h (port v.ac) _ _ (step _ v.cd)]

theorem box_near :
    BoxLaw (rent s.val) (pane P.fresh k s ⋙ W.rank.Q ρ) := by
  intro i B
  exact {
    zero a w := (W.rank.Q ρ).map_isZero (P.pane_zero k s i B a w)
    same l w := by
      change IsIso ((W.rank.Q ρ).map ((pane P.fresh k s).go (put_mono i B l)))
      have := P.pane_same k s i B l w
      infer_instance
    duo := P.pane_duo_near k s hρ i B
  }

omit hρ

theorem box_echo : BoxLaw (rent s.val) (pane P.fresh k s ⋙ W.rank.echo b) :=
  let g := LensChange.bump b
  (P.box_near (g.key k) (g.row s) b.near_bump_le_error).pull (f := fun _ => g.pole) (s := fun _ => g.wid)
    (fun _ => g.align (rent s.val _))

/-- VP binary splitting survives. -/
theorem window : WindowLaw e P.fresh where
  vp b k s := by
    rw [← rent_eq]
    intro i B
    exact {
      zero := P.pane_zero k s i B
      same := P.pane_same k s i B
      duo t w := descend_pair W.sound (W.closed k)
        ((P.box_echo k s i B).duo t w)
    }

variable {s} {u : e.RowV I b} (l : s ≤ u)

/-- Lift a jump to arcs with an intervening new row. -/
theorem arc_jump (t : d.RowV I b) (h : u.val ≤ t.val) :
    ∃ v : P.window.ink k u ⟶ W.H.ink k t, ∀ B,
      ((P.window.pen b k).go l ≫ v).app (sections B) =
        (P.jumpV k s t (le_trans (α := Sv I b) l h)).app B := by
  have j := (P.window.pane_box k u).bay (W.H.pane_box k t)
    (fun _ => coptic.zoom _) (fun _ => coptic.zoom _) (P.jumpV k u t h)
  refine ⟨(P.window.pane_box k u).prolongNat (W.H.pane_box k t)
    (fun _ => coptic.zoom _) (fun _ => coptic.zoom _) (P.jumpV k u t h),fun B => ?_⟩
  exact (((P.window.pen_bay k l).component B).comp (j.component B)).eq.trans
    (NatTrans.congr_app (P.jumpV_closure k s t _ u l h) B)

include hρ
open Category

/-- Critical slots from recovery: the arrow of new arcs is invertible. -/
theorem slot_full {t : d.RowV I b} (h : u.val ≤ t.val)
    {m B} (g : Tape m (t.val - s.val)) (w : widths s.val B = m) :
    IsIso ((W.rank.Q ρ).map (((P.window.pen b k).go l).app (reading B g.nn))) := by
  obtain ⟨v,vb⟩ := P.arc_jump k l t h
  have n : s.val ≤ t.val := le_trans (α := Sv I b) l h
  let x := reading B g.nn
  let a := readLE B g.nn
  have iso := P.flash_iso k s t n hρ g w a rfl
  let f := (P.window.pen b k).go l ≫ v
  have e :
      (P.window.ink k s).go a ≫ f.app x = P.flash k s t n a :=
    (f.go_naturality a).trans (((Same.of_eq (vb B)).comp .refl).eq)
  have i : IsIso ((W.rank.Q ρ).map (f.app x)) := by
    apply iso_right (f := (W.rank.Q ρ).map ((P.window.ink k s).go a))
    · have : IsIso ((P.window.ink k s).go a) :=
        (P.window.ink_arc k s).read_iso g.nn fun i => by
          rw [g.size,← w]; rfl
      infer_instance
    · rw [← Functor.map_comp,e]
      exact iso
  apply full_near_of_eq W.sound hρ
  · refine splitMono_left _ ((W.rank.Q ρ).map (v.app x)) ?_
    rw [← Functor.map_comp]
    change IsSplitMono ((W.rank.Q ρ).map (f.app x))
    infer_instance
  · intro j z
    exact ((P.gauge k s).heft_read P.window B g.nn j z).trans
      ((P.gauge k u).heft_read P.window B g.nn j z).symm

def rich (ρ : ErrorRate ι) (l : s ≤ u) (x : I → Arc (Pv b)) : Prop :=
  IsIso ((W.rank.Q ρ).map (((P.window.pen b k).go l).app x))

omit hρ in
theorem rich_iff {a c z y : I → Pv b} (t : Tile a c z y) :
    P.rich k ρ l (panel t.ab) ↔ P.rich k ρ l (panel t.cd) := by
  let f := Functor.whiskerRight ((P.window.pen b k).go l) (W.rank.Q ρ)
  have h := f.go_naturality t.shifts
  have i := ((P.window.ink_arc k s).post (W.rank.Q ρ)).panel_iso t
  have j := ((P.window.ink_arc k u).post (W.rank.Q ρ)).panel_iso t
  constructor
  · intro a
    exact iso_right i (h.symm ▸ iso_comp a j)
  · intro b
    exact iso_left j (h ▸ iso_comp i b)

/-- Split on obstructions in near quotient. -/
theorem soft_near (B) :
    IsSplitEpi ((W.rank.Q ρ).map (((P.window.pen b k).go l).app (obsAll B))) := by
  let m i := (widths u.val B i)⁻
  obtain ⟨t,h⟩ := W.g.highV u
  obtain ⟨g⟩ := tape_exists m (sub_nonneg.mpr (le_trans (α := Sv I b) l h))
  have size (i) : mass (g.main i) = m i := (g.size i).trans (posPart_eq_self.mpr (negPart_nonneg _))

  have d : B ≤ B + g.main := le_add_of_nonneg_right g.nn
  have iso : P.rich k ρ l (panel d) := by
    -- Compare to a critical representative.
    let p i := coptic.repSlot (rent s.val i) (d i)
    let lo i := (p i).r
    let hi i := (p i).s
    have x : Tile B (B + g.main) (fun i => (p i).c) (fun i => (p i).d) :=
      ⟨funext fun i => (p i).fromSlot.inf_eq,funext fun i => (p i).fromSlot.sup_eq⟩
    have y : Tile lo hi (fun i => (p i).c) (fun i => (p i).d) :=
      ⟨funext fun i => (p i).fromRep.inf_eq,funext fun i => (p i).fromRep.sup_eq⟩
    have e : hi - lo = g.main := by rw [← y.diff,x.diff,add_sub_cancel_left]
    have w : widths s.val hi = m := by
      funext i
      rw [widths,← size,← e,Pi.sub_apply,map_sub]
      have k : mass (lo i) + rent s.val i = 0 := (p i).critical
      rw [eq_sub_iff_add_eq,add_right_comm,add_assoc,k,add_zero]
    have a : hi - g.main = lo := by rw [← e,sub_sub_cancel]
    have b : panel y.ab = reading hi g.nn :=
      funext fun i => Arc.slot_eq (congrFun a.symm i) rfl
    rw [P.rich_iff k l x,← P.rich_iff k l y,b]
    exact P.slot_full k hρ l h g w

  -- Connecting map.
  let f := Functor.whiskerRight ((P.window.pen b k).go l) (W.rank.Q ρ)
  have c : panel d ≤ obsAll B := fun i => connLE (d i)
  change IsSplitEpi (f.app _)
  have endiso := iso_go _ c (fun i v =>
    (((P.window.ink_arc k u).post (W.rank.Q ρ)) i v).crit_conn (d i)
      (by rw [Pi.add_apply,add_sub_cancel_left,size]; rfl))
  refine splitEpi_right (((P.window.ink k s) ⋙ W.rank.Q ρ).go c) _ ?_
  rw [NatTrans.go_naturality]
  have := iso_comp (show IsIso (f.app (panel d)) from iso) endiso
  infer_instance

omit hρ

theorem soft_vp :
    Soft ((P.window.pen b k).go l) := by
  intro B
  apply (Complete.reflectsGInv W.sound.complete (W.closed k) b).isSplitEpi
  let g := LensChange.bump b
  change IsSplitEpi ((W.rank.Q b.error).map (g.vp.map
    (((P.window.pen b k).go l).app (obsAll B))))
  rw [P.window.obs_change]
  exact P.soft_near (g.key k) b.near_bump_le_error (g.row.monotone l) (g.box B)

theorem clear : Clear e P.fresh where
  toWindowLaw := P.window
  softV k s u h := by
    rw [← rent_eq,← rent_eq]
    exact (P.window.pen_bay k h).toArch.softens (P.soft_vp k h)

theorem lit : Lit e P.fresh F := ⟨P.clear,P.bright⟩

end Landing
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
