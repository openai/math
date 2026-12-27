module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Calibrate
import Mathlib.Tactic.Abel

/-!
Unary duality and normalization at a passive reference pole.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C] [Preadditive C]


section
variable {P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

namespace Arc

/-- Reverse both ends. -/
def rev (k : P) : Arc P → Arc P
  | sec b => obs (k-b)
  | slot a b h => slot (k-b) (k-a) (sub_le_sub_left h k)
  | obs a => sec (k-a)

theorem rev_le (k : P) : Antitone (rev k) := by
  rintro (_|_|_) (_|_|_) h
  all_goals try exact False.elim h
  all_goals simp at h
  all_goals try exact sub_le_sub_left h k
  all_goals try exact True.intro
  exact ⟨sub_le_sub_left h.2 k, sub_le_sub_left h.1 k⟩

@[simp] theorem rev_rev (k : P) (x) : rev k (rev k x) = x := by cases x <;> simp [rev]

end Arc

/-- Reflect an arced system in `p ↦ k - p`. -/
def dual (k : P) (V : Arc P ⥤ C) : Arc P ⥤ Cᵒᵖ where
  obj x := Opposite.op (V.obj (Arc.rev k x))
  map f := (V.go (rev_le _ f.le)).op
  map_id _ := by simp
  map_comp _ _ := by rw [← op_comp, V.go_go]

end

variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : W}
  {k a b c d : P}
  {V F : Arc P ⥤ C}

theorem Arced.dual {C : Type*} [Category* C] [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : W} {k : P} {V : Arc P ⥤ C}
    (hV : Arced o V) (w : mass k = 0) :
    Arced (-o) (dual k V) where
  null b a := by
    change (V.go (sec_le_obs _ _)).op = _
    rw [hV.null]; rfl
  slot_zero {a b} h z := (hV.slot_zero (sub_le_sub_left h k)
    (by rw [show k-a-(k-b) = b-a by abel, z])).op
  excision t := by
    change IsIso (V.go (t.reflect k).shift).op
    have := hV.excision (t.reflect k)
    infer_instance
  crit_eval {a b} h z := by
    change IsIso (V.go (connLE (sub_le_sub_left h k))).op
    have := hV.crit_conn (sub_le_sub_left h k) (by
      rw [show k-a-(k-b) = b-a by abel,z,map_sub,w,
        show 0 - mass b + o = -(mass b + -o) by abel,negPart_neg])
    infer_instance
  crit_conn {a b} h z := by
    change IsIso (V.go (evalLE (sub_le_sub_left h k))).op
    have := hV.crit_eval (sub_le_sub_left h k) (by
      rw [show k-a-(k-b) = b-a by abel,z,map_sub,w,
        show 0 - mass a + o = -(mass a + -o) by abel,posPart_neg])
    infer_instance
  ses_slot h g := (hV.ses_slot (sub_le_sub_left g k) (sub_le_sub_left h k)).op

/-!
For normalization on infinitely many passive axes we use a critical
square fixed by the reflection (with the vertices interchanged).
This will allow representing a simultaneous obstruction with no change
of the object on those axes. Moreover dualizing twice, or varying on
other axes, coherently respects that normalization.
-/

/-- In this square, the path `sec d → [c,d] ← [a,b] → obs a`
is identity (used when critical). -/
def Linked (t : Tile a b c d) (V : Arc P ⥤ C) : Prop :=
  ∃ e : V.obj (obs a) = V.obj (sec d),
    V.go t.shift = V.go (connLE t.ab) ≫ eqToHom e ≫ V.go (evalLE t.cd)

namespace Linked

variable {t : Tile a b c d}

theorem post {C : Type*} [Category* C] [Preadditive C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {a b c d : P} {V : Arc P ⥤ C} {t : Tile a b c d}
    {D : Type*} [Category* D] (h : Linked t V) (G : C ⥤ D) :
    Linked t (V ⋙ G) := by
  obtain ⟨e,w⟩ := h
  refine ⟨congrArg G.obj e,?_⟩
  change G.map (V.go _) = _
  rw [w,G.map_comp,G.map_comp,eqToHom_map]
  rfl

theorem dual_of_reflect {C : Type*} [Category* C] [Preadditive C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {k a b c d : P} {V : Arc P ⥤ C} {t : Tile a b c d}
    (h : Linked (t.reflect k) V) : Linked t (dual k V) := by
  obtain ⟨e,w⟩ := h
  refine ⟨congrArg Opposite.op e.symm,?_⟩
  change (V.go (t.reflect k).shift).op = _
  rw [w,op_comp,op_comp,eqToHom_op,Category.assoc]
  rfl

/-- A path-fixed identification is respected by morphisms. -/
theorem natural (hV : Linked t V) (hF : Linked t F)
    (v : Arced o V) (f : Arced o F)
    (b₀ : mass b + o = 0) (c₀ : mass c + o = 0) (α : V ⟶ F) :
    Same (α.app (obs a)) (α.app (sec d)) := by
  obtain ⟨e,k⟩ := hV
  obtain ⟨e',k'⟩ := hF
  apply Same.mk e e'
  have := v.conn_iso t.ab b₀
  have := f.eval_iso t.cd c₀
  rw [← cancel_mono (F.go (evalLE t.cd)), ← cancel_epi (V.go (connLE t.ab))]
  have q := α.go_naturality t.shift
  rw [k,k'] at q
  simpa [α.go_naturality_assoc,α.go_naturality] using q.symm

end Linked

/-- Linkedness in a calibrated system if the critical square lines up
with the chosen representatives. -/
theorem Calibrated.linked {C : Type*} [Category* C] [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : W} {a b c d : P} {V : Arc P ⥤ C}
    {z : Zoom P o} (hV : Calibrated z V) (t : Tile a b c d)
    (et : z.top a = b)
    (ec : (z.atSlot t.ab).c = c) (ed : (z.atSlot t.ab).d = d) (es : (z.atSlot t.ab).s = d) :
    Linked t V := by
  subst b
  change (z.atSlot (z.le_top a)).c = c at ec
  change (z.atSlot (z.le_top a)).d = d at ed
  change (z.atSlot (z.le_top a)).s = d at es
  subst c
  subst ed
  obtain ⟨e,he⟩ := hV.slot_eq t.ab
  obtain ⟨j,hj⟩ := hV.obs_eq a
  refine ⟨j.symm.trans (e.trans (congrArg (fun x => V.obj (sec x)) es)),?_⟩
  rw [he,hj]
  have same := Same.go V (congrArg sec es) rfl (z.atSlot t.ab).arrow (evalLE t.cd)
  rw [same.conj,eqToHom_refl,Category.comp_id,eqToHom_trans_assoc,eqToHom_trans_assoc]

/-- A reflecting center for a zoom at offset zero,
keeping the reference pole passive. -/
structure Center (d : P) (z : Zoom P (0 : W)) where
  k : P
  mass_k : mass k = 0
  b : P
  c : P
  mass_b : mass b = 0
  mass_c : mass c = 0
  tile : Tile (k-d) b c d
  et : z.top (k-d) = b
  ec : (z.atSlot tile.ab).c = c
  ed : (z.atSlot tile.ab).d = d
  es : (z.atSlot tile.ab).s = d

namespace Center
variable {z : Zoom P (0 : W)} (L : Center d z)

theorem linked (hV : Calibrated z V) : Linked L.tile V :=
  hV.linked L.tile L.et L.ec L.ed L.es

theorem rep_obs {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {d : P} {z : Zoom P (0 : W)} (L : Center d z)
    : z.rep (obs (L.k-d)) = d := by
  exact (congrArg z.rep (Arc.slot_eq (h := z.le_top _) (g := L.tile.ab) rfl L.et)).trans L.es

theorem linked_dual {C : Type*} [Category* C] [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {d : P} {V : Arc P ⥤ C} {z : Zoom P (0 : W)} (L : Center d z)
    (h : Linked L.tile V) : Linked L.tile (dual L.k V) := by
  apply Linked.dual_of_reflect
  have g : L.b + L.c = L.k := by simpa using L.tile.sum.symm
  have t := L.tile.reflect L.k
  show Linked t V
  revert t
  rw [sub_sub_cancel, show L.k - L.b = L.c from by rw [← g]; abel,
    show L.k - L.c = L.b from by rw [← g]; abel]
  intro; exact h

end Center

theorem Pad.exists_center (f : Pad P) (hf : ∀ p, 0 ≤ p → f.fill p 0 = 0) (w : 0 ≤ mass d) :
    Nonempty (Center d (f.zoom (0 : W))) := by
  let x := f.fill 0 (mass d)
  let u := f.fill x (mass d)
  have x0 := (f.off (le_refl 0) w).right
  have mx : mass x = mass d := f.exact_mass le_rfl w
  have mu : mass u = mass d := f.exact_mass x0 w
  let k := (d - x) + (d - u)
  have mk : mass k = 0 := by simp [k,mx,mu]
  let a := k - d
  let b := a + x
  have dif : b - a = x := by simp [b]
  have ma : mass a = - mass d := by rw [map_sub,mk,zero_sub]
  have neg : (mass a + 0)⁻ = mass d := by rw [add_zero,ma,negPart_neg,posPart_eq_self.mpr w]
  have pos : (mass a + 0)⁺ = 0 := by rw [add_zero,ma,posPart_neg,negPart_eq_zero.mpr w]
  have ed : b + u = d := by unfold b a k; abel
  have tile : Tile a b (a+u) d := by
    have t : Off (b - a) u := dif.symm ▸ f.off x0 w
    convert t.tile_add using 1
    exact ed.symm
  refine ⟨⟨k,mk,b,a+u,by rw [map_add,ma,mx]; simp, by rw [map_add,ma,mu]; simp,
    tile, ?_, ?_, ?_, ?_⟩⟩
  · change a + f.fill 0 (mass a + 0)⁻ = _
    rw [neg]
  · change a + f.fill (b-a) (mass a + 0)⁻ = _
    rw [neg,dif]
  · change b + f.fill (b-a) (mass a + 0)⁻ = _
    rw [neg,dif]
    exact ed
  · change b + f.fill (b-a) (mass a + 0)⁻ - f.fill (b-a) (mass a + 0)⁺ = _
    rw [neg,dif,pos,hf x x0,sub_zero]
    exact ed

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
