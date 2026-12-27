module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Zest.Atrium
open P2 SharedCat Bead
open scoped Cut

noncomputable section

open Preadditive

/--
The ambient wide chain `H(-1) → L → H → L(+)`.
Quotient by bottom widths gives `qL qH qR`.
-/
lemma intermediate {P : Type*} [Category* P] [Preadditive P]
    {B L H R l h r : Obj P}
    (a : B ⟶ L) (b : L ⟶ H) (c : H ⟶ R)
    (qL : L ⟶ l) (qH : H ⟶ h) (qR : R ⟶ r)
    (F : l ⟶ h) (G : h ⟶ r)
    (ab : IsSES (a ≫ b) qH)
    (bc : IsSES (b ≫ c) qR)
    (cm : Mono c)
    (ep : Epi qL)
    (up : qL ≫ F = b ≫ qH)
    (down : qH ≫ G = c ≫ qR)
    (pB : (reps P).essImage B)
    (pL : (reps P).essImage L)
    (pH : (reps P).essImage H)
    (pR : (reps P).essImage R) :
    AbsExact F G := by
  constructor
  · rw [← cancel_epi qL, comp_zero, ← Category.assoc, up, Category.assoc,
      down, ← Category.assoc, bc.zero]
  have := ab.mono
  have := bc.mono
  have := ab.epi
  obtain ⟨⟨⟨u, hu⟩⟩⟩ := Obj.splitMono pB pH (a ≫ b)
  obtain ⟨⟨⟨v, hv⟩⟩⟩ := Obj.splitMono pL pR (b ≫ c)
  obtain ⟨⟨⟨t, ht⟩⟩⟩ := Obj.splitMono pH pR c
  -- The retraction c v of b preserves the bottom. Projecting off
  -- that bottom gives an actual map h → L.
  have z : (a ≫ b) ≫ (c ≫ v - u ≫ a) = 0 := by
    rw [comp_sub, ← Category.assoc _ u, hu, Category.id_comp,
      Category.assoc a, ← Category.assoc b, hv, Category.comp_id, sub_self]
  let s := ab.desc _ z
  have hs : qH ≫ s = c ≫ v - u ≫ a := ab.g_desc ..
  -- Complementary path
  have w : (b ≫ c) ≫ (t - v ≫ b) ≫ qH = 0 := by
    rw [← Category.assoc, comp_sub, ← Category.assoc _ v, hv,
      Category.assoc, ht, Category.id_comp, Category.comp_id, sub_self, zero_comp]
  refine ⟨s ≫ qL, bc.desc _ w, ?_⟩
  rw [← cancel_epi qH, Category.comp_id, comp_add]
  rw [← Category.assoc qH G, down, Category.assoc c, bc.g_desc, sub_comp, comp_sub,
    ← Category.assoc c t, ht, Category.id_comp]
  rw [Category.assoc s, up, ← Category.assoc qH s, hs, sub_comp,
    Category.assoc u, ← Category.assoc a, ab.zero, comp_zero, sub_zero,
    Category.assoc, Category.assoc, add_sub_cancel]

open Filter
open scoped NNReal

variable (C : Context) (s : Spec)

@[expose] public section

abbrev room (w : Wrd Unit) := (hub C).XG (.clear _) (fun _ => w)
abbrev bead (w : Wrd Unit) := QSlot (room C w) [hubCut C s]

/-- Widening at ∞. -/
def light (t : ℝ≥0) : Cut (hub C).P :=
  ⟨Ctrl.const _ ((t : ℝ) • Pole.H), fun _ x => mul_nonneg t.2 (Pole.H_nonneg x)⟩

abbrev fee (t) := LegTwist.pinCut () (light C t) (S := (hub C).S) (L := (hub C).L)

/-- Pay for wider width. -/
def expand (t) (d : (hub C).T) := d + (fee C t).val

end

public lemma wide (w : Wrd Unit) (d : (hub C).T) :
    ∀ᶠ t in atTop, Concentrated (room C w) (expand C t d) := by
  let charge := (hub C).margins (hub_valid C w) d.leg () - d.twist.width ()
  obtain ⟨M, hM⟩ := (hub_bounded C).expLin_bound charge.controlled
  filter_upwards [eventually_ge_atTop M.toNNReal] with t ht
  have E : expand C t d = ⟨d.twist + Twist.unary () (light C t).val, d.leg⟩ :=
    LegTwist.ext rfl (add_zero _)
  rw [E]
  apply ((hub C).frameG _ (hub_valid C w) d.leg).toInertia.inZero
  apply (Twist.Null.wideWith_iff _).mpr
  · rintro ⟨⟩
    rw [Twist.width_add, Pi.add_apply, Twist.width_unary_eq, ← sub_le_iff_le_add']
    change charge ≤ mass (light C t).val
    intro i
    change charge i ≤ ((t : ℝ) • Pole.H).width
    rw [Pole.width_smul, Pole.width_H, mul_one]
    exact (le_abs_self _).trans ((hM i).trans (Real.toNNReal_le_iff_le_coe.mp ht))
  · rintro ⟨⟩ ⟨⟩
    rw [SeamTuple.diagonal]
    exact (nulls _).zero_mem

lemma rep (w : Wrd Unit) (d : (hub C).T) :
    ∀ᶠ t in atTop, (reps (hub C).vp).essImage ((Γ (room C w)).obj (expand C t d)) :=
  (wide C w d).mono fun _ => ((hub C).isPMatG _ (hub_valid C w)).repr

lemma reg (w : Wrd Unit) : QSlot.Reg (room C w) (hubCut C s) :=
  (tray_sound C s w 1 0).blank.regular.head

lemma iso {I : Type*} [Finite I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] [Abelian A]
    (X : Sh I T A) (p : Cut T) (h : IsIso (QSlot.increase X p))
    {x y : T} (l : x ≤ y) (e : x = y - p) :
    IsIso ((Γ X).map (homOfLE l)) := by
  subst x
  change IsIso ((sections _ _).map ((QSlot.increase X p).app y))
  infer_instance

@[expose] public section

abbrev go (t) (d) : d ⟶ expand C t d :=
  homOfLE (le_add_of_nonneg_right (fee C t).prop)

end

public theorem pin (t w d) : IsIso ((Γ (bead C s w)).map (go C t d)) := by
  have h := (hub C).unpinned_arch (.clear _) ((hub C).beadFibre (hub_light C) s)
    (light C t) (fun _ x hx => by change (t : ℝ) * Pole.H x = 0; rw [hx, mul_zero])
    (Leg.priced_bounded (hub_bounded C) _ _)
  exact iso _ (fee C t) (h.pin (hub_loose C _) (hub_valid C w) ()) _
    (add_sub_cancel_right ..).symm

attribute [local instance] pin

@[expose] public section

/-- Projection to nominal slot sections via the invertible pin. -/
def readout (t w d) :
    (Γ (room C w)).obj (expand C t d) ⟶ (Γ (bead C s w)).obj d :=
  (Γmap (QSlot.π (room C w) [hubCut C s])).app _ ≫ inv ((Γ (bead C s w)).map (go C t d))

end

lemma ses (w) {d e} (h : d ≤ e) (u : d = e - (hubCut C s).val) :
    ∀ᶠ t in atTop, IsSES
      ((Γ (room C w)).map (homOfLE (show expand C t d ≤ expand C t e from add_le_add_left h _)))
      (readout C s t w e) := by
  have m (t) (b) (l : b ≤ expand C t e) (eqn : b = expand C t e - (hubCut C s).val)
      (k : Concentrated (room C w) b) :
      IsSES ((Γ (room C w)).map (homOfLE l)) (readout C s t w e) := by
    subst b
    refine ((reg C s w).ses_sections k).of_iso (.refl _) (.refl _)
      (asIso ((Γ (bead C s w)).map (go C t e))).symm ?_ ?_
    · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    · rw [Iso.refl_hom, Category.id_comp]
      rfl
  exact (wide C w d).mono fun t k => m t _ _ (by unfold expand; rw [u, sub_add_eq_add_sub]) k

public lemma presentation (w d) :
    ∀ᶠ t in atTop,
      (reps (hub C).vp).essImage ((Γ (room C w)).obj (expand C t d)) ∧
      IsSplitEpi (readout C s t w d) ∧
      IsSES
        ((Γ (room C w)).map
          (homOfLE (show expand C t (d - (hubCut C s).val) ≤ expand C t d from
            add_le_add_left (sub_le_self _ (hubCut C s).prop) _)))
        (readout C s t w d) := by
  filter_upwards [rep C w d, ses C s w (sub_le_self d (hubCut C s).prop) rfl] with t r k
  have := k.epi
  exact ⟨r, Obj.splitEpi (tray_represented C s w 1 d) _, k⟩

lemma expand_eq (t) {a x y} (e : x + a = y) :
    expand C t x + a = expand C t y := by
  unfold expand
  rw [add_right_comm, e]

variable {w v : Wrd Unit} {a b x y z : (hub C).T}

/-- Compatibility as in the leg-slot quotient definition. -/
public lemma readout_square (t)
    (f : Sat (room C w) (room C v) a)
    (h : x + a ≤ y) (k : expand C t x + a ≤ expand C t y) :
    readout C s t w x ≫ (f.qslot [hubCut C s]).Γ.app x y h =
      f.Γ.app _ _ k ≫ readout C s t v y := by
  let F : Sat (Γ (bead C s w)) (Γ (bead C s v)) a :=
    (f.qslot [hubCut C s]).Γ
  have u : F.app x y h ≫ (Γ (bead C s v)).map (go C t y) =
           (Γ (bead C s w)).map (go C t x) ≫ F.app _ _ k := by
    rw [F.post, F.pre]
  change _ ≫ F.app x y h = _
  unfold readout
  rw [← Category.assoc (f.Γ.app ..), IsIso.eq_comp_inv, Category.assoc,
    u, Category.assoc, IsIso.inv_hom_id_assoc]
  have M := congrArg (sections _ _).map (f.π_qslot [hubCut C s] _ _ k)
  rw [Functor.map_comp, Functor.map_comp] at M
  exact M

public theorem in_interval
    {f : Sat (room C w) (room C v) a}
    {g : Sat (room C v) (room C w) b}
    (h : f.InvertedBy g)
    (cost : a + b = (hubCut C s).val)
    (xy : x + a = y)
    (yz : y + b = z) :
    AbsExact
      ((f.qslot [hubCut C s]).Γ.app x y xy.le)
      ((g.qslot [hubCut C s]).Γ.app y z yz.le) := by
  let y₀ := y - (hubCut C s).val
  have begin : y₀ + b = x := by
    unfold y₀; rw [← cost, ← sub_sub, sub_add_cancel, ← xy, add_sub_cancel_right]
  have x₀ : x = z - (hubCut C s).val := by
    rw [eq_sub_iff_add_eq, ← cost, ← add_assoc, xy, yz]
  obtain ⟨t, ⟨rB, _⟩, ⟨rL, ep, _⟩, ⟨rH, _, ab⟩, rR, bc⟩ :=
    ((presentation C s v y₀).and
      ((presentation C s w x).and
        ((presentation C s v y).and
          ((rep C w z).and
            (ses C s w (h.le xy.le yz.le) x₀))))).exists
  have i : f.Γ.InvertedBy g.Γ := h.map _
  refine intermediate
    (g.Γ.app _ _ (expand_eq C t begin).le)
    (f.Γ.app _ _ (expand_eq C t xy).le)
    (g.Γ.app _ _ (expand_eq C t yz).le)
    _ _ _ _ _ ?_ ?_ ?_ ?_
    (readout_square C s t f _ _) (readout_square C s t g _ _) rB rL rH rR
  · rw [i.right_app]
    exact ab
  · rw [i.left_app]
    exact bc
  · have ec : i.symm.cost = hubCut C s := Subtype.ext ((add_comm ..).trans cost)
    exact i.symm.mono_app (ec.symm ▸ (reg C s v).sections)
      _ (expand_eq C t yz).ge
  · infer_instance

end
end BSD.P4.Zest.Atrium

end OAI.NumberTheory.BirchSwinnertonDyer
