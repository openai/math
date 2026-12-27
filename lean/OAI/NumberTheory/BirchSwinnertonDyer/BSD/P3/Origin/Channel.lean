module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Azimuth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Stereo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Opening both windows

This is where the compatibility with polynomials in the keys occurs.
On a doubly pinned slot we need both the unary action from the first
axis and the Witt action from the pinned seat. For the latter, descend
the passive seat formula (eye_witt) through the slot, using high widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}

attribute [local irreducible] QSlot

section
variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {F : A ⥤ C} {P : C ⥤ D} {H : A ⥤ D} (e : F ⋙ P ≅ H)
    {x x' : A} {y y' : C} {z z' : D}

abbrev span (a : F.obj x ≅ y) (b : H.obj x ⟶ z) : P.obj y ⟶ z :=
  P.map a.inv ≫ e.hom.app x ≫ b

theorem span_square {a : F.obj x ≅ y} {b : H.obj x ⟶ z}
    {a' : F.obj x' ≅ y'} {b' : H.obj x' ⟶ z'}
    {i : x ⟶ x'} {j : y ⟶ y'} {k : z ⟶ z'}
    (l : F.map i ≫ a'.hom = a.hom ≫ j)
    (r : H.map i ≫ b' = b ≫ k) :
    P.map j ≫ span e a' b' = span e a b ≫ k := by
  refine chain_three ?_ (e.hom.naturality i) r
  change P.map j ≫ P.map a'.inv = P.map a.inv ≫ P.map (F.map i)
  rw [← P.map_comp, ← P.map_comp]
  congr 1
  rw [← cancel_epi a.hom, ← Category.assoc, ← l, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

end

variable {R : Realization} [R.World] {z : ℝ} (M : Refinement R z p p)
  (n : ℕ) (B : AxBlock (Axis z) Unit)
  {b : ℝ} {U : Plain Unit}
local notation "P" => peer M n B
local notation "F" => Obj.change (M.agreeOver n B)
local notation "S" => M.agreeTxn n B
local notation "W" => R.framem (p.val ^ n)

local notation "Y" => refined M n B
local notation "X" => wall R p n B.booth
local notation "H" => reach R p n B

variable (b)

theorem descends₁ : (S).Descends [W₀ p b] [W₁ p b] := by
  have ho := (W).isPMat B.ord
  have hy := (M.fplus n).isPMat B
  refine (S).descends (M.sound_agree n B).rays ho.toIsWeak hy.toIsWeak ho.conc_high
    (R.window_regular p _ B.ord _ _) (M.window_regular p n B _ _) ?_
  intro q
  change q ∈ [W₁ p b] ↔ q ∈ [zoomCut p (W₀ p b)]
  rw [zoom_W]

variable (R p) in
theorem descends₂ : (H).Descends [W₀ p b] [W₂ p b] := by
  have ho := (W).isPMat B.ord
  have hx := (W).isPMat B.booth
  refine (H).descends (R.sound_grow (p.val^n) free B.sub_booth).rays ho.toIsWeak hx.toIsWeak ho.conc_high
    (R.window_regular p _ B.ord _ _) (R.window_regular p _ B.booth _ _) ?_
  have e : (Twist.inflateMap R.ref free).cut (W₀ p b) = W₂ p b := by
    apply Subtype.ext
    change (Twist.unary _ _).extend free = _
    rw [Twist.extend_unary]
    rfl
  simp [e]

variable (U)
local notation "enterZ" => enter R p n B.booth b (hang R.ref U)
local notation "enterW" => Wenter R p n B.booth b (hang R.ref U)
local notation "d₂" => descends₂ p R n B b
local notation "d₁" => descends₁ M n B b

def channel :
    (P).obj (G (QSlot Y [W₁ p b]) (zoom p U)) ⟶
      G (chamber R p n B.booth b) (hang R.ref U) :=
  span (hop M n B) (((S).qslot d₁).app U) ((((H).qslot d₂).app U).hom ≫ enterW)

private theorem paste {C : Type*} [Category* C] {x x' y y' z z' : C}
    {i : x ⟶ x'} {j : y ⟶ y'} {k : z ⟶ z'}
    {a : x ⟶ y} {a' : x' ⟶ y'} {b : y ⟶ z} {b' : y' ⟶ z'}
    (l : i ≫ a' = a ≫ j) (r : j ≫ b' = b ≫ k) :
    i ≫ a' ≫ b' = (a ≫ b) ≫ k := by
  rw [← Category.assoc,l,Category.assoc,r,Category.assoc]

theorem channel_π :
    (P).map (gπ Y [W₁ p b] (zoom p U)) ≫ channel M n B b U =
      eye M n B U ≫ enterZ := by
  have r : gπ X [W₂ p b] (hang R.ref U) ≫ enterW =
      (filmπ R p p n B.booth).app (hang R.ref U) ≫ enterZ :=
    (go_π X (fromW R p n B.booth b) _).trans (go_π X (fromZ R p n B.booth b) _).symm
  have k := span_square (hop M n B) ((S).qslot_π d₁ U) (paste ((H).qslot_π d₂ U) r)
  exact k

abbrev routed :=
  ((P).mapEndRingHom _).comp ((sec (zoom p U)).comp (TowerEnd.slot _ (live₁ M n B b)))

theorem channel_keys :
    (M.windowActs n B ()).Rel (wKeys R p n B.booth b)
      (Stereo (routed M n B b U) (sec _) (channel M n B b U)) := by
  intro k
  rw [wKeys,key,WindowActions.map_eval]
  have r := go_op X (fromW R p n B.booth b) (hang R.ref U) (extraW R p n B.booth b)
    ((R.windowActs p n B.booth (some ())).eval k)
  have o := R.window_regular p (p.val^n) B.ord () (dur p b)
  have l := window_live ((W).mat B.ord) p () (dur p b)
  have t := span_square (hop M n B)
    (M.window_agree n B () k o (M.window_regular p n B _ _) l (live₁ M n B b) ((S).natRel_π d₁) U)
    (paste (R.window_grow p n free B.sub_booth () k o (R.window_regular p _ B.booth _ _) l
      (extraW R p n B.booth b) ((H).natRel_π d₂) U) r)
  exact t

section
variable {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D)
    {x y : C} {x' y' : D} {p : x ⟶ y} {q : x' ⟶ y'}
    {i : L.obj x ⟶ x'} {j : L.obj y ⟶ y'} {a : x' ⟶ x'} {b : y' ⟶ y'}

private theorem descend_center [L.PreservesEpimorphisms]
    (e : Epi p)
    (sq : L.map p ≫ j = i ≫ q)
    (c : CatCenter C)
    (l : L.map (c.app x) ≫ i = i ≫ a)
    (r : a ≫ q = q ≫ b) :
    L.map (c.app y) ≫ j = j ≫ b := by
  rw [← cancel_epi (L.map p), ← Category.assoc, ← L.map_comp, c.naturality, L.map_comp,
    Category.assoc, ← Category.assoc (L.map p) j, sq]
  exact paste l r

private theorem across {s : x ⟶ x} {t : y ⟶ y}
    (iso : IsIso i)
    (sq : L.map p ≫ j = i ≫ q)
    (l : L.map s ≫ i = i ≫ a)
    (r : L.map t ≫ j = j ≫ b)
    (k : s ≫ p = p ≫ t) :
    a ≫ q = q ≫ b := by
  rw [← cancel_epi i, ← Category.assoc, ← l, Category.assoc, ← Category.assoc i, ← sq]
  exact paste ((L.map_comp ..).symm.trans ((congrArg L.map k).trans (L.map_comp ..))) r

end

variable {b U} (h : Room b U)
include h

theorem channel_poly (t : Poly p) :
    (P).map (sh (zoom p U) (TowerEnd.slot _ (live₁ M n B b) (interp M n B () t))) ≫
        channel M n B b U =
      channel M n B b U ≫ sh (hang R.ref U) (duet R p n B.booth b t) := by
  refine eval_stereo (k := (CatCenter.tower _ _).comp (M.kappa n B))
    (k' := (zKeys R p n B.booth b).t) (channel_keys M n B b U) ?_ t
  intro a
  change (P).map ((Γmap (TowerEnd.slot _ (live₁ M n B b)
    (CatCenter.tower _ _ (M.kappa n B a)))).app _) ≫ _ = _
  rw [CatCenter.slot_tower,CatCenter.gamma]
  have k := descend_center P (gπ_ses M n B h le_rfl).epi (channel_π M n B b U)
    _ (eye_witt M n B h.green a) (enter_keys R p n B.booth b (.t a) _)
  exact k

theorem channel_sings {t : Poly p} {g}
    (hg : LiftOp M n B (interp M n B () t) b g) {s} (m : Matches M n B (U := U) g s) :
    Sings R p n B.booth b t s :=
  across P (eye_iso M n B h.green) (channel_π M n B b U)
    m (channel_poly M n B h t) hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
