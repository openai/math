module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Place
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Erode
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street

/-!
# Film: slicing and padding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_bot map_top map_inf map_sup
open _root_.Topology TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {ι I J : Type} [Fintype I] [Fintype J]

namespace Film

variable {U : UFrame ι} {T : ι → Tray K I} {T' : ι → Tray K J} {w u : Shape I} {v : Shape J}
  {R : ∀ n, Rack (T n) w} {R₀ : ∀ n, Rack (T n) u} {R' : ∀ n, Rack (T' n) v}

section Slice
variable (X₀ : Film U R₀) (X : Film U R) {D : u.Slice w}
  (p : ∀ n, (R₀ n).Erosion (R n) D)

def cutLift : X₀.toRoll.Lift X.toRoll where
  f n := (p n).lift
  scale := 1
  comm n x y := by
    rw [one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, (p n).gap_lift]

def slice : LatticeHom X₀.L X.L := (X₀.cutLift X p).lift

lemma slice_cls (x) :
    X₀.slice X p (X₀.cls x) = X.cls (fun n => (p n).lift (x n)) :=
  (X₀.cutLift X p).lift_cls x

lemma fits : X.frame.Fits X₀.frame D (X₀.slice X p) where
  gap_lift x y := ((X₀.cutLift X p).gaps ..).trans (one_mul _)
  bot := by
    change X₀.slice _ _ (⊥ : X₀.L) = X.axis ..
    rw [X₀.bot_cls,X₀.slice_cls]
    exact X.cong (.of_forall fun n => (p n).lift_bot)
  top := by
    change X₀.slice _ _ (⊤ : X₀.L) = X.axis ..
    rw [X₀.top_cls,X₀.slice_cls]
    exact X.cong (.of_forall fun n => (p n).lift_top)
  axis i t := by
    change X₀.slice _ _ (X₀.axis _ _) =
      X₀.slice _ _ (⊥ : X₀.L) ⊔ (X.axis _ _ ⊓ X₀.slice _ _ (⊤ : X₀.L))
    rw [axis,axis,X₀.bot_cls,X₀.top_cls,X₀.slice_cls,X₀.slice_cls,X₀.slice_cls,X.inf_cls,X.sup_cls]
    exact X.cong (.of_forall fun n => (p n).axis ..)

lemma slice_spare (c hc i A) :
    X₀.slice X p (X₀.spare c hc i A) =
      X₀.slice X p ⊥ ⊔ (X.spare c hc i A ⊓ X₀.slice X p ⊤) := by
  rw [spare,spare,X₀.bot_cls,X₀.top_cls,X₀.slice_cls,X₀.slice_cls,X₀.slice_cls,X.inf_cls,X.sup_cls]
  exact X.cong (.of_forall fun n => (p n).spare ..)

lemma lifts (d) : End.Lifts (X₀.slice X p) (endOf (X₀.step d)) (endOf (X.step d)) := by
  intro x
  obtain ⟨x,rfl⟩ := X₀.onto x
  change X₀.slice _ _ ((X₀.step _).img _) = _ ⊔ (X.step _).img _
  rw [X₀.img, X₀.bot_cls,X₀.slice_cls,X₀.slice_cls,X₀.slice_cls,X.img,X.sup_cls]
  apply X.cong
  apply Eventually.of_forall
  intro n
  cases d n with
  | some d => exact (p n).img ..
  | none => exact (sup_eq_right.mpr (OrderHomClass.mono _ bot_le)).symm

end Slice

section Pad

variable (X : Film U R) (Y : Film U R') {f : I ↪ J} {a : I → TimeGroup K}
  {r : ∀ n, (T n).Route (T' n) f a}
  (p : ∀ n, (R n).Placement (R' n) (r n))

def padLift : X.toRoll.Lift Y.toRoll where
  f n := (p n).lift.toLatticeHom
  scale := v.vol / w.vol
  comm n x y := by
    change _ * gap ((p n).lift x) ((p n).lift y) = _
    rw [div_mul_eq_mul_div, mul_div_assoc,gap, ← map_inf, sub_div,
      (p n).rk_lift, (p n).rk_lift, ← sub_div, ← gap]
    field_simp [w.vol_pos.ne']

def pad : BoundedLatticeHom X.L Y.L where
  __ := (X.padLift Y p).lift
  map_bot' := by
    change (X.padLift Y p).lift ⊥ = ⊥
    rw [X.bot_cls,Y.bot_cls,Roll.Lift.lift_cls]
    exact Y.cong (.of_forall fun n => map_bot (p n).lift)
  map_top' := by
    change (X.padLift Y p).lift ⊤ = ⊤
    rw [X.top_cls,Y.top_cls,Roll.Lift.lift_cls]
    exact Y.cong (.of_forall fun n => map_top (p n).lift)

lemma pad_cls (x) :
    X.pad Y p (X.cls x) = Y.cls (fun n => (p n).lift (x n)) :=
  (X.padLift Y p).lift_cls x

lemma gap_pad (x y) :
    gap (X.pad Y p x) (X.pad Y p y) = v.vol / w.vol * gap x y :=
  (X.padLift Y p).gaps x y

lemma rank_pad (x) : rk (X.pad Y p x) = v.vol / w.vol * rk x := by
  simpa [gap] using X.gap_pad Y p x ⊥

lemma mono_pad {x y} : X.pad Y p x ≤ X.pad Y p y ↔ x ≤ y := by
  rw [← gap_eq_zero, X.gap_pad, mul_eq_zero]
  simp [(div_pos v.vol_pos w.vol_pos).ne', gap_eq_zero]

lemma pad_axis (i t) : X.pad Y p (X.axis i t) = Y.axis (f i) (scale (a i) * t) := by
  rw [axis,pad_cls]
  exact Y.cong (.of_forall fun n => (p n).axis ..)

variable {d : ∀ n, Option (T n).D} {e : ∀ n, Option (T' n).D}
  (h : ∀ᶠ n in U.f, e n = (d n).map (r n).step)
include h

lemma pad_img (x) :
    X.pad Y p ((X.step d).img x) = (Y.step e).img (X.pad Y p x) := by
  obtain ⟨x,rfl⟩ := X.onto x
  rw [X.img, pad_cls,pad_cls,Y.img]
  apply Y.cong
  filter_upwards [h] with n hn
  rw [hn]
  cases d n with
  | some d => exact (p n).img ..
  | none => rfl

lemma pad_pre (x) :
    X.pad Y p ((X.step d).pre x) = (Y.step e).pre (X.pad Y p x) := by
  have g : End.Lifts (X.pad Y p).toLatticeHom (endOf (X.step d)) (endOf (Y.step e)) := by
    intro z
    change X.pad _ _ ((X.step _).img z) = X.pad Y p ⊥ ⊔ _
    rw [map_bot,bot_sup_eq]
    exact X.pad_img Y p h z
  have z : X.pad Y p ((X.step d).pre x) =
      X.pad Y p ⊤ ⊓ (Y.step e).pre (X.pad Y p x) :=
    g.pre _ (X.gap_pad Y p) x
  rwa [map_top,top_inf_eq] at z

omit h

variable {N : Type} [Fintype N] {V : ι → Tray K N} {v' : Shape N} {g : N ↪ J} {b : N → TimeGroup K}
    {R₂ : ∀ n, Rack (V n) v'}

lemma pad_product (Z : Film U R₂) {t : ∀ n, (V n).Route (T' n) g b}
    (q : ∀ n, (R₂ n).Placement (R' n) (t n))
    (df : Disjoint (Set.range f) (Set.range g))
    (dg : ∀ n, Disjoint (Set.range (r n).g) (Set.range (t n).g)) (x z) :
    rk (X.pad Y p x ⊓ Z.pad Y q z) / v.vol =
      rk x / w.vol * (rk z / v'.vol) := by
  obtain ⟨x,rfl⟩ := X.onto x
  obtain ⟨z,rfl⟩ := Z.onto z
  rw [pad_cls,pad_cls,Y.inf_cls]
  exact tendsto_nhds_unique_of_eventuallyEq (Y.frac _) ((X.frac x).mul (Z.frac z))
    (.of_forall fun n => (p n).product (q n) df (dg n) ..)

end Pad
end Film

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
