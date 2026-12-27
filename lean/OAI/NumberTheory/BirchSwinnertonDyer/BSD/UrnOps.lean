module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Working with brush lifts

Passage to subpanels, and from a brush lift on gate to
`Station.Has` (when source and target urns belong to the station).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.QSlot.Step
open _root_.CategoryTheory CategoryTheory P2

variable {I T C : Type*} [Finite I] [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F : Sh I T C} {x : T} {ps qs : List (Cut T)}

omit [Abelian C] in
private lemma epiR {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p : X ⟶ Z} (e : IsSplitEpi p) (eq : f ≫ g = p) : IsSplitEpi g :=
  .mk' ⟨section_ p ≫ f, by rw [Category.assoc, eq, IsSplitEpi.id]⟩

lemma arrow_res_epi (h : Step F x ps x qs)
    (e : IsSplitEpi ((Γmap (π F qs)).app x)) : IsSplitEpi h.arrow := by
  have eq : (Γmap (π F ps)).app x ≫ h.arrow = (Γmap (π F qs)).app x :=
    ((sections I C).map_comp _ _).symm.trans (congrArg (sections I C).map (by simp [h.π_hom]))
  exact epiR e eq

end BSD.SharedCat.QSlot.Step

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short

variable {R : Realization} [R.World]
variable {α β I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I}
    {w v z : α → Wrd I} {P Q : Panel b I}

variable {V : Set I} {f : BrushAll V w v} {d : WashAll V w v}

open Filter

lemma Station.Slot.lse_step_high {S : Station R B (.ord b I)}
    (hx : S.Slot P.cuts w) (hy : S.Slot Q.cuts w) :
    ∀ᶠ x in (Dial.ord b I).rays.high, ∀ s : Step R B x P x Q,
      (hx.seatRig P x).LSE (hy.seatRig Q x) (s.arrow w) := by
  filter_upwards [(S.scan hy.valid).pm.splitEpi_high hy.reg] with x h s
  have := (s.model hy).arrow_res_epi h
  rw [← s.ap hx hy]
  exact @Rig.lse_ap _ _ _ _ _ _ _ _ _ _ this

namespace Scan
variable {X Y : Room R B (.ord b I)}
variable {X' Y' : ∀ s : Sonde R b B, s.Room}
variable (S : Scan (.ord b I) X X') (H : Scan (.ord b I) Y Y')

lemma lift_zero (g : Arrow (.ord b I) X' Y' 0)
    (h : ∀ᶠ x in (Dial.ord b I).rays.high,
      (S.rig x).Lift (H.rig x) (g.app x x (add_zero x).le)) :
    S.Lift H g := by
  refine S.lift_high H g (h.mono fun x hk => ?_)
  rw [← g.post (add_zero x).le (add_zero x).ge]
  exact hk.comp (H.lift_up _)

end Scan

omit [Finite I] [LinearOrder I] in
private lemma brush_cost : ∀ i, (f i).op.cost ≤ (Dial.ord b I).eval i 0 :=
  fun _ => by simp [Brush.cost]

namespace Urn

variable {u : Urn R b B w} {t : Urn R b B v} {hp : P.Safe}

lemma Paints.of_high (a : OpenOn R B P V)
    (h : ∀ᶠ x in (Dial.ord b I).rays.high,
      (u.rig hp x).Lift (t.rig hp x) (a.arrow f x)) :
    u.Paints t hp f := by
  refine ⟨a, ?_⟩
  cases P with | mk ps =>
  let g := Station.evalArrow R B ps (fun i => (f i).op) brush_cost
  have l := (u.panel hp).lift_zero (t.panel hp) g h
  exact fun x => l.app x x (add_zero x).le

lemma Tints.of_high (a : OpenOn R B P V)
    (h : ∀ᶠ x in (Dial.ord b I).rays.high,
      (u.rig hp x).LIso (t.rig hp x) (a.iso d x)) :
    u.Tints t hp d :=
  .of_both (.of_high a (h.mono fun _ g => g.hom)) (.of_high a (h.mono fun _ g => g.inv))

lemma Paints.restrict (hf : u.Paints t hp f) (hq : Q.Safe)
    (h : ∀ p ∈ P.cuts, ∃ q ∈ Q.cuts, q ≤ p) :
    u.Paints t hq f := by
  have s (x) : Step R B x P x Q :=
    .stamp ⟨le_rfl, by simp only [sub_self, add_zero]; exact h⟩
  apply of_high (hf.active.res (s 0))
  filter_upwards [(u.slot hp).lse_step_high (u.slot hq)] with x k
  apply (k (s x)).lift_of_comp
  rw [hf.active.step]
  exact (hf.run x).comp (t.step hp hq _)

lemma Paints.enlarge (hf : u.Paints t hp f) (hq : Q.Safe) (h : P.cuts ⊆ Q.cuts) :
    u.Paints t hq f :=
  hf.restrict hq (fun _ g => ⟨_,h g,le_rfl⟩)

lemma Paints.on (hf : u.Paints t Panel.safe_nil f) (hq : Q.Safe) :
    u.Paints t hq f :=
  hf.enlarge hq (by simp)

lemma Tints.restrict (hf : u.Tints t hp d) (hq : Q.Safe)
    (h : ∀ p ∈ P.cuts, ∃ q ∈ Q.cuts, q ≤ p) :
    u.Tints t hq d :=
  .of_both (hf.hom.restrict hq h) (hf.inv.restrict hq h)

lemma Tints.enlarge (hf : u.Tints t hp d) (hq : Q.Safe) (h : P.cuts ⊆ Q.cuts) :
    u.Tints t hq d :=
  hf.restrict hq (fun _ g => ⟨_,h g,le_rfl⟩)

lemma Tints.on (hf : u.Tints t Panel.safe_nil d) (hq : Q.Safe) :
    u.Tints t hq d :=
  hf.enlarge hq (by simp)

end Urn

namespace Station

/-- Given a Brush at a gate (key duration actual!), get Has from a seat-wise
lifting proof (e.g., `Urn.Paints.run`). -/
lemma has_painted {S : Station R B (.ord b I)} (k : Gate b I)
    (cuts : P.cuts = k.cuts (.ord b I))
    (hx : S.Slot P.cuts w) (hy : S.Slot P.cuts v)
    (sg : ∀ i, (f i).op.Single (k.key i))
    (a : OpenOn R B P V)
    (h : ∀ x, (hx.seatRig P x).Lift (hy.seatRig P x) (a.arrow f x)) :
    S.Has (k.cuts (.ord b I)) 0 (fun i => (f i).op) := by
  rw [← cuts]
  refine ⟨hx, hy, brush_cost, fun s => ?_, ?_⟩
  · rw [cuts]
    exact (sg _).admits_gate s _ (f _).avail
  · cases P with | mk ps =>
    exact hx.scan.lift_zero hy.scan (evalArrow R B ps _ brush_cost) (.of_forall h)

end Station
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
