module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Yard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Panel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slot.SlotRegular

/-!
# The event sheaves

The readout at any fixed refinement lifts to a decomposition of the *sheaf*.
On the pieces, even before measurement, the corresponding seat wedge acts
by zero.

## Splitting

* Lift idempotents uniquely, using localization for the sheaf.
* Split using kernels, so the images are themselves sheaves.
* Then pass along the measurement functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

namespace Track

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Selvage
open scoped Cut RootOrder ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ## Splitting partitions -/

private theorem parts_partition {C : Type*} [Category* C] [Abelian C] {J : Type*} [Fintype J]
    {Y : C} (Q : Partition Y J) :
    ∃ q : Parts (fun j => kernel (𝟙 _ - Q.e j)) Y, ∀ j, q.π j ≫ q.ι j = Q.e j := by
  let ι j := kernel.ι (𝟙 _ - Q.e j)
  have h (j) : ι j ≫ Q.e j = ι j := by
    have e := kernel.condition (𝟙 _ - Q.e j)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at e
    exact e.symm
  let π j := kernel.lift (𝟙 _ - Q.e j) (Q.e j)
    (by rw [Preadditive.comp_sub, Category.comp_id, Q.idem, sub_self])
  have k (j) : π j ≫ ι j = Q.e j := kernel.lift_ι ..
  refine ⟨⟨ι, π, ?_, ?_, Finset.univ, by simp_rw [k]; exact Q.full⟩, k⟩
  · intro j
    rw [← cancel_mono (ι j), Category.assoc, k, h, Category.id_comp]
  · intro i j hne
    rw [← cancel_mono (ι j), Category.assoc, k, ← h i,
      Category.assoc, Q.orth hne, comp_zero, zero_comp]

section Local

variable {J T : Type*} [Finite J] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {Y : Sh J T C} {r : RayData J ℝ T} (hY : r.IsSheaf Y)
variable {ι : Type*} [Fintype ι]
include hY

private theorem parts_lift (Q : Partition (Γ Y) ι) :
    ∃ (W : ι → Sh J T C) (parts : Parts W Y),
      (∀ i, r.IsSheaf (W i)) ∧
      ∀ i, Γmap (parts.π i ≫ parts.ι i) = Q.e i := by
  let q : Partition Y ι :=
    { e i := hY.lift hY (Q.e i)
      idem i := hY.ext hY (by simp [Q.idem])
      orth e := hY.ext hY (by simp [Q.orth e])
      full := hY.ext hY (by
        rw [Γmap_id]
        calc
          _ = ∑ i, Γmap (hY.lift hY (Q.e i)) := (sectionsFunctor J T C).map_sum
            (fun i => hY.lift hY (Q.e i)) Finset.univ
          _ = _ := by simp only [hY.Γmap_lift, Q.full]) }
  obtain ⟨p,hp⟩ := parts_partition q
  refine ⟨_, p, fun i => hY.kernel hY _, fun i => ?_⟩
  rw [hp]
  exact hY.Γmap_lift hY _

private theorem parts_events (Q : ∀ t, Partition ((Γ Y).obj t) ι)
    (nat : ∀ {t u} (f : t ⟶ u) (i : ι),
      (Q t).e i ≫ (Γ Y).map f = (Γ Y).map f ≫ (Q u).e i)
    (w : ι → Cut T)
    (kill : ∀ t i, QSlot.inc (Γ Y) (w i) t ≫ (Q t).e i = 0) :
    ∃ (W : ι → Sh J T C) (parts : Parts W Y),
      (∀ i, QSlot.Killed (W i) (w i)) ∧
      ∀ i t, (Γmap (parts.π i ≫ parts.ι i)).app t = (Q t).e i := by
  let q : Partition (Γ Y) ι :=
    { e i :=
      { app t := (Q t).e i
        naturality _ _ f := (nat f i).symm }
      idem i := by ext t; exact (Q t).idem _
      orth h := by ext t; exact (Q t).orth h
      full := by ext t; rw [NatTrans.app_sum]; exact (Q t).full }
  obtain ⟨W,p,hW,hp⟩ := parts_lift hY q
  have read (i) (t) : (Γmap (p.π i ≫ p.ι i)).app t = (Q t).e i := by
    rw [hp]
  refine ⟨_, p, ?_, read⟩
  intro i
  rw [(hW i).killed_iff]
  intro t
  let v : Retract (Γ (W i)) (Γ Y) :=
    ⟨Γmap (p.ι i), Γmap (p.π i), by rw [← Γmap_comp, p.ι_π, Γmap_id]⟩
  have hv : (Q t).e i = v.r.app t ≫ v.i.app t := by
    rw [← read, Γmap_comp]
    rfl
  clear_value v
  rw [← cancel_epi (v.r.app (t - (w i).val)), ← cancel_mono (v.i.app t), comp_zero, zero_comp]
  unfold QSlot.inc
  rw [← v.r.naturality, Category.assoc, ← hv]
  exact kill t i

end Local

/-! ## Transport to the measured sheaf and screen readout -/

private theorem parts_move {C : Type*} [Category* C] [Preadditive C] {J : Type*}
    {W : J → C} {X Y : C} (parts : Parts W Y) (e : X ≅ Y) :
    ∃ q : Parts W X, ∀ j,
      q.π j ≫ q.ι j = e.hom ≫ parts.π j ≫ parts.ι j ≫ e.inv := by
  let q : Parts W X :=
    { π j := e.hom ≫ parts.π j
      ι j := parts.ι j ≫ e.inv
      ι_π _ := by simp
      ι_π_ne h := by simp [parts.ι_π_ne h]
      sum_id := by
        obtain ⟨s,hs⟩ := parts.sum_id
        refine ⟨s, ?_⟩
        simp only [Category.assoc, ← Preadditive.comp_sum]
        simp_rw [← Category.assoc, ← Preadditive.sum_comp, hs]
        simp }
  exact ⟨q, fun j => Category.assoc ..⟩

namespace Stage
variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}

variable (h : Stage b X r c P a)
include h
variable (F : Reel p b X)

theorem events (n : ℕ) :
    ∃ (E : PhaseBlock p n → Sh (Option I) (Root I) A),
      Nonempty (Parts E (yard b p X P)) ∧
      (∀ B, QSlot.Killed (E B) (wedge b B)) ∧
      Nonempty (Panel (h.tray F).E E) := by
  obtain ⟨W,q,k,read⟩ := parts_events (h.sh.qslot [seat p b]) (fun D => F.read D n)
    (fun f B => F.natural f B) (wedge b) (fun D B => F.wedge_zero D B)
  let E B := (Sh.push P).obj (W B)
  let parts : Parts E (yard b p X P) := q.map (Sh.push P)
  refine ⟨E, ⟨parts⟩, fun B => ?_, ?_⟩
  · exact (k B).map ((Functor.whiskeringRight _ _ _).obj P)
  obtain ⟨g,hg⟩ := parts_move (parts.map (sectionsFunctor _ _ _))
    (Sh.Γpush P (QSlot X [seat p b]))
  refine ⟨⟨g, ?_⟩⟩
  intro D B
  have e : g.π B ≫ g.ι B = Functor.whiskerRight (Γmap (q.π B ≫ q.ι B)) P := by
    rw [hg]
    change _ ≫ Γmap ((Sh.push P).map (q.π B)) ≫ Γmap ((Sh.push P).map (q.ι B)) ≫ _ = _
    rw [← Category.assoc (Γmap _), ← Γmap_comp, ← Functor.map_comp,
      ← Category.assoc, ← Sh.Γpush_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (NatTrans.congr_app e D).trans (congrArg P.map (read B D))

/-- Event sheaves at all depths, with wedge guards on every slot. -/
theorem supply :
    ∃ E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A,
      (∀ n, Nonempty (Panel (h.tray F).E (@E n))) ∧
      (∀ {n} (B : PhaseBlock p n), Nonempty (Retract (E B) (yard b p X P))) ∧
      ∀ {n} (B : PhaseBlock p n) ps, IsGuard (RΓ (E B)) ps (wedge b B) := by
  choose E parts k pnl using h.events F
  refine ⟨@E, pnl, fun {n} B => ?_, fun {n} B ps d i => ?_⟩
  · obtain ⟨q⟩ := parts n
    exact ⟨⟨q.ι B, q.π B, q.ι_π B⟩⟩
  · have ks := Slot.killed_slot _ ps _ (Slot.killed_global _ _ (k n B))
    exact (ks.map (HomologicalComplex.homologyFunctor _ _ i)).eq_zero _ le_rfl

end Stage
end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
