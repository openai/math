module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Flip
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

/-! Realizing all address swaps preserving base. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

namespace FlipBuild
open Arr

variable (τ : α → α) (inv : Function.Involutive τ) (same : ∀ i, base (τ i) = base i)

def route (s : Finset α) : W.C.Back.Arr :=
  s.ten fun i => D.enter (τ i) ⊚ (D.enter i).inv

def lift (e : Chart W α) : Chart W α :=
  ⟨e.supp.image τ, route D τ e.supp ⊚ e.arr⟩

theorem single (i : α) : route D τ {i} = D.enter (τ i) ⊚ (D.enter i).inv :=
  Finset.ten_singleton ..

theorem empty : route D τ ∅ = 1 := Finset.ten_empty _

include same

theorem single_on (i : α) :
    route D τ {i} :ₒ (D.box {i}).back ⟶ (D.box {τ i}).back := by
  rw [single]
  have := D.enter_on i
  have h := D.enter_on (τ i)
  rw [same] at h
  wt

include inv

theorem union {s t} (dj : Disjoint s t) : route D τ (s ∪ t) = route D τ s * route D τ t := by
  refine Finset.ten_union dj ?_
  intro i _ j _ n
  change Commute (D.enter (τ i) ⊚ (D.enter i).inv) (D.enter (τ j) ⊚ (D.enter j).inv)
  rw [← single, ← single]
  have a := single_on D τ same i
  have b := single_on D τ same j
  apply commute_of_apart
  · rw [a.src, b.src]
    exact (D.apart (by simpa)).back
  · rw [a.tgt, b.tgt]
    exact (D.apart (by simpa using inv.injective.ne n)).back

omit inv same [BackAPI] in
theorem ind {p : Finset α → Prop} (empty : p ∅) (single : ∀ i, p {i})
    (union : ∀ s t, Disjoint s t → p s → p t → p (s ∪ t)) (s : Finset α) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | @insert i s hi ih =>
    rw [Finset.insert_eq]
    exact union _ _ (by simpa) (single _) ih

theorem on (s : Finset α) :
    route D τ s :ₒ (D.box s).back ⟶ (D.box (s.image τ)).back := by
  induction s using ind with
  | empty => rw [empty, Finset.image_empty, D.empty]; wt
  | single i => rw [Finset.image_singleton]; exact single_on D τ same i
  | union s t dj hs ht =>
    rw [union D τ inv same dj, Finset.image_union, D.union dj,
      D.union ((Finset.disjoint_image inv.injective).mpr dj)]
    wt

omit inv in
theorem iso (s) : (route D τ s).Iso := by
  refine Finset.ten_induction Iso (fun _ _ => Iso.mul) (by wt) ?_
  intro i _
  have := D.enter_on i
  have h := D.enter_on (τ i)
  rw [same] at h
  have := D.enter_iso i
  have := D.enter_iso (τ i)
  wt

theorem twice (s) :
    route D τ (s.image τ) ⊚ route D τ s = (D.box s).back.id := by
  induction s using ind with
  | empty =>
    rwₒ [Finset.image_empty, empty, D.empty, Ob.back_one, ← Ob.id_one, id_comp]
  | single i =>
    have := D.enter_on i
    have h := D.enter_on (τ i)
    rw [same] at h
    rwₒ [Finset.image_singleton, single, single, inv, comp_assoc,
      ← comp_assoc (D.enter (τ i)).inv, (D.enter_iso _).inv_comp, id_comp,
      (D.enter_iso _).comp_inv, this.tgt]
  | union s t dj hs ht =>
    have := on D τ inv same s
    have := on D τ inv same t
    have := on D τ inv same (s.image τ)
    have := on D τ inv same (t.image τ)
    rwₒ [Finset.image_union, union D τ inv same dj,
      union D τ inv same ((Finset.disjoint_image inv.injective).mpr dj),
      ← comp_mul_comp, hs, ht, D.union dj, Ob.back_mul, Ob.id_mul]

variable {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}

theorem loc (he : D.Loc s A e) : D.Loc (s.image τ) A (lift D τ e) := by
  have := on D τ inv same s
  have := iso D τ same s
  rw [lift, he.supp]
  exact ⟨rfl, by dsimp only; wt, by dsimp only; wt⟩

theorem mul (he : D.Loc s A e) (hd : D.Loc t B d) (dj : Disjoint s t) :
    lift D τ (e * d) = lift D τ e * lift D τ d := by
  have := on D τ inv same s
  have := on D τ inv same t
  refine Chart.ext (Finset.image_union ..) ?_
  dsimp only [Chart.arr_mul, lift]
  rwₒ [Chart.supp_mul, he.supp, hd.supp, union D τ inv same dj, comp_mul_comp]

omit same [BackAPI] in
theorem image₂ (s : Finset α) : (s.image τ).image τ = s := by
  simp [Finset.image_image, inv.comp_self]

end FlipBuild

open FlipBuild Arr in
public theorem flip_exists (τ : α → α) (inv : Function.Involutive τ)
    (same : ∀ i, base (τ i) = base i) : Nonempty (D.Flip τ) := by
  have pre (e u) : lift D τ (e.pre u) = (lift D τ e).pre u :=
    Chart.ext rfl (comp_assoc ..).symm
  obtain ⟨r, hr⟩ := D.realize ∅ (Finset.image τ) (lift D τ) (fun _ => loc D τ inv same)
    pre (fun _ he hd dj => ⟨(Finset.disjoint_image inv.injective).mpr dj,
      _, loc D τ inv same hd, mul D τ inv same he hd dj⟩)
    (fun t _ => ⟨_, Finset.empty_subset _, image₂ τ inv t⟩)
  refine ⟨⟨_, _, inv, loc D τ inv same, pre, mul D τ inv same,
    ?_, ?_, hr (Finset.empty_subset _)⟩⟩
  · intro s A e he
    refine Chart.ext (image₂ τ inv _) ?_
    dsimp only [lift]
    rwₒ [← comp_assoc, twice D τ inv same, id_comp]
  · intro i
    refine Chart.ext (Finset.image_singleton ..) ?_
    have := D.enter_on i
    have h := D.enter_on (τ i)
    rw [same] at h
    dsimp only [port, lift]
    rwₒ [single, comp_assoc, (D.enter_iso _).inv_comp, comp_id]

end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
