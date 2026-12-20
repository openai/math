module
public import OAI.NumberTheory.BSD.C11.Mural.Linearize
public import OAI.NumberTheory.BSD.Cat.CutPi
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-! # Finite products of framed gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

variable {J K : Type} [Finite J] [Finite K]
  {A B : J → C.Obj} {A' B' : K → C.Obj}

namespace Net

omit [Finite ι]
variable (N : ∀ j, Net ι (A j).Cut)

def piCut : Net ι (C.pi A).Cut where
  toFun s := Cut.pi fun j => N j s
  map_bot' := by simp
  map_top' := by simp
  map_inf' _ _ := by simp only [map_inf, Cut.pi_inf]
  map_sup' _ _ := by simp only [map_sup, Cut.pi_sup]

@[simp] theorem piCut_apply (s) : piCut N s = Cut.pi fun j => N j s := rfl
@[simp] theorem piCut_lo (i) : (piCut N).lo i = Cut.pi fun j => (N j).lo i := rfl
@[simp] theorem piCut_hi (i) : (piCut N).hi i = Cut.pi fun j => (N j).hi i := rfl

end Net

theorem diag_piMap {p : ∀ j, K → A j ⟶ₒ A j}
    (hp : ∀ j, Diag (p j)) : Diag (fun k => Hom.piMap fun j => p j k) := by
  let := Fintype.ofFinite K
  apply Diag.of_orth
  · intro i k h
    ext x; funext j
    change (p j i * p j k) (x j) = 0
    rw [(hp j).orth h]; rfl
  · rw [finsum_eq_sum_of_fintype]
    ext x; funext j
    rw [Hom.sum_apply]
    change eval A j (∑ k, Hom.piMap (fun j => p j k) x) = x j
    rw [map_sum]
    simp only [eval_apply, Hom.piMap_apply, ← Hom.sum_apply, (hp j).sum_univ]
    rfl

namespace Mural
variable (m : ∀ j, Mural ι (A j) (B j))

theorem plan_pi :
    Plan (Net.piCut fun j => (m j).net)
      (fun i => Hom.piMap fun j => ((m j).net.hi i).incl)
      (fun i => Hom.piMap fun j => (m j).paint i)
      (fun i => Hom.piMap fun j => (m j).pin i) where
  dom i := by simp [Cut.piMap_range]
  ker i := by
    rw [Cut.piMap_ker, Net.piCut_lo, Cut.piMap_comap_pi]
    simp only [fun j => (m j).plan.ker i]
  diag := diag_piMap fun j => (m j).diag
  range i := by simp [Cut.piMap_range, range_paint, range_pin]

def pi : Mural ι (C.pi A) (C.pi B) := (plan_pi m).build

@[simp] theorem net_pi : (pi m).net = Net.piCut fun j => (m j).net := rfl

@[simp] theorem pin_pi (i) : (pi m).pin i = Hom.piMap fun j => (m j).pin i :=
  congrFun (plan_pi m).pin_build i

@[simp] theorem piece_pi (i) : (pi m).piece i = Cut.pi fun j => (m j).piece i := by
  simp only [← range_pin, pin_pi, Cut.piMap_range]

theorem presents_pi (i) :
    (pi m).Presents i (Hom.piMap fun j => ((m j).net.hi i).incl)
      (Hom.piMap fun j => (m j).paint i) :=
  (plan_pi m).presents i

@[simp] theorem ink_pi (i x y) : (pi m).Ink i x y ↔ ∀ j, (m j).Ink i (x j) (y j) := by
  rw [(presents_pi m i).ink_iff]
  constructor
  · rintro ⟨t,rfl,rfl⟩ j; exact (m j).ink_paint i (t j)
  · intro h
    choose t ht ht' using h
    exact ⟨t,funext ht,funext ht'⟩

@[simp] theorem split_pi (U) : (pi m).Split (Cut.pi U) ↔ ∀ j, (m j).Split (U j) := by
  simp only [Split, pin_pi, Cut.piMap_map_pi, Cut.pi_le_pi]
  exact forall_comm

@[simp] theorem apply_pi (i U) :
    (pi m).apply i (Cut.pi U) = Cut.pi fun j => (m j).apply i (U j) := by
  rw [(presents_pi m i).apply_eq, Cut.piMap_comap_pi, Cut.piMap_map_pi]; rfl

@[simp] theorem back_pi (i U) :
    (pi m).back i (Cut.pi U) = Cut.pi fun j => (m j).back i (U j) := by
  rw [(presents_pi m i).back_eq, Cut.piMap_comap_pi, Cut.piMap_map_pi]; rfl

theorem tracks_eval (j : J) : (pi m).Tracks (m j) id (eval A j) (eval B j) :=
  fun _ _ _ t => (ink_pi ..).mp t j

theorem tracks_single [DecidableEq J] (j : J) :
    (m j).Tracks (pi m) id (single A j) (single B j) := by
  intro i x y t
  refine (ink_pi ..).mpr fun k => ?_
  rcases eq_or_ne k j with rfl|h
  · simpa
  · simp [h]

section
variable {m} {P Q : J → C.Obj} {p : ∀ j, Mural κ (P j) (Q j)}
  {n : Mural κ X Y} {e : ι → κ}

theorem tracks_pi {f : ∀ j, X ⟶ₒ A j} {g : ∀ j, Y ⟶ₒ B j} {d}
    (h : ∀ j, n.Tracks (m j) d (f j) (g j)) :
    n.Tracks (pi m) d (Hom.pi f) (Hom.pi g) :=
  fun _ _ _ t => (ink_pi ..).mpr fun j => h j t

theorem tracks_piMap {f : ∀ j, A j ⟶ₒ P j} {g : ∀ j, B j ⟶ₒ Q j}
    (h : ∀ j, (m j).Tracks (p j) e (f j) (g j)) :
    (pi m).Tracks (pi p) e (Hom.piMap f) (Hom.piMap g) :=
  fun _ _ _ t => (ink_pi ..).mpr fun j => h j ((ink_pi ..).mp t j)

theorem matches_pi {f : ∀ j, A j ≅ₒ P j} {g : ∀ j, B j ≅ₒ Q j} {d}
    (h : ∀ j, (m j).Matches (p j) d (f j) (g j)) :
    (pi m).Matches (pi p) d (Iso.pi f) (Iso.pi g) :=
  .of_tracks (tracks_piMap fun j => (h j).tracks)

theorem tracks_sum {L : Type*} {q : Mural ι X' Y'} (s : Finset L)
    {f : L → X' ⟶ₒ X} {g : L → Y' ⟶ₒ Y}
    (h : ∀ j ∈ s, q.Tracks n e (f j) (g j)) :
    q.Tracks n e (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Tracks.zero (m := q) (n := n) (e := e))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem tracks_descPi {f : ∀ j, A j ⟶ₒ X} {g : ∀ j, B j ⟶ₒ Y}
    (h : ∀ j, (m j).Tracks n e (f j) (g j)) :
    (pi m).Tracks n e (Hom.descPi f) (Hom.descPi g) := by
  let := Fintype.ofFinite J
  rw [Hom.descPi_eq, Hom.descPi_eq]
  exact tracks_sum _ fun j _ => (tracks_eval m j).trans (h j)

variable {q : ∀ k, Mural κ (A' k) (B' k)}

theorem Tracks.matrix {f : ∀ k j, A j ⟶ₒ A' k} {g : ∀ k j, B j ⟶ₒ B' k}
    (h : ∀ k j, (m j).Tracks (q k) e (f k j) (g k j)) :
    (pi m).Tracks (pi q) e (Hom.matrix f) (Hom.matrix g) :=
  tracks_pi fun k => tracks_descPi (h k)

theorem tracks_pi_iff {f g} :
    (pi m).Tracks (pi q) e f g ↔
      ∀ k j, (m j).Tracks (q k) e (f.entry k j) (g.entry k j) := by
  classical
  constructor
  · intro h k j
    rw [Hom.entry_eq, Hom.entry_eq]
    exact ((tracks_single m j).trans h).trans (tracks_eval q k)
  · intro h; simpa using Tracks.matrix h

end

theorem linearize_pi (e : ι ≃ κ) (he : Monotone e) :
    (pi m).linearize e he = pi (fun j => (m j).linearize e he) := by
  apply linearize_eq
  exact fun _ _ _ t => (ink_pi ..).mpr fun j =>
    (m j).tracks_linearize e he ((ink_pi ..).mp t j)

@[simp] theorem linear_pi [C.Full] (U) :
    (pi m).linear (Cut.pi U) = Cut.pi fun j => (m j).linear (U j) := by
  calc
    _ = ((pi m).toLinear).linear _ := (linear_toLinear ..).symm
    _ = ⨆ i, Cut.pi fun j => (m j).toLinear.apply i (U j) := by
      unfold toLinear
      rw [linearize_pi, linear_eq_iSup]
      simp only [apply_pi]
    _ = Cut.pi (fun j => ⨆ i, (m j).toLinear.apply i (U j)) :=
      (Cut.pi_iSup _).symm
    _ = _ := by simp only [← linear_eq_iSup, linear_toLinear]

end Mural

namespace Mural
variable (m : Mural ι X Y)

/-- Copies of a mural. -/
abbrev cp (J : Type) [Finite J] : Mural ι (C.copies J X) (C.copies J Y) :=
  pi (fun _ => m)

theorem ink_cp (i x y) : (m.cp J).Ink i x y ↔ ∀ j, m.Ink i (x j) (y j) :=
  ink_pi ..

theorem pin_cp (i) : (m.cp J).pin i = Hom.piMap fun _ => m.pin i :=
  pin_pi ..

theorem linearize_cp (e : ι ≃ κ) (he : Monotone e) :
    (m.cp J).linearize e he = (m.linearize e he).cp J :=
  linearize_pi ..

variable {m}
variable {n : Mural κ X' Y'}

theorem Tracks.cp {e f g} (h : m.Tracks n e f g) (J : Type) [Finite J] :
    (m.cp J).Tracks (n.cp J) e (Hom.piMap fun _ => f) (Hom.piMap fun _ => g) :=
  tracks_piMap fun _ => h

theorem Matches.cp {e f g} (h : m.Matches n e f g) (J : Type) [Finite J] :
    (m.cp J).Matches (n.cp J) e (Iso.pi fun _ => f) (Iso.pi fun _ => g) :=
  matches_pi fun _ => h

variable (m) {R : Type*} [Semiring R]

theorem tracks_scalar (S : C.Scalars R) (r : R) :
    m.Tracks m id (S.map X r) (S.map Y r) := by
  rintro i _ _ ⟨t,rfl,rfl⟩
  exact ⟨_,S.comm_apply _ r t,S.comm_apply _ r t⟩

theorem tracks_matrix (S : C.Scalars R) (M : Matrix K J R) :
    (m.cp J).Tracks (m.cp K) id (X.matrix (S.map X) M) (Y.matrix (S.map Y) M) :=
  Tracks.matrix fun _ _ => m.tracks_scalar S _

end Mural
end OAI.NumberTheory.BSD
