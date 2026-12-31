module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Objectwise detection, including infinitely many faces
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

open DC Finset

variable {C D E : Cell R ι}

section

variable [LinearOrder ι]

variable (C)

theorem hor_zero (x : C.cochains) (s)
    (h : ∀ t : Finset ι, #t < #s → x t = 0) : C.hor x s = 0 := by
  rw [hor_apply]
  exact sum_eq_zero (fun i hi ↦ by rw [h _ (card_erase_lt_of_mem hi), map_zero, smul_zero])

theorem total_d_congr (x y : C.cochains) (s)
    (h : ∀ t : Finset ι, #t ≤ #s → x t = y t) :
    C.total.d x s = C.total.d y s := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub, total_d,
      hor_zero C (x-y) s (fun t ht ↦ sub_eq_zero.mpr (h _ ht.le))]
  simp [h s le_rfl]

/-- Extend a partial primitive one step. -/
theorem total_peel_step (i : ℤ) (h : ∀ s, (C.full s).Van (i - #s))
    (x : C.total) (xp : C.total.p i x = x) (dx : C.total.d x = 0)
    (n : ℕ) (y : C.total) (yp : C.total.p (i-1) y = y)
    (hy : ∀ s : Finset ι, #s < n → C.total.d y s = x s) :
    ∃ y', C.total.p (i-1) y' = y' ∧
      (∀ s : Finset ι, #s < n+1 → C.total.d y' s = x s) ∧
      ∀ s : Finset ι, #s < n → y' s = y s := by
  let z : C.total := x - C.total.d y
  have zp : C.total.p i z = z := by
    rw [map_sub, xp, C.total.homog_d (sub_add_cancel i 1) yp]
  have dz : C.total.d z = 0 := by rw [map_sub, dx, dd, sub_self]
  have hz (s : Finset ι) (hs : #s < n) : z s = 0 := sub_eq_zero.mpr (hy s hs).symm
  have aux (s : Finset ι) :
      ∃ w, (C.full s).p (i-1 - #s) w = w ∧
        (#s ≤ n → alt #s • (C.full s).d w = z s) ∧ (#s < n → w = 0) := by
    rcases lt_trichotomy #s n with hs | hs | hs
    · exact ⟨0, map_zero _, by simp [hz s hs], fun _ ↦ rfl⟩
    · have dzs := congrFun dz s
      rw [total_d, C.hor_zero _ _ (by rw [hs]; exact hz), zero_add,
        Pi.zero_apply, alt_eq_zero] at dzs
      obtain ⟨w, wp, dw⟩ := (C.full s).exists_primitive (i-1 - #s)
        (j := i - #s) (by omega) (congrFun zp s) dzs ((h s).elim ..)
      exact ⟨alt #s • w, by rw [map_zsmul, wp], by simp [dw], by omega⟩
    · exact ⟨0, map_zero _, by omega, fun _ ↦ rfl⟩
  choose w wp dw hw using aux
  have pw : C.total.p (i-1) w = w := funext wp
  refine ⟨w + y, by rw [map_add, pw, yp], ?_, fun s hs ↦ by simp [hw s hs]⟩
  intro s hs
  rw [map_add, Pi.add_apply, total_d, C.hor_zero _ _ (fun _ ht ↦ hw _ (by omega)),
    zero_add, dw _ (by omega)]
  exact sub_add_cancel _ _

/-- Objectwise detection at one total degree, no boundedness needed. -/
theorem total_van_of_full (i : ℤ) (h : ∀ s, (C.full s).Van (i - #s)) :
    C.total.Van i := by
  rw [van_iff]
  intro x xp dx
  let Good (n : ℕ) := {y : C.total // C.total.p (i-1) y = y ∧
    ∀ s : Finset ι, #s < n → C.total.d y s = x s}
  have k (n : ℕ) (y : Good n) :
      ∃ y' : Good (n+1), ∀ s : Finset ι, #s < n → y'.val s = y.val s := by
    obtain ⟨y', a, b, c⟩ := C.total_peel_step i h x xp dx n y.1 y.2.1 y.2.2
    exact ⟨⟨y', a, b⟩, c⟩
  choose step hstep using k
  let y : ∀ n, Good n := Nat.rec ⟨0, map_zero _, by simp⟩ step
  let z : C.total := fun s ↦ (y (#s+1)).val s
  have stable (s : Finset ι) (n : ℕ) (hn : #s+1 ≤ n) : z s = (y n).val s := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hstep n (y n) s hn).symm
  refine ⟨z, ?_⟩
  funext s
  rw [C.total_d_congr z (y (#s+1)).val s (fun t ht ↦ stable t (#s+1) (by omega))]
  exact (y (#s+1)).2.2 s (by omega)

theorem total_van (i : ℤ) (h : ∀ s hs, (C.X s hs).Van (i - #s)) :
    C.total.Van i := by
  apply total_van_of_full
  intro s
  by_cases hs : C.live s
  · exact (((padEval _ hs).quasi_of_bijective (padEval_bijective _ hs)).van _).mpr (h s hs)
  · exact van_of_subsingleton _ (C.dead hs) _

end

namespace Hom

/-- Pointwise cone as everywhere-live cell. -/
@[instance_reducible] def cones (f : C ⟶c D) : Cell R ι where
  live _ := True
  X s _ := (f.map s).cone
  res a _ _ := DC.Hom.coneMap _ _ (C.arr a) (D.arr a) (fun x ↦ (f.natural a x).symm)
  convex _ _ _ _ := trivial
  res_self _ _ z := Prod.ext (C.arr_self z.1) (D.arr_self z.2)
  res_res a b _ _ _ z := Prod.ext (C.arr_arr a b z.1) (D.arr_arr a b z.2)

theorem cones_res (f : C ⟶c D) {s t : Finset ι} (a : s ⊆ t) (z) :
    (f.cones.res a trivial trivial).f z = ((C.arr a).f z.1, (D.arr a).f z.2) := rfl

variable [LinearOrder ι]

def toConesF (f : C ⟶c D) : f.total.cone →ₗ[R] f.cones.total where
  toFun z s _ := (alt #s • z.1 s, z.2 s)
  map_add' _ _ := funext <| fun _ ↦ funext <| fun _ ↦ Prod.ext (smul_add ..) rfl
  map_smul' c _ := funext <| fun _ ↦ funext <| fun _ ↦ Prod.ext (smul_comm _ c _) rfl

theorem toConesF_apply (f : C ⟶c D) (z) (s) :
    f.toConesF z s ⟨trivial⟩ = (alt #s • z.1 s, z.2 s) := rfl

theorem hor_toConesF (f : C ⟶c D) (z) (s) :
    f.cones.hor (f.toConesF z) s ⟨trivial⟩ = (-(alt #s • C.hor z.1 s), D.hor z.2 s) := by
  rw [hor_apply, hor_apply, hor_apply, sum_apply, smul_sum, ← sum_neg_distrib]
  apply Prod.ext
  · rw [Prod.fst_sum]
    apply sum_congr rfl
    intro i hi
    rw [Pi.smul_apply, f.cones.arr_f _ trivial, cones_res, toConesF_apply]
    dsimp only
    rw [map_zsmul, ← card_erase_add_one hi, Nat.cast_add, Nat.cast_one, alt_add_one, neg_smul,
      neg_neg, smul_comm]
    rfl
  · rw [Prod.snd_sum]
    apply sum_congr rfl
    intro i hi
    rw [Pi.smul_apply, f.cones.arr_f _ trivial, cones_res, toConesF_apply]
    rfl

def toCones (f : C ⟶c D) : f.total.cone ⟶d f.cones.total where
  f := f.toConesF
  d_f z := by
    funext s ⟨_⟩
    rw [total_d, Pi.add_apply, hor_toConesF, Pi.smul_apply, pi_d, toConesF_apply, toConesF_apply,
      DC.Hom.cone_d]
    apply Prod.ext
    · change -(alt #s • C.hor z.1 s) + alt #s • -(C.full s).d (alt #s • z.1 s) =
        alt #s • -(C.total.d z.1 s)
      rw [total_d, smul_neg, smul_neg, smul_add, neg_add, map_zsmul]
    · change D.hor z.2 s + alt #s • ((f.map s).f (alt #s • z.1 s) + (D.full s).d (z.2 s)) =
        (f.map s).f (z.1 s) + D.total.d z.2 s
      rw [total_d, smul_add, map_zsmul, alt_alt, add_left_comm]
  p_f i z := by
    funext s ⟨_⟩
    apply Prod.ext
    · change (C.full s).p (i - #s + 1) (alt #s • z.1 s) =
        alt #s • (C.full s).p (i + 1 - #s) (z.1 s)
      rw [map_zsmul, show i - #s + 1 = i + 1 - #s by omega]
    · rfl

theorem toCones_bijective (f : C ⟶c D) : Bijective f.toCones.f := by
  let g (w : f.cones.total) : f.total.cone :=
    (fun s ↦ alt #s • (w s ⟨trivial⟩).1, fun s ↦ (w s ⟨trivial⟩).2)
  have l : LeftInverse g f.toCones.f := fun z ↦
    Prod.ext (funext fun s ↦ alt_alt #s (z.1 s)) rfl
  have r : RightInverse g f.toCones.f := fun w ↦
    funext fun s ↦ funext fun _ ↦ Prod.ext (alt_alt #s (w s ⟨trivial⟩).1) rfl
  exact ⟨l.injective, r.surjective⟩

theorem total_cone_van (f : C ⟶c D) (i : ℤ) (h : ∀ s, (f.map s).cone.Van (i - #s)) :
    f.total.cone.Van i :=
  ((f.toCones.quasi_of_bijective f.toCones_bijective).van i).mpr
    (f.cones.total_van i (fun s _ ↦ h s))

theorem total_through (f : C ⟶c D) (i : ℤ) (h : ∀ s, (f.map s).Through (i - #s)) :
    f.total.Through i := by
  simp only [DC.Hom.through_iff] at *
  exact fun _ hj ↦ total_cone_van _ _ (fun s ↦ h s _ (by omega))

theorem total_quasi (f : C ⟶c D) (h : ∀ s, (f.map s).Quasi) : f.total.Quasi := by
  simp only [DC.Hom.quasi_iff] at *
  exact fun _ ↦ total_cone_van _ _ (fun s ↦ h s _)

end Hom

/-! Live-cell criteria. -/

namespace Hom

variable {s : Finset ι}

theorem map_bijective_of_app (f : C ⟶c D) (hc : C.live s) (hd : D.live s)
    (h : Bijective (f.app s hc hd).f) : Bijective (f.map s).f := by
  constructor
  · intro x y e
    funext ⟨hc⟩
    exact h.1 (congrFun e ⟨hd⟩)
  · intro y
    obtain ⟨x, e⟩ := h.2 (y ⟨hd⟩)
    exact ⟨fun _ ↦ x, funext fun _ ↦ e⟩

theorem map_bijective_of_same (f : C ⟶c D) (e : C.live s ↔ D.live s)
    (h : ∀ hc hd, Bijective (f.app s hc hd).f) : Bijective (f.map s).f := by
  by_cases hc : C.live s
  · exact f.map_bijective_of_app hc (e.mp hc) (h ..)
  · exact ⟨fun _ _ _ ↦ (C.dead hc).elim ..,
      fun _ ↦ ⟨0, (D.dead (hc ∘ e.mpr)).elim ..⟩⟩

theorem map_cone_van_iff (f : C ⟶c D) (hc : C.live s) (hd : D.live s) (i) :
    (f.map s).cone.Van i ↔ (f.app s hc hd).cone.Van i :=
  DC.Hom.cone_van_congr _ _ (padEval _ hc) (padEval _ hd) (fun _ ↦ rfl)
    (DC.Hom.quasi_of_bijective _ (padEval_bijective _ hc))
    (DC.Hom.quasi_of_bijective _ (padEval_bijective _ hd)) i

theorem map_cone_van_of_same (f : C ⟶c D) (e : C.live s ↔ D.live s)
    (i) (h : ∀ hc hd, (f.app s hc hd).cone.Van i) : (f.map s).cone.Van i := by
  by_cases hc : C.live s
  · exact (f.map_cone_van_iff hc (e.mp hc) i).mpr (h ..)
  · exact DC.Hom.cone_van _ _ (van_of_subsingleton _ (D.dead (hc ∘ e.mpr)) _)
      (van_of_subsingleton _ (C.dead hc) _)

theorem map_through_of_same (f : C ⟶c D) (e : C.live s ↔ D.live s)
    (i) (h : ∀ hc hd, (f.app s hc hd).Through i) : (f.map s).Through i := by
  simp only [DC.Hom.through_iff] at *
  exact fun _ hj ↦ f.map_cone_van_of_same e _ (fun hc hd ↦ h hc hd _ hj)

theorem map_quasi_of_same (f : C ⟶c D) (e : C.live s ↔ D.live s)
    (h : ∀ hc hd, (f.app s hc hd).Quasi) : (f.map s).Quasi := by
  simp only [DC.Hom.quasi_iff] at *
  exact fun _ ↦ f.map_cone_van_of_same e _ (fun hc hd ↦ h hc hd _)

variable [LinearOrder ι]

theorem total_bijective_of_same (f : C ⟶c D) (e : ∀ s, C.live s ↔ D.live s)
    (h : ∀ s hc hd, Bijective (f.app s hc hd).f) : Bijective f.total.f :=
  f.total_bijective (fun s ↦ f.map_bijective_of_same (e s) (h s))

theorem total_cone_van_of_same (f : C ⟶c D) (e : ∀ s, C.live s ↔ D.live s)
    (i) (h : ∀ s hc hd, (f.app s hc hd).cone.Van (i - #s)) : f.total.cone.Van i :=
  f.total_cone_van i (fun s ↦ f.map_cone_van_of_same (e s) _ (h s))

theorem total_through_of_same (f : C ⟶c D) (e : ∀ s, C.live s ↔ D.live s)
    (i) (h : ∀ s hc hd, (f.app s hc hd).Through (i - #s)) : f.total.Through i :=
  f.total_through i (fun s ↦ f.map_through_of_same (e s) _ (h s))

theorem total_quasi_of_same (f : C ⟶c D) (e : ∀ s, C.live s ↔ D.live s)
    (h : ∀ s hc hd, (f.app s hc hd).Quasi) : f.total.Quasi :=
  f.total_quasi (fun s ↦ f.map_quasi_of_same (e s) (h s))

end Hom

theorem full_van (C : Cell R ι) (s) (hs : C.live s) (i) :
    (C.full s).Van i ↔ (C.X s hs).Van i :=
  ((padEval _ hs).quasi_of_bijective (padEval_bijective _ _)).van i

theorem full_van_iff (C : Cell R ι) (s i) :
    (C.full s).Van i ↔ ∀ hs, (C.X s hs).Van i := by
  by_cases hs : C.live s
  · exact ⟨fun h k ↦ (C.full_van s k i).mp h, fun h ↦ (C.full_van s hs i).mpr (h hs)⟩
  · exact ⟨fun _ k ↦ (hs k).elim, fun _ ↦ van_of_subsingleton _ (C.dead hs) _⟩

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP
