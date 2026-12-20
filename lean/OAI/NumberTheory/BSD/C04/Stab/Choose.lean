module

public import OAI.NumberTheory.BSD.C04.Stab.Step
public import OAI.NumberTheory.BSD.C04.Wall.Ray
import OAI.NumberTheory.BSD.C04.Face.Append
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Existence and choice of desks

On each desk, we can apply the one-ray theorem, in particular giving
the input to the step lemma. Thus by induction all desks exist.
-/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function

namespace OAI.NumberTheory.BSD.WallSys

open scoped GOp

variable {ι R : Type} [Finite ι] [Field R] [LinearOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
    {C : Stage} {c : ℝ} {W : WallSys ι R C c} {F G : Face ι R}
    {a b : Wall ι}

namespace Desk

variable (E : Desk W F)

theorem pd {A} (h : 0 < (E.obj A).vol) : F.PD A := by
  by_contra hn
  rw [E.vol, Face.cap_of_not hn, map_zero, mul_zero] at h
  exact lt_irrefl _ h

theorem posCover (hab : a.Alt b) (s t) :
    (E.D.single a s).PosCover (E.D.single b t) := by
  intro A h
  rw [WallAct.deg_single, WallAct.deg_single, WallPos.weight_single,
    WallPos.weight_single, ← hab.sq R, sub_sub, ← add_smul] at h
  exact E.cover hab s t (E.pd h)

theorem ray (ha : F.Free a) (hab : a.Alt b) :
    GOp.Ray (LinearMap.toSpanSingleton R _ (a.sq R)).toAddMonoidHom
      (E.D.single a) (E.D.single b) := by
  refine E.D.ray (fun s => ?_) (fun t => ?_) ?_ (E.posCover hab)
  · rw [WallAct.deg_single, WallPos.weight_single]; rfl
  · rw [WallAct.deg_single, WallPos.weight_single, ← hab.sq R]; rfl
  · intro A
    let d := (F.add a 1).cap A
    refine ⟨F.val A / d, c * algebraMap R ℝ d, fun t => ?_⟩
    change (E.obj (A + t • a.sq R)).vol = _
    rw [E.vol, ha.cap_ray_one, map_mul, ← mul_assoc]

theorem constant (ha : ¬ F.Free a) (t : R) (A) :
    (E.obj (A + t • a.sq R)).vol = (E.obj A).vol := by
  rw [E.vol, E.vol, Face.cap_congr (show F.eff (A + t • a.sq R) = F.eff A by
    rw [Face.eff_add, Face.eff_smul, Face.eff_wall_zero ha, smul_zero, add_zero])]

variable [C.Strict]

theorem lex (hab : a.Alt b) (s t) : (E.D.single a s).Lex (E.D.single b t) := by
  by_cases ha : F.Free a
  · exact (E.ray ha hab).lex s t
  refine E.D.lex_of_constant (fun u => ?_) (fun u A => ?_) (E.posCover hab) s t
  · simp only [WallAct.deg_single, WallPos.weight_single, hab.sq R]
  · rw [WallAct.deg_single, WallPos.weight_single]
    exact E.constant ha _ _

theorem mono_single (ha : F.Free a) (s) : (E.D.single a s).Mono := by
  obtain ⟨b,hb⟩ := a.exists_alt
  exact (E.ray ha hb).mono s

theorem mono (p : WallPos ι R) (hp : ∀ w ∈ p.val.support, F.Free w) :
    (E.D p).Mono := by
  rw [← WallPos.sum_single p]
  exact Finset.sum_induction _ (fun p => (E.D p).Mono)
    (fun x y hx hy => by rw [E.D.add]; exact hx.comp hy)
    (by rw [E.D.zero]; exact GOp.iso_one.1)
    (fun a ha => E.mono_single (hp a ha) _)

variable {s : Thick R}

theorem append (ha : F.Free a) (hs : 0 < s.val) :
    ∃ E' : Desk W (F.add a s.val), ∀ A, E.Exact E' A := by
  obtain ⟨b, hab⟩ := a.exists_alt
  exact E.step ha hs hab (E.mono_single ha s) fun e =>
    (E.lex hab s s).symm.comap_range e

/-- Restricting to an appended face has as kernel the wall image.
Above threshold it is surjective. -/
theorem append_exact (ha : F.Free a) (hs : 0 < s.val)
    (E' : Desk W (F.add a s.val)) (A) :
    E.Exact E' A := by
  obtain ⟨_,h⟩ := E.append ha hs
  exact E.exact_congr E' (h A)

end Desk

variable [C.Strict]

theorem exists_desk (W : WallSys ι R C c) (F : Face ι R) :
    Nonempty (Desk W F) := by
  induction F using Face.induction with
  | empty => exact ⟨.empty W⟩
  | append _ _ s ih ha hs => exact ⟨(ih.some.append (s := ⟨s,hs.le⟩) ha hs).choose⟩

/-- Chosen stabilized desk. -/
def stab (W : WallSys ι R C c) (F : Face ι R) : Desk W F :=
  (W.exists_desk F).some

namespace Desk

/-- Stabilizing along one wall. -/
theorem ker_enter_single {s : Thick R} (hs : 0 < s.val)
    (E : Desk W ((⊥ : Face ι R).add a s.val)) (A) :
    (E.enter A).ker = (W.D.single a s).range A := by
  rw [← res_empty]
  exact ((empty W).append_exact (Face.bottom_free a) hs E A).1

omit [C.Strict] in
theorem comap_ker_enter (E : Desk W F) (p) (h : (E.D p).Mono)
    {A B} (e : A + p.weight = B) :
    ((W.D p).run A B).comap (E.enter B).ker = (E.enter A).ker := by
  rw [← Hom.ker_comp, E.natural, Hom.ker_comp,
    Hom.ker_eq_bot.mpr (h (by rwa [WallAct.deg])), Hom.comap_bot]

private theorem free {R : Type} [Zero R] [LE R] {F : Face ι R} (hd : F.dim ≠ 0) :
    ∃ a, F.Free a := by
  by_contra! h
  have hs : F.span = ⊤ := by
    refine top_unique ?_
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact F.span.zero_mem
    obtain ⟨v,e⟩ := Col.exists_col x hx
    rw [← e]
    exact F.span.smul_mem _ (by by_contra hn; exact h _ (Face.free_wall (i := 0) |>.mpr hn))
  let := Fintype.ofFinite ι
  apply hd
  rw [Face.dim, ← F.finrank_span, hs, finrank_top, Module.finrank_pi,
    Nat.card_eq_fintype_card, Nat.sub_self]

/-- Appending with sufficiently large thickness makes restriction injective. -/
theorem exists_res_injective (E : Desk W F) (ha : F.Free a) (A) :
    ∃ s : R, 0 < s ∧ ∀ E' : Desk W (F.add a s), Injective (E.res E' (F.le_add ..) A) := by
  obtain ⟨b,hb⟩ := a.exists_alt
  obtain ⟨r,d,hd⟩ := (E.ray ha hb).grows A
  have hs := (show (0 : R) < 1 from one_pos).trans_le (le_max_right r _)
  let s : Thick R := ⟨_,hs.le⟩
  refine ⟨s.val, hs, fun E' => Hom.ker_eq_bot.mp ?_⟩
  rw [(E.append_exact ha (s := s) hs E' A).1]
  refine (HeckeWeil.AR.eq_of_len_eq bot_le ?_).symm
  have hv := hd (-s.val)
  rw [map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    max_eq_right (sub_nonpos.mpr (show r ≤ s.val from le_max_left ..)), map_zero, mul_zero] at hv
  rw [Cut.len_bot, (E.mono_single ha s).len_range (sub_add_cancel A _), WallAct.deg_single,
    WallPos.weight_single]
  exact hv.symm

/-- Can always detect an object by restricting to a point. -/
theorem detect (E : Desk W F) (A) :
    ∃ (G : Face ι R) (h : F ≤ G), G.dim = 0 ∧ ∀ E' : Desk W G, Injective (E.res E' h A) := by
  induction n : F.dim using Nat.strong_induction_on generalizing F with
  | h k ih =>
    by_cases hd : F.dim = 0
    · exact ⟨F, le_rfl, hd, fun E' => (E.res_bijective E' A).1⟩
    obtain ⟨a,ha⟩ := free hd
    obtain ⟨s,hs,hi⟩ := E.exists_res_injective ha A
    have hd' : (F.add a s).dim < k := by have := ha.dim_add hs; omega
    let E' := W.stab (F.add a s)
    obtain ⟨G,h,hG,hi'⟩ := ih _ hd' E' rfl
    exact ⟨G,(F.le_add ..).trans h,hG, fun E'' => by
      rw [E.res_trans E' E'' (F.le_add ..) h]
      exact (hi' E'').comp (hi E')⟩

end Desk
end OAI.NumberTheory.BSD.WallSys

namespace OAI.NumberTheory.BSD

theorem faceCutFill : FaceCutGap where
  cut W F := by
    intro A hp
    let E := W.stab F
    rw [← (E.high hp).2]
    refine ⟨?_, ?_⟩
    · rw [← E.vol]
      exact (GOp.epi_iff_vol _).mp (E.high hp).1
    · intro p hs B e
      have hp' : (B - F.cost).PD := by
        rw [← e, ← sub_add_eq_add_sub]
        exact hp.mono (le_add_of_nonneg_right p.weight_nonneg)
      rw [← (E.high hp').2]
      exact E.comap_ker_enter p (E.mono p hs) e

end OAI.NumberTheory.BSD
