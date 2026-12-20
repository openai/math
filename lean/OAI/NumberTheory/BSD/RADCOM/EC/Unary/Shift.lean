module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Average
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
import OAI.NumberTheory.BSD.RADCOM.EC.H.Map

/-! Degree shifting by an embedding into copies of a positive twist. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F] {X : Space F}
variable {m p j : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype j] [DecidableEq j]

/--
Input: SES and its pullback, with acyclic middle terms both times.
We package just the LES properties needed in the shift.
-/
structure Shift (u : X ⟶ X) (V : Bundle X m) (U : Bundle X p) (W : Bundle X j) where
  f : Matrix p m X.Fn
  g : Matrix j p X.Fn
  hf : f ∈ V.hom U
  hg : g ∈ U.hom W
  comp : g * f = 0
  exactΓ : Exact (Bundle.Γmap hf) (Bundle.Γmap hg)
  inj' : Injective (Bundle.Γmap (Bundle.comap_mem u hf))
  acyclic' : (U.pull u).Acyclic
  delta (q : ℕ) : W.H q →ₗ[F] V.H (q+1)
  delta' (q : ℕ) : (W.pull u).H q →ₗ[F] (V.pull u).H (q+1)
  exact (q) : Exact (Bundle.Hmap hg q) (delta q)
  exact' (q) : Exact (Bundle.Hmap (Bundle.comap_mem u hg) q) (delta' q)
  surj (q) : Surjective (delta q)
  pull (q) (x) : delta' q (W.Hpull u q x) = V.Hpull u (q+1) (delta q x)

structure Shifts (u : X ⟶ X) (T : Line X) : Prop where
  admissible : X.Admissible
  exists_shift {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) :
    ∃ (d : ℕ) (_ : 0 < d)
      (p : Type) (_ : Fintype p) (_ : DecidableEq p)
      (j : Type) (_ : Fintype j) (_ : DecidableEq j)
      (W : Bundle X j),
      Nonempty (Shift u V ((Bundle.free X p).twist (d • T)) W)

variable [X.Group] {n : ℤ} {r : ℕ} {T : Line X}

theorem Shifts.descends (hs : Shifts (n • 𝟙 _) T)
    (hx : Detect X) (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ d : ℕ, 0 < d → Descends n (d • T))
    (V : Bundle X m) : BDescends n V := by
  obtain ⟨d,hpos,_,_,_,_,_,_,_,⟨s⟩⟩ := hs.exists_shift V
  exact BDescends.of_exact hx hfib hn (Descends.sumCopies (hd d hpos)) s.hf s.hg s.exactΓ s.comp s.inj'

lemma Shift.step [X.Admissible] {V : Bundle X m} {U : Bundle X p} {W : Bundle X j}
    (s : Shift (n • 𝟙 _) V U W)
    (hx : Detect X) (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : BDescends n U) (q : ℕ) (ih : Injective (W.Hpull (n • 𝟙 _) q)) :
    Injective (V.Hpull (n • 𝟙 _) (q+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hz
  obtain ⟨y,rfl⟩ := s.surj q x
  rw [← s.pull] at hz
  obtain ⟨z,ez⟩ := (s.exact' q _).mp hz
  rcases q with _ | q
  · obtain ⟨t,rfl⟩ := W.toH0_bijective.surjective y
    obtain ⟨v,rfl⟩ := (U.pull _).toH0_bijective.surjective z
    rw [Bundle.Hmap_toH0, Bundle.Hpull_toH0] at ez
    obtain ⟨w,ew⟩ := lift_of_pull_section hx hn hfib hd s.hg t v
      ((W.pull _).toH0_bijective.injective ez)
    exact (s.exact 0 _).mpr ⟨U.toH0 w, by rw [Bundle.Hmap_toH0, ew]⟩
  · have hy : y = 0 := by
      apply ih
      rw [← ez, (s.acyclic' _ q.succ_ne_zero).allEq z 0, map_zero, map_zero]
    rw [hy, map_zero]

theorem Shifts.injective (hs : Shifts (n • 𝟙 _) T)
    (hx : Detect X) (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ d : ℕ, 0 < d → Descends n (d • T))
    (V : Bundle X m) (q : ℕ) : Injective (V.Hpull (n • 𝟙 _) q) := by
  have := hs.admissible
  induction q generalizing m with
  | zero =>
    intro x y e
    obtain ⟨x,rfl⟩ := V.toH0_bijective.surjective x
    obtain ⟨y,rfl⟩ := V.toH0_bijective.surjective y
    rw [Bundle.Hpull_toH0, Bundle.Hpull_toH0] at e
    rw [hx.pull_injective hfib hn V ((V.pull _).toH0_bijective.injective e)]
  | succ q ih =>
    obtain ⟨d,hpos,_,_,_,_,_,_,_,⟨s⟩⟩ := hs.exists_shift V
    exact s.step hx hn hfib (Descends.sumCopies (hd d hpos)) q (ih _)

end OAI.NumberTheory.BSD.RADCOM.UnaryAux
