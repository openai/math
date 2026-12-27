module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Staff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project
import Mathlib.RingTheory.Flat.Basic

/-!
# Compatibility with period targets; strict Künneth application
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
open BSD.Plate

/-- Betti Hodge target of a de Rham complex. -/
structure Port (A : DG) where
  H : DG
  per : A.H.Hom H
  bij : Function.Bijective per
  [mod : Module ℂ H]
  [lin : H.Linear ℂ]
  [fin : FiniteDimensional ℂ H]
  mh : Hodge H
  good : mh.Good
  part (n) : mh.Into mh (H.part n)
  ground (x) : x ∈ mh.F 0

attribute [instance] Port.mod Port.lin Port.fin

variable {A B Z : DG}

namespace Port

variable (P : Port A)

abbrev F (p : ℕ) := P.mh.F p
abbrev D := P.H.sliceSubmodule ℂ

def Reads (f : ℕ → A.Sub) : Prop :=
  ∀ p x, x ∈ (f p).hIm ↔ P.per x ∈ P.F p

lemma anti {i j : ℕ} (l : i ≤ j) : P.F j ≤ P.F i := P.good.f_anti (by omega)

lemma pitch {x} {j : ℤ} (h : x ∈ P.mh.F j) : x ∈ P.F j.toNat := by
  rcases le_or_gt 0 j with l | l
  · simpa [F, l]
  rw [Int.toNat_of_nonpos (by omega)]
  exact P.ground _

lemma pieces (d : ℤ) {T : P.H → Prop}
    (piece : ∀ i j, ∀ x ∈ P.D d, x ∈ P.mh.I i j → T x)
    (add : ∀ x y, T x → T y → T (x+y))
    (x) (dx : x ∈ P.D d) : T x := by
  rw [← (show P.H.Deg d x from dx).eq]
  refine P.good.induction (P:=fun x => T (P.H.part d x))
    (fun i j y h => piece i j _ (DG.deg_part ..) ((P.part d).pure (map_add _) h)) ?_ x
  intros
  rw [map_add]
  exact add _ _ ‹_› ‹_›

end Port

/-- (1, 1) Künneth generation with MHS-compatible pairing. -/
structure Chorus (P : Port A) (Q : Port B) (L : Port Z) where
  cup : P.H →ₗ[ℂ] Q.H →ₗ[ℂ] L.H
  mh : P.mh.Product Q.mh L.mh cup
  generate (T : L.H → Prop) :
    (∀ x ∈ P.D 1, ∀ y ∈ Q.D 1, T (cup x y)) →
    (∀ u v, T u → T v → T (u+v)) →
    ∀ z ∈ L.D 2, T z
  mem : ∀ x ∈ P.D 1, ∀ y ∈ Q.D 1, cup x y ∈ L.D 2
  inj : Function.Injective (TensorProduct.lift cup)

namespace Chorus

variable {P : Port A} {Q : Port B} {L : Port Z} (C : Chorus P Q L)

lemma high (p : ℕ) (T : L.H → Prop)
    (cup : ∀ x ∈ P.D 1, ∀ y ∈ Q.D 1, ∀ r s, p ≤ r + s → x ∈ P.F r → y ∈ Q.F s → T (C.cup x y))
    (add : ∀ u v, T u → T v → T (u+v))
    (z) (dz : z ∈ L.D 2) (hz : z ∈ L.F p) : T z := by
  rw [← L.good.proj_f_eq p z hz]
  let U w := T (L.mh.proj (fun _ j => p ≤ j) w)
  have add' : ∀ u v, U u → U v → U (u+v) := by
    intro u v hu hv
    unfold U
    rw [map_add]
    exact add _ _ hu hv
  refine C.generate U ?_ add' z dz
  intro x dx y dy
  refine P.pieces _ (T:=fun x => U (C.cup x y)) ?_ (by
    intro x x' hx hx'; rw [map_add, LinearMap.add_apply]; exact add' _ _ hx hx') _ dx
  intro i j x dx hx
  refine Q.pieces _ (T:=fun y => U (C.cup x y)) ?_ (by
    intro y y' hy hy'; rw [map_add]; exact add' _ _ hy hy') _ dy
  intro k l y dy hy
  unfold U
  by_cases e : p ≤ j+l
  · rw [L.good.proj_pos (C.mh.pure hx hy) e]
    exact cup x dx y dy j.toNat l.toNat (by omega) (P.pitch hx.2.1) (Q.pitch hy.2.1)
  rw [L.good.proj_neg (C.mh.pure hx hy) e]
  simpa using cup 0 (zero_mem _) y dy p 0 (by omega) (zero_mem _) (Q.ground _)

lemma join {I J : Type} [Fintype I] [Fintype J] {a : I → P.H} {b : J → Q.H}
    {f : I → ℕ} {g : J → ℕ}
    (s : Staff (P.D 1) P.F f a)
    (t : Staff (Q.D 1) Q.F g b) :
    Staff (L.D 2) L.F (fun k : J × I => g k.1 + f k.2) (fun k => C.cup (a k.2) (b k.1)) where
  mem k := C.mem _ (s.mem _) _ (t.mem _)
  mark := by
    rintro ⟨j, i⟩ p h
    exact L.good.f_anti (by simp only at h; omega)
      (C.mh.f _ _ _ (s.mark i _ le_rfl) _ (t.mark j _ le_rfl))
  span p := by
    apply C.high
    · intro x dx y dy u v l hx hy
      obtain ⟨m, hm, rfl⟩ := s.span u x dx hx
      obtain ⟨n, hn, rfl⟩ := t.span v y dy hy
      refine ⟨fun k => n k.1 * m k.2, ?_, ?_⟩
      · rintro ⟨j, i⟩ h
        simp only at *
        rcases lt_or_ge (g j) v with e|e
        · rw [hn _ e, zero_mul]
        rw [hm i (by omega), mul_zero]
      · simp [Fintype.sum_prod_type, Finset.smul_sum, mul_smul]
    · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
      exact ⟨fun i => m i + n i, fun i h => by simp only [hm i h, hn i h, add_zero],
        by simp [add_smul, Finset.sum_add_distrib]⟩
  free := by
    have u := (Fintype.linearIndependent_iff.mpr s.free).tmul_of_flat_left
      (Fintype.linearIndependent_iff.mpr t.free)
    have v := (u.map' _ (LinearMap.ker_eq_bot.mpr C.inj)).comp _ (Equiv.prodComm J I).injective
    exact Fintype.linearIndependent_iff.mp (by simpa [Function.comp_def] using v)

end Chorus

variable {X : Type} [TopologicalSpace X] {M : Stage X} {R : Scale M}
  {T : Beat R A} {U : Beat R B}

variable {I : Type} [Fintype I]

def Alphabet (P : Port M.dR) (α : I → Letter R) : Prop :=
  Staff (P.D 1) P.F (fun i => (α i).fuel) (fun i => P.per (α i).class)

lemma alphabet (P : Port M.dR) (r : P.Reads R.f)
    (van : ∀ z ∈ P.D 1, z ∈ P.F 2 → z = 0) :
    ∃ (I : Type) (_ : Fintype I) (α : I → Letter R), Alphabet P α := by
  obtain ⟨I, fin, f, b, s⟩ := Staff.choose (P.D 1) P.F (fun z _ => P.ground z)
    (fun _ l z dz hz => van z dz (P.anti l hz))
  choose a da ea using fun i => P.per.lift_deg (s.mem i) (P.bij.2 _)
  have ma (i) : a i ∈ (R.f (f i)).hIm := by rw [r, ea]; exact s.mark i _ le_rfl
  choose x hx mx dx ex using fun i => DG.Sub.hIm_deg (ma i) (da i)
  refine ⟨I, fin, fun i => ⟨f i, x i, dx i, hx i, mx i⟩, ?_⟩
  simpa only [Alphabet, Letter.class, ex, ea]

variable {α : I → Letter R} {d : ℕ}

def Bud.Tuned (b : Bud T d) (P : Port A) : Prop :=
  Staff (P.D 1) P.F b.fuel (fun i => P.per (b.label i))

lemma Chorus.advance (b : Bud T d) (S : Stair T U Z)
    {K : Port M.dR} {P : Port A} {Q : Port B} {L : Port Z} (C : Chorus K P L)
    (j : Q.H →ₗ[ℂ] L.H)
    (inj : ∀ x ∈ Q.D 1, j x = 0 → x = 0)
    (maps : ∀ x ∈ Q.D 1, j x ∈ L.D 2 ∧ ∀ p, x ∈ Q.F p → j x ∈ L.F p)
    (pull : ∀ x, L.per (S.j.H x) = j (Q.per x))
    (cup : ∀ v x, L.per (S.cup.H v x) = C.cup (K.per v) (P.per x))
    (r : Q.Reads U.f)
    (letters : Alphabet K α)
    (s : b.Tuned P) : (b.bloom S α).Tuned Q := by
  let e := b.bloom S α
  refine (C.join letters s).pull (-j) (by simpa) (by simpa) _
    (fun k => Q.per.deg₀ ((e.s.deg (e.n k)).cl _)) ?_ ?_
  · intro k p h
    exact Q.anti h ((r _ _).mp (DG.Sub.mem_hIm.mpr
      ⟨_, e.s.cycle (e.n k), e.s.mem (e.n k), rfl⟩))
  · rintro ⟨k, l⟩
    rw [LinearMap.neg_apply, ← pull, ← map_neg, b.bloom_label, cup]

lemma Port.reflects (P : Port A) (Q : Port B) (d)
    (f : P.H →ₗ[ℂ] Q.H) (mh : P.mh.Into Q.mh f)
    (inj : ∀ x ∈ P.D d, f x = 0 → x = 0) (x) (dx : x ∈ P.D d)
    (n : ℕ) (hx : f x ∈ Q.F n) : x ∈ P.F n := by
  let y := (P.mh.proj fun _ p => n ≤ p) x
  have dy : P.H.Deg d y :=
    ((P.part d).proj P.good P.good (map_add _) (fun _ p => n ≤ p) x).symm.trans
      (congrArg _ (show P.H.part d x = x from dx))
  have eq : f x = f y := (Q.good.proj_f_eq n _ hx).symm.trans
    (mh.proj P.good Q.good (map_add _) _ _)
  have e := inj (x-y) (sub_mem dx dy) (by rw [map_sub, eq, sub_self])
  rw [sub_eq_zero.mp e]
  exact P.good.proj_f ..

lemma Port.van (P : Port A) {f} (r : P.Reads f) {d n}
    (zero : ∀ v ∈ f n, A.Deg d v → v = 0)
    (y) (dy : y ∈ P.D d) (h : y ∈ P.F n) : y = 0 := by
  obtain ⟨x, dx, rfl⟩ := P.per.lift_deg₀ dy (P.bij.2 y)
  obtain ⟨v, hv, m, dv, rfl⟩ := DG.Sub.hIm_deg ((r _ _).mpr h) dx
  obtain rfl := zero _ m dv
  rw [DG.cl_zero, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
