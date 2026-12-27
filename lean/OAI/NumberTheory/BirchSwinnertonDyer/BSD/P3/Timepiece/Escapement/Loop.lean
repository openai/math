module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Tempo.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Transition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Quartz

/-!
# Returning to the first coefficient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Timepiece Comb
open SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open P2
open scoped RankMetric
open Tempo Refinement

variable {R : Realization} {n : ℕ} {p : Nat.Primes}

/-- Nakayama condition for evidence lifting. -/
theorem redWire_reflect (h : 1 ≤ n) (e : End (W R p n))
    (he : e * e = e) (hr : e.coeHom ≫ redWire R p h = 0) :
    e = 0 := by
  let ew : End (R.Wmod _) := e.coeHom.hom
  suffices ew = 0 by
    apply ObjectProperty.hom_ext
    exact this
  refine reflects_of_mod (p.1^1) n ?_ (f := R.trans (pow_dvd_pow _ h)) ?_ _ ?_ ?_
  · simp only [pow_one, ← Nat.cast_pow]
    exact R.Wmod_end_char _
  · rw [← nsmul_one]
    exact ((ShortComplex.exact_iff_image_eq_kernel _).mp (R.trans_exact _)).ge
  · exact congrArg (fun a : End (W R p n) => a.coeHom.hom) he
  · exact congrArg (fun a : W R p n ⟶ W R p 1 => a.hom) hr

/-- Reduce to the first coefficient (zero arrow in the trivial case). -/
def loop (R : Realization) (p : Nat.Primes) (n : ℕ) : W R p n ⟶ W R p 1 :=
  if h : 1 ≤ n then redWire R p h else 0

theorem loop_square {x : End (W R p n)} {y : End (W R p 1)}
    (h : ∀ h : 1 ≤ n, x.coeHom ≫ redWire R p h = redWire R p h ≫ y.coeHom) :
    x.coeHom ≫ loop R p n = loop R p n ≫ y.coeHom := by
  unfold loop
  split
  · exact h _
  · simp

theorem loop_reflect (e : End (W R p n))
    (he : e * e = e) (hr : e.coeHom ≫ loop R p n = 0) :
    e = 0 := by
  by_cases h : 1 ≤ n
  · exact redWire_reflect h e he (by simpa [loop,h] using hr)
  obtain rfl : n = 0 := by omega
  suffices hz : (1 : End (W R p 0)) = 0 by rw [← one_mul e, hz, zero_mul]
  apply ObjectProperty.hom_ext
  exact (show (1 : End (R.Wmod 1)) = 0 by
    simpa using R.Wmod_end_char 1)

theorem loop_full (S : Spin len p (W R p n)) (T : Spin len p (W R p 1))
    (h : S.toEvents.Intertwines T.toEvents (loop R p n))
    {U} (hm : MeasurableSet U) (hf : T.proj U = 1) :
    S.proj U = 1 := by
  suffices S.proj Uᶜ = 0 by rwa [S.compl hm, sub_eq_zero, eq_comm] at this
  refine loop_reflect _ (S.idempotent _) ((h Uᶜ).trans ?_)
  have : T.toEvents Uᶜ = 0 := (T.compl hm).trans (by rw [hf, sub_self])
  simp [this]

/-! ## One display on any pair -/

variable [R.World] {m : ℕ} {z : ℝ}

def angle (R : Realization) (k : Bool → Fob p) : Comb.Phase p :=
  Comb.phase p ((k false).kappa R)

omit [R.World] in
theorem angle_rotate (k : Bool → Fob p) (a : ℝ) :
    angle R (fun b => (k b).rot a) = angle R k + ↑a := by
  unfold angle
  rw [Fob.kappa_rot, phase_mul _ (Real.exp_pos _) (Fob.kappa_pos ..),
    phase_exp_neg, add_comm]

namespace Drama

variable (A : Drama R z p p n) (B : Drama R z p p m)
variable (e : Bool ↪ Axis z) (k : Bool → Fob p)

/-- Probe operator in a display. -/
def test (A : Drama R z p p n) (e : Bool ↪ Axis z) (k : Bool → Fob p) :
    Comb.Probe → End (W R p n) :=
  A.Z (.world p) e k

variable {A B e} {θ : W R p n ⟶ W R p m} {u : Ultrafilter ℕ} {α : ℝ}

theorem Z_of_sky
    (h : Nonempty (Sky u (fun _ => A) (fun _ => B) (AxBlock.of e) α
      ((reel R u).rawArrow _ _ (fun _ => θ))))
    (P P' : Carousel p) (k k') (hk : ∀ b, P'.fob (k' b) = (P.fob (k b)).rot α)
    (Z) :
    (A.Z P e k Z).coeHom ≫ θ = θ ≫ (B.Z P' e k' Z).coeHom := by
  obtain ⟨η⟩ := h
  have hw := η.run P P' k k' hk Z
  rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow] at hw
  exact reel_eq _ hw

theorem test_of_sky
    (h : Nonempty (Sky u (fun _ => A) (fun _ => B) (AxBlock.of e) α
      ((reel R u).rawArrow _ _ (fun _ => θ))))
    (k k' : Bool → Fob p) (hk : ∀ b, k' b = (k b).rot α) (Z) :
    (A.test e k Z).coeHom ≫ θ = θ ≫ (B.test e k' Z).coeHom :=
  Z_of_sky h (.world p) (.world p) k k' hk Z

theorem Shows.test {x : End (W R p n)} (h : A.Shows (AxBlock.of e) x) (k Z) :
    Commute x (A.test e k Z) :=
  test_of_sky (h.sky (pure 0)) k k (by simp) Z

variable (A e)

theorem test_mem (k Z) :
    A.test e k Z ∈ A.support (Set.range e) :=
  (A.mem_support _ _).mpr fun _ h => (h (AxBlock.of e) Set.Subset.rfl).test k Z

/-- Restrict to any subcollection of charts. -/
theorem Z_eq_test (P : Carousel p) (k : Bool → P.K) :
    A.Z P e k = A.test e (P.fob ∘ k) := by
  funext Z
  let u : Ultrafilter ℕ := pure 0
  have η := Sky.still (A := A) (A' := A) (B := AxBlock.of e) (θ := 𝟙 _) u (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have eq := Z_of_sky ⟨η⟩ P (.world p) k (P.fob ∘ k)
    (fun _ => (Fob.rot_zero _).symm) Z
  rw [Category.comp_id, Category.id_comp] at eq
  exact eq

def ReadsAll (S : Spin len p (W R p n)) : Prop :=
  ∀ (e : Bool ↪ Axis z) k, Display S (angle R k) (A.test e k)

/-- To read every world display at arbitrary precision it suffices to
connect all tests to a first-coefficient drama. -/
theorem exists_readsAll (A₁ : Drama R z p p 1)
    (h : ∀ e k Z, (A.test e k Z).coeHom ≫ loop R p n =
      loop R p n ≫ (A₁.test e k Z).coeHom) :
    ∃ S, A.ReadsAll S := by
  obtain ⟨S, hS⟩ := A₁.tuned (.world p)
  obtain ⟨T, hT⟩ := hS.lifts (loop R p n) loop_reflect
    (fun F => A.test F.axis F.kind)
    (fun F => h F.axis F.kind)
    (fun P Q hd U V => A.support.commute hd _ (A.test_mem P.axis P.kind U)
      _ (A.test_mem Q.axis Q.kind V))
  exact ⟨T, fun e k => hT ⟨e,k⟩⟩

theorem test_tendsto {F : ℕ → Drama R z p p n}
    (h : ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop →
      Nonempty (Sky u F (fun _ => A) (AxBlock.of e) 0 (𝟙 _)))
    (k Z) :
    Tendsto (fun i => (F i).test e k Z) atTop (𝓝 (A.test e k Z)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨η⟩ := h u hu
  have hw := η.run (.world p) (.world p) k k (fun _ => (Fob.rot_zero _).symm) Z
  rw [Category.comp_id, Category.id_comp] at hw
  have k := reel_tendsto hw
  exact tendsto_iff_dist_tendsto_zero.mpr k

end Drama
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
