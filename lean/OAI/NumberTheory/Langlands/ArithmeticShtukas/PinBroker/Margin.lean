module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Bell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Fee
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Climate
import OAI.NumberTheory.Langlands.Price.Display

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker

open _root_.CategoryTheory Laureate Galley LatticeModifications Supply DG Stitch

/-! ## Uniformity of the settlement margin -/

variable {G W : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The warranty domains are ample to test gaps. -/
@[expose] def Ample (s : Climate G W) (allowed : Set W → Prop) : Prop :=
  ∀ w : W, ∀ ε : ℝ, 0 < ε → ∃ v, dist v w < ε ∧ ∃ K, allowed K ∧ s.Booked v K

private lemma uniform {D : TriCat.{0}} {P : Price D} {v : W →ₗ[ℝ] (D → ℝ)}
    (hv : Bill.Sound P v) (m : ℝ) (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x y < δ → ∀ z, P.mass z = m → |v x z - v y z| ≤ ε := by
  obtain ⟨k,h⟩ := hv.bound
  let M := |k*m| + 1
  have pos : 0 < M := by dsimp [M]; positivity
  refine ⟨ε / M, by positivity, fun x y lt z hz => ?_⟩
  have h := h (x-y) z
  rw [map_sub, Pi.sub_apply, hz, ← dist_eq_norm] at h
  calc
    _ ≤ dist x y * (k*m) := by apply h.trans_eq; ring
    _ ≤ dist x y * M := by
      gcongr
      exact (le_abs_self _).trans (by unfold M; linarith)
    _ ≤ ε := ((lt_div_iff₀ pos).mp lt).le

open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}

@[expose] def Sobers (c : Laureate.Cup r) (s : Climate G W) (K : Set W)
    (v : W → r.o.D.Obj → ℝ) : Prop :=
  ∀ a : c.C.Obj, ∀ f : DyeIndex → r.o.D.Obj,
    (∀ σ, Nonempty ((c.u σ).ob a ≅ c.d.ob (f σ))) →
    ∀ u, s.Booked u K → ∀ t : ℝ, t ≠ 0 →
    (∀ σ, |v u (f σ) - (if σ 0 = 0 then t else 0)| ≤ |t|/4) → False

theorem no_burst {c : Laureate.Cup r} {s : Climate G W} {allowed}
    {v : W →ₗ[ℝ] (r.o.D.Obj → ℝ)} {q : r.o.D.Obj → ℂ} {p : Zone F}
    (ample : Ample s allowed) (h : c.Clear)
    (bound : Bill.Sound (r.o.price p) v)
    (trial : ∀ T, allowed T → Sobers c s T v)
    (re : ∃ u, ∀ X, v u X = (q X).re)
    (im : ∃ u, ∀ X, v u X = (q X).im) :
    ¬ Arch.Burst r.o q c.d c.u := by
  rintro ⟨a,z,ne,b⟩
  choose f iso fee using b
  obtain ⟨u,t,nt,gap⟩ : ∃ u, ∃ t : ℝ, t ≠ 0 ∧ ∀ σ,
      v u (f σ) = if σ 0 = 0 then t else 0 := by
    by_cases k : z.re ≠ 0
    · obtain ⟨u,h⟩ := re
      exact ⟨u,_,k,fun σ => by rw [h,fee]; split <;> rfl⟩
    · obtain ⟨u,h⟩ := im
      have k' : z.im ≠ 0 := fun e => ne (Complex.ext (not_not.mp k) e)
      exact ⟨u,_,k',fun σ => by rw [h,fee]; split <;> rfl⟩
  obtain ⟨δ,pos,cont⟩ := uniform bound ((c.priceC p).mass a) (|t|/4)
    (div_pos (abs_pos.mpr nt) (by norm_num))
  obtain ⟨x,hx,T,ok,b⟩ := ample u δ pos
  refine trial T ok a f iso x b t nt (fun σ => ?_)
  rw [← gap]
  apply cont x u hx
  rw [← (h.upgrade p).mass, ← (h.pin p σ).mass]
  exact (c.priceP p).mass_iso (iso σ).some.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker
