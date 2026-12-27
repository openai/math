module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Weigh

/-!
# Price of a cohomology basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Module
variable {R S : Type} [CommRing R] [CommRing S]
  (p : Nat.Primes) {K : Type} [NormedField K]


structure Trio.Pure (A : Trio R) : Prop where
  zero : Subsingleton A.H0
  two : Subsingleton A.H2

namespace Trio
namespace Pure

variable {A : Trio R}

lemma mk' (hi : Injective A.d0) (hs : Surjective A.d1) : A.Pure :=
  ⟨A.h0_subsingleton_iff.mpr hi, A.h2_subsingleton_iff.mpr hs⟩

lemma injective (h : A.Pure) : Injective A.d0 := A.h0_subsingleton_iff.mp h.zero

lemma surjective (h : A.Pure) : Surjective A.d1 := A.h2_subsingleton_iff.mp h.two

lemma injective' (h : A.Pure) : Injective A.d0' :=
  fun _ _ he => h.injective (congrArg Subtype.val he)

lemma exact (A : Trio R) : Function.Exact A.Z.subtype A.d1 :=
  fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

end Pure

lemma Map.Quasi.pure_iff {σ : R →+* S} {A : Trio R} {B : Trio S}
    {f : Map σ A B} (hf : f.Quasi) :
    A.Pure ↔ B.Pure :=
  ⟨fun ⟨_,_⟩ => ⟨hf.bij0.2.subsingleton, hf.bij2.2.subsingleton⟩,
   fun ⟨_,_⟩ => ⟨hf.bij0.1.subsingleton, hf.bij2.1.subsingleton⟩⟩

end Trio

namespace Music

variable {I : Tracks}

section
variable (M : Music R I)

lemma finite0 : Module.Finite R M.C.X0 := Module.Finite.of_basis M.b0

lemma free0 : Module.Free R M.C.X0 := Module.Free.of_basis M.b0

lemma finite1 : Module.Finite R M.C.X1 := Module.Finite.of_basis M.b1

lemma free1 : Module.Free R M.C.X1 := Module.Free.of_basis M.b1

lemma finite2 : Module.Finite R M.C.X2 := Module.Finite.of_basis M.b2

lemma free2 : Module.Free R M.C.X2 := Module.Free.of_basis M.b2

lemma finiteH2 : Module.Finite R M.C.H2 :=
  haveI := M.finite2
  .of_surjective M.C.q2 M.C.q2_surjective

lemma finiteH1 [IsNoetherianRing R] : Module.Finite R M.C.H1 :=
  haveI := M.finite1
  .of_surjective M.C.q1 M.C.q1_surjective

variable {ι : Type}

/-- Complete a cohomology basis out to an adapted basis of degree one. -/
structure Dress (x : Basis ι R M.C.H1) where
  z : Basis (I.I0 ⊕ ι) R M.C.Z
  u : Basis I.I2 R M.C.X2
  b : Basis ((I.I0 ⊕ ι) ⊕ I.I2) R M.C.X1
  low : Interlude M.C.d0' M.C.q1 M.b0 x z
  high : Interlude M.C.Z.subtype M.C.d1 z u b

variable (h : M.C.Pure) (x : Basis ι R M.C.H1)
include h

lemma exists_dress : Nonempty (M.Dress x) := by
  obtain ⟨z,hz⟩ := Interlude.exists _ _ M.b0 x h.injective'
    (fun _ => M.C.q1_eq_zero') M.C.q1_surjective
  obtain ⟨b,hb⟩ := Interlude.exists _ _ z M.b2 M.C.Z.subtype_injective
    (Trio.Pure.exact M.C) h.surjective
  exact ⟨z,M.b2,b,hz,hb⟩

lemma card_eq_charge [Nontrivial R] [Fintype ι]
    (x : Basis ι R M.C.H1) :
    (Fintype.card ι : ℤ) = I.charge := by
  obtain ⟨d⟩ := M.exists_dress h x
  unfold Tracks.charge
  rw [Fintype.card_congr (M.b1.indexEquiv d.b), Fintype.card_sum, Fintype.card_sum]
  omega

omit h in
/-- Three blocks of columns: boundaries, cycles, lifts. -/
def cols (v : ι → M.C.Z) (y : I.I2 → M.C.X1) :
    (I.I0 ⊕ ι) ⊕ I.I2 → M.C.X1 :=
  Sum.elim (Sum.elim (fun i => M.C.d0 (M.b0 i)) (fun i => v i)) y

lemma exists_dress_cols (v : ι → M.C.Z) (hv : ∀ i, M.C.q1 (v i) = x i)
    (u : Basis I.I2 R M.C.X2) (y : I.I2 → M.C.X1) (hy : ∀ i, M.C.d1 (y i) = u i) :
    ∃ d : M.Dress x, d.u = u ∧ ⇑d.b = M.cols v y := by
  obtain ⟨z,hz,hv'⟩ := Interlude.exists_lift _ _ M.b0 x h.injective'
    (fun _ => M.C.q1_eq_zero') v hv
  obtain ⟨b,hb,hy'⟩ := Interlude.exists_lift _ _ z u M.C.Z.subtype_injective
    (Trio.Pure.exact M.C) y hy
  refine ⟨⟨z,u,b,hz,hb⟩, rfl, funext ?_⟩
  change ∀ i, b i = _
  rintro ((i|i)|i)
  · rw [← hb.left, ← hz.left]; rfl
  · rw [← hb.left, hv']; rfl
  · exact hy' i

end

lemma finrank_eq_charge {F : Type} [Field F] (M : Music F I) (h : M.C.Pure) :
    (finrank F M.C.H1 : ℤ) = I.charge := by
  have := M.finiteH1
  simpa using M.card_eq_charge h (finBasis F M.C.H1)

section

variable (M : Music K I) {ι κ : Type}

/-- Valuation of the basis in inverse determinant of complex,
used on models pure in degree one. -/
@[no_expose] def price (x : Basis ι K M.C.H1) : ℝ :=
  Classical.epsilon fun r => ∃ d : M.Dress x,
    weigh p M.b1 d.b - weigh p M.b2 d.u = r

variable {M} [Fintype ι] {x : Basis ι K M.C.H1} {y : Basis κ K M.C.H1}

lemma Dress.change (d : M.Dress x) (e : M.Dress y) :
    weigh p M.b1 d.b - weigh p M.b2 d.u + weigh p x y =
    weigh p M.b1 e.b - weigh p M.b2 e.u := by
  rw [← weigh_trans p M.b1 d.b e.b, ← weigh_trans p M.b2 d.u e.u,
    d.high.weigh p e.high, d.low.weigh p e.low, weigh_self]
  ring

lemma Dress.price (d : M.Dress x) :
    M.price p x = weigh p M.b1 d.b - weigh p M.b2 d.u := by
  obtain ⟨e,he⟩ : ∃ e : M.Dress x, weigh p M.b1 e.b - weigh p M.b2 e.u = M.price p x :=
    Classical.epsilon_spec (p := fun r => ∃ e : M.Dress x,
      weigh p M.b1 e.b - weigh p M.b2 e.u = r) ⟨_, d,rfl⟩
  rw [← he, ← d.change p e, weigh_self, add_zero]

lemma price_change (h : M.C.Pure) (x : Basis ι K M.C.H1) (y : Basis κ K M.C.H1) :
    M.price p x + weigh p x y = M.price p y := by
  obtain ⟨d⟩ := M.exists_dress h x
  obtain ⟨e⟩ := M.exists_dress h y
  let := Fintype.ofEquiv ι (x.indexEquiv y)
  rw [d.price, e.price, d.change p e]

lemma price_reindex (h : M.C.Pure) (x : Basis ι K M.C.H1) (i : ι ≃ κ) :
    M.price p (x.reindex i) = M.price p x := by
  rw [← price_change p h x, weigh_reindex, weigh_self, add_zero]

end

namespace Map

variable {ι : Type}

lemma cols_map {M : Music R I} {N : Music S I} {σ : R →+* S}
    (f : Map σ M N) (v : ι → M.C.Z) (y : I.I2 → M.C.X1) :
    N.cols (f.m.z ∘ v) (f.m.f1 ∘ y) = f.m.f1 ∘ M.cols v y := by
  funext i
  rcases i with ((i|i)|i)
  · exact (show N.C.d0 (N.b0 i) = _ by rw [← f.m_b0, f.m.comm0]; rfl)
  · rfl
  · rfl

end Map
end Music
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

/-! Exact costs, keeping the scalars in Glow's price calculations.
We fix arbitrary orientations depending **only** on shapes and index sets. -/

open Module
open scoped Classical

abbrev Tracks.Center (I : Tracks) (ι : Type) := (I.I0 ⊕ ι) ⊕ I.I2
def Tracks.Balanced (I : Tracks) (ι : Type) := Nonempty (I.I1 ≃ I.Center ι)

def Tracks.Balanced.order {I : Tracks} {ι : Type} (h : I.Balanced ι) :
    I.I1 ≃ I.Center ι :=
  Classical.choice h

variable {R S : Type} [CommRing R] [CommRing S]
  (p : Nat.Primes) {K : Type} [NormedField K]
  {I : Tracks} {ι : Type}

namespace Music

/-- Price before taking valuation. -/
@[no_expose] def rawCost (M : Music R I) (x : Basis ι R M.C.H1) : R :=
  Classical.epsilon fun r =>
    ∃ (d : M.Dress x) (h : I.Balanced ι), d.u = M.b2 ∧ M.b1.det (d.b ∘ h.order) = r

variable (M : Music R I)

lemma balanced [Nontrivial R] (h : M.C.Pure) (x : Basis ι R M.C.H1) :
    I.Balanced ι := by
  obtain ⟨d⟩ := M.exists_dress h x
  exact ⟨M.b1.indexEquiv d.b⟩

private lemma rawCost_spec (hI : I.Balanced ι) (h : M.C.Pure) (x : Basis ι R M.C.H1) :
    ∃ (d : M.Dress x) (_ : I.Balanced ι), d.u = M.b2 ∧ M.b1.det (d.b ∘ hI.order) = M.rawCost x := by
  unfold rawCost
  apply Classical.epsilon_spec (p := fun r =>
    ∃ (d : M.Dress x) (h : I.Balanced ι), d.u = M.b2 ∧ M.b1.det (d.b ∘ h.order) = r)
  choose v hv using fun i => M.C.q1_surjective (x i)
  choose y hy using fun i => h.surjective (M.b2 i)
  obtain ⟨d,hd,-⟩ := M.exists_dress_cols h x v hv M.b2 y hy
  exact ⟨_,d,hI,hd,rfl⟩

variable [Fintype ι]

lemma rawCost_unit [Nontrivial R] (h : M.C.Pure) (x : Basis ι R M.C.H1) : IsUnit (M.rawCost x) := by
  obtain ⟨d,hI,-,hd⟩ := M.rawCost_spec (M.balanced h x) h x
  rw [← hd, ← Basis.det_reindex]
  exact Basis.isUnit_det ..

private lemma rawCost_det [DecidableEq ι]
    (hI : I.Balanced ι) (h : M.C.Pure)
    (x : Basis ι R M.C.H1) {y : Basis ι R M.C.H1} (d : M.Dress y) :
    M.rawCost x * x.det y * M.b2.det d.u = M.b1.det (d.b ∘ hI.order) := by
  obtain ⟨e,-,heu,he⟩ := M.rawCost_spec hI h x
  rw [← he, ← Basis.det_reindex, ← Basis.det_reindex, mul_assoc, ← heu]
  rw [← Basis.det_mul_det (b' := e.b) (b'' := d.b),
    e.high.det d.high, e.low.det d.low, Basis.det_self, one_mul]

lemma rawCost_change [Nontrivial R] [DecidableEq ι]
    (h : M.C.Pure) (x y : Basis ι R M.C.H1) :
    M.rawCost x * x.det y = M.rawCost y := by
  obtain ⟨d,hI,hdu,hd⟩ := M.rawCost_spec (M.balanced h x) h y
  rw [← hd, ← M.rawCost_det hI h x d, hdu, Basis.det_self, mul_one]

lemma Dress.rawCost [d₁ : DecidableEq I.I1] [d₂ : DecidableEq I.I2]
    {M : Music R I} {x : Basis ι R M.C.H1}
    (d : M.Dress x) (hI : I.Balanced ι) (h : M.C.Pure) :
    M.rawCost x * M.b2.det d.u = M.b1.det (d.b ∘ hI.order) := by
  obtain rfl : d₁ = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  obtain rfl : d₂ = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  rw [← M.rawCost_det hI h x d, Basis.det_self, mul_one]

lemma pitch_rawCost (M : Music K I)
    (h : M.C.Pure) (x : Basis ι K M.C.H1) :
    pitch p (M.rawCost x) = M.price p x := by
  obtain ⟨d,hI,hdu,hd⟩ := M.rawCost_spec (M.balanced h x) h x
  rw [d.price, weigh_eq _ _ _ hI.order, hdu, weigh_self, sub_zero, hd]

lemma det_cols [d₁ : DecidableEq I.I1] [d₂ : DecidableEq I.I2] [DecidableEq ι]
    (hI : I.Balanced ι) (h : M.C.Pure) (x : Basis ι R M.C.H1)
    (v : ι → M.C.Z) (y : I.I2 → M.C.X1) :
    M.b1.det (M.cols v y ∘ hI.order) =
      M.rawCost x * x.det (M.C.q1 ∘ v) * M.b2.det (M.C.d1 ∘ y) := by
  obtain rfl : d₁ = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  obtain rfl : d₂ = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  obtain ⟨e,-,heu,he⟩ := M.rawCost_spec hI h x
  rw [← Basis.det_reindex, ((M.b1.reindex _).det.eq_smul_basis_det e.b),
    AlternatingMap.smul_apply, Basis.det_reindex, he, smul_eq_mul, mul_assoc]
  let z := Sum.elim (M.C.d0' ∘ M.b0) v
  have hz := e.low.rows M.b0 z (M.C.q1 ∘ v) (fun _ => rfl)
    (fun i => M.C.q1_d0' _) (fun _ => rfl)
  have hleft : ∀ i, M.C.Z.subtype (z i) = M.cols v y (.inl i) := by rintro (_|_) <;> rfl
  rw [e.high.rows z _ (M.C.d1 ∘ y) hleft
      (fun i => by rw [← hleft]; exact (z i).prop) (fun _ => rfl),
    hz, Basis.det_self, one_mul, heu]

variable {M} {N : Music S I} {σ : R →+* S}

lemma Map.det_cols [DecidableEq I.I1] [DecidableEq I.I2] [DecidableEq ι]
    (f : Map σ M N) (hI : I.Balanced ι) (h : N.C.Pure) (x : Basis ι S N.C.H1)
    (v : ι → M.C.Z) (z : ι → M.C.H1) (hv : ∀ i, M.C.q1 (v i) = z i)
    (y : I.I2 → M.C.X1) (u : I.I2 → M.C.X2) (hy : ∀ i, M.C.d1 (y i) = u i) :
    σ (M.b1.det (M.cols v y ∘ hI.order)) =
      N.rawCost x * x.det (f.m.h1 ∘ z) * σ (M.b2.det u) := by
  rw [← f.b1.det, ← Function.comp_assoc, ← f.cols_map v y, ← f.b2.det, N.det_cols hI h x]
  simp only [show N.C.q1 ∘ f.m.z ∘ v = f.m.h1 ∘ z from funext fun i =>
      by simp [← f.m.h1_q1, hv],
    show N.C.d1 ∘ f.m.f1 ∘ y = f.m.f2 ∘ u from funext fun i =>
      by simp [f.m.comm1, hy]]

lemma Map.rawCost [Nontrivial R]
    (f : Map σ M N) (h : M.C.Pure) (h' : N.C.Pure)
    (x : Basis ι R M.C.H1) (x' : Basis ι S N.C.H1) (hx : InTune x x' f.m.h1) :
    σ (M.rawCost x) = N.rawCost x' := by
  choose v hv using fun i => M.C.q1_surjective (x i)
  choose y hy using fun i => h.surjective (M.b2 i)
  have hI := M.balanced h x
  simpa only [M.det_cols hI h x, show M.C.q1 ∘ v = ⇑x from funext hv,
    show M.C.d1 ∘ y = ⇑M.b2 from funext hy, show f.m.h1 ∘ x = ⇑x' from funext hx.app,
    Basis.det_self, map_one, mul_one] using f.det_cols hI h' x' v x hv y M.b2 hy

end Music

namespace Music
namespace Map

lemma price {L : Type} [NormedField L] [Fintype ι]
    {M : Music K I} {N : Music L I} {σ : K →+* L}
    (f : Map σ M N) (h : M.C.Pure) (h' : N.C.Pure) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (x : Basis ι K M.C.H1) (x' : Basis ι L N.C.H1)
    (hx : InTune x x' f.m.h1) :
    N.price p x' = M.price p x := by
  rw [← N.pitch_rawCost p h', ← M.pitch_rawCost p h, ← f.rawCost h h' x x' hx,
    pitch_congr p (hσ _)]

end Map
end Music
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
