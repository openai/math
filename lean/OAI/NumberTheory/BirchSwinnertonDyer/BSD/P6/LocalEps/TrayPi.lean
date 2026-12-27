module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioPi

/-!
# Sum of column liabilities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common.Hodge Module Pay
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}


variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S} {ι : Type}

namespace Trio

lemma Pure.pi {A : ι → Trio R} (h : ∀ i, (A i).Pure) : (Trio.pi A).Pure :=
  haveI : ∀ i, Subsingleton (A i).H0 := fun i => (h i).zero
  haveI : ∀ i, Subsingleton (A i).H2 := fun i => (h i).two
  ⟨(piH0 A).injective.subsingleton, (piH2 A).injective.subsingleton⟩

def Pass.pi {A B : ι → Trio R} (f : ∀ i, Pass (A i) (B i)) :
    Pass (Trio.pi A) (Trio.pi B) where
  h0 := (piH0 A).trans ((LinearEquiv.piCongrRight (fun i => (f i).h0)).trans (piH0 B).symm)
  h1 := (piH1 A).trans ((LinearEquiv.piCongrRight (fun i => (f i).h1)).trans (piH1 B).symm)
  h2 := (piH2 A).trans ((LinearEquiv.piCongrRight (fun i => (f i).h2)).trans (piH2 B).symm)

lemma Pass.pi_h1 {A B : ι → Trio R} (f : ∀ i, Pass (A i) (B i)) (x i) :
    (proj B i).h1 ((Pass.pi f).h1 x) = (f i).h1 ((proj A i).h1 x) := by
  simp [Pass.pi]

def piFrame [Fintype ι] {κ : ι → Type}
    (A : ι → Trio R) (x : ∀ i, Basis (κ i) R (A i).H1) :
    Basis (Σ i, κ i) R (pi A).H1 :=
  (Pi.basis x).map (piH1 A).symm

lemma piFrame_apply [Fintype ι] [DecidableEq ι] {κ : ι → Type}
    (A : ι → Trio R) (x : ∀ i, Basis (κ i) R (A i).H1) (i j) :
    piFrame A x ⟨i,j⟩ = (single A i).h1 (x i j) := by
  apply (piH1 A).injective
  rw [piFrame,Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basis_apply]
  ext
  simp

lemma h1_pi_single [DecidableEq ι]
    {A : ι → Trio R} {B : ι → Trio S} (f : ∀ i, Map σ (A i) (B i))
    (i) (x : (A i).H1) :
    (piMap f).h1 ((single A i).h1 x) = (single B i).h1 ((f i).h1 x) := by
  rw [← Map.comp_h1, ← single_piMap, Map.comp_h1]

end Trio

section
variable [Fintype ι] {I : ι → Tracks}

abbrev Tracks.pi (I : ι → Tracks) : Tracks where
  I0 := Σ i, (I i).I0
  I1 := Σ i, (I i).I1
  I2 := Σ i, (I i).I2

abbrev Music.pi (M : ∀ i, Music R (I i)) : Music R (Tracks.pi I) where
  C := Trio.pi fun i => (M i).C
  b0 := Pi.basis fun i => (M i).b0
  b1 := Pi.basis fun i => (M i).b1
  b2 := Pi.basis fun i => (M i).b2

def Music.Map.pi {M : ∀ i, Music R (I i)} {N : ∀ i, Music S (I i)}
    (f : ∀ i, Music.Map σ (M i) (N i)) :
    Music.Map σ (Music.pi M) (Music.pi N) where
  m := Trio.piMap fun i => (f i).m
  b0 := by
    classical
    rintro ⟨i,j⟩
    simp only [Music.pi,Pi.basis_apply]
    rw [← (f i).m_b0,Pi.single_op (fun i => (f i).m.f0) (fun i => map_zero _)]
    rfl
  b1 := by
    classical
    rintro ⟨i,j⟩
    simp only [Music.pi,Pi.basis_apply]
    rw [← (f i).m_b1,Pi.single_op (fun i => (f i).m.f1) (fun i => map_zero _)]
    rfl
  b2 := by
    classical
    rintro ⟨i,j⟩
    simp only [Music.pi,Pi.basis_apply]
    rw [← (f i).m_b2,Pi.single_op (fun i => (f i).m.f2) (fun i => map_zero _)]
    rfl

end

namespace Tray

abbrev pi (A : ι → Tray D) : Tray D where
  disc := Trio.pi fun i => (A i).disc
  bot := Trio.pi fun i => (A i).bot
  top := Trio.pi fun i => (A i).top
  low := Trio.piMap fun i => (A i).low
  high := Trio.piMap fun i => (A i).high

def Rewrite.pi {A B : ι → Tray D} (f : ∀ i, Rewrite (A i) (B i)) :
    Rewrite (Tray.pi A) (Tray.pi B) where
  disc := Trio.Pass.pi fun i => (f i).disc
  bot := Trio.Pass.pi fun i => (f i).bot
  top := Trio.Pass.pi fun i => (f i).top
  low x := (Trio.piH1 _).injective (by
    ext i
    simp only [Tray.pi,Trio.piH1_apply,Trio.Pass.pi_h1,Trio.piMap_h1]
    exact (f i).low _)
  high x := (Trio.piH1 _).injective (by
    ext i
    simp only [Tray.pi,Trio.piH1_apply,Trio.Pass.pi_h1,Trio.piMap_h1]
    exact (f i).high _)

variable [Fintype ι]

abbrev Model.pi (M : ι → Model D) : Model D where
  I := Tracks.pi fun i => (M i).I
  disc := Music.pi fun i => (M i).disc
  bot := Music.pi fun i => (M i).bot
  top := Music.pi fun i => (M i).top
  low := Music.Map.pi fun i => (M i).low
  high := Music.Map.pi fun i => (M i).high

def Setup.pi {A : ι → Tray D} (s : ∀ i, (A i).Setup) :
    (Tray.pi A).Setup where
  m := Model.pi fun i => (s i).m
  e := Rewrite.pi fun i => (s i).e

lemma Ready.pi {A : ι → Tray D} (h : ∀ i, (A i).Ready) : (Tray.pi A).Ready where
  setup := ⟨Setup.pi fun i => (h i).setup.some⟩
  bp := Trio.Pure.pi fun i => (h i).bp
  tp := Trio.Pure.pi fun i => (h i).tp

variable {κ : ι → Type} [∀ i, Fintype (κ i)]

section Columns

variable [DecidableEq ι]

open Trio (proj single piH1)

def listed (A : ι → Trio R) (v : ∀ i, κ i → (A i).H1) (j : Σ i, κ i) :
    (Trio.pi A).H1 :=
  (single A j.1).h1 (v j.1 j.2)

lemma band_listed (A : ι → Trio R) (v : ∀ i, κ i → (A i).H1) (r) (i) :
    (proj A i).h1 (band R (listed A v) r) = band R (v i) (fun j => r ⟨i,j⟩) := by
  simp only [band_apply,Fintype.sum_sigma,listed,map_sum,map_smul,Trio.single_h1]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma rest_listed (A : ι → Trio R) (v : ∀ i, κ i → (A i).H1) :
    Nonempty (Rest R (listed A v) ≃ₗ[R] ∀ i, Rest R (v i)) := by
  let f := LinearMap.pi fun i => (band R (v i)).range.mkQ.comp (proj A i).h1
  have hs : Surjective f := by
    intro x
    choose y hy using fun i => (band R (v i)).range.mkQ_surjective (x i)
    exact ⟨(piH1 A).symm y, funext fun i => by simp [f,hy]⟩
  have he : Function.Exact (band R (listed A v)) f := by
    intro x
    have : f x = 0 ↔ ∀ i, (proj A i).h1 x ∈ (band R (v i)).range := by
      rw [funext_iff]
      exact forall_congr' (fun i => Submodule.Quotient.mk_eq_zero _)
    rw [this]
    constructor
    · intro hx
      choose r hr using hx
      refine ⟨(fun j => r j.1 j.2), (piH1 A).injective (funext fun i => ?_)⟩
      rw [Trio.piH1_apply, band_listed]
      exact hr i
    · rintro ⟨r,rfl⟩ i
      rw [band_listed]
      exact ⟨_,rfl⟩
  exact ⟨he.linearEquivOfSurjective hs⟩

end Columns

variable (A : ι → Tray D)

lemma due_pi [DecidableEq ι] (v : ∀ i, κ i → (A i).disc.H1)
    (h : ∀ i, (A i).Covered (v i)) :
    (pi A).due (listed _ v) = ∑ i, (A i).due (v i) := by
  obtain ⟨e⟩ := rest_listed _ v
  unfold due
  rw [cost_congr e,cost_pi _ (fun i => (h i).short), Finset.sum_sub_distrib]
  congr 1
  exact (cost_congr (Trio.piH2 _)).trans (cost_pi _ (fun i => (h i).shortTwo))

lemma gap_pi (h : ∀ i, (A i).Ready)
    (x : ∀ i, Basis (κ i) K (A i).bot.H1) (y : ∀ i, Basis (κ i) K (A i).top.H1) :
    (pi A).gap (Trio.piFrame _ x) (Trio.piFrame _ y) =
    ∑ i, (A i).gap (x i) (y i) := by
  classical
  choose v hx hy using fun i => (h i).columns (x i) (y i)
  refine ((Ready.pi h).settles (listed _ v) _ _ ?_ ?_).eq_of
    (ColumnDisc.Settles.sum (fun i => (h i).settles _ _ _ (hx i) (hy i)) _)
    (due_pi A v (fun i => (h i).covered _ _ (hy i)))
  · rintro ⟨i,j⟩
    rw [Trio.piFrame_apply, ← hx]; exact Trio.h1_pi_single (fun i => (A i).low) i _
  · rintro ⟨i,j⟩
    rw [Trio.piFrame_apply, ← hy]; exact Trio.h1_pi_single (fun i => (A i).high) i _

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
