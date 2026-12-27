module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Float

/-!
# Paired seats
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


open Brand PowerSeries.WithPiTopology

variable {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  {A B : Seat p R} {A' B' : Seat p S} {σ : R →+* S} {b : Branch p}

structure Stake (p : Nat.Primes) where
  d : Counter p
  P : Strike d.V

namespace Stake

variable (u : Stake p) (k : Bell p R) (l : Bell p S)

def table := k.z.mapMatrix u.P.q

lemma unit : IsUnit (u.table k).det :=
  (k.z.map_det u.P.q) ▸ u.P.unit.map k.z

def form : Staff R →ₗ[R] Staff R →ₗ[R] R :=
  Matrix.toBilin' (u.table k)

lemma cont : Continuous fun x : Staff R × Staff R => u.form k x.1 x.2 := by
  simp only [form,Matrix.toBilin'_apply]
  fun_prop

lemma single (i j) :
    u.form k (Pi.single i 1) (Pi.single j 1) = k.z (u.P.q i j) := by
  rw [form,Matrix.toBilin'_apply]
  simp [Pi.single_apply]; rfl

lemma form_cast [T2Space S] (c : Continuous σ) (x y) :
    σ (u.form k x y) = u.form l (σ ∘ x) (σ ∘ y) := by
  simp only [form,Matrix.toBilin'_apply,table,map_sum,map_mul,
    RingHom.mapMatrix_apply,Matrix.map_apply,k.toKey.cast l.toKey c, Function.comp_apply]

def In (A B : Seat p R) : Prop :=
  ∀ g x y, u.form k (A.act g x) (B.act g y) = k.χ g * u.form k x y

variable {u k}

def In.pair (h : u.In k A B) : CRep.Pair A.V B.V k.T :=
  ⟨u.form k, h, u.cont k⟩


variable (u k)

private lemma push_defect [T2Space S] (s : Stem A A' σ) (t : Stem B B' σ)
    (g x y) :
    σ (u.form k (A.act g x) (B.act g y)) = σ (k.χ g * u.form k x y) ↔
      u.form l (A'.act g (σ ∘ x)) (B'.act g (σ ∘ y)) =
        l.χ g * u.form l (σ ∘ x) (σ ∘ y) := by
  rw [u.form_cast k l s.cont,map_mul,u.form_cast k l s.cont,
    k.toKey.cast_χ l.toKey s.cont]
  have a : σ ∘ A.act g x = _ := s.comm g x
  have b : σ ∘ B.act g y = _ := t.comm g y
  rw [a,b]; rfl

lemma push [T2Space S] (h : u.In k A B) (s : Stem A A' σ) (t : Stem B B' σ) :
    u.In l A' B' := by
  intro g x y
  suffices (u.form l).compl₁₂ (A'.act g) (B'.act g) = l.χ g • u.form l from
    congrArg (· x y) this
  refine LinearMap.ext_basis (Pi.basisFun S _) (Pi.basisFun S _) (fun i j => ?_)
  have single (a) : Pi.basisFun S (Fin 2) a = σ ∘ Pi.single a 1 := by
    ext; simp [Pi.single_apply,apply_ite σ]
  rw [single,single]
  exact (u.push_defect k l s t g _ _).mp (by rw [h])


open _root_.CategoryTheory CategoryTheory

abbrev changeRep (n : ℤ) : (u.d.V.atT n).V ⟶ (u.d.rational n).V :=
  (u.d.V.atT n).c.etIso.hom

lemma change_basis (n i) : u.changeRep n ((u.d.V.atT n).b i) = Pi.single i 1 := by
  change (u.d.V.atT n).b.equivFun _ = _
  ext; simp [Pi.single_apply,eq_comm]

lemma change_form (n x y) :
    u.form (Bell.rat p) (u.changeRep n x) (u.changeRep (-n) y) =
      (u.P.pair n).map x y := by
  suffices (u.form (Bell.rat p)).compl₁₂ (u.changeRep n).hom (u.changeRep (-n)).hom =
    (u.P.pair n).map from congrArg (· x y) this
  refine LinearMap.ext_basis (u.d.V.atT n).b (u.d.V.atT (-n)).b (fun i j => ?_)
  change u.form (Bell.rat p) (u.changeRep n _) (u.changeRep (-n) _) = _
  rw [u.change_basis,u.change_basis,u.single]
  exact (u.P.entry n i j).symm

lemma rational (n) : u.In (Bell.rat p) (u.d.rational n) (u.d.rational (-n)) := by
  have surj (m) : Surjective (u.changeRep m) :=
    (u.d.V.atT m).b.equivFun.surjective
  intro g x y
  obtain ⟨x,rfl⟩ := surj n x
  obtain ⟨y,rfl⟩ := surj (-n) y
  change u.form _ ((u.d.rational n).V.ρ g _) ((u.d.rational (-n)).V.ρ g _) = _
  rw [← (u.changeRep n).comm,← (u.changeRep (-n)).comm,
    u.change_form,u.change_form]
  exact (u.P.pair n).comm ..


lemma whole (b : Branch p) : u.In (Bell.whole p) (u.d.top b) (u.d.back (-b)) := by
  intro g x y
  refine ev_dense b (fun n hn _ => ?_)
  exact (u.push_defect (Bell.whole p) (Bell.rat p)
    ((u.d.plays _ _).stem (u.d.plays_ev hn) (continuous_ev ..) (fun _ => rfl))
    ((u.d.plays _ _).stem (u.d.plays_ev hn.negative) (continuous_ev ..) (ev_reverse p n))
    g x y).mpr (u.rational n ..)

lemma plays [T2Space R] {φ ψ : Λ p →+* R} (a : u.d.Plays b A φ) (d : u.d.Plays (-b) B ψ)
    (c : Continuous φ) (e : ∀ x, φ (reverse p x) = ψ x) :
    u.In k A B :=
  u.push _ _ (u.whole b) ((u.d.plays _ _).stem a c (fun _ => rfl)) ((u.d.plays _ _).stem d c e)

end Stake

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
