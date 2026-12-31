module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Tether.Relation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lines

/-!
# Edges of the star diagram

Wrapping the Rack as a diagram of additive relations.
To memoize the correspondence of relation edges (on arrays)
with slot maps (on scalars), we use a `Cable`.

-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

open Fabric CX Function

section
variable {τ A B C : Type} {f : A → B} {g : B → C}

abbrev vec (f : A → B) (z : τ → A) : τ → B := fun i => f (z i)

lemma vec_surj (h : Surjective f) : Surjective (vec (τ:=τ) f) := by
  intro z
  choose w hw using fun i => h (z i)
  exact ⟨w,funext hw⟩

lemma vec_bij (h : Bijective f) : Bijective (vec (τ:=τ) f) :=
  ⟨fun _ _ e => funext fun i => h.1 (congrFun e i), vec_surj h.2⟩

lemma vec_exact [Zero C] (h : Exact f g) : Exact (vec (τ:=τ) f) (vec g) := by
  intro z
  constructor
  · intro hz
    have k (i : τ) : ∃ a, f a = z i := (h _).mp (congrFun hz i)
    choose a ha using k
    exact ⟨a,funext ha⟩
  · rintro ⟨a,rfl⟩
    exact funext fun i => (h _).mpr ⟨a i,rfl⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
  {ι τ : Type} [Fintype ι]
  {k : Rack ι τ m}
  {J L M : Set (HD I K)} {d e g : HD I K} {i j l : ℤ}

def line (k : Rack ι τ m) (J : Set (HD I K)) (d : HD I K) (i : ℤ) : Tether where
  P := τ → P.co J d i
  X := τ → X.co J d i
  dotP z := ∀ t, z t ∈ P.dot J d i
  dotX z := ∀ t, z t ∈ X.dot J d i
  link z w := (z,w) ∈ k.gamma J d i
  sub h h' := (k.gamma J d i).sub_mem h h'

lemma iso : (line k J d i).Iso ↔ k.Connect J d i ∧ k.Ports J d i :=
  ⟨fun h => ⟨h.1,h.2.p,h.2.x⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma good (tr : k.Track J d) : (line k J d i).Good :=
  fun _ _ z => k.dots tr.spread tr.laid z

lemma vec_net {H : Hull E I K} {f : H.co J d i →ₗ[E.R] H.co L e j}
    (h : H.spin.Dots H.spin f) : Tether.Net (fun z => ∀ t, z t ∈ H.dot J d i)
    (fun z => ∀ t, z t ∈ H.dot L e j) (vec (τ:=τ) f) where
  zero := funext fun _ => map_zero f
  maps hz t := h.maps (hz t)
  lift hz he := by
    obtain ⟨a,rfl⟩ := he
    choose b hb hb' using fun t => h.lift (hz t) ⟨a t,rfl⟩
    exact ⟨b,hb,funext hb'⟩

/-- Witness that the scalar maps on P and X are compatible with the relation,
via stencil-wise maps u. -/
structure Cable (k : Rack ι τ m)
    (p : P.co J d i →ₗ[E.R] P.co L e j)
    (x : X.co J d i →ₗ[E.R] X.co L e j)
    (u : ∀ A, k.allowed A → k.origin U A J d i →ₗ[E.R] k.origin U A L e j) : Prop where
  pnet : P.spin.Dots P.spin p
  xnet : X.spin.Dots X.spin x
  carry : k.Carries p x u

namespace Cable

variable {p : P.co J d i →ₗ[E.R] P.co L e j}
  {x : X.co J d i →ₗ[E.R] X.co L e j}
  {u : ∀ A, k.allowed A → k.origin U A J d i →ₗ[E.R] k.origin U A L e j}
  (h : Cable k p x u)

def edge : (line k J d i).Edge (line k L e j) where
  p := vec p
  x := vec x
  pnet := vec_net h.pnet
  xnet := vec_net h.xnet
  send z := h.carry.forward z

theorem onto (hp : Surjective p) (hx : Surjective x) :
    h.edge.Onto := ⟨vec_surj hp, vec_surj hx⟩

theorem back (hu : ∀ A ha, Surjective (u A ha)) : h.edge.Back :=
  h.carry.backward hu

include h in
theorem iff (hu : ∀ A ha, Surjective (u A ha))
    (hp : Bijective p) (hx : Bijective x) :
    (line k J d i).Iso ↔ (line k L e j).Iso :=
  h.edge.iso_iff (h.back hu) (vec_bij hp) (vec_bij hx)

variable {p' : P.co L e j →ₗ[E.R] P.co M g l}
  {x' : X.co L e j →ₗ[E.R] X.co M g l}
  {u' : ∀ A, k.allowed A → k.origin U A L e j →ₗ[E.R] k.origin U A M g l}
  (h' : Cable k p' x' u')

theorem pair (hp : Exact p p') (hx : Exact x x') :
    h.edge.ExactPair h'.edge :=
  ⟨vec_exact hp, vec_exact hx⟩

variable {p'' : P.co J d i →ₗ[E.R] P.co M g l}
  {x'' : X.co J d i →ₗ[E.R] X.co M g l}
  {u'' : ∀ A, k.allowed A → k.origin U A J d i →ₗ[E.R] k.origin U A M g l}

include h h' in
theorem via (h'' : Cable k p'' x'' u'')
    (hp : ∀ z, p'' z = p' (p z)) (hx : ∀ z, x'' z = x' (x z))
    (hc : (line k L e j).Cover) :
    h''.edge.Hit :=
  h''.edge.hit_through h.edge h'.edge
    (fun z => funext fun t => hp (z t))
    (fun z => funext fun t => hx (z t)) hc

end Cable

lemma hop (s : k.Track J d) (t : k.Track L e)
    (p : P.F.Hop J L d e) (x : X.F.Hop J L d e) (u : U.F.Hop J L d e) (i : ℤ) :
    Cable k (p.run.map.H i) (x.run.map.H i)
      (fun A ha => ((u.ins (s.pm A ha).nonneg).shift _ _).run.map.H (i-1)) :=
  ⟨P.spin.dots_to p.run _, X.spin.dots_to x.run _, k.carries_hop s t u p x _⟩

lemma restrict (s : k.Track J d) (t : k.Track L d) (h : J ⊆ L) (i : ℤ) :
    Cable k ((P.F.res h d).H i) ((X.F.res h d).H i)
      (fun _ _ => (U.F.res (Set.insert_subset_insert h) _).H _) :=
  hop s t (.cut h) (.cut h) (.cut h) i

lemma climb (s : k.Track J d) (t : k.Track J e) (h : d ≤ e) (i : ℤ) :
    Cable k ((P.F.up J h).H i) ((X.F.up J h).H i)
      (fun _ _ => (U.F.up _ (by gcongr)).H _) :=
  hop s t (.up h) (.up h) (.up h) i

private theorem waived {H : Hull E I K} {a : HD I K}
    (hw : H.F.Waive J a) (h : d ≤ e) (de : d+a=e) (i) :
    Bijective ((H.F.up J h).H i) :=
  (H.F.up J h).quasi_of_bijective (hw.bij_of h de.ge) _

lemma cross {a : HD I K} (s : k.Track J d) (t : k.Track J (d+a))
    (ha : 0 ≤ a)
    (p : P.F.Waive J a) (x : X.F.Waive J a) (u : U.F.Waive J a)
    (i : ℤ) :
    (line k J d i).Iso ↔ (line k J (d+a) i).Iso := by
  refine (climb s t (le_add_of_nonneg_right ha) i).iff ?_
    (waived p _ rfl _) (waived x _ rfl _)
  intro A _
  apply (waived (u.cut (Set.subset_insert _ _)) _ ?_ _).2
  rw [add_right_comm, sub_add_eq_add_sub]

end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
