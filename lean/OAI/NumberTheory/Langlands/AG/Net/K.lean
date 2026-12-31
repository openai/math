module

public import OAI.NumberTheory.Langlands.AG.Net.K.Maps

/-!
# Fluid of complexes up to homotopy

`send φ f` is the class of a map f; `hit φ f` the corresponding
arrow of `complexes`, recording φ as well. We give tools for working
with arrows and their fibers (`maps`), including linear maps for pre-
and post-composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex

namespace Net.K
variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}
  {P : BComplex A} {Q : BComplex B} {R : BComplex C}
  {φ : A ⟶ B} {ψ : B ⟶ C}

def rep (u : maps φ P Q) : Map (ring φ) P Q := (send_surj u).choose

lemma send_rep (u : maps φ P Q) : send φ (rep u) = u :=
  (send_surj u).choose_spec

lemma rep_send (φ : A ⟶ B) (f : Map (ring φ) P Q) :
    rep (send φ f) ≈ₕ f :=
  (send_eq_iff φ).mp (send_rep _)

structure Flight (P : BComplex A) (Q : BComplex B) where
  base : A ⟶ B
  el : maps base P Q

def flight (φ : A ⟶ B) (f : Map (ring φ) P Q) : Flight P Q := ⟨φ, send φ f⟩

lemma flight_repr (a : Flight P Q) :
    ∃ φ f, a = flight φ f :=
  ⟨_, _, congrArg (Flight.mk a.base) (send_rep a.el).symm⟩

lemma flight_ext {φ ψ : A ⟶ B} {f : Map (ring φ) P Q} {g : Map (ring ψ) P Q}
    (e : φ = ψ) (h : ∀ x, f.m x = g.m x) :
    flight φ f = flight ψ g := by
  subst ψ
  rw [map_ext h]

def chainFlight (a : Flight P Q) (b : Flight Q R) : Flight P R :=
  flight (a.base ≫ b.base) ((rep b.el).comp (rep a.el))

lemma chain_flight (φ : A ⟶ B) (ψ : B ⟶ C)
    (f : Map (ring φ) P Q) (g : Map (ring ψ) Q R) :
    chainFlight (flight φ f) (flight ψ g) = flight (φ ≫ ψ) (g.comp f) :=
  congrArg (Flight.mk _) ((send_eq_iff _).mpr ((rep_send ψ g).comp (rep_send φ f)))

set_option backward.isDefEq.respectTransparency.types false in
def complexes (k : Type) [CommRing k] : Fluid k where
  obj A := BComplex A
  hom := Flight
  base := Flight.base
  id P := flight (𝟙 _) P.id
  comp := chainFlight
  base_id _ := rfl
  base_comp _ _ := rfl
  id_comp a := by
    obtain ⟨_, _, rfl⟩ := flight_repr a
    rw [chain_flight]
    exact flight_ext (Category.id_comp _) fun _ => rfl
  comp_id a := by
    obtain ⟨_, _, rfl⟩ := flight_repr a
    rw [chain_flight]
    exact flight_ext (Category.comp_id _) fun _ => rfl
  assoc a b c := by
    obtain ⟨_, _, rfl⟩ := flight_repr a
    obtain ⟨_, _, rfl⟩ := flight_repr b
    obtain ⟨_, _, rfl⟩ := flight_repr c
    simp only [chain_flight]
    exact flight_ext (Category.assoc ..) fun _ => rfl

abbrev ArrK (P : BComplex A) (Q : BComplex B) := (complexes k).hom P Q

def launch (u : maps φ P Q) : ArrK P Q := ⟨_, u⟩

@[simp] lemma base_launch (u : maps φ P Q) : ⌊launch u⌋ₐ = φ := rfl

lemma launch_injective : Function.Injective (launch (P := P) (Q := Q) (φ := φ)) :=
  fun _ _ h => by cases h; rfl

/-- Build an arrow from a representative. -/
def hit (φ : A ⟶ B) (f : Map (ring φ) P Q) : ArrK P Q :=
  launch (send φ f)

lemma launch_send (φ : A ⟶ B) (f : Map (ring φ) P Q) :
    launch (send φ f) = hit φ f := rfl

@[simp] lemma base_hit (φ : A ⟶ B) (f : Map (ring φ) P Q) : ⌊hit φ f⌋ₐ = φ := rfl

lemma hit_comp (φ : A ⟶ B) (ψ : B ⟶ C)
    (f : Map (ring φ) P Q) (g : Map (ring ψ) Q R) :
    hit φ f ≫ₐ hit ψ g = hit (φ ≫ ψ) (g.comp f) := chain_flight ..

lemma hit_ext {φ ψ : A ⟶ B} {f : Map (ring φ) P Q} {g : Map (ring ψ) P Q}
    (e : φ = ψ) (h : ∀ x, f.m x = g.m x) :
    hit φ f = hit ψ g := flight_ext e h

lemma hit_eq (φ : A ⟶ B) {f g : Map (ring φ) P Q} :
    hit φ f = hit φ g ↔ f ≈ₕ g := launch_injective.eq_iff.trans (send_eq_iff _)

lemma hit_repr (a : ArrK P Q) : ∃ φ f, a = hit φ f := flight_repr a

lemma exists_hit (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) : ∃ f, a = hit φ f := by
  obtain ⟨φ', f, rfl⟩ := hit_repr a
  rw [← e]; exact ⟨f, rfl⟩

def raw (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) : Map (ring φ) P Q :=
  (exists_hit a e).choose

lemma hit_raw (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) : hit φ (raw a e) = a :=
  (exists_hit a e).choose_spec.symm

lemma factor {T : Type} (f : Map (ring φ) P Q → T)
    (h : ∀ a b, a ≈ₕ b → f a = f b) :
    ∃ g : maps φ P Q → T, ∀ a, g (send φ a) = f a :=
  ⟨fun u => f (rep u), fun a => h _ _ (rep_send _ a)⟩

variable {ω : A ⟶ C}

lemma exists_pre (a : ArrK P Q) (e : ⌊a⌋ₐ ≫ ψ = ω) :
    ∃ F : maps ψ Q R →ₗ[C] maps ω P R,
      ∀ v, launch (F v) = a ≫ₐ launch v := by
  obtain ⟨α, f, rfl⟩ := hit_repr a
  rw [base_hit] at e; subst ω
  obtain ⟨F, h⟩ := factor (φ := ψ) (Q := R)
    (fun g => send (α ≫ ψ) (g.comp f))
    (fun _ _ r => (send_eq_iff _).mpr (r.pre _))
  refine ⟨⟨⟨F, add_of_send ?_⟩, ?_⟩, ?_⟩
  · intro u v w l
    rw [h, h, h]
    exact send_add _ fun _ => l _
  · intro b u
    change F _ = b • F _
    refine smul_of_send (G := (b • ·)) ?_ u
    intro g i l
    rw [h, h]
    exact send_smul _ fun _ => l _
  · intro u
    obtain ⟨g, rfl⟩ := send_surj u
    change launch (F _) = _
    erw [h, launch_send, launch_send, hit_comp]

lemma exists_post (b : ArrK Q R) (p : ⌊b⌋ₐ = ψ) (e : φ ≫ ψ = ω) :
    ∃ F : maps φ P Q →ₛₗ[ring ψ] maps ω P R,
      ∀ v, launch (F v) = launch v ≫ₐ b := by
  subst ω
  obtain ⟨g, rfl⟩ := exists_hit b p
  obtain ⟨F, h⟩ := factor (φ := φ) (P := P)
    (fun f => send (φ ≫ ψ) (g.comp f))
    (fun _ _ r => (send_eq_iff _).mpr (r.post _))
  refine ⟨⟨⟨F, add_of_send ?_⟩, ?_⟩, ?_⟩
  · intro u v w l
    rw [h, h, h]
    exact send_add _ fun x => (congrArg g.m (l x)).trans (map_add _ _ _)
  · intro b u
    change F _ = ring ψ b • F _
    refine smul_of_send (G := (ring ψ b • ·)) ?_ u
    intro f i l
    rw [h, h]
    exact send_smul _ fun x => (congrArg g.m (l x)).trans (g.m.map_smulₛₗ ..)
  · intro u
    obtain ⟨f, rfl⟩ := send_surj u
    change launch (F _) = _
    erw [h, launch_send, launch_send, hit_comp]

def pre (a : ArrK P Q) (e : ⌊a⌋ₐ ≫ ψ = ω) : maps ψ Q R →ₗ[C] maps ω P R :=
  (exists_pre a e).choose

lemma launch_pre (a : ArrK P Q) (e : ⌊a⌋ₐ ≫ ψ = ω) (u : maps ψ Q R) :
    launch (pre a e u) = a ≫ₐ launch u := (exists_pre a e).choose_spec u

def post (b : ArrK Q R) (p : ⌊b⌋ₐ = ψ) (e : φ ≫ ψ = ω) :
    maps φ P Q →ₛₗ[ring ψ] maps ω P R :=
  (exists_post b p e).choose

lemma launch_post (b : ArrK Q R) (p : ⌊b⌋ₐ = ψ) (e : φ ≫ ψ = ω) (u : maps φ P Q) :
    launch (post b p e u) = launch u ≫ₐ b :=
  (exists_post b p e).choose_spec u

lemma post_hit (φ : A ⟶ B) (ψ : B ⟶ C) (f : Map (ring φ) P Q) (g : Map (ring ψ) Q R) :
    post (hit ψ g) (base_hit ..) rfl (send φ f) = send (φ ≫ ψ) (g.comp f) :=
  launch_injective (by erw [launch_post, launch_send, launch_send, hit_comp])

end Net.K
end OAI.NumberTheory.Langlands.AG
