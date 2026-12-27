module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.Here

/-!
# Deformation retractions and postboxes

A stalk deformation retraction from a complex of sheaves onto a subcomplex;
a postbox property characterizing the normalized Godement resolution. The
tag of a stalk element is its pair of values under projection and homotopy.
In a postbox, tags sampled *over open sets* are injective; global sections of
a degree correspond freely to tags subject just to the annihilation identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

/-- A strong deformation retract. Inclusion on sheaves; projection and
homotopy only on stalks. -/
structure DR (A D : Sheaf X) where
  η : A.Hom D
  p (x) : (D.stalk x).Hom (A.stalk x)
  h (x) : D.stalk x →+ D.stalk x
  ofDeg (x) : (D.stalk x).OfDeg (D.stalk x) (-1) (h x)
  pη (x a) : p x (η.here x a) = a
  ph (x b) : p x (h x b) = 0
  hη (x a) : h x (η.here x a) = 0
  hh (x b) : h x (h x b) = 0
  hd (x b) : h x ((D.stalk x).d b) = b - η x (p x b) - (D.stalk x).d (h x b)

/-- Postbox axioms. -/
structure Box (d : DR A D) : Prop where
  detect {x w} : D.Good x w →
    (∀ᶠ z in 𝓝 x, d.p z (w z) = 0 ∧ d.h z (w z) = 0) → w x = 0
  post {i : ℤ} {a : ∀ x, A.stalk x} {b : ∀ x, D.stalk x} :
    (∀ x, (A.stalk x).Deg i (a x)) →
    (∀ x, (D.stalk x).Deg (i-1) (b x)) →
    (∀ x, d.p x (b x) = 0) → (∀ x, d.h x (b x) = 0) →
    ∃ w, (∀ x, D.Good x w) ∧ (∀ x, (D.stalk x).Deg i (w x)) ∧
      (∀ x, d.p x (w x) = a x) ∧ (∀ x, d.h x (w x) = b x)

attribute [simp] DR.pη DR.ph DR.hη DR.hh

variable {x : X}

namespace DR
variable (d : DR A D)

theorem h_deg {b} (db : (D.stalk x).Deg i b) : (D.stalk x).Deg (i-1) (d.h x b) :=
  d.ofDeg x db

@[simp] theorem part_h (z b) (n) :
    (D.stalk z).part n (d.h z b) = d.h z ((D.stalk z).part (n+1) b) := by
  rw [(d.ofDeg z).part, sub_neg_eq_add]

theorem h_part (z b) (n) :
    d.h z ((D.stalk z).part n b) = (D.stalk z).part (n-1) (d.h z b) := by simp

@[simp] theorem odd_h (z b) : (D.stalk z).odd (d.h z b) = -d.h z ((D.stalk z).odd b) := by
  simp [(d.ofDeg z).odd]

@[simp] theorem par_h (z b) (n) :
    (D.stalk z).par n (d.h z b) = tw n (d.h z ((D.stalk z).par n b)) := by
  simp [(d.ofDeg z).par]

theorem h_odd (z b) : d.h z ((D.stalk z).odd b) = -(D.stalk z).odd (d.h z b) := by simp
theorem h_par (z b) (n) :
    d.h z ((D.stalk z).par n b) = tw n ((D.stalk z).par n (d.h z b)) := by simp

theorem homotopy (z b) :
    (D.stalk z).d (d.h z b) + d.h z ((D.stalk z).d b) = b - d.η z (d.p z b) := by
  rw [d.hd,add_sub_cancel]

theorem hd_of {b} (p : d.p x b = 0) (h : d.h x b = 0) :
    d.h x ((D.stalk x).d b) = b := by simp [d.hd,p,h]

@[simp] theorem hdh (z b) :
    d.h z ((D.stalk z).d (d.h z b)) = d.h z b := d.hd_of (d.ph ..) (d.hh ..)

theorem injective_η : d.η.Injective :=
  fun x => Function.LeftInverse.injective (d.pη x)
theorem surjective_p (z) : Function.Surjective (d.p z) :=
  fun a => ⟨_,d.pη z a⟩

def trivial (A : Sheaf X) : DR A A where
  η := A.id
  p x := (A.stalk x).id
  h _ := 0
  ofDeg _ _ _ _ := DG.deg_zero ..
  pη _ _ := rfl
  ph _ _ := rfl
  hη _ _ := rfl
  hh _ _ := rfl
  hd x a := by simp

variable (e : DR D E)

/-- Composite deformation retraction. -/
def trans : DR A E where
  η := e.η.comp d.η
  p x := (d.p x).comp (e.p x)
  h x := e.h x + ((e.η x).toAddMonoidHom.comp ((d.h x).comp (e.p x).toAddMonoidHom))
  ofDeg x _ _ ha := (e.h_deg ha).add ((e.η x).deg₀ (d.h_deg ((e.p x).deg₀ ha)))
  pη x a := by simp
  ph x a := by simp
  hη x a := by simp
  hh x a := by simp
  hd x a := by
    simp [-DG.Hom.d_apply,e.hd,(e.p x).map_d,d.hd]
    rw [(e.η x).d_apply₀, sub_add_sub_comm, sub_add_sub_cancel]

@[simp] theorem trans_η : (d.trans e).η = e.η.comp d.η := rfl
@[simp] theorem trans_p (z) : (d.trans e).p z = (d.p z).comp (e.p z) := rfl
@[simp] theorem trans_h (z a) :
    (d.trans e).h z a = e.h z a + e.η z (d.h z (e.p z a)) := rfl

end DR

/-- Induct from any sufficiently low degree. -/
@[elab_as_elim]
theorem ascend {P : ℤ → Prop} (n : ℤ) (bound : ℤ)
    (low : ∀ k, k < bound → P k)
    (step : ∀ k, P (k-1) → P k) : P n := by
  refine Int.inductionOn' n (bound-1) (low _ (by omega)) ?_ ?_
  · exact fun k _ h => step _ (by simpa)
  · exact fun k hk _ => low _ (by omega)

namespace Box
variable {d : DR A D}

theorem detect_eq (H : Box d) {w v} (g : D.Good x w) (k : D.Good x v)
    (e : ∀ᶠ z in 𝓝 x, d.p z (w z) = d.p z (v z) ∧ d.h z (w z) = d.h z (v z)) :
    w x = v x :=
  sub_eq_zero.mp (H.detect (g.sub k) (e.mono fun z hz => by simpa [sub_eq_zero]))

/-- The general uniqueness argument for comparing two values in a postbox:
if a relation is locally generated, implies equality of `p`-tags and implies
equality of `h`-tags modulo the relation, then it implies equality. -/
theorem same (H : Box d) (P : ∀ x, D.stalk x → D.stalk x → Prop)
    (extend : ∀ x b c, P x b c → ∃ w v, D.Good x w ∧ D.Good x v ∧ w x = b ∧ v x = c ∧
      ∀ᶠ z in 𝓝 x, P z (w z) (v z))
    (p : ∀ x b c, P x b c → d.p x b = d.p x c)
    (h : ∀ x (r : D.stalk x →+ D.stalk x), (∀ b c, P x b c → r b = r c) →
      ∀ b c, P x b c → r (d.h x b) = r (d.h x c)) :
    ∀ x b c, P x b c → b = c := by
  have aux (i) : ∀ x b c, P x b c → (D.stalk x).part i b = (D.stalk x).part i c := by
    obtain ⟨l,bdd⟩ := D.bdd
    induction i using ascend (bound:=l) with
    | low k kl =>
      intro x b c _
      rw [(bdd x kl).part,(bdd x kl).part]
    | step k ih =>
      intro x b c e
      obtain ⟨w,v,g,t,rfl,rfl,ev⟩ := extend x b c e
      refine H.detect_eq (g.part k) (t.part k) (ev.mono fun z m => ⟨?_,?_⟩)
      · rw [DG.Hom.map_part,DG.Hom.map_part,p z _ _ m]
      · rw [DR.h_part,DR.h_part]
        exact h z _ (ih z) _ _ m
  exact fun x b c e => DG.part_ext fun i => aux i x b c e

theorem sameParam (H : Box d) {I : X → Type*} (F G : ∀ x, I x → D.stalk x)
    (extend : ∀ x t, ∃ w v, D.Good x w ∧ D.Good x v ∧ F x t = w x ∧ G x t = v x ∧
      ∀ᶠ z in 𝓝 x, ∃ u, F z u = w z ∧ G z u = v z)
    (p : ∀ x t, d.p x (F x t) = d.p x (G x t))
    (h : ∀ x (r : D.stalk x →+ D.stalk x), (∀ t, r (F x t) = r (G x t)) →
      ∀ t, r (d.h x (F x t)) = r (d.h x (G x t))) :
    ∀ x t, F x t = G x t := by
  intro x t
  refine H.same (fun x b c => ∃ t, F x t = b ∧ G x t = c) ?_ ?_ ?_ x _ _ ⟨t,rfl,rfl⟩
  · rintro z _ _ ⟨u,rfl,rfl⟩
    obtain ⟨_,_,a,b,c,d,e⟩ := extend z u
    exact ⟨_,_,a,b,c.symm,d.symm,e⟩
  · rintro z _ _ ⟨u,rfl,rfl⟩
    exact p z u
  · rintro z r ih _ _ ⟨u,rfl,rfl⟩
    exact h z r (fun v => ih _ _ ⟨v,rfl,rfl⟩) u

theorem sameUnary (H : Box d) (B : Sheaf Y) (f : CMap X Y)
    {F G : ∀ x, B.stalk (f x) → D.stalk x}
    (goodF : ∀ {x s}, B.Good (f x) s → D.Good x (fun z => F z (s (f z))))
    (goodG : ∀ {x s}, B.Good (f x) s → D.Good x (fun z => G z (s (f z))))
    (p : ∀ x a, d.p x (F x a) = d.p x (G x a))
    (h : ∀ x (r : D.stalk x →+ D.stalk x), (∀ a, r (F x a) = r (G x a)) →
      ∀ a, r (d.h x (F x a)) = r (d.h x (G x a))) :
    ∀ x a, F x a = G x a := by
  refine H.sameParam F G ?_ p h
  intro x a
  obtain ⟨s,g,rfl⟩ := B.realize a
  exact ⟨_,_,goodF g,goodG g,rfl,rfl,.of_forall fun z => ⟨s (f z),rfl,rfl⟩⟩

theorem sameBinary (H : Box d) (B : Sheaf Y) (f : CMap X Y) (C : Sheaf Z) (g : CMap X Z)
    {F G : ∀ x, B.stalk (f x) → C.stalk (g x) → D.stalk x}
    (goodF : ∀ {x s t}, B.Good (f x) s → C.Good (g x) t →
      D.Good x (fun z => F z (s (f z)) (t (g z))))
    (goodG : ∀ {x s t}, B.Good (f x) s → C.Good (g x) t →
      D.Good x (fun z => G z (s (f z)) (t (g z))))
    (p : ∀ x a b, d.p x (F x a b) = d.p x (G x a b))
    (h : ∀ x (r : D.stalk x →+ D.stalk x), (∀ a b, r (F x a b) = r (G x a b)) →
      ∀ a b, r (d.h x (F x a b)) = r (d.h x (G x a b))) :
    ∀ x a b, F x a b = G x a b := by
  intro x a b
  refine H.sameParam (fun z => Function.uncurry (F z)) (fun z => Function.uncurry (G z))
    ?_ (fun z _ => p z _ _) (fun z r e _ => h z r (fun a b => e (a,b)) _ _) x (a,b)
  rintro z ⟨a,b⟩
  obtain ⟨s,m,rfl⟩ := B.realize a
  obtain ⟨t,n,rfl⟩ := C.realize b
  exact ⟨_,_,goodF m n,goodG m n,rfl,rfl,.of_forall fun _ => ⟨(_, _),rfl,rfl⟩⟩

theorem ge_local (H : Box d) {U : Set X} (o : IsOpen U)
    (a : ∀ x ∈ U, (A.stalk x).GE i) :
    ∀ x ∈ U, (D.stalk x).GE i := by
  have aux (j) : j < i → ∀ x ∈ U, (D.stalk x).Vanishes j := by
    obtain ⟨l,bdd⟩ := D.bdd
    induction j using ascend (bound:=l) with
    | low j e => exact fun _ x _ => bdd x e
    | step j ih =>
      intro e x hx b db
      obtain ⟨w,g,dw,rfl⟩ := D.realize_deg db
      apply H.detect g
      filter_upwards [o.mem_nhds hx] with z hz
      exact ⟨a z hz e ((d.p z).deg₀ (dw z)),ih (by omega) z hz (d.h_deg (dw z))⟩
  exact fun x hx j e => aux j e x hx

theorem ge (H : Box d) (a : A.GE i) : D.GE i :=
  fun x => H.ge_local isOpen_univ (fun z _ => a z) x (Set.mem_univ x)

theorem subsingleton_local (H : Box d) {U : Set X} (o : IsOpen U)
    (a : ∀ x ∈ U, Subsingleton (A.stalk x)) :
    ∀ x ∈ U, Subsingleton (D.stalk x) := by
  intro x hx
  constructor
  intro b c
  refine DG.part_ext fun j => ?_
  have van : (D.stalk x).Vanishes j :=
    H.ge_local o (fun z hz _ _ _ _ => (a z hz).allEq ..) x hx (show j < j+1 by omega)
  rw [van.part,van.part]

theorem detect_isolated (H : Box d) (o : IsOpen ({x} : Set X))
    {b} (p : d.p x b = 0) (h : d.h x b = 0) : b = 0 := by
  obtain ⟨w,g,rfl⟩ := D.realize b
  apply H.detect g
  filter_upwards [o.mem_nhds (Set.mem_singleton x)] with z hz
  obtain rfl : z = x := hz
  exact ⟨p,h⟩

theorem h_isolated (H : Box d) (o : IsOpen ({x} : Set X)) (b) :
    d.h x b = 0 := H.detect_isolated o (d.ph ..) (d.hh ..)

theorem ηp_isolated (H : Box d) (o : IsOpen ({x} : Set X)) (b) :
    d.η x (d.p x b) = b := by
  apply sub_eq_zero.mp
  apply H.detect_isolated o
  · simp
  · exact H.h_isolated o _

theorem bijective_η_isolated (H : Box d) (o : IsOpen ({x} : Set X)) :
    Function.Bijective (d.η x) :=
  ⟨d.injective_η x,fun b => ⟨_,H.ηp_isolated o b⟩⟩

end Box

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
