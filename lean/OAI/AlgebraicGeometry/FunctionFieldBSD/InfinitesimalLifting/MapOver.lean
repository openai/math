module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UniversalLift

/-! # Functoriality of universal vector extensions on affine fibres -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp.UVE

open UVBase

variable {k l m R S T : Type} [CommRing k] [CommRing l] [CommRing m]
    [CommRing R] [CommRing S] [CommRing T]
variable {A : AGp (Sp k)} {B : AGp (Sp l)} {C : AGp (Sp m)}
variable {s : k →+* R} {t : l →+* R} {u : m →+* R}
variable (U : A.UVE) (V : B.UVE) (W : C.UVE)

private def problem (f : HomOver A s B t) : Problem A allTest s (Fin V.n) where
  Y _ i := V.E.atPt (i.comp t)
  ok _ i x y := V.p.pt _ y = f.pt i x
  sub := by intros; rw [map_sub,map_sub]; congr 1
  dom _ _ _ := V.surj _ _
  vec _ i := V.i (Sp.pt (i.comp t))
  inj _ _ := V.inj _
  ker _ _ _ := by rw [map_zero]; exact V.exact ..
  map _ _ φ h := V.E.mapPt φ (over t h)
  map_vec _ _ _ _ _ := V.mapPt_i ..
  map_ok _ _ φ hφ _ _ h := by rw [Hom.pt_mapPt,h,f.naturality' φ hφ]
  map_map _ _ _ _ _ _ _ _ := V.E.mapPt_mapPt ..

/-- Pair of conditions characterizing induced morphism on UVE. -/
structure Lifts (f : HomOver A s B t) (g : HomOver U.E s V.E t) : Prop where
  comm {T : Type} [CommRing T] (i : R →+* T) (x : U.E.atPt (i.comp s)) :
    V.p.pt _ (g.pt i x) = f.pt i (U.p.pt _ x)
  linear {T : Type} [CommRing T] (i : R →+* T) :
    ∃ h : (Fin U.n → T) →ₗ[T] (Fin V.n → T), ∀ v, g.pt i (U.i _ v) = V.i _ (h v)

lemma exists_lifts (f : HomOver A s B t) : ∃ g, U.Lifts V f g := by
  let sol := (U.universal s).solve (V.problem f)
  exact ⟨⟨sol.val trivial, fun i φ x => sol.naturality trivial trivial φ rfl x⟩,
    sol.ok trivial, fun i => ⟨sol.onVec trivial i, sol.val_i trivial i⟩⟩

variable {U V} in
private def Lifts.solution {f : HomOver A s B t} {g : HomOver U.E s V.E t}
    (h : U.Lifts V f g) : U.toUVBase.Solution (V.problem f) where
  val _ := g.pt
  ok _ := h.comm
  naturality _ _ := g.naturality'
  linear := by
    intro T _ _ i r v w e
    change g.pt i (U.i _ v) = V.i _ w at e
    change g.pt i _ = V.i _ _
    obtain ⟨h,hh⟩ := h.linear i
    rw [hh] at e
    rw [hh,map_smul,V.inj _ e]

variable {U V} in
lemma Lifts.unique {f : HomOver A s B t} {g g' : HomOver U.E s V.E t}
    (h : U.Lifts V f g) (h' : U.Lifts V f g') : g = g' := by
  apply HomOver.ext
  intro _ _ i x
  exact congrArg (fun s => s.val trivial i x)
    ((U.universal s).solution_unique h.solution h'.solution)

/-- The induced map on UVEs over a given affine base. -/
def mapOver : HomOver A s B t →+ HomOver U.E s V.E t where
  toFun f := (U.exists_lifts V f).choose
  map_zero' := by
    apply (U.exists_lifts V _).choose_spec.unique
    exact ⟨by simp, fun _ => ⟨0, by simp⟩⟩
  map_add' f g := by
    apply (U.exists_lifts V _).choose_spec.unique
    have h := (U.exists_lifts V f).choose_spec
    have h' := (U.exists_lifts V g).choose_spec
    constructor
    · simp [h.comm, h'.comm]
    · intro T _ i
      obtain ⟨a,ha⟩ := h.linear i
      obtain ⟨b,hb⟩ := h'.linear i
      exact ⟨a+b, by simp [ha,hb]⟩

variable (f : HomOver A s B t)

lemma lifts_mapOver : U.Lifts V f (U.mapOver V f) :=
  (U.exists_lifts V f).choose_spec

def onVecOver (i : R →+* T) : (Fin U.n → T) →ₗ[T] (Fin V.n → T) :=
  ((U.lifts_mapOver V f).linear i).choose

@[simp] lemma p_mapOver (i : R →+* T) (x : U.E.atPt (i.comp s)) :
    V.p.pt _ ((U.mapOver V f).pt i x) = f.pt i (U.p.pt _ x) :=
  (U.lifts_mapOver V f).comm i x

@[simp] lemma mapOver_i (i : R →+* T) (v : Fin U.n → T) :
    (U.mapOver V f).pt i (U.i _ v) = V.i _ (U.onVecOver V f i v) :=
  ((U.lifts_mapOver V f).linear i).choose_spec v

@[simp] lemma mapOver_id (s : k →+* R) :
    U.mapOver U (HomOver.id A s) = .id U.E s := by
  apply (U.lifts_mapOver U _).unique
  exact ⟨fun _ _ => rfl, fun _ => ⟨.id,fun _ => rfl⟩⟩

lemma mapOver_comp (g : HomOver B t C u) :
    U.mapOver W (g.comp f) = (V.mapOver W g).comp (U.mapOver V f) := by
  apply (U.lifts_mapOver W _).unique
  exact ⟨by simp, fun i =>
    ⟨(V.onVecOver W g i).comp (U.onVecOver V f i), by simp⟩⟩

@[simp] lemma p_mapOver_pt' {s' : k →+* T} {t' : l →+* T} (i : R →+* T)
    (hs : i.comp s = s') (ht : i.comp t = t') (x : U.E.atPt s') :
    V.p.pt _ ((U.mapOver V f).pt' i hs ht x) = f.pt' i hs ht (U.p.pt _ x) := by
  subst s' t'
  exact U.p_mapOver V f i x

@[simp] lemma mapOver_pt'_i {s' : k →+* T} {t' : l →+* T} (i : R →+* T)
    (hs : i.comp s = s') (ht : i.comp t = t') (v : Fin U.n → T) :
    (U.mapOver V f).pt' i hs ht (U.i _ v) = V.i _ (U.onVecOver V f i v) := by
  subst s' t'
  exact U.mapOver_i V f i v

lemma mapOver_bc {s' : k →+* S} {t' : l →+* S} (i : R →+* S)
    (hs : i.comp s = s') (ht : i.comp t = t') :
    U.mapOver V (f.bc i hs ht) = (U.mapOver V f).bc i hs ht := by
  apply (U.lifts_mapOver V _).unique
  exact ⟨by simp [HomOver.bc_pt], fun j =>
    ⟨U.onVecOver V f (j.comp i), by simp [HomOver.bc_pt]⟩⟩

lemma onVecOver_nat {i : R →+* S} {j : R →+* T} (φ : S →+* T)
    (h : φ.comp i = j) (v : Fin U.n → S) :
    U.onVecOver V f j (fun b => φ (v b)) =
      fun a => φ (U.onVecOver V f i v a) := by
  apply V.inj (Sp.pt (j.comp t))
  have he := (U.mapOver V f).naturality' φ h (U.i _ v)
  rwa [U.mapPt_i, U.mapOver_i, U.mapOver_i, V.mapPt_i] at he

lemma onVecOver_bc {s' : k →+* S} {t' : l →+* S} (i : R →+* S)
    (hs : i.comp s = s') (ht : i.comp t = t') (j : S →+* T) :
    U.onVecOver V (f.bc i hs ht) j = U.onVecOver V f (j.comp i) := by
  apply LinearMap.ext
  intro v
  apply V.inj (Sp.pt (j.comp t'))
  rw [← U.mapOver_i, U.mapOver_bc, HomOver.bc_pt, U.mapOver_pt'_i]

lemma onVecOver_comp (g : HomOver B t C u) (i : R →+* T) :
    U.onVecOver W (g.comp f) i =
      (V.onVecOver W g i).comp (U.onVecOver V f i) := by
  apply LinearMap.ext
  intro v
  apply W.inj (Sp.pt (i.comp u))
  rw [← U.mapOver_i, U.mapOver_comp V]
  simp

@[simp] lemma onVecOver_id (s : k →+* R) (i : R →+* T) :
    U.onVecOver U (HomOver.id A s) i = .id := by
  apply LinearMap.ext
  intro v
  apply U.inj (Sp.pt (i.comp s))
  rw [← U.mapOver_i, U.mapOver_id]
  rfl

lemma onVecOver_add (g : HomOver A s B t) (i : R →+* T) :
    U.onVecOver V (f+g) i = U.onVecOver V f i + U.onVecOver V g i := by
  apply LinearMap.ext
  intro v
  apply V.inj (Sp.pt (i.comp t))
  rw [← U.mapOver_i, map_add]
  simp

end OAI.NumberTheory.Transcendence.AGp.UVE
