module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Web.WebCriterion

/-!
# Generation of trails

In the Ardy setting (smooth arithmetic bases), paths and triple gal
generate a dense subgroupoid: use stable subwebs and finite products
to approximate on finitely many tests. Thus one has closed-predicate
induction.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
open Plate Filter _root_.Topology Topology CategoryTheory

variable {R : Type} [CommRing R] {a b : R →+* ℂ} {E F G : Web R}

lemma nonempty [IsDomain R] (hr : Ardy R) (a b : R →+* ℂ) : Nonempty (Trail a b) := by
  let P (x : R →+* ℂ) := Nonempty (Trail a x)
  have hp {x y} (p : Trail x y) (h : P x) : P y := h.map (·.trans p)
  have hi : Ardy.Invariant P := ⟨fun r => hp (path r), fun r σ τ => hp (gal r σ τ)⟩
  exact hr.everywhere hi (show P a from ⟨refl a⟩) b

lemma stable (hr : Ardy R) (he : E.Representable) {P : ∀ b, E.F b → Prop}
    (hs : E.Stable P) (p : Trail a b) (x : E.F a) (hx : P a x) :
    P b (p.act E he x) := by
  have h := p.naturality (Web.subι hs) (he.sub hr hs) he ⟨x,hx⟩
  exact (congrArg (P b) h).mp (p.act _ (he.sub hr hs) ⟨x,hx⟩).property

lemma act_prod (p : Trail a b) (he : E.Representable) (hf : F.Representable)
    (h : (E.prod F).Representable) (x : E.F a) (y : F.F a) :
    p.act _ h (x,y) = (p.act _ he x, p.act _ hf y) :=
  Prod.ext (p.naturality (E.fst F) h he (x,y)) (p.naturality (E.snd F) h hf (x,y))

lemma binary (hr : Ardy R) (he : E.Representable) (hf : F.Representable) (hg : G.Representable)
    (u : ∀ b, E.F b → F.F b → G.F b)
    (hpath : ∀ {a b} (r : Path a b) x y, u b (E.tr r x) (F.tr r y) = G.tr r (u a x y))
    (hgal : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ) x y,
      u _ (E.gal r σ τ x) (F.gal r σ τ y) = G.gal r σ τ (u _ x y))
    (p : Trail a b) (x y) :
    u b (p.act _ he x) (p.act _ hf y) = p.act _ hg (u a x y) := by
  let f : E.prod F ⟶ G :=
    ⟨fun _ x => u _ x.1 x.2, fun r _ => hpath r _ _, fun r σ τ _ => hgal r σ τ _ _⟩
  have h := p.naturality f (he.prod hf hr) hg (x,y)
  rw [act_prod p he hf] at h
  exact h

lemma pointed (hr : Ardy R) (p : Trail a b) {P : Trail a b → Prop}
    (hp : ∀ᶠ q in 𝓝 p, P q) :
    ∃ (E : Web R) (he : E.Representable) (x : E.F a),
      ∀ q : Trail a b, q.act E he x = p.act E he x → P q := by
  obtain ⟨s,hs⟩ := zone_sub hp
  suffices ∃ (E : Web R) (he : E.Representable) (x : E.F a),
      ∀ q : Trail a b, q.act E he x = p.act E he x → q ∈ p.zone s by
    obtain ⟨E,he,x,h⟩ := this
    exact ⟨E,he,x, fun q e => hs (h q e)⟩
  clear hs
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨_, Web.representable_const R Unit, (), fun _ _ _ h => by simp at h⟩
  | @insert X s _ ih =>
    obtain ⟨E,he,x,h⟩ := ih
    let := X.property.finite a
    let w (_ : X.val.F a) := X.val
    have hw : (Web.pi w).Representable := Web.representable_pi hr (fun _ => X.property)
    refine ⟨_, he.prod hw hr, (x,id), fun q e Y hy => ?_⟩
    rw [act_prod q he hw, act_prod p he hw] at e
    rcases Finset.mem_insert.mp hy with rfl | hy
    · ext i
      change q.act _ Y.property ((Web.piπ w i).app a id) = _
      rw [← q.naturality _ hw, (Prod.mk.inj e).2]
      exact p.naturality _ hw _ _
    · exact h q (Prod.mk.inj e).1 Y hy

theorem induction (hr : Ardy R)
    (P : ∀ {a b}, Trail (R := R) a b → Prop)
    (hpath : ∀ {a b} (r : Path a b), P (path r))
    (hgal : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ), P (gal r σ τ))
    (htrans : ∀ {a b c} (p : Trail a b) (q : Trail b c), P p → P q → P (p.trans q))
    (hclosed : ∀ a b, IsClosed {p : Trail a b | P p})
    (p : Trail a b) : P p := by
  by_contra h
  have hp : ∀ᶠ q in 𝓝 p, ¬ P q := (hclosed _ _).isOpen_compl.mem_nhds h
  obtain ⟨E,he,x,hx⟩ := pointed hr p hp
  let Q (c) (y : E.F c) := ∃ q : Trail a c, P q ∧ q.act _ he x = y
  have push {c d} (r : Trail c d) (hr : P r) {y} (hy : Q c y) :
      Q d (r.act _ he y) := by
    obtain ⟨q,hq,rfl⟩ := hy
    exact ⟨q.trans r,htrans _ _ hq hr,rfl⟩
  have both {c d} (r : Trail c d) (hr : P r) (hr' : P r.symm) (y) :
      Q c y ↔ Q d (r.act _ he y) := by
    exact ⟨push _ hr, fun h => by simpa using push _ hr' h⟩
  have hs : E.Stable Q :=
    ⟨fun r => both _ (hpath r) (by rw [← path_symm]; exact hpath _),
      fun r σ τ => both _ (hgal r σ τ) (by rw [gal_symm]; exact hgal ..)⟩
  have hx0 : Q a x := ⟨refl _,path_refl (a:=a) ▸ hpath (.refl _),rfl⟩
  obtain ⟨q,hq,e⟩ := stable hr he hs p x hx0
  exact hx q e hq

lemma act_const {I : Type} [Finite I] (p : Trail a b) (x : I) :
    p.act _ (Web.representable_const R I) x = x := by
  exact (p.naturality (Web.constMap R (fun _ : Unit => x))
    (Web.representable_const R Unit) (Web.representable_const R I) ()).symm

lemma unary (he : E.Representable) (hf : F.Representable)
    (u : ∀ b, E.F b → F.F b)
    (hpath : ∀ {a b} (r : Path a b) x, u b (E.tr r x) = F.tr r (u a x))
    (hgal : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ) x,
      u _ (E.gal r σ τ x) = F.gal r σ τ (u _ x))
    (p : Trail a b) (x) :
    u b (p.act _ he x) = p.act _ hf (u a x) :=
  p.naturality (show E ⟶ F from ⟨u,hpath,hgal⟩) he hf x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
