module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Diffuse

/-!
# Continuity via ultraproduct comparison

For a family of theory maps we build their ultraproduct. This
preserves quasi-isomorphisms. Its effect on cohomology of diagrams
can be represented in terms of the original maps. Hence also for
bounded-length zigzags, in particular the four-step weather route.

Suppose we have such a zigzag family under stamps from a fixed
theory, and also a direct "eventual" map which becomes a
quasi-isomorphism into the ultraproduct (e.g. by finiteness).
If the fixed theory is local and dense for some weather system, then by
uniqueness, the zigzag and direct map agree into the ultraproduct.
Hence the zigzag and direct map eventually agree on cohomology
(elementwise for a fixed diagram and input class).

This will apply to drift pullbacks.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
namespace BSD.Plate.Et

open Theory

variable {I : Type} {F : Ultrafilter I}

namespace Diffuse

variable {A B : I → DG} (D : Diffuse F A) (S : Diffuse F B)
variable (f : ∀ i, (B i).Hom (A i))


lemma qi_map (e : ∀ i, (f i).QI) : (D.map S.toDevice f).QI := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x,hx,rfl⟩ := DG.exists_cl _ a
    rw [DG.Hom.H_cl, DG.cl_eq_zero] at ha
    rw [DG.cl_eq_zero]
    apply S.detect
    filter_upwards [S.cycle hx,D.boundary ha,D.ev_map _ f x] with i c h k
    rw [← DG.cl_eq_zero c]
    apply (e i).injective
    rwa [DG.Hom.H_cl,map_zero,DG.cl_eq_zero,← k]
  · intro a
    induction a using DG.induction with
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y, map_add _ _ _⟩
    | deg n a h =>
      obtain ⟨x,c,d,rfl⟩ := h.exists_cl
      have : ∀ᶠ i in F, ∃ y, (B i).Deg n y ∧ (B i).Cycle y ∧
          (A i).Boundary (f i y - D.ev x i) := by
        filter_upwards [D.cycle c,D.deg d] with i ci di
        obtain ⟨z,hz⟩ := (e i).surjective ((A i).cl _ ci)
        have dz : (B i).H.Deg n z := by
          apply (e i).injective
          rw [← DG.Hom.part_apply₀, hz, (di.cl ci).eq]
        obtain ⟨y,cy,dy,rfl⟩ := dz.exists_cl
        rw [DG.Hom.H_cl,DG.cl_eq] at hz
        exact ⟨y,dy,cy,hz⟩

      obtain ⟨y,hy⟩ := S.lift_pred _ this
      have cy : S.obj.Cycle y := by
        apply S.ext
        filter_upwards [S.d y,S.zero,hy] with i a b h
        rw [a,b,h.1.eq]
      use S.obj.cl y cy
      rw [DG.Hom.H_cl,DG.cl_eq]
      apply D.detect
      filter_upwards [D.sub _ x,D.ev_map _ f y,hy] with i a b h
      rw [a,b]
      exact h.2

end Diffuse

variable {k : Type} [CommRing k] {A : Type} [AddCommGroup A]

namespace Haze

variable {U V : I → Theory (QP k)} (H : Haze F U) (K : Haze F V)

@[instance_reducible] def map (u : ∀ i, (U i).Hom (V i)) : H.theory.Hom K.theory where
  app P := (K.atObj P).map (H.atObj P).toDevice (fun i => (u i).app P)
  natural {P Q} f x := by
    let m (P) := (K.atObj P).map (H.atObj P).toDevice (fun i => (u i).app P)
    have e (P x) : ∀ᶠ i in F, (K.atObj P).ev (m P x) i =
        (u i).app P ((H.atObj P).ev x i) := (K.atObj P).ev_map _ _ _
    change m P (H.pull f x) = K.pull f (m Q x)
    apply (K.atObj P).ext
    filter_upwards [H.ev_pull f x,K.ev_pull f (m Q x),e Q x,e P (H.pull f x)]
      with i a b c d
    rw [b,c,d,a,(u i).natural]

lemma ev_map (u : ∀ i, (U i).Hom (V i)) (P x) :
    ∀ᶠ i in F, (K.atObj P).ev ((H.map K u).app P x) i =
      (u i).app P ((H.atObj P).ev x i) :=
  (K.atObj P).ev_map _ _ _

variable (D : Dia (QP k))

lemma ext_ev {x y : ∀ i, D.eval (U i)}
    (h : ∀ j, ∀ᶠ i in F, D.get _ (x i) j = D.get _ (y i) j) :
    ∀ᶠ i in F, x i = y i := by
  filter_upwards [eventually_all.mpr h] with i hi using Dia.eval_ext hi

lemma rep_zero : ∀ᶠ i in F, H.rep D 0 i = 0 := by
  apply ext_ev
  intro j
  simp only [get_rep, map_zero, Pi.zero_apply]
  exact (H.atObj _).zero

lemma rep_sub (x y) : ∀ᶠ i in F, H.rep D (x-y) i = H.rep D x i - H.rep D y i := by
  apply ext_ev
  intro j
  simp only [map_sub, Pi.sub_apply, get_rep]
  exact (H.atObj _).sub _ _

lemma rep_d (x) : ∀ᶠ i in F, H.rep D ((D.eval _).d x) i = (D.eval _).d (H.rep D x i) := by
  apply ext_ev
  intro j
  simp only [get_rep]
  exact H.ev_d ..

lemma rep_cycle {x} (h : (D.eval H.theory).Cycle x) :
    ∀ᶠ i in F, (D.eval _).Cycle (H.rep D x i) := by
  filter_upwards [H.rep_d D x,H.rep_zero D] with i a b
  rw [DG.cycle_iff, ← a,h.eq,b]

lemma rep_boundary_sub {x y} (h : (D.eval H.theory).Boundary (x-y)) :
    ∀ᶠ i in F, (D.eval _).Boundary (H.rep D x i - H.rep D y i) := by
  obtain ⟨z,hz⟩ := h
  filter_upwards [H.rep_d D z,H.rep_sub D x y] with i a b
  rw [← b, ← hz, a]
  exact DG.boundary_d ..

lemma rep_map (u : ∀ i, (U i).Hom (V i)) (x) :
    ∀ᶠ i in F, K.rep D ((H.map K u).eval D x) i =
      (u i).eval D (H.rep D x i) := by
  apply ext_ev
  intro j
  simp only [Hom.get_eval₀, get_rep]
  exact H.ev_map ..

lemma exists_face (a : (D.eval H.theory).H) :
    ∃ b : ∀ i, (D.eval (U i)).H, ∀ x c, (D.eval H.theory).cl x c = a →
      ∀ᶠ i in F, ∃ h, b i = (D.eval _).cl (H.rep D x i) h := by
  classical
  obtain ⟨x,c,rfl⟩ := DG.exists_cl _ a
  refine ⟨fun i => if c : (D.eval _).Cycle (H.rep D x i) then (D.eval _).cl _ c else 0, ?_⟩
  intro y d h
  rw [DG.cl_eq] at h
  filter_upwards [H.rep_boundary_sub D h,H.rep_cycle D c,H.rep_cycle D d] with i b ci di
  use di
  rw [_root_.dite_eq_left ci]
  exact ((DG.cl_eq ..).mpr b).symm

def face (a : (D.eval H.theory).H) : ∀ i, (D.eval (U i)).H :=
  (H.exists_face D a).choose

lemma face_cl (x c) :
    ∀ᶠ i in F, ∃ h, H.face D ((D.eval _).cl x c) i = (D.eval _).cl (H.rep D x i) h :=
  (H.exists_face D _).choose_spec _ _ rfl

lemma face_map (u : ∀ i, (U i).Hom (V i)) (a) :
    ∀ᶠ i in F, K.face D ((H.map K u).pass D a) i =
      (u i).pass D (H.face D a i) := by
  obtain ⟨x,c,rfl⟩ := DG.exists_cl _ a
  simp only [Hom.pass,DG.Hom.H_cl]
  filter_upwards [H.face_cl D x c,H.rep_map K D u x,
    K.face_cl D _ (((H.map K u).eval D).cycle c)]
    with i ⟨d,e⟩ h ⟨g,k⟩
  rw [e,k,DG.Hom.H_cl]
  exact DG.cl_congr h

lemma rep_assemble {T} (u : Eventual F T U) (x) :
    ∀ᶠ i in F, H.rep D ((H.assemble u).eval D x) i = u.act D x i := by
  apply ext_ev
  intro j
  simp only [get_rep, Eventual.get_act, Hom.get_eval₀]
  exact H.ev_assemble ..

lemma face_assemble {T} (u : Eventual F T U) (a) :
    ∀ᶠ i in F, ∀ v : (D.eval T).Hom (D.eval (U i)), (∀ x, u.act D x i = v x) →
      H.face D ((H.assemble u).pass D a) i = v.H a := by
  obtain ⟨x,c,rfl⟩ := DG.exists_cl _ a
  filter_upwards [H.rep_assemble D u x,
    H.face_cl D _ (((H.assemble u).eval D).cycle c)] with i r ⟨d,e⟩
  intro v h
  rw [Hom.pass, DG.Hom.H_cl, DG.Hom.H_cl,e]
  exact DG.cl_congr (r.trans (h x))

end Haze

/-- Vertexwise test needed for quasi-isomorphisms of diagrams. -/
def Test (k : Type) [CommRing k] : Prop :=
  ∀ {T U : Theory (QP k)} (u : T.Hom U), (∀ P, (u.app P).QI) → u.pass.Iso

open Cloud

variable (F) (X Y : I → Cloud k A)

abbrev vapor : Haze F (fun i => (X i).T) := Classical.ofNonempty

@[instance_reducible] def vaporStamp (P) :=
  ((vapor F X).atObj P).assemble (fun i => (X i).s.app P)

lemma ev_vaporStamp (P a) :
    ∀ᶠ i in F, ((vapor F X).atObj P).ev (vaporStamp F X P a) i = (X i).s.app P a :=
  ((vapor F X).atObj P).ev_assemble _ _

@[instance_reducible] def mist : Cloud k A where
  T := (vapor F X).theory
  ge P := ((vapor F X).atObj P).ge (fun i => (X i).ge P)
  s := {
    app := vaporStamp F X
    natural {P Q} f a := by
      change (vapor F X).pull f (vaporStamp F X Q a) = vaporStamp F X P a
      apply ((vapor F X).atObj P).ext
      filter_upwards [ev_vaporStamp F X P a,ev_vaporStamp F X Q a,
        (vapor F X).ev_pull f (vaporStamp F X Q a)] with i p q e
      rw [p,e,q,(X i).s.natural f a] }

variable {X Y}

@[instance_reducible] def mistArrow (u : ∀ i, Arrow (X i) (Y i)) :
    Arrow (mist F X) (mist F Y) where
  hom := (vapor F X).map (vapor F Y) (fun i => (u i).hom)
  respects P a := by
    apply ((vapor F Y).atObj P).ext
    filter_upwards [ev_vaporStamp F X P a,ev_vaporStamp F Y P a,
      (vapor F X).ev_map (vapor F Y) (fun i => (u i).hom) P (vaporStamp F X P a)] with i p q e
    exact e.trans ((congrArg ((u i).hom.app P) p).trans (((u i).respects P a).trans q.symm))

lemma iso_mistArrow (test : Test k) (u : ∀ i, Arrow (X i) (Y i))
    (e : ∀ i, (u i).pass.Iso) : (mistArrow F u).pass.Iso :=
  test _ fun P => ((vapor F Y).atObj P).qi_map ((vapor F X).atObj P)
    (fun i => (u i).hom.app P) (fun i => Pass.Iso.vertex _ (e i) P)

variable (X Y)

/-- A family of comparisons obtained via a flight on ultraproducts. -/
def Promenade (p : ∀ i, Pass (X i).T (Y i).T) : Prop :=
  ∃ q, Flight (mist F X) (mist F Y) q ∧
    ∀ D a, ∀ᶠ i in F, (vapor F Y).face D (q D a) i = p i D ((vapor F X).face D a i)

variable {X Y}

lemma Promenade.fwd (u : ∀ i, Arrow (X i) (Y i)) :
    Promenade F X Y (fun i => (u i).pass) :=
  ⟨_, .fwd (mistArrow F u), fun D => (vapor F X).face_map _ D _⟩

lemma Promenade.back (test : Test k) (u : ∀ i, Arrow (X i) (Y i))
    (e : ∀ i, (u i).pass.Iso) :
    Promenade F Y X (fun i => (u i).pass.inv (e i)) := by
  have t := iso_mistArrow F test u e
  refine ⟨_, .back (mistArrow F u) t, fun D a => ?_⟩
  let b := (mistArrow F u).pass.inv t D a
  have h : ∀ᶠ i in F, (vapor F Y).face D ((mistArrow F u).pass D b) i =
      (u i).pass D ((vapor F X).face D b i) :=
    (vapor F X).face_map _ D _ _
  filter_upwards [h] with i hi
  rw [Pass.eq_inv_iff, ← hi]
  simp only [b,Pass.apply_inv]

lemma Promenade.comp {F} {Z : I → Cloud k A} {p q}
    (h : Promenade F Y Z p) (g : Promenade F X Y q) :
    Promenade F X Z (fun i => (p i).comp (q i)) := by
  obtain ⟨t,f,u⟩ := h
  obtain ⟨s,d,v⟩ := g
  refine ⟨_,f.comp d,fun D a => ?_⟩
  filter_upwards [v D a,u D (s D a)] with i vi ui
  rw [Pass.comp_apply,Pass.comp_apply,ui,vi]

lemma Promenade.route (test : Test k) (w : I → Weather k A)
    (h : ∀ i, (w i).Dense (X i)) (g : ∀ i, (w i).Local (Y i)) :
    Promenade F X Y (fun i => (w i).route (h i) (g i)) :=
  .comp (.back F test (fun i => (w i).η _) g)
    (.comp (.fwd F (fun i => (w i).β (Y i)))
      (.comp (.back F test (fun i => (w i).β _) h) (.fwd F (fun i => (w i).η _))))

structure Bridge (C : Cloud k A) (Y : I → Cloud k A)
    extends Haze.Eventual F C.T (fun i => (Y i).T) where
  respects P : ∀ᶠ i in F, ∀ a, app i P (C.s.app P a) = (Y i).s.app P a

namespace Bridge

@[instance_reducible] def id (C : Cloud k A) : Bridge F C (fun _ => C) where
  app _ P := (C.T.obj P).id
  natural _ := .of_forall fun _ _ => rfl
  respects _ := .of_forall fun _ _ => rfl

variable {F} {C : Cloud k A} (u : Bridge F C Y)

@[instance_reducible] def arrow : Arrow C (mist F Y) where
  hom := (vapor F Y).assemble u.toEventual
  respects P a := by
    apply ((vapor F Y).atObj P).ext
    filter_upwards [u.respects P,ev_vaporStamp F Y P a,
      (vapor F Y).ev_assemble u.toEventual P (C.s.app P a)] with i h e k
    exact k.trans ((h a).trans e.symm)

lemma id_face (D a) :
    ∀ᶠ i in F, (vapor F (fun _ => C)).face D ((id F C).arrow.pass D a) i = a := by
  filter_upwards [(vapor F (fun _ => C)).face_assemble D (id F C).toEventual a]
    with i h
  specialize h (D.eval C.T).id (fun x => Dia.eval_ext fun j =>
    (id F C).toEventual.get_act D x i j)
  rw [DG.Hom.H_id] at h
  exact h

/-- Continuity criterion for comparisons, elementwise on cohomology. -/
lemma agree (test : Test k)
    (w : Weather k A) (hd : w.Dense C) (hl : w.Local C)
    (fin : ∀ P, Finite (C.T.obj P).H)
    (qi : ∀ P, ∀ᶠ i in F, (u.app i P).QI)
    {p} (h : Promenade F (fun _ => C) Y p) (D a) :
    ∀ᶠ i in F, ∀ v : (D.eval C.T).Hom (D.eval (Y i).T),
      (∀ x j, u.app i _ (D.get _ x j) = D.get _ (v x) j) →
      p i D a = v.H a := by
  obtain ⟨q,f,hq⟩ := h
  have t : u.arrow.pass.Iso :=
    test _ fun P => (vapor F Y).qi_assemble u.toEventual P (qi P)
  have e := w.unique hd (w.local_of_iso _ t hl)
    (f.comp (.fwd (id F C).arrow)) (.fwd u.arrow)
  filter_upwards [hq D ((id F C).arrow.pass D a), id_face (F := F) (C := C) D a,
    (vapor F Y).face_assemble D u.toEventual a] with i g r s
  intro v hv
  rw [r, ← Pass.comp_apply,e] at g
  rw [← g]
  exact s v fun x => Dia.eval_ext fun j =>
    (u.toEventual.get_act ..).trans (hv x j)

end Bridge

variable {J : Type}

/-- Specialization to weather comparison families. -/
lemma Climate.agree (c : Climate k A J) (σ : J) (τ : I → J)
    (u : Bridge F (c.X σ) (fun i => c.X (τ i)))
    (test : Test k)
    (fin : ∀ P, Finite ((c.X σ).T.obj P).H)
    (qi : ∀ P, ∀ᶠ i in F, (u.app i P).QI)
    (D a) :
    ∀ᶠ i in F, ∀ v : (D.eval (c.X σ).T).Hom (D.eval (c.X (τ i)).T),
      (∀ x j, u.app i _ (D.get _ x j) = D.get _ (v x) j) →
      c.gal σ (τ i) D a = v.H a :=
  u.agree test (c.w σ) (c.dense _ _) (c.here _) fin qi
    (.route F test (fun i => c.w (τ i)) (fun _ => c.dense _ _) (fun _ => c.here _)) D a

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
