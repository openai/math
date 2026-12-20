module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Function
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cocy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE

/-! # Affine base changes and rigidity -/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Limits

namespace OAI.NumberTheory.Transcendence.AGp.UVBase

variable {K R T D : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing D]
  {A : AGp (Sp K)} {s : K →+* R}

structure Edge (A : AGp (Sp K)) (s : K →+* R) where
  X : Scheme.{0}
  p : X ⟶ A.alg.X
  q : X ⟶ Sp R
  pb : IsPullback p q A.alg.π (Sp.map s)

instance : Nonempty (Edge A s) := ⟨⟨_,_,_,IsPullback.of_hasPullback ..⟩⟩

def Rigid (A : AGp (Sp K)) : Prop :=
  ∀ {R : Type} [CommRing R] {s : K →+* R} (e : Edge A s), Function.Surjective e.q.spSections

namespace Edge

variable (e : Edge A s)

def lift (i : R →+* T) (x : A.atPt (i.comp s)) : e.X.pt T :=
  e.pb.ptLift x.val (Sp.pt i) (by rw [x.property,Sp.map_pt,Sp.toRingHom_pt])

@[simp] lemma p_lift (i : R →+* T) (x : A.atPt (i.comp s)) :
    e.p.pt (e.lift i x) = x.val := e.pb.ptLift_fst ..

@[simp] lemma q_lift (i : R →+* T) (x : A.atPt (i.comp s)) :
    e.q.pt (e.lift i x) = Sp.pt i := e.pb.ptLift_snd ..

lemma map_lift {i : R →+* T} {j : R →+* D} (φ : T →+* D) (h : φ.comp i = j)
    (x : A.atPt (i.comp s)) :
    (e.lift i x).map φ = e.lift j (A.mapPt φ (over s h) x) :=
  e.pb.pt_ext (by rw [Scheme.pt.pt_map,p_lift,p_lift,val_mapPt])
    (by rw [Scheme.pt.pt_map,q_lift,q_lift,Sp.pt_map,h])

lemma surj (x : e.X.pt T) : ∃ i y, e.lift i y = x := by
  refine ⟨(e.q.pt x).toRingHom,A.mkPt (e.p.pt x) ?_,e.pb.pt_ext (by rw [p_lift]; rfl) (by simp)⟩
  rw [← Scheme.pt.pt_comp,e.pb.w, Scheme.pt.pt_comp, Sp.map_pt]

lemma descend {B : Type} (f : (i : R →+* T) → A.atPt (i.comp s) → B) :
    ∃ g : e.X.pt T → B, ∀ i x, g (e.lift i x) = f i x := by
  have h (p : e.X.pt T) : ∃ b, ∀ i x, e.lift i x = p → b = f i x := by
    obtain ⟨i,x,rfl⟩ := e.surj p
    refine ⟨f i x,?_⟩
    intro j y w
    obtain rfl : j = i := by simpa using congrArg (fun z => (e.q.pt z).toRingHom) w
    obtain rfl : y = x := pt.ext (by simpa using congrArg e.p.pt w)
    rfl
  exact ⟨fun p => (h p).choose,fun i x => (h _).choose_spec i x rfl⟩

def desc {B : Type} (f : (i : R →+* T) → A.atPt (i.comp s) → B) :=
  (e.descend f).choose

@[simp] lemma desc_lift {B : Type} (f : (i : R →+* T) → A.atPt (i.comp s) → B) (i x) :
    e.desc f (e.lift i x) = f i x := (e.descend f).choose_spec i x

lemma triv (c : e.X.Cocy) (f : ∀ {T : Type} [CommRing T] (i : R →+* T), A.atPt (i.comp s) → T)
    (nat : ∀ {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
      (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)),
      f j (A.mapPt φ (over s h) x) = φ (f i x) + c.val (e.lift i x) φ) :
    Nonempty c.Triv := by
  refine ⟨⟨e.desc f, ?_⟩⟩
  intro T D _ _ p φ
  obtain ⟨i,x,rfl⟩ := e.surj p
  rw [map_lift _ _ rfl,desc_lift,desc_lift,nat _ rfl]

lemma cocy (c : Cocy A allTest s) :
    ∃ d : e.X.Cocy, ∀ {T D : Type} [CommRing T] [CommRing D]
      {i : R →+* T} {j : R →+* D}
      (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)),
      d.val (e.lift i x) φ = c.val trivial trivial φ h x := by
  refine ⟨⟨fun p φ => e.desc (fun _ x => c.val trivial trivial φ rfl x) p, ?_⟩, ?_⟩
  · intro T D B _ _ _ p φ ψ
    obtain ⟨i,x,rfl⟩ := e.surj p
    rw [map_lift _ _ rfl,desc_lift,desc_lift,desc_lift]
    exact c.comp trivial trivial trivial φ rfl ψ rfl x
  · intro T D _ _ i j φ h x
    subst j
    exact desc_lift ..

end Edge

lemma Rigid.one (h : Rigid A) (s : K →+* R)
    (f : ∀ {T : Type} [CommRing T] (i : R →+* T), A.atPt (i.comp s) → T)
    (nat : ∀ {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
      (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)),
      f j (A.mapPt φ (over s h) x) = φ (f i x))
    (i : R →+* T) (x : A.atPt (i.comp s)) :
    f i x = f i 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Edge A s))
  obtain ⟨a,ha⟩ := Scheme.exists_section_of_pt (e.desc f) (by
    intro B D _ _ p φ
    obtain ⟨i,x,rfl⟩ := e.surj p
    rw [e.map_lift φ rfl,e.desc_lift,e.desc_lift,nat _ rfl])
  obtain ⟨k,rfl⟩ := h e a
  rw [← e.desc_lift f, ← e.desc_lift f i 0, ha, ha, Scheme.pt.readO_sp,
      Scheme.pt.readO_sp,e.q_lift,e.q_lift]

lemma Rigid.two (h : Rigid A) (s : K →+* R)
    (f : ∀ {T : Type} [CommRing T] (i : R →+* T),
      A.atPt (i.comp s) → A.atPt (i.comp s) → T)
    (nat : ∀ {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
      (φ : T →+* D) (h : φ.comp i = j) (x y : A.atPt (i.comp s)),
      f j (A.mapPt φ (over s h) x) (A.mapPt φ (over s h) y) = φ (f i x y))
    (i : R →+* T) (x y : A.atPt (i.comp s)) :
    f i x y = f i 0 0 := by
  have e := h.one (i.comp s) (fun j x => f (j.comp i) x (A.mapPt j (RingHom.comp_assoc .. |>.symm) y)) ?_ (.id T) x
  · change f i x (A.mapPt (.id T) (RingHom.id_comp _) y) =
      f i 0 (A.mapPt (.id T) (RingHom.id_comp _) y) at e
    rw [mapPt_id] at e
    exact e.trans (h.one s (fun j => f j 0) (fun φ w x => by
      rw [← nat φ w, map_zero]) i y)
  · intro D B _ _ j l φ w z
    subst l
    rw [← nat φ (over i (Eq.refl (φ.comp j))),mapPt_mapPt]

end OAI.NumberTheory.Transcendence.AGp.UVBase
