module

public import OAI.NumberTheory.BirchSwinnertonDyer.Represent

/-!
# Trails and tracks

The natural-equivalences groupoid of fibers on represented webs,
i.e. the usual étale fundamental groupoid at complex points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Plate CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]
  {a b c d : R →+* ℂ} {E F : Web R}

/-- A natural equivalence of fiber functors on represented webs. -/
structure Trail (a b : R →+* ℂ) where
  act (E : Web R) : E.Representable → (E.F a ≃ E.F b)
  naturality {E F : Web R} (f : E ⟶ F) (h k x) :
    f.app b (act E h x) = act F k (f.app a x)

abbrev Track (a : R →+* ℂ) := Trail a a

namespace Trail

@[ext] lemma ext {p q : Trail a b} (h : ∀ E e, p.act E e = q.act E e) : p = q := by
  cases p; cases q; congr; exact funext fun _ => funext fun _ => h _ _

def refl (a : R →+* ℂ) : Trail a a where
  act _ _ := .refl _
  naturality _ _ _ _ := rfl

def trans (p : Trail a b) (q : Trail b c) : Trail a c where
  act E h := (p.act E h).trans (q.act E h)
  naturality f h k _ := by simp only [Equiv.trans_apply,q.naturality f h k,p.naturality f h k]

def symm (p : Trail a b) : Trail b a where
  act E h := (p.act E h).symm
  naturality f h k _ := by
    rw [Equiv.eq_symm_apply, ← p.naturality f h k, Equiv.apply_symm_apply]

@[simp] lemma refl_act (h : E.Representable) :
    (refl a).act E h = .refl _ := rfl
@[simp] lemma trans_act (p : Trail a b) (q : Trail b c) (h : E.Representable) :
    (p.trans q).act E h = (p.act E h).trans (q.act E h) := rfl
@[simp] lemma symm_act (p : Trail a b) (h : E.Representable) :
    p.symm.act E h = (p.act E h).symm := rfl

lemma trans_assoc (p : Trail a b) (q : Trail b c) (r : Trail c d) :
    (p.trans q).trans r = p.trans (q.trans r) := rfl

@[simp] lemma refl_trans (p : Trail a b) : (refl a).trans p = p := rfl
@[simp] lemma trans_refl (p : Trail a b) : p.trans (refl b) = p := rfl
@[simp] lemma symm_symm (p : Trail a b) : p.symm.symm = p := rfl
@[simp] lemma symm_trans (p : Trail a b) (q : Trail b c) :
    (p.trans q).symm = q.symm.trans p.symm := rfl
@[simp] lemma trans_symm (p : Trail a b) : p.trans p.symm = refl _ := by ext; simp
@[simp] lemma symm_trans_self (p : Trail a b) : p.symm.trans p = refl _ := by ext; simp
@[simp] lemma trans_symm_trans (p : Trail a b) (q : Trail a c) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc,trans_symm,refl_trans]
@[simp] lemma symm_trans_trans (p : Trail a b) (q : Trail b c) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc,symm_trans_self,refl_trans]

/-- Composition product, not travel order. -/
instance : Group (Trail a a) where
  mul p q := q.trans p
  one := refl a
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel p := p.trans_symm

lemma mul_def (p q : Track a) : p * q = q.trans p := rfl
lemma one_def : (1 : Track a) = refl a := rfl
lemma inv_def (p : Track a) : p⁻¹ = p.symm := rfl

@[simp] lemma one_act (h : E.Representable) :
    (1 : Track a).act E h = .refl _ := rfl
@[simp] lemma mul_act_apply (p q : Track a) (h : E.Representable) (x) :
    (p*q).act E h x = p.act E h (q.act E h x) := rfl
@[simp] lemma inv_act (p : Track a) (h : E.Representable) :
    (p⁻¹).act E h = (p.act E h).symm := rfl

/-- Transport from end loops to start loops. -/
def pull (p : Trail a b) : Track b →* Track a where
  toFun q := p.trans (q.trans p.symm)
  map_one' := p.trans_symm
  map_mul' q r := by simp [mul_def,trans_assoc]

lemma pull_def (p : Trail a b) (q : Track b) :
    p.pull q = p.trans (q.trans p.symm) := rfl

lemma pull_act (p : Trail a b) (q : Track b) (h : E.Representable) (x) :
    p.act E h ((p.pull q).act E h x) = q.act E h (p.act E h x) := by
  simp [pull_def]

def path (r : Path a b) : Trail a b where
  act E _ := E.tr r
  naturality f _ _ := f.tr _

@[simp] lemma path_act (r : Path a b) (h : E.Representable) :
    (path r).act E h = E.tr r := rfl

lemma path_refl : path (Path.refl a) = refl a := ext fun E _ => Equiv.ext E.tr_refl
lemma path_trans (r : Path a b) (s : Path b c) :
    path (r.trans s) = (path r).trans (path s) := ext fun E _ => Equiv.ext (E.tr_trans r s)
lemma path_homotopic {r s : Path a b} (h : r.Homotopic s) :
    path r = path s := ext fun E _ => Equiv.ext (E.tr_homotopic h)
lemma path_symm (r : Path a b) : path r.symm = (path r).symm :=
  ext fun E _ => E.tr_symm r

section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ)

def gal : Trail (σ.comp r) (τ.comp r) where
  act E _ := E.gal r σ τ
  naturality f _ _ := f.gal _ _ _

@[simp] lemma gal_act (h : E.Representable) :
    (gal r σ τ).act E h = E.gal r σ τ := rfl
end

def map (p : Trail a b) (f : S →+* R) : Trail (a.comp f) (b.comp f) where
  act E h := p.act (E.bc f) (h.bc f)
  naturality u h k := p.naturality (u.bc f) (h.bc f) (k.bc f)

lemma map_act (p : Trail a b) (f : S →+* R) {X : Web S} (h : X.Representable) :
    (p.map f).act X h = p.act (X.bc f) (h.bc f) := rfl

def ofEq (e : a = b) : Trail a b := e ▸ refl a

@[simp] lemma ofEq_refl : ofEq (rfl : a=a) = refl _ := rfl
lemma ofEq_trans (e : a=b) (e' : b=c) : ofEq (e.trans e') = (ofEq e).trans (ofEq e') := by
  cases e; cases e'; rfl
lemma ofEq_symm (e : a=b) : ofEq e.symm = (ofEq e).symm := by cases e; rfl

lemma ofEq_act (e : a=b) (h : E.Representable) :
    (ofEq e).act E h = E.cast e := by cases e; rfl

open Filter _root_.Topology Topology

abbrev Test (R : Type) [CommRing R] := {E : Web R // E.Representable}

def zone (p : Trail a b) (s : Finset (Test R)) : Set (Trail a b) :=
  {q | ∀ E ∈ s, q.act E.val E.property = p.act E.val E.property}

instance : TopologicalSpace (Trail a b) where
  IsOpen U := ∀ p ∈ U, ∃ s, p.zone s ⊆ U
  isOpen_univ := fun _ _ => ⟨∅,Set.subset_univ _⟩
  isOpen_inter U V hu hv := by
    classical
    intro p hp
    obtain ⟨s,hs⟩ := hu p hp.1
    obtain ⟨t,ht⟩ := hv p hp.2
    exact ⟨s ∪ t, fun _ h => ⟨hs (fun _ hx => h _ (Finset.mem_union_left _ hx)),
      ht (fun _ hx => h _ (Finset.mem_union_right _ hx))⟩⟩
  isOpen_sUnion T ht := by
    rintro p ⟨U,hU,hp⟩
    obtain ⟨s,hs⟩ := ht _ hU _ hp
    exact ⟨s, fun _ h => ⟨U,hU,hs h⟩⟩

lemma zone_mem (p : Trail a b) (s : Finset (Test R)) : p.zone s ∈ 𝓝 p := by
  have ho : IsOpen (p.zone s) := fun _ h => ⟨s,fun _ h' E hE => (h' E hE).trans (h E hE)⟩
  exact ho.mem_nhds (fun _ _ => rfl)

lemma zone_sub {p : Trail a b} {U : Set (Trail a b)} (h : U ∈ 𝓝 p) :
    ∃ s, p.zone s ⊆ U := by
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp h
  obtain ⟨s,hs⟩ := ho p hp
  exact ⟨s, hs.trans hv⟩

lemma eventually_act (p : Trail a b) (h : E.Representable) :
    ∀ᶠ q in 𝓝 p, q.act E h = p.act E h :=
  mem_of_superset (p.zone_mem {⟨E,h⟩}) (fun _ h' => h' ⟨E,h⟩ (Finset.mem_singleton_self _))

lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → Trail a b} {p : Trail a b} :
    Tendsto f l (𝓝 p) ↔ ∀ E h, ∀ᶠ x in l, (f x).act E h = p.act E h := by
  refine ⟨fun hf E h => hf.eventually (p.eventually_act h), ?_⟩
  intro hf U hu
  obtain ⟨s,hs⟩ := zone_sub hu
  have : ∀ᶠ x in l, f x ∈ p.zone s :=
    (eventually_all_finset _).mpr (fun _ _ => hf _ _)
  exact this.mono fun _ h => hs h

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Trail a b} :
    Continuous f ↔ ∀ x E h, ∀ᶠ y in 𝓝 x, (f y).act E h = (f x).act E h := by
  simp only [continuous_iff_continuousAt,ContinuousAt,tendsto_iff]

lemma continuous_trans : Continuous (fun p : Trail a b × Trail b c => p.1.trans p.2) := by
  rw [continuous_iff]
  intro p E h
  filter_upwards [continuous_fst.continuousAt.eventually (p.1.eventually_act h),
    continuous_snd.continuousAt.eventually (p.2.eventually_act h)] with q h₁ h₂
  rw [trans_act,trans_act,h₁,h₂]

lemma continuous_symm : Continuous (symm : Trail a b → Trail b a) :=
  continuous_iff.mpr fun p _ h => (p.eventually_act h).mono fun _ e => by rw [symm_act,symm_act,e]

lemma continuous_pull (p : Trail a b) : Continuous p.pull :=
  continuous_trans.comp (continuous_const.prodMk
    (continuous_trans.comp (continuous_id.prodMk continuous_const)))

lemma continuous_map (f : S →+* R) : Continuous (fun p : Trail a b => p.map f) :=
  continuous_iff.mpr fun p _ h => p.eventually_act (h.bc f)

instance : IsTopologicalGroup (Trail a a) where
  continuous_mul := continuous_trans.comp (continuous_snd.prodMk continuous_fst)
  continuous_inv := continuous_symm

/-- Equality may be tested on actual covers. -/
lemma ext_spread {p q : Trail a b} (e : E ≅ F) (h : F.Representable)
    (he : p.act F h = q.act F h) :
    p.act E (h.of_iso e) = q.act E (h.of_iso e) := by
  ext x
  apply (Web.iso_bijective e b).injective
  rw [p.naturality _ (h.of_iso e) h,q.naturality _ (h.of_iso e) h,he]

lemma ext_cover {p q : Trail a b}
    (h : ∀ {T : Type} [CommRing T] {f : R →+* T} (hf : f.IsEtCover),
      p.act hf.web hf.representable = q.act hf.web hf.representable) :
    p = q := by
  refine ext fun X hx => ?_
  obtain ⟨_,_,_,hf,⟨e⟩⟩ := hx
  exact ext_spread e _ (h hf)

lemma continuous_cover {X : Type*} [TopologicalSpace X] {p : X → Trail a b}
    (h : ∀ (x : X) {T : Type} [CommRing T] {f : R →+* T} (hf : f.IsEtCover),
      ∀ᶠ y in 𝓝 x, (p y).act hf.web hf.representable = (p x).act hf.web hf.representable) :
    Continuous p := by
  refine continuous_iff.mpr fun x E he => ?_
  obtain ⟨_,_,_,hf,⟨e⟩⟩ := he
  exact (h x hf).mono fun _ => ext_spread e _

section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ υ : Ω →+* ℂ)

lemma gal_self : gal r σ σ = refl _ := by
  refine ext_cover fun hf => Equiv.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (hf.pointsEquiv r σ).surjective x
  exact hf.gal_points r σ σ y

lemma gal_trans : (gal r σ τ).trans (gal r τ υ) = gal r σ υ := by
  refine ext_cover fun hf => Equiv.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (hf.pointsEquiv r σ).surjective x
  simp [hf.gal_points]

lemma gal_symm : (gal r σ τ).symm = gal r τ σ := by
  rw [← symm_trans_trans (gal r σ τ) (gal r τ σ),gal_trans,gal_self,trans_refl]

lemma gal_extend {L : Type} [Field L] [IsAlgClosed L]
    (i : Ω →+* L) (s t : L →+* ℂ) :
    gal r (s.comp i) (t.comp i) = gal (i.comp r) s t := by
  refine ext_cover fun hf => Equiv.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (hf.pointsEquiv r (s.comp i)).surjective x
  rw [gal_act,hf.gal_points]
  exact (hf.web_gal (i.comp r) s t (i.comp y.1) (congrArg i.comp y.2)).symm

end
end Trail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
