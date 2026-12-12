import OAI.Geometry.Manifold.Gluing.SmoothStructure
import OAI.Topology.AffinePlot

/-!
Smooth germs on model spaces admit derivatives compatible with composition and vector operations.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

abbrev ModelSpace (A : OpenManifold k) := A.atlas.E

abbrev PartialDiffeo (A : OpenManifold k) (B : OpenManifold l) := A.atlas.PartialDiffeo B.atlas

abbrev Diffeo (A : OpenManifold k) (B : OpenManifold l) := A.atlas.Diffeo B.atlas

/-- Local diffeomorphism at a point. -/
def LocalDiffeoAt (A : OpenManifold k) (B : OpenManifold l) := A.atlas.LocalDiffeoAt B.atlas

def SmoothAt (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (x : A.X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt A.atlas.I B.atlas.I ∞ f y

def SmoothGermWithin (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (s : Set A.X)
    (x : A.X) :
    Prop :=
  ∃ g, SmoothAt A B g x ∧ g =ᶠ[𝓝[s] x] f

/-- Derivative in fixed coordinates. -/
def derivAt (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (x : A.X) :
    ModelSpace A →L[ℝ] ModelSpace B := mfderiv A.atlas.I B.atlas.I f x

variable {s : Set A.X} {t : Set B.X} {x : A.X}
  {f : A.X → B.X} {g : B.X → C.X}

theorem smoothAt_of_global (h : A.atlas.SmoothMap B.atlas f) (x) : SmoothAt A B f x :=
  Eventually.of_forall h

lemma smoothAt_id : SmoothAt A A id x := smoothAt_of_global contMDiff_id _

lemma smoothAt_const (c : B.X) : SmoothAt A B (fun _ => c) x := smoothAt_of_global contMDiff_const _

lemma smoothAt_fst {z : A.X × B.X} : SmoothAt (A.prod B) A Prod.fst z :=
  smoothAt_of_global contMDiff_fst _

lemma smoothAt_snd {z : A.X × B.X} : SmoothAt (A.prod B) B Prod.snd z :=
  smoothAt_of_global contMDiff_snd _

namespace SmoothAt

theorem atPoint (h : SmoothAt A B f x) : ContMDiffAt A.atlas.I B.atlas.I ∞ f x :=
  mem_of_mem_nhds h

theorem continuous (h : SmoothAt A B f x) : ContinuousAt f x := h.atPoint.continuousAt

theorem diff (h : SmoothAt A B f x) : MDifferentiableAt A.atlas.I B.atlas.I f x :=
  h.atPoint.mdifferentiableAt (by simp)

theorem near (h : SmoothAt A B f x) : ∀ᶠ y in 𝓝 x, SmoothAt A B f y :=
  eventually_eventually_nhds.mpr h

theorem comp (h : SmoothAt B C g (f x)) (p : SmoothAt A B f x) : SmoothAt A C (g ∘ f) x :=
  ((p.continuous.eventually h).and p).mono fun y ⟨hy, py⟩ => hy.comp y py

theorem congr (h : SmoothAt A B f x) {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') :
    SmoothAt A B f' x :=
  (e.symm.eventually_nhds.and h).mono fun _ ⟨a, b⟩ => b.congr_of_eventuallyEq a

theorem pair (h : SmoothAt A B f x) {g : A.X → C.X} (p : SmoothAt A C g x) :
    SmoothAt A (B.prod C) (fun y => (f y, g y)) x :=
  ((show ∀ᶠ _ in _, _ from h).and p).mono fun _ ⟨h, p⟩ => h.prodMk p

theorem fst {p : A.X → B.X × C.X} (h : SmoothAt A (B.prod C) p x) :
    SmoothAt A B (fun y => (p y).1) x :=
  smoothAt_fst.comp h

theorem snd {p : A.X → B.X × C.X} (h : SmoothAt A (B.prod C) p x) :
    SmoothAt A C (fun y => (p y).2) x :=
  smoothAt_snd.comp h

theorem global (h : ∀ x, SmoothAt A B f x) : A.atlas.SmoothMap B.atlas f :=
  fun x => (h x).atPoint

theorem smoothGermWithin (h : SmoothAt A B f x) : SmoothGermWithin A B f s x := ⟨_, h, .rfl⟩

theorem d_comp (h : SmoothAt B C g (f x)) (p : SmoothAt A B f x) :
    derivAt A C (g ∘ f) x = (derivAt B C g (f x)).comp (derivAt A B f x) :=
  mfderiv_comp x h.diff p.diff

end SmoothAt

theorem d_congr {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') : derivAt A B f x = derivAt A B f' x :=
  e.mfderiv_eq

lemma d_id : derivAt A A id x = .id ℝ _ :=
  mfderiv_id

lemma d_const (c : B.X) : derivAt A B (fun _ => c) x = 0 :=
  mfderiv_const ..

lemma d_fst {z : A.X × B.X} :
    derivAt (A.prod B) A Prod.fst z = .fst ℝ _ _ := mfderiv_fst

lemma d_snd {z : A.X × B.X} :
    derivAt (A.prod B) B Prod.snd z = .snd ℝ _ _ := mfderiv_snd

lemma SmoothAt.d_pair {g : A.X → C.X} (hf : SmoothAt A B f x) (hg : SmoothAt A C g x) :
    derivAt A (B.prod C) (fun y => (f y, g y)) x = (derivAt A B f x).prod (derivAt A C g x) :=
  (hf.diff.hasMFDerivAt.prodMk hg.diff.hasMFDerivAt).mfderiv

namespace SmoothGermWithin

lemma congr (h : SmoothGermWithin A B f s x) {f' : A.X → B.X} (e : f =ᶠ[𝓝[s] x] f') :
    SmoothGermWithin A B f' s x :=
  let ⟨p, h, g⟩ := h
  ⟨p, h, g.trans e⟩

lemma mono (h : SmoothGermWithin A B f s x) {u} (h' : s ∈ 𝓝[u] x) : SmoothGermWithin A B f u x :=
  let ⟨p, h, g⟩ := h
  ⟨p, h, g.filter_mono (nhdsWithin_le_of_mem h')⟩

lemma smoothAt (h : SmoothGermWithin A B f s x) (h' : s ∈ 𝓝 x) : SmoothAt A B f x :=
  let ⟨_, h, g⟩ := h
  h.congr ((nhdsWithin_eq_nhds.mpr h') ▸ g)

lemma near (h : SmoothGermWithin A B f s x) : ∀ᶠ y in 𝓝 x, SmoothGermWithin A B f s y := by
  obtain ⟨p, h, g⟩ := h
  rw [EventuallyEq, eventually_nhdsWithin_iff] at g
  exact (h.near.and g.eventually_nhds).mono fun y ⟨h, g⟩ =>
    ⟨p, h, eventually_nhdsWithin_iff.mpr g⟩

lemma continuous (h : SmoothGermWithin A B f s x) (hx : x ∈ s) : ContinuousWithinAt f s x :=
  let ⟨_, p, q⟩ := h
  p.continuous.continuousWithinAt.congr_of_eventuallyEq_of_mem q.symm hx

lemma comp (h : SmoothGermWithin B C g t (f x)) (p : SmoothGermWithin A B f s x)
    (hx : x ∈ s) (ht : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    SmoothGermWithin A C (g ∘ f) s x := by
  have hf : Tendsto f (𝓝[s] x) (𝓝[t] (f x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f (p.continuous hx) ht
  obtain ⟨f', p, e⟩ := p
  obtain ⟨g', h, a⟩ := h
  rw [← e.eq_of_nhdsWithin hx] at h
  refine ⟨_, h.comp p, ?_⟩
  exact (e.fun_comp _).trans (a.comp_tendsto hf)

lemma pair (h : SmoothGermWithin A B f s x) {g : A.X → C.X} (p : SmoothGermWithin A C g s x) :
    SmoothGermWithin A (B.prod C) (fun y => (f y, g y)) s x :=
  let ⟨_, h, e⟩ := h
  let ⟨_, p, d⟩ := p
  ⟨_, h.pair p, (e.and d).mono fun _ he => Prod.ext he.1 he.2⟩

lemma fst {p : A.X → B.X × C.X} (h : SmoothGermWithin A (B.prod C) p s x) :
    SmoothGermWithin A B (fun y => (p y).1) s x :=
  let ⟨_, h, e⟩ := h
  ⟨_, h.fst, e.fun_comp Prod.fst⟩

lemma snd {p : A.X → B.X × C.X} (h : SmoothGermWithin A (B.prod C) p s x) :
    SmoothGermWithin A C (fun y => (p y).2) s x :=
  let ⟨_, h, e⟩ := h
  ⟨_, h.snd, e.fun_comp Prod.snd⟩

end SmoothGermWithin

lemma SmoothAt.compOn (h : SmoothAt B C g (f x)) (p : SmoothGermWithin A B f s x) (hx : x ∈ s) :
    SmoothGermWithin A C (g ∘ f) s x :=
  SmoothGermWithin.comp (t := univ) h.smoothGermWithin p hx (Eventually.of_forall fun _ => trivial)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

abbrev vec (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : OpenManifold (Module.finrank ℝ E) :=
  OpenManifold.self E rfl

abbrev R : OpenManifold 1 := OpenManifold.self ℝ (by simp)

lemma smoothAt_self_iff (he : Module.finrank ℝ E = m)
    (hf : Module.finrank ℝ F = n) (f : E → F) (x : E) :
    SmoothAt (.self E he) (.self F hf) f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  eventually_congr (Eventually.of_forall fun _ => contMDiffAt_iff_contDiffAt)

lemma d_self (he : Module.finrank ℝ E = m)
    (hf : Module.finrank ℝ F = n) (f : E → F) (x : E) :
    derivAt (.self E he) (.self F hf) f x = fderiv ℝ f x :=
  mfderiv_eq_fderiv

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
variable {k l m n : ℕ} {P : OpenManifold k} {A : OpenManifold l} {B : OpenManifold m}
variable {s : Set P.X} {p : P.X}
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {e : Module.finrank ℝ E = m}

variable {hF : Module.finrank ℝ F = n}

lemma SmoothAt.post {f : P.X → E} (hf : SmoothAt P (.self E e) f p)
    (g : E → F) (hg : ContDiff ℝ ∞ g)
    (hF : Module.finrank ℝ F = n) :
    SmoothAt P (.self F hF) (fun q => g (f q)) p :=
  ((smoothAt_self_iff e hF g _).mpr (Eventually.of_forall fun _ => hg.contDiffAt)).comp hf

lemma SmoothGermWithin.post {f : P.X → E} (hf : SmoothGermWithin P (.self E e) f s p)
    (g : E → F) (hg : ContDiff ℝ ∞ g)
    (hF : Module.finrank ℝ F = n) :
    SmoothGermWithin P (.self F hF) (fun q => g (f q)) s p :=
  let ⟨_, k, i⟩ := hf
  ⟨_, k.post g hg hF, i.fun_comp g⟩

lemma SmoothAt.prodVec {f : P.X → E} {g : P.X → F}
    (hf : SmoothAt P (.self E e) f p)
    (hg : SmoothAt P (.self F hF) g p) :
    SmoothAt P (vec (E × F)) (fun q => (f q, g q)) p := by
  filter_upwards [hf, hg]
  intro q (hf : ContMDiffAt P.atlas.I 𝓘(ℝ, E) ∞ f q) (hg : ContMDiffAt P.atlas.I 𝓘(ℝ, F) ∞ g q)
  exact hf.prodMk_space hg

lemma SmoothGermWithin.prodVec {f : P.X → E} {g : P.X → F}
    (hf : SmoothGermWithin P (.self E e) f s p)
    (hg : SmoothGermWithin P (.self F hF) g s p) :
    SmoothGermWithin P (vec (E × F)) (fun q => (f q, g q)) s p :=
  let ⟨_, a, i⟩ := hf
  let ⟨_, b, j⟩ := hg
  ⟨_, a.prodVec b, (i.and j).mono fun _ e => Prod.ext e.1 e.2⟩

variable {r : Module.finrank ℝ ℝ = n}

lemma SmoothAt.add {f : P.X → E} {g : P.X → E}
    (hf : SmoothAt P (.self E e) f p)
    (hg : SmoothAt P (.self E e) g p) :
    SmoothAt P (.self E e) (fun q => f q + g q) p :=
  (hf.prodVec hg).post (fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd) e

lemma SmoothAt.sub {f : P.X → E} {g : P.X → E}
    (hf : SmoothAt P (.self E e) f p)
    (hg : SmoothAt P (.self E e) g p) :
    SmoothAt P (.self E e) (fun q => f q - g q) p :=
  (hf.prodVec hg).post (fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd) e

lemma SmoothAt.smul {f : P.X → ℝ} {g : P.X → E}
    (hf : SmoothAt P (.self ℝ r) f p)
    (hg : SmoothAt P (.self E e) g p) :
    SmoothAt P (.self E e) (fun q => f q • g q) p :=
  (hf.prodVec hg).post (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd) e

lemma SmoothAt.neg {f : P.X → E} (hf : SmoothAt P (.self E e) f p) :
    SmoothAt P (.self E e) (fun q => -f q) p :=
  hf.post Neg.neg contDiff_id.neg e

lemma SmoothAt.mul {f g : P.X → ℝ}
    (hf : SmoothAt P (.self ℝ r) f p)
    (hg : SmoothAt P (.self ℝ r) g p) :
    SmoothAt P (.self ℝ r) (fun q => f q * g q) p :=
  hf.smul hg

lemma SmoothGermWithin.add {f : P.X → E} {g : P.X → E}
    (hf : SmoothGermWithin P (.self E e) f s p)
    (hg : SmoothGermWithin P (.self E e) g s p) :
    SmoothGermWithin P (.self E e) (fun q => f q + g q) s p :=
  (hf.prodVec hg).post (fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd) e

lemma SmoothGermWithin.sub {f : P.X → E} {g : P.X → E}
    (hf : SmoothGermWithin P (.self E e) f s p)
    (hg : SmoothGermWithin P (.self E e) g s p) :
    SmoothGermWithin P (.self E e) (fun q => f q - g q) s p :=
  (hf.prodVec hg).post (fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd) e

lemma SmoothGermWithin.smul {f : P.X → ℝ} {g : P.X → E}
    (hf : SmoothGermWithin P (.self ℝ r) f s p)
    (hg : SmoothGermWithin P (.self E e) g s p) :
    SmoothGermWithin P (.self E e) (fun q => f q • g q) s p :=
  (hf.prodVec hg).post (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd) e

lemma SmoothGermWithin.neg {f : P.X → E} (hf : SmoothGermWithin P (.self E e) f s p) :
    SmoothGermWithin P (.self E e) (fun q => -f q) s p :=
  hf.post Neg.neg contDiff_id.neg e

lemma SmoothGermWithin.mul {f g : P.X → ℝ}
    (hf : SmoothGermWithin P (.self ℝ r) f s p)
    (hg : SmoothGermWithin P (.self ℝ r) g s p) :
    SmoothGermWithin P (.self ℝ r) (fun q => f q * g q) s p :=
  hf.smul hg

lemma SmoothAt.inv {f : P.X → ℝ} (hf : SmoothAt P (.self ℝ r) f p) (ne : f p ≠ 0) :
    SmoothAt P (.self ℝ r) (fun q => (show ℝ from (f q)⁻¹)) p :=
  ((smoothAt_self_iff r r Inv.inv _).mpr
    ((eventually_ne_nhds ne).mono fun _ h => contDiffAt_id.inv h)).comp hf

lemma SmoothGermWithin.inv {f : P.X → ℝ} (hf : SmoothGermWithin P (.self ℝ r) f s p) (hp : p ∈ s)
    (ne : f p ≠ 0) :
    SmoothGermWithin P (.self ℝ r) (fun q => (show ℝ from (f q)⁻¹)) s p :=
  let ⟨_, a, i⟩ := hf
  ⟨_, a.inv ((i.eq_of_nhdsWithin hp).symm ▸ ne), i.fun_comp (Inv.inv : ℝ → ℝ)⟩

lemma smoothAt_affine (a : E →ᵃ[ℝ] F) (x : E) :
    SmoothAt (vec E) (vec F) a x :=
  (smoothAt_self_iff rfl rfl _ _).mpr
    (Eventually.of_forall fun _ => (show ContDiff ℝ ∞ a by
      rw [a.decomp]
      exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const).contDiffAt)

def smoothPlot (A : OpenManifold l) : Topology.AffinePlot A.X where
  Admissible {E} _ _ _ {s} _ f := ∀ x ∈ s, SmoothGermWithin (vec E) A f s x
  const _ _ _ _ := (smoothAt_const _).smoothGermWithin
  pull h a i e x hx :=
    ((h _ (i hx)).comp (smoothAt_affine a x).smoothGermWithin hx (mem_of_superset self_mem_nhdsWithin i)).congr
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hy => (e hy).symm))

end

end OAI.Geometry.Skein.FramedFamily
