module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Spill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent

/-!
# Galois along total families

The total family over the filled cover, including the center,
is smooth quasi-projective.
Galois action there on Betti cohomology is compatible with the
fiber restrictions. Apply this to the representing classes.

All compatibility here is with an arbitrary field automorphism
of the complex numbers over the coefficient number field.
The dyadic result for Galois automorphisms of the algebraic closure
will follow later.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic
open Sing

section Square
variable {K L : Type} [CommRing K] [CommRing L]
  {a a' : K →+* ℂ} {b b' : L →+* ℂ}
  (X : QP K) (Y : QP L)
  (R : Type) [CommRing R] [GalTag R]
  (g : ℂ ≃+* ℂ)

-- cf. OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Inclusion
lemma onto_map (S : Sch K) (ha : g.toRingHom.comp a = a') :
    Function.Surjective (S.map _ ha) := by
  subst a'
  have e : g.symm.toRingHom.comp (g.toRingHom.comp a) = a :=
    RingHom.ext (fun _ => g.symm_apply_apply _)
  exact fun y => ⟨S.map _ e y, (S.map_map_eq g.comp_symm y).trans (S.map_id y)⟩

/-- Galois map for a field automorphism and a specified target point. -/
def fly (ha : g.toRingHom.comp a = a') :
    (X.B a R).Hom (X.B a' R) := by
  subst a'
  exact X.gal R a (.id _) g.toRingHom

variable {R}
variable (ha : g.toRingHom.comp a = a') (hb : g.toRingHom.comp b = b')

private lemma bc :
    (X.bc a).gal R (.id ℂ) (.id ℂ) g.toRingHom =
      fly X R g (a := a) rfl :=
  X.gal_bc (.id ℂ) g.toRingHom R a (.id ℂ)

/-- For an algebraic map between two fibers and a compatible
continuous map after applying the automorphism, compare pullbacks.
Indeed the latter map must be given by the same algebraic map
evaluated after applying the automorphism. -/
lemma fly_square {f : X.space.pt a → Y.space.pt b}
    {f' : X.space.pt a' → Y.space.pt b'}
    (hf : Continuous f) (hf' : Continuous f')
    (alg : ∃ u : X.space.bc a ⟶ Y.space.bc b, ∀ x, u.app (.id _) x = f x)
    (sq : ∀ x, Y.space.map _ hb (f x) = f' (X.space.map _ ha x)) (x) :
    fly X R g ha (bPull hf R x) = bPull hf' R (fly Y R g hb x) := by
  subst a' b'
  obtain ⟨u, hu⟩ := alg
  obtain rfl : f = u.app (.id _) := (funext hu).symm
  obtain rfl : f' = u.app g.toRingHom := by
    funext z
    obtain ⟨z, rfl⟩ := onto_map g X.space rfl z
    exact (sq z).symm.trans (u.naturality (f := .id ℂ) g.toRingHom rfl z).symm
  rw [← bc, ← bc]
  exact QP.gal_B (.id ℂ) (.id ℂ) g.toRingHom R (⟨u⟩ : X.bc a ⟶ Y.bc b) x

end Square

def Fill.markedQP {L : Latch} (w : Fill L) (hf : w.f.IsEtCover)
    (n : ℕ+) : QP L.K :=
  ((QP.spec w.f (by
    let := w.f.toAlgebra
    have : Algebra.Etale L.A w.S := hf.etale
    exact inferInstanceAs (Algebra.Smooth L.A w.S))).bc (L.powerA n)).restrict
    (L.root n).plus.C (RingHom.smooth_algebraMap.mpr inferInstance)

namespace Ram

variable {L : Latch} {Y : QP L.R} {A : QP L.K}
    (r : Ram L) (m : Model L Y A) (n : ℕ+)

@[instance_reducible]
def family (hf : r.w.f.IsEtCover) : QP L.K :=
  m.X.along (B := r.w.markedQP hf n) (r.ground n).p

variable (hf : r.w.f.IsEtCover)
    {R : Type} [CommRing R] [GalTag R]
    (g : ℂ ≃+* ℂ)
    (hg : g.toRingHom.comp L.σ = L.σ)

abbrev move (c : r.w.Points n) :=
  (r.w.marked n).map _ hg c

lemma fly_center (c : r.w.Points n) (hc : r.Center n c) (b : Betti (r.Last m n) R) :
    fly A R g hg (bPull (r.continuous_restrictC m n c hc) R b) =
      bPull (r.continuous_restrictC m n (r.move n g hg c) (r.center_map n _ hg _ hc)) R
        (fly (r.family m n hf) R g hg b) :=
  fly_square A (r.family m n hf) g hg hg _ _
    ((r.ground n).center_algebraic ..)
    (fun _ => (r.ground n).map_center ..)
    b

lemma move_over (c : r.w.Points n) (q : r.J.R →+* ℂ) :
    r.w.Over (r.w.π n (r.move n g hg c)) (g.toRingHom.comp q) ↔
      r.w.Over (r.w.π n c) q :=
  r.w.over_π_map ..

lemma fly_punct (c : r.w.Points n) (q : r.J.R →+* ℂ)
    (h : r.w.Over (r.w.π n c) q) (b : Betti (r.Last m n) R) :
    fly Y R g rfl (bPull (r.continuous_restrictP m n c q h) R b) =
      bPull (r.continuous_restrictP m n _ _ ((r.move_over n g hg c q).mpr h)) R
        (fly (r.family m n hf) R g hg b) :=
  fly_square Y (r.family m n hf) g rfl hg _ _
    ((r.ground n).punct_algebraic ..)
    (fun _ => (r.ground n).map_punct ..)
    b

lemma represents_fly (u : r.Marks Y R)
    (eq : ∀ c q h, fly Y R g rfl (u (r.w.π n c) q h) =
      u _ _ ((r.move_over n g hg c q).mpr h))
    {b} (hb : r.Represents m n u b) :
    r.Represents m n u (fly (r.family m n hf) R g hg b) := by
  intro c q
  obtain ⟨c, rfl⟩ := (show Function.Surjective (r.move n g hg) from onto_map g _ hg) c
  obtain ⟨q, rfl⟩ : ∃ z, g.toRingHom.comp z = q :=
    ⟨g.symm.toRingHom.comp q, RingHom.ext (fun _ => g.apply_symm_apply _)⟩
  intro h'
  have h := (r.move_over n g hg c q).mp h'
  rw [← r.fly_punct m n hf g hg c q h, hb c q h, eq]

end Ram
end BSD.P6.PoGeo.Bubble
end

/-!
## Marking with a filled cover

For a representable web on the punctured line, we obtain a two-step
tower with tautological markings, as follows:

* The first power ensures the representing finite cover extends
  unramified at the center.
* The second power does not affect this extension.
* Markings on the punctured cover respect Galois and transport.
* At a root bridge from a center point, the marking gives the tip value
  corresponding to this center point via ray crossing. Thus this
  correspondence is compatible with the tangent Galois action.

Here a center point means a point of the last cover above zero.
These surject onto all possible values at the tip.
-/

@[expose] public noncomputable section
open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic

private lemma track {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (h : f.IsEtCover)
    {b b' : R →+* ℂ} (p : Path b b')
    (x : h.web.F b) (y : h.web.F b') (q : Path x.1 y.1)
    (hq : ∀ s, (q s).comp f = p s) :
    h.web.tr p x = y := by
  rw [h.web_tr]
  refine (h.top.isCoveringMap.monodromy_eq_iff ..).mpr ⟨.mk q, ?_⟩
  change Path.Homotopic.Quotient.mk (q.map (webMap f).continuous) = .mk (p.cast x.2 y.2)
  congr 1
  exact Path.ext (funext hq)

variable {L : Latch}

namespace Fill

lemma cross (w : Fill L) (h : w.f.IsEtCover) (t : Tip L.U)
    {c d : w.E} (p : Path c d)
    (hc : w.z c = 0) (hd : w.z d = t.base)
    (pin : ∀ s, ‖w.z (p s)‖ < t.radius) (hc' hd') :
    L.crossFiber t h.web ⟨w.ev c, hc'⟩ = ⟨w.ev d, hd'⟩ := by
  have h0 : L.zero = w.proj c := Subtype.ext hc.symm
  have h1 : L.incl t.base = w.proj d := Subtype.ext hd.symm
  let q := (p.map w.sq.continuous_snd).cast h0 h1
  have e := Path.Homotopic.Quotient.exact (t.disk_paths t.ray q t.ray_mem pin)
  erw [Latch.crossFiber, Equiv.trans_apply, h.web_cast]

  apply Subtype.ext
  have he := e.map ⟨_, L.plus.continuous_atPoint⟩
  have : h.web.tr (t.ray.map L.plus.continuous_atPoint) ⟨w.ev c, hc'⟩ =
      ⟨w.ev d, (w.ev_base _).trans (congrArg _ h1.symm)⟩ :=
    (h.web.tr_homotopic he _).trans (track h _ _ _ (p.map w.sq.continuous_fst)
      (fun _ => w.ev_base _))
  have k := congrArg Subtype.val this
  exact k

end Fill

/-- A marking isomorphism for the first root of a tower. -/
structure Ink (r : Ram L) (W : Web L.R) where
  et : r.w.f.IsEtCover
  φ : et.web.bc r.J.delete ≅ W.bc (L.power r.k)

namespace Ink

variable {r : Ram L} {W : Web L.R} (i : Ink r W)

lemma exists_of_rep (t : Tip L.U) (hW : W.Representable) :
    ∃ r : Ram L, Nonempty (Ink r W) := by
  obtain ⟨k, S, _, f, hf, ⟨φ⟩⟩ := L.root_cover t hW
  exact ⟨⟨k, ⟨S, f, hf.top⟩⟩, ⟨hf, φ⟩⟩

def mark (e : r.w.E) (q : r.J.R →+* ℂ) (h : r.w.Over e q) : W.F (r.down q) :=
  i.φ.hom.app q ⟨r.w.ev e, h⟩

lemma flat {e e' : r.w.P} (p : Path e e') :
    W.tr (p.map r.param.continuous_val) (i.mark _ _ (r.w.over_param e)) =
      i.mark _ _ (r.w.over_param e') := by
  have h := i.φ.hom.tr (p.map r.w.param.continuous_val)
    ⟨r.w.ev e, r.w.over_param e⟩
  exact h.symm.trans (congrArg _ (track i.et _ _ _
    (p.map (r.w.sq.continuous_fst.comp continuous_subtype_val)) (fun _ => r.w.over_param _)))

lemma gal (g : ℂ →+* ℂ)
    {e e' : r.w.E} (he : g.comp (r.w.ev e) = r.w.ev e')
    (q : r.J.R →+* ℂ) (h h') :
    W.gal (r.down q) (.id ℂ) g (i.mark e q h) =
      i.mark e' (g.comp q) h' := by
  have h1 := i.φ.hom.gal q (.id ℂ) g ⟨_, h⟩
  refine h1.symm.trans (congrArg _ ?_)
  exact (i.et.web_gal _ _ _ _ h).trans (Subtype.ext he)

variable (n : ℕ+) (t : Tip L.U)

def centralValue (c : r.w.Points n) (hc : r.Center n c) : W.F (L.probe t) :=
  L.fromCenter t r.k i.φ ⟨_, r.ev_center n hc⟩

lemma onto (x : W.F (L.probe t)) :
    ∃ c hc, i.centralValue n t c hc = x := by
  obtain ⟨θ, rfl⟩ := (L.fromCenter t r.k i.φ).surjective x
  obtain ⟨c, hc, hθ⟩ := r.w.lift_center n θ.2
  exact ⟨c, hc, congrArg _ (Subtype.ext hθ)⟩

lemma via_bridge {c d} (B : r.RootBridge n t c d) (hc : r.Center n c) :
    i.centralValue n t c hc =
      W.cast (L.probe_power t r.k)
        (i.mark (r.w.π n d) _ (r.over_tip n t B)) := by
  rw [centralValue, Latch.fromCenter, Equiv.trans_apply, Equiv.trans_apply]
  refine congrArg (W.cast _) (congrArg (Web.isoApp i.φ _) ?_)
  exact r.w.cross i.et _ (B.path.map (r.w.sq_ν n).continuous_fst) hc B.tip B.path_in _ _

lemma tangent (hW : W.Representable)
    (g : L.G) (s : ℂ →+* ℂ) (hs : ∀ z, s (qbarComplex z) = qbarComplex (g.val z))
    (h : s.comp L.σ = L.σ)
    (c : r.w.Points n) (hc : r.Center n c) :
    (L.tangent t g).act W hW (i.centralValue n t c hc) =
      i.centralValue n t _ (r.center_map n _ h _ hc) :=
  (L.tangent_fromCenter_cover t g r.k hW i.et i.φ s hs _ _ rfl).symm

end Ink
end BSD.P6.PoGeo.Bubble

end
end OAI.NumberTheory.BirchSwinnertonDyer
