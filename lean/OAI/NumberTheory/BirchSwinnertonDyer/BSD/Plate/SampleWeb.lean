module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SampleSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.WebRep

/-!
# Motion and Galois for web families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory

open Common TruncPath Mesh
open scoped Common.Analytic

/-
For a web on Spec R, the action of g at a rational point x combines
web.gal and transport back through the equality of conjugate endpoint.
-/

variable {R S : Type} [CommRing R] [CommRing S]
variable (a : ℚ →+* R) (x y : (Sch.spec a).pt (.id ℚ))
variable (g : GalAbs ℚ)

namespace Web


lemma ratEq (e : Ω →+* ℂ) :
    e.comp ((algebraMap ℚ Ω).comp x.1) = incQ.comp x.1 :=
  congrArg (·.comp x.1) (Subsingleton.elim (e.comp (algebraMap ℚ Ω)) incQ)

/-- Galois on a web at a rational point. -/
def rain (W : Web R) :
    W.F (incQ.comp x.1) ≃ W.F (incQ.comp x.1) :=
  (W.gal ((algebraMap ℚ Ω).comp x.1) baseEmb (emb g)).trans (W.cast (ratEq a x (emb g)))

lemma Hom.rain {W Y : Web R} (f : W ⟶ Y) (c) :
    f.app _ (W.rain a x g c) = Y.rain a x g (f.app _ c) := by
  unfold Web.rain
  erw [Equiv.trans_apply, Hom.cast, f.gal]
  rfl

abbrev spring (p : RatArc (Sch.spec a) x y) :
    PathQ (incQ.comp x.1) (incQ.comp y.1) :=
  p.push (Param.spec a incQ).continuous_val

namespace Representable

variable {j : R →+* S} (h : j.IsEtCover)

/-- The representing cover, on the geometric curve. -/
@[instance_reducible] def cover : Cover (base (Sch.spec a)) where
  Y := base (Sch.spec (j.comp a))
  f := (Sch.specMap j rfl).bc _
  etale := (((Sch.isEtCover_specMap j rfl).mpr h).bc _).etale
  fin := (((Sch.isEtCover_specMap j rfl).mpr h).bc _).finite


abbrev stem := (cover a h).fiber (basept (Sch.spec a) x)

lemma sap (z : stem a x h) :
    z.1.1.comp j = (algebraMap ℚ Ω).comp x.1 :=
  congrArg Subtype.val z.2

def dew (e : Ω →+* ℂ) (z : stem a x h) :
    h.web.F (incQ.comp x.1) :=
  ⟨e.comp z.1.1, (congrArg e.comp (sap a x h z)).trans (ratEq a x e)⟩

lemma dew_surj : Function.Surjective (dew a x h baseEmb) := by
  intro w
  obtain ⟨⟨v,hv⟩,rfl⟩ := (h.pointsEquiv ((algebraMap ℚ Ω).comp x.1) baseEmb).surjective w
  exact ⟨⟨⟨v, Subsingleton.elim _ _⟩, Subtype.ext hv⟩, rfl⟩

lemma rain_dew (z : stem a x h) :
    h.web.rain a x g (dew a x h baseEmb z) = dew a x h (emb g) z := by
  unfold Web.rain dew
  erw [Equiv.trans_apply, h.web_cast, h.web_gal _ _ _ _ (sap a x h z)]

private lemma sys_send {u v : R →+* ℂ} (s : h.web.F u) (t : h.web.F v)
    (q : PathQ s.1 t.1) :
    h.web.sys.along (send (webMap j) s.2 t.2 q) s = t := by
  obtain ⟨s,rfl⟩ := s
  obtain ⟨t,rfl⟩ := t
  erw [send_rfl, h.web_sys]
  exact h.top.isCoveringMap.monodromy_map q

variable [(Sch.spec a).IsAffineCurve]

def fieldMap (e : Ω →+* ℂ) :
    C((base (Sch.spec a)).pt e, R →+* ℂ) :=
  ⟨_, (Param.spec a (e.comp (algebraMap ℚ Ω))).continuous_val⟩

lemma dew_flow (e : Ω →+* ℂ) (p : RatArc (Sch.spec a) x y) (z : stem a x h) :
    h.web.sys.along (spring a x y p) (dew a x h e z) =
      dew a y h e ((cover a h).walk (sent e p) z) := by
  obtain ⟨q,hq⟩ := ((cover a h).walk_iff (sent e p) z _).mp rfl
  have hp : send (fieldMap a e) (ratEq a x e) (ratEq a y e) (sent e p) = spring a x y p :=
    (send_comp (ha := sect_basept ..) (hb := sect_basept ..)
      (h := fieldMap a baseEmb) (ha'' := rfl) (hb'' := rfl) (fun _ => rfl) p).trans (send_rfl ..)
  let u := dew a x h e z
  let v := dew a y h e ((cover a h).walk (sent e p) z)
  let r : PathQ u.1 v.1 := send (fieldMap (j.comp a) e) rfl rfl q
  have step : send (webMap j) u.2 v.2 r = spring a x y p := by
    rw [← hp, ← hq]
    exact send_square (p := (cover a h).arch e) (r := fieldMap (j.comp a) e)
      (hp := (cover a h).arch_fiber e z) (hp' := (cover a h).arch_fiber e _)
      (hr := rfl) (hr' := rfl)
      (hq := u.2) (hq' := v.2) (fun _ => rfl) q
  rw [← step]
  exact sys_send h u v r

lemma find_path {W : Web R} (hw : W.Representable)
    (d m : ℕ) [NeZero m] (p : RatArc (Sch.spec a) x y) (v : W.F (incQ.comp x.1)) :
    ∃ q : RatArc (Sch.spec a) x y,
      RatFinite.move (Sch.spec a) d m x y baseEmb (emb g) (cls _ _ p) = cls _ _ q ∧
      W.rain a y g (W.sys.along (spring a x y p) v) =
        W.sys.along (spring a x y q) (W.rain a x g v) := by
  obtain ⟨_,_,_,k,⟨e⟩⟩ := hw
  obtain ⟨z,hz⟩ := dew_surj a x k (e.hom.app _ v)
  obtain ⟨q,hq,b⟩ := RatFinite.realize (d := d) (m := m) (e := baseEmb)
    (f := emb g) (cover a k) z p
  refine ⟨q,b,(iso_bijective e _).1 ?_⟩
  rw [e.hom.rain, e.hom.maps, e.hom.maps, e.hom.rain, ← hz, rain_dew,
    dew_flow, dew_flow, rain_dew, hq]

end Representable
end Web

namespace Dia
variable (D : Dia (QP R)) (w : D.Woven) (A : Type) [CommRing A]

lemma fixQ : g ∈ fixer (placeQ ()) :=
  (mem_fixer ..).mpr (Subsingleton.elim ..)

-- Separate the following conversion steps to keep private kernel
-- conversion fast (in particular, unfold rain abstractly).
private lemma rain_match [GalTag A] (b : R →+* Qbar) (t : g ∈ fixer b) (c) :
    (D.web w A).cast (congrArg arch ((mem_fixer ..).mp t))
      ((D.web w A).gal b baseEmb (arch g.toAlgHom.toRingHom) c) = D.gact b A g c := by
  rw [web_gal, gact_of_mem_fixer _ _ _ t]
  exact D.web_cast_symm ..

private lemma rat_match [GalTag A] (i : R →+* ℚ) (c) :
    D.ratAct i A g c = D.gact ((placeQ ()).comp i) A g c :=
  DFunLike.congr_fun ((eventually_seat.mp (D.eventually_gact_bc i (placeQ ()))).2 g (fixQ g) A) c

private lemma rain_unfold (W : Web R) (t : g ∈ fixer ((placeQ ()).comp x.1)) (c) :
    W.rain a x g c =
      W.cast (congrArg arch ((mem_fixer ..).mp t))
        (W.gal ((placeQ ()).comp x.1) baseEmb (arch g.toAlgHom.toRingHom) c) := rfl

lemma rain_eq [GalTag A] (c) :
    (D.web w A).rain a x g c = D.ratAct x.1 A g c := by
  have t : g ∈ fixer ((placeQ ()).comp x.1) :=
    (mem_fixer ..).mpr (congrArg (·.comp x.1) ((mem_fixer ..).mp (fixQ g)))
  refine (rain_unfold a x g (D.web w A) t c).trans ?_
  exact (D.rain_match g w A _ t c).trans (D.rat_match g A _ _).symm

lemma spring_eq [GalTag A] (p : RatArc (Sch.spec a) x y) (c) :
    (D.web w A).sys.along (Web.spring a x y p) c =
      (w.threaded (.spec a incQ)).motionQ A p c := by
  induction p using Path.Homotopic.Quotient.ind
  rfl

lemma ratAct_motion [Finite A] (ha : a.Smooth) [(Sch.spec a).IsAffineCurve]
    (d m : ℕ) [NeZero m] (p : RatArc (Sch.spec a) x y)
    (c : (D.pt (incQ.comp x.1)).B A) :
    ∃ q : RatArc (Sch.spec a) x y,
      RatFinite.move (Sch.spec a) d m x y baseEmb (emb g) (cls _ _ p) = cls _ _ q ∧
      D.ratAct y.1 A g ((w.threaded (.spec a incQ)).motionQ A p c) =
        (w.threaded (.spec a incQ)).motionQ A q (D.ratAct x.1 A g c) := by
  obtain ⟨q,hq,h⟩ := Web.Representable.find_path a x y g (web_rep D w A a ha) d m p c
  rw [spring_eq, spring_eq, rain_eq, rain_eq] at h
  exact ⟨q, hq, h⟩

lemma ratAct_extB (i : R →+* ℚ) [GalTag A] {B : Type} [CommRing B] [GalTag B]
    (u : A →+* B) (c) :
    (D.pt (incQ.comp i)).extB u (D.ratAct i A g c) =
      D.ratAct i B g ((D.pt (incQ.comp i)).extB u c) :=
  (D.bc i).extB_gact (placeQ ()) u g c

lemma ratAct_smul (i : R →+* ℚ) [GalTag A] (z : A) (c) :
    D.ratAct i A g (z • c) = z • D.ratAct i A g c :=
  (D.bc i).gact_smul (placeQ ()) A g z c

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
