module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Origin

/-!
# Incidence frames

A `Scroll` is a biextension (to extend the elliptic pairing from
`Common.EC.Seal`), equipped with normalized frames, one according
to each triple of flags whose chart condition (`On`) holds. They
are functorial under base change and satisfy a transition property
at field points: the loss measures the canonical frame in terms of
the given one. Thus e.g. upon coming in near v=x we should change
the first flag, with transition t(v−x).

For existence we take the origin line L, verify that
L(v−x) / L(−x) / L(v) is the right line generically, and use
`ModelExtension` to extend the biextension on this line.
The raw frames are tensors of the obvious frames provided by L.
For each x and its flag we multiply by the common factor to normalize at v=0.
This gives exactly the normalizing convention (at infinity in v)
for contact ratios.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
variable {W : WeierstrassCurve R} {a : R →+* S} {b : R →+* T} {k : R →+* K}

@[expose] public section

structure Scroll (W : WeierstrassCurve R) extends Biext (sm W) (sm W) where
  page {S : Type} [CommRing S] {a : R →+* S} (x v : (sm W).pt a)
    (c : Tabs) : (obj a).E
  fst {S : Type} [CommRing S] {a : R →+* S} {x v : (sm W).pt a} {c}
    (h : On x v c) : (obj a).fst (page x v c) = x
  snd {S : Type} [CommRing S] {a : R →+* S} {x v : (sm W).pt a} {c}
    (h : On x v c) : (obj a).snd (page x v c) = v
  axis {S : Type} [CommRing S] {a : R →+* S} {x : (sm W).pt a} {d : Flag} (h : d.Contains (-x)) :
    page x 0 (spineTabs d) = (obj a).v.zero x
  map_page {S T : Type} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
    {x v : (sm W).pt a} {c} (h : On x v c) (i : S →+* T) (e : i.comp a = b) :
    map i e (page x v c) = page ((sm W).map i e x) ((sm W).map i e v) c
  turn {K : Type} [Field K] {k : R →+* K} {x v : (sm W).pt k} {c}
    (h : On x v c) :
    page x v (sight x v) = c.loss x v • page x v c

end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

namespace OriginLine

open GS.Var

def envelope {G : GS R} (L : LineBundle G.space) : LineBundle (G.space.prod G.space) :=
  let x := fst G G.space
  let v := snd G.space G
  L.pull (v-x).mor * (L.pull (-x).mor)⁻¹ * (L.pull v.mor)⁻¹

lemma envelope_cl {G : GS K} {L : LineBundle G.space} {s : L.Section} (h : OriginEq s)
    {E : EC K} {P : Biext E.toGS E.toGS} (sel : EC.Seal E P) (i : G ≅ E.toGS) :
    (envelope L).cl = GS.prodPull i.hom i.hom P.line.cl := by
  have hs : OriginEq (s.pull i.inv.space) := h.pull i.inv
  have cl := sel.cl _ _ hs.ne_zero ((hs _).mpr rfl) hs.degree
  have undo : i.hom.space.pullCls (L.pull i.inv.space).cl = L.cl := by
    rw [LineBundle.cl_pull, Sch.pullCls_pullCls]
    change (i.hom ≫ i.inv).space.pullCls _ = _
    rw [i.hom_inv_id]; exact Sch.id_pullCls _
  let x := fst G G.space
  let v := snd G.space G
  change (v-x).pullCls L.cl + -((-x).pullCls L.cl) + -(v.pullCls L.cl) =
    pairCls (push i.hom x) (push i.hom v) P.line.cl
  rw [← neg_neg (pairCls _ _ _), ← P.biPrimitive.1.neg_pull, cl, map_neg, neg_neg,
      GS.pair_cross, GS.zero_pullCls_local, add_zero, ← map_neg (push i.hom),
      ← map_add (push i.hom), push_pullCls, push_pullCls, push_pullCls, undo,
      add_comm (-x) v, sub_eq_add_neg v]
  rfl

variable (O : OriginLine W)

def leaf {x : (sm W).pt a} {D : Flag} : D.Contains x → (O.L.fiber x).Frame :=
  match D with
  | off => O.σ
  | here => O.κ

lemma map_leaf {x : (sm W).pt a} {y : (sm W).pt b} {D : Flag} (h : D.Contains x)
    (i : S →+* T) (e : i.comp a = b) (m : (sm W).map i e x = y) (k : D.Contains y) :
    (O.L.map i e m).frame (O.leaf h) = O.leaf k := by
  cases D
  · exact O.map_σ i e m h k
  · exact O.map_κ i e m h k

lemma leaf_ratio {x : (sm W).pt k} {D : Flag} (h : D.Contains x)
    {d : Flag} (g : d.Contains x) (e : d = spot x) :
    (O.leaf g).ratio (O.leaf h) = D.loss x := by
  by_cases hx : x = 0
  · subst x
    have : D = d := by
      cases D with
      | off => exact False.elim ((aff_iff.mp h) rfl)
      | here => rw [e, spot_zero]
    subst D
    rw [LineMod.Frame.ratio_self, loss_zero]
  rw [spot_off hx] at e
  subst d
  cases D
  · rw [LineMod.Frame.ratio_self, loss_off]
  · refine (O.ratio g h).trans (Units.ext (h.loss_val g).symm)

variable {x v : (sm W).pt a} {c : Tabs}

def core (h : On x v c) :=
  ((O.leaf h.diff).mul (O.leaf h.neg).dual).mul (O.leaf h.point).dual

def frame (h : On x v c) : ((envelope O.L).fiber (f := a) (x,v)).Frame :=
  O.core h

lemma map_frame (h : On x v c) (i : S →+* T) (e : i.comp a = b) :
    ((envelope O.L).map i e rfl).frame (O.frame h) = O.frame (h.map i e) := by
  let p := O.L.map i e (map_sub ((sm W).map i e) v x)
  let q := O.L.map i e (map_neg ((sm W).map i e) x)
  let r := O.L.map (x := v) i e rfl
  suffices (((p.tensor q.dual).tensor r.dual).frame (O.core h)) = O.core (h.map i e) from this
  unfold core p q r
  rw [LineMod.Trans.frame_tensor,LineMod.Trans.frame_tensor,
      LineMod.Trans.dual_frame,LineMod.Trans.dual_frame,
      O.map_leaf _ _ _ _ (h.map i e).diff, O.map_leaf _ _ _ _ (h.map i e).point,
      O.map_leaf _ _ _ _ (h.map i e).neg]

lemma frame_ratio {x v : (sm W).pt k} (h : On x v c) :
    (O.frame (on_sight x v)).ratio (O.frame h) = c.loss x v := by
  change (O.core _).ratio (O.core h) = _
  unfold core
  rw [LineMod.Frame.ratio_mul, LineMod.Frame.ratio_mul,
      LineMod.Frame.ratio_dual, LineMod.Frame.ratio_dual,
      O.leaf_ratio h.diff (on_sight x v).diff rfl,
      O.leaf_ratio h.neg (on_sight x v).neg rfl,
      O.leaf_ratio h.point (on_sight x v).point rfl]
  simp [Tabs.loss, div_eq_mul_inv]

variable (Q : Biext (sm W) (sm W)) (φ : (envelope O.L).Iso Q.line)

open Classical in
def raw (x v : (sm W).pt a) (c : Tabs) : (Q.obj a).E :=
  if h : On x v c then Q.panel.enc x v ((O.frame h).map (φ.app (x,v)))
  else (Q.obj a).v.zero x

lemma fst_raw (h : On x v c) : (Q.obj a).fst (O.raw Q φ x v c) = x := by
  rw [raw, _root_.dite_eq_left h]
  exact Q.panel.fst_enc ..

lemma snd_raw (h : On x v c) : (Q.obj a).snd (O.raw Q φ x v c) = v := by
  rw [raw, _root_.dite_eq_left h]
  exact Q.panel.snd_enc ..

lemma map_raw (h : On x v c) (i : S →+* T) (e : i.comp a = b) :
    Q.map i e (O.raw Q φ x v c) =
      O.raw Q φ ((sm W).map i e x) ((sm W).map i e v) c := by
  rw [raw, _root_.dite_eq_left h, raw, _root_.dite_eq_left (h.map i e)]
  refine (Q.panel.map_enc _ _ _ _ _ rfl).trans (congrArg _ ?_)
  erw [← O.map_frame h i e]
  exact LineMod.Frame.ext (φ.naturality i e rfl (O.frame h).val)

lemma raw_turn {x v : (sm W).pt k} (h : On x v c) :
    O.raw Q φ x v (sight x v) = c.loss x v • O.raw Q φ x v c := by
  symm
  rw [raw, _root_.dite_eq_left h, raw, _root_.dite_eq_left (on_sight x v)]
  refine (Q.panel.enc_smul ..).symm.trans (congrArg _ ?_)
  exact (LineMod.Frame.eq_ratio_iff ..).mp
    (((LineMod.Frame.ratio_map ..).trans (O.frame_ratio h)).symm)

def adjust (x : (sm W).pt a) (d : Flag) : Sˣ :=
  (Q.obj a).ratio ((Q.obj a).v.zero x) (O.raw Q φ x 0 (spineTabs d))

lemma adjust_turn {x v : (sm W).pt k} (h : On x v c) :
    O.adjust Q φ x (sight x v).neg = O.adjust Q φ x c.neg := by
  change O.adjust Q φ x (spot (-x)) = _
  rw [adjust, ← sight_zero, O.raw_turn Q φ (.axis h.neg), loss_spine, one_smul]
  rfl

def scroll : Scroll W where
  toBiext := Q
  page x v c := O.adjust Q φ x c.neg • O.raw Q φ x v c
  fst h := by simpa using O.fst_raw Q φ h
  snd h := by simpa using O.snd_raw Q φ h
  axis h := (Q.obj _).ratio_smul
    (by erw [O.fst_raw Q φ (.axis h)]; simp)
    (by erw [O.snd_raw Q φ (.axis h)]; simp)
  map_page h i e := by
    rw [Q.map_smul,O.map_raw Q φ h]
    unfold adjust
    rw [Q.map_ratio i e (by rw [O.fst_raw Q φ (.axis h.neg)]; simp)
      (by rw [O.snd_raw Q φ (.axis h.neg)]; simp),
      Q.map_v_zero,O.map_raw Q φ (.axis h.neg),map_zero]
  turn h := by rw [O.raw_turn Q φ h, O.adjust_turn Q φ h, smul_comm]

end OriginLine

/-- Extend a normalized pairing to the entire smooth-point group scheme,
with the incidence frames, even over the bad primes. -/
public theorem exists_scroll [IsDomain R] [IsPrincipalIdealRing R] [Algebra R K]
    [IsFractionRing R K] {E : EC K} {P : Biext E.toGS E.toGS}
    (h : EC.Seal E P) (i : (sm W).bc (algebraMap R K) ≅ E.toGS) :
    ∃ Q : Scroll W, Nonempty ((Q.bc (algebraMap R K)).Morphism P i.hom i.hom) := by
  obtain ⟨O⟩ := OriginLine.nonempty W
  obtain ⟨s,hs,_⟩ := O.exists_section
  have : ((sm W).bc (algebraMap R K)).IsAV := GS.IsAV.of_iso i
  let M := OriginLine.envelope O.L
  have e : (M.bc (algebraMap R K)).cl = GS.prodPull i.hom i.hom P.line.cl :=
    OriginLine.envelope_cl (hs.bc _) h i
  obtain ⟨Q,line⟩ := ModelExtension.exists_of_line K _ _ M
    (by rw [e]; exact P.biPrimitive.prodPull _ _)
  obtain ⟨φ⟩ := LineBundle.cl_eq.mp (congrArg LineBundle.cl line.symm)
  refine ⟨O.scroll Q φ, Biext.morphism_iff.mpr ?_⟩
  change (Q.line.bc _).cl = _
  rw [line,e]

@[expose] public section

def Scroll.base (Q : Scroll W) (a : R →+* S) : Scroll (W.map a) where
  toBiext := Q.bc a
  page {_} _ {j} := Q.page (a := j.comp a)
  fst h := Q.fst h.base
  snd h := Q.snd h.base
  axis {_} _ {j} _ _ h := Q.axis (a := j.comp a) h
  map_page h i e := Q.map_page h.base i (right_whisker a e)
  turn h := Q.turn h.base

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
