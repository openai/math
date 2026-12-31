module

public import OAI.NumberTheory.Langlands.Calibration.CleftAPI
public import OAI.NumberTheory.Langlands.Calibration.Swing
import all OAI.NumberTheory.Langlands.Calibration.Swing
import all OAI.NumberTheory.Langlands.Calibration.Overlap
import OAI.NumberTheory.Langlands.Calibration.CleftLemmas
import OAI.NumberTheory.Langlands.AFBasic

/-!
# One sway gluing two local probes

Local version of `Calibration/{Overlap,Swing}`. Align the two models
on the actual intersection, then transport that alignment along the
joint and use it to build the cone probe.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Calibration.Cleft

open _root_.CategoryTheory Limits ActionA Law LatticeModifications.Lifting Wk
open scoped Ac

variable {A D : Ac.{0}} [Tensor A] {C : TriCat.{0}} {S : ActionA C.ac A}
  {T : ActionA D A} {r l t : Region S} {w : C → ℝ}

private def sub (p : r ≤ l) : r.cat ⥤ l.cat :=
  l.stable.lift r.ι (fun X ↦ p _ X.property)

private lemma exact (p : r ≤ l) : TriCat.Exact (sub p) := fun _ _ _ _ _ ↦ id

private def restrict (F : ModFun l.action T) (p : r ≤ l) : ModFun r.action T where
  toAF := (exact p).af.seq F.toAF
  move X := F.move ((exact p).af X)
  natural f := F.natural ((exact p).af.map f)
  assoc X := F.assoc ((exact p).af X)
  unit X := F.unit ((exact p).af X)

private lemma il : l ⊓ t ≤ l := fun _ h ↦ h.1
private lemma it : l ⊓ t ≤ t := fun _ h ↦ h.2

private structure Seam (F : ModFun l.action T) (G : ModFun t.action T) where
  arrow : ModTrans (restrict F (il (t := t))) (restrict G it)
  iso (X) : (arrow.app X).IsIso

private abbrev Fits [Abel D] [Measured D] (F : ModFun l.action T) (w : C → ℝ) :=
  FitsModel F.toAF (fun X : l.cat ↦ w X.obj)

private lemma fits [Abel D] [Measured D] {F : ModFun l.action T}
    (h : Fits F w) (p : r ≤ l) : Fits (restrict F p) w :=
  ⟨fun _ _ _ _ _ a ↦ h.1 (exact p a), fun X ↦ h.2 ((sub p).obj X)⟩

private theorem sew [Abel A] [Measured A] [TensorMeasured A] [EnvelopeAPI] [Calc]
    (join : JoinPrinciple A) (u : l.Gains w) (v : t.Gains w) :
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (T : ActionA E A)
      (F : ModFun l.action T) (G : ModFun t.action T),
      T.IsRealizable ∧ Fits F w ∧ Fits G w ∧ Nonempty (Seam F G) := by
  obtain ⟨B, _, _, S₁, F, r₁, _, hF⟩ := u.model
  obtain ⟨D, _, _, S₂, G, r₂, _, hG⟩ := v.model
  change Fits F w at hF
  change Fits G w at hG
  let I := l ⊓ t
  let P : ModFun I.action S₁ := restrict F il
  let Q : ModFun I.action S₂ := restrict G it
  obtain ⟨E, _, _, T, i, j, a, real, _, hi, hj, opt⟩ := joint join r₁ r₂ P Q
  refine ⟨E, _, _, T, F.seq i, G.seq j, real, hF.seq hi, hG.seq hj, ⟨a, ?_⟩⟩
  have p : Fits P w := fits hF _
  have q : Fits Q w := fits hG _
  have mass (X : I.cat.ac) : len B (P X) = len D (Q X) :=
    (p.2 (I.cat.unpack X)).trans (q.2 _).symm
  have b : I.Gains w := u.mono il
  have rk {X Y : I.cat.ac} (f : Mor X Y) :
      (len B).rk (P.map f) = (len D).rk (Q.map f) := by
    obtain ⟨_, _, h⟩ := I.cat.cone f.untri
    exact p.rhythm.unique q.rhythm b.bounded
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) h h
  intro X
  change (a.app X).IsIso
  refine iso_of_kernel ((hi.len_eq _).trans ((mass X).trans (hj.len_eq _).symm))
    ((opt X 0).mpr ?_)
  intro _ _ _ _ _ _
  simp only [TLaw.ppLen, TLaw.pull_rk, TLaw.pull_mass, law_mass, law_rk, zero_mul, add_zero,
    mass, rk, le_refl]

private def pre {B E : Ac.{0}} {S : ActionA B A} {U : ActionA E A}
    {F G : ModFun S T} (a : ModTrans F G) (I : Wk U S) :
    Mor (post (ofMod F) I) (post (ofMod G) I) :=
  Wk.mk (fun X ↦ a.app (af I X))
    (fun f ↦ a.natural ((af I).map f)) (fun X b ↦ by
      change T.map (a.app (af I X)) (aid b) ≫ₐ
          (G.move (af I X) b).hom ≫ₐ G.map (move I X b).hom =
        ((F.move (af I X) b).hom ≫ₐ F.map (move I X b).hom) ≫ₐ _
      rw [← Mor.seq_assoc, a.natural_move, Mor.seq_assoc, ← a.natural, Mor.seq_assoc])

private def Lands (r l : Region S) (J : Calibration.End S) : Prop :=
  ∀ {X}, r X → l (J.func.obj X)

variable {J K : Calibration.End S}

private def map (j : Lands r l J) : r.cat ⥤ l.cat :=
  l.stable.lift (r.ι ⋙ J.func) (fun X ↦ j X.property)

private lemma exactMap (j : Lands r l J) : TriCat.Exact (map j) :=
  fun _ _ _ _ _ h ↦ J.exact (r.exact_ι h)

private def land (j : Lands r l J) : Wk r.action l.action :=
  ⟨(exactMap j).af,
    fun X a ↦ l.upIso (J.move.app (r.incl X) a),
    fun f g ↦ l.ext_mor (J.move.natural (r.incl.map f) g)⟩

private def edge (j : Lands r l J) (e : Lands r l K) (a : Edge J K) :
    Mor (land j) (land e) :=
  Wk.mk (fun X ↦ ⟨a.arrow.app X.obj⟩)
    (fun f ↦ l.ext_mor (congrArg C.packMor (a.arrow.naturality (r.incl.map f).untri)))
    (fun X b ↦ l.ext_mor (congrArg C.packMor (a.comm X.obj b)))

private abbrev along (F : ModFun l.action T) (j : Lands r l J) : Wk r.action T :=
  post (ofMod F) (land j)

variable {F : ModFun l.action T} {G : ModFun t.action T}
  {d : Sway S} (i : Seam F G) (h : d.Covers l t r)

include h in
private lemma jl : Lands r l d.J := fun x ↦ (h.joint x).1

include h in
private lemma jt : Lands r t d.J := fun x ↦ (h.joint x).2

private def cross : Mor (along F (jl h)) (along G (jt h)) :=
  pre i.arrow (land (show Lands r (l ⊓ t) d.J from h.joint))

include h in
private lemma left : Lands r l d.L := h.left

include h in
private lemma right : Lands r t d.R := h.right

private def bridge : Mor (along F (jl h)) (bip (along F (left h)) (along G (right h))) :=
  bip.lift ((post (ofMod F)).map (edge (jl h) (left h) d.left))
    (cross i h ≫ₐ (post (ofMod G)).map (edge (jt h) (right h) d.right))

/-- The square at X is carried by one side. -/
private structure Spot (d : Sway S) (l : Region S) (X : C) : Prop where
  x : l X
  tail : l (d.tail X)
  joint : l (d.J.func.obj X)
  left : l (d.L.func.obj X)
  right : l (d.R.func.obj X)

private lemma spot {X : C} (x : l X) (z : l (d.tail X)) (j : l (d.J.func.obj X)) :
    Spot d l X := by
  obtain ⟨_, a⟩ := d.triangle X
  have b := l.stable.mid a.ext j (l.stable.mid (C.biprod_tri _ _).ext x z)
  exact ⟨x, z, j, l.thick.retract ⟨_, _, biprod.inl_fst⟩ b, l.thick.retract ⟨_, _, biprod.inr_snd⟩ b⟩

include h in
private lemma spotL (X : r.cat.ac) (x : l X.obj) : Spot d l X.obj :=
  spot x (h.tail_left X.property x) ((jl h) X.property)

include h in
private lemma spotR (X : r.cat.ac) (x : t X.obj) : Spot d t X.obj :=
  spot x (h.tail_right X.property x) ((jt h) X.property)

namespace Spot

variable {X Y : C} (s : Spot d l X) (s' : Spot d l Y)

private def src : l.cat.ac := ⟨_, s.joint⟩

private def L : l.cat.ac := ⟨_, s.left⟩

private def R : l.cat.ac := ⟨_, s.right⟩

private def last : l.cat.ac := bip ⟨_, s.x⟩ ⟨_, s.tail⟩

private def f : Mor s.src s.L := ⟨d.left.arrow.app X⟩

private def g : Mor s.src s.R := ⟨d.right.arrow.app X⟩

private def span : Mor s.src (bip s.L s.R) := bip.lift s.f s.g

private lemma row : ∃ a : _ ⟶ l.cat.unpack s.last, l.cat.tri s.span.untri a := by
  obtain ⟨k, hk⟩ := Swing.row d X
  let b : (bip s.L s.R).obj ≅ d.L.func.obj X ⊞ d.R.func.obj X :=
    (l.incl.bipIso s.L s.R).untri
  let c : s.last.obj ≅ X ⊞ d.tail X := (l.incl.bipIso ⟨_, s.x⟩ ⟨_, s.tail⟩).untri
  have e : s.span.untri.hom ≫ b.hom = (Swing.span d X).untri :=
    congrArg Mor.untri (l.incl.bipIso_lift s.f s.g)
  refine ⟨⟨b.hom ≫ k ≫ c.inv⟩, ?_⟩
  change C.tri s.span.untri.hom (b.hom ≫ k ≫ c.inv)
  refine hk.of_iso (.refl _) b.symm c.symm ?_ ?_
  · erw [← e, Iso.symm_hom, Category.assoc, b.hom_inv_id, Category.comp_id, Iso.refl_hom,
      Category.id_comp]
  · exact (b.inv_hom_id_assoc (k ≫ c.inv)).symm

private lemma rhythm {v} (r : Rhythm v) (b : Bounded v) (a : C.susp X Y) :
    (v (l.cat.unpack s'.src) - r.rk s'.span.untri) +
      (v (l.cat.unpack (bip s.L s.R)) - r.rk s.span.untri) =
    v (l.cat.unpack s.last) := by
  obtain ⟨_, t⟩ := s.row
  obtain ⟨_, u⟩ := s'.row
  obtain ⟨_, v⟩ := t.rot
    (show l.cat.susp _ (l.cat.unpack s'.src) from l.susp.mpr (a.map d.J.exact))
  obtain ⟨_, w⟩ := v.rot
    (show l.cat.susp _ (l.cat.unpack (bip s'.L s'.R)) from
      Swing.susp (l.susp.mpr (a.map d.L.exact)) (l.susp.mpr (a.map d.R.exact)))
  obtain ⟨_, z⟩ := w.rot
    (show l.cat.susp _ (l.cat.unpack s'.last) from
      Swing.susp (l.susp.mpr a) (l.susp.mpr (d.susp a)))
  rw [r.unique r b (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) u z]
  erw [← r.cohom w, ← r.cohom t, ← r.cohom v]
  erw [add_sub_cancel_right, add_sub_cancel_left, add_comm]

-- As in `Swing.read`.
private lemma read [Abel D] [Measured D] (fit : Fits F w)
    (b : Bounded (fun X : l.cat ↦ w X.obj))
    (a : C.susp X Y) {x y x' y' : D} {f : Mor x x'} {g : Mor y y'}
    (m : Swing.Same f (F.map s.span)) (n : Swing.Same g (F.map s'.span)) :
    (len D).sb g.ker + len D f.range.quot = w X + w (d.tail X) := by
  let v (Z : l.cat) := w Z.obj
  let u : l.cat.ac := ⟨_, s.x⟩
  let z : l.cat.ac := ⟨_, s.tail⟩
  have e (Z : l.cat) : len D (F.toAF.sample Z) = v Z := fit.2 Z
  have add : v (l.cat.unpack s.last) = v (l.cat.unpack u) + v (l.cat.unpack z) := by
    rw [← e, ← e, ← e]
    exact ((len D).iso (F.toAF.bipIso u z)).trans ((len D).bip ..)
  change _ = v (l.cat.unpack u) + v (l.cat.unpack z)
  rw [← add, ← rhythm s s' (v := v) fit.rhythm b a, ← e, ← e]
  congr 1
  · rw [eq_sub_iff_add_eq]
    exact ((congrArg ((len D).sb g.ker + ·) n.rk.symm).trans ((len D).ker_add_rk g)).trans n.src
  · rw [eq_sub_iff_add_eq, add_comm]
    exact ((congrArg (· + len D f.range.quot) m.rk.symm).trans
      ((len D).sb_add_quot f.range)).trans m.tgt

end Spot

section
variable [Abel D] [Measured D]

private lemma sameL (X : r.cat.ac) (s : Spot d l X.obj) :
    Swing.Same (app (bridge i h) X) (F.map s.span) := by
  let Y : (l ⊓ t).cat.ac := ⟨_, h.joint X.property⟩
  let Z : (l ⊓ t).cat.ac := ⟨_, s.right, h.right X.property⟩
  let g : Mor Y Z := ⟨d.right.arrow.app X.obj⟩
  refine Swing.compare F.toAF s.f s.g
    (a := F.map s.f)
    (b := i.arrow.app Y ≫ₐ (restrict G (it (l := l))).map g)
    (.refl _) (.refl _) (i.iso Z).iso (by simp) ?_
  simp only [IsoA.refl_hom, Mor.aid_seq]
  exact i.arrow.natural g

private lemma sameR (X : r.cat.ac) (s : Spot d t X.obj) :
    Swing.Same (app (bridge i h) X) (G.map s.span) := by
  let Y : (l ⊓ t).cat.ac := ⟨_, h.joint X.property⟩
  let Z : (l ⊓ t).cat.ac := ⟨_, h.left X.property, s.left⟩
  let f : Mor Y Z := ⟨d.left.arrow.app X.obj⟩
  refine Swing.compare G.toAF s.f s.g
    (a := (restrict F (il (t := t))).map f)
    (b := (i.iso Y).iso.hom ≫ₐ G.map s.g)
    (i.iso Y).iso.symm (i.iso Z).iso.symm (.refl _) ?_ ?_
  · let e : AI (restrict F (il (t := t))).toAF (restrict G it).toAF :=
      ⟨fun X ↦ (i.iso X).iso, i.arrow.natural⟩
    exact e.inv_natural f
  · erw [IsoA.refl_hom, Mor.seq_aid, IsoA.symm_hom, IsoA.inv_hom_seq]
    rfl

private lemma small (m : Fits F w) (b : Bounded (fun X : l.cat ↦ w X.obj))
    (j : Lands r l J) :
    Swing.Small (af (along F j)) := by
  refine ⟨fun _ _ _ _ _ h ↦ m.1 (exactMap j h), fun X ↦ ?_⟩
  refine (b ((map j).obj X)).subset ?_
  intro n hn hz
  obtain ⟨e⟩ := (exactMap j).shift X n
  exact hn (((len D).iso (F.toAF.sampleIso e)).trans ((m.2 _).trans hz))

end

variable [Abel A] [Measured A] [TensorMeasured A] [Calc] [EnvelopeAPI] [DeformationAPI]

include h in
public theorem turn (join : JoinPrinciple A) (reg : Regular S)
    (u : l.Gains w) (v : t.Gains w) :
    ∃ z, r.Gains z ∧ ∀ X, r X → (l X ∨ t X) → z X = w X + w (d.tail X) := by
  obtain ⟨_, _, _, _, _, _, real, f, g, ⟨i⟩⟩ := sew join u v
  obtain ⟨s⟩ := (r.regular reg).shift
  obtain ⟨z, p, e⟩ := Swing.coned join s real (bridge i h) (small f u.bounded _)
    (Swing.small_bip (small f u.bounded _) (small g v.bounded _))
  refine ⟨r.extend z, p.extend, fun X x a ↦ (r.extend_obj z ⟨X, x⟩).trans ((e _).trans ?_)⟩
  let Y : r.cat.ac := ⟨X, x⟩
  have b := r.susp.mp (s.susp (r.cat.unpack Y))
  rcases a with a | a
  · exact Spot.read _ _ f u.bounded b (sameL i h Y (spotL h Y a))
      (sameL i h (s.shift Y) (spotL h _ ((l.stable.susp b).mpr a)))
  · exact Spot.read _ _ g v.bounded b (sameR i h Y (spotR h Y a))
      (sameR i h (s.shift Y) (spotR h _ ((t.stable.susp b).mpr a)))

end OAI.NumberTheory.Langlands.Calibration.Cleft
