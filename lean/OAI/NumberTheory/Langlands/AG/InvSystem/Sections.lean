module

public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.InvSystem.Approximation
public import OAI.NumberTheory.Langlands.AG.QC.Total
import OAI.NumberTheory.Langlands.AG.VectorApprox
import OAI.NumberTheory.Langlands.AG.QC.HomObj

/-! # Sections and morphisms over affine limits -/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Space QC

local notation:70 f:71 " ◃ " M:70 => CategoryTheory.Functor.obj (pull f) M

variable {k : Type} [CommRing k] {X Y L : Space k}

public section

/-- A property on pullbacks has an open locus. -/
@[expose] def HasOpen {X : Space k} (P : ∀ {Y : Space k}, (Y ⟶ X) → Prop) : Prop :=
  ∃ U : Set X.Pt, IsOpen U ∧ ∀ {Y : Space k} (p : Y ⟶ X), P p ↔ ∀ y, ptMap p y ∈ U

/-- Upstream QC tools used here. -/
class SectionTools (k : Type) [CommRing k] : Prop where
  total_zariski {X : Space k} [Zariski X] (M : QC X) : Zariski M.total
  rank_open {X : Space k} {M : QC X} (hM : M.IsBundle) (n : ℕ) :
    HasOpen (fun p => (p ◃ M).HasRank n)
  surjective_open {X : Space k} {M N : QC X} (hN : N.IsFinite) (f : M ⟶ N) :
    HasOpen (fun p => Surjective ((pull p).map f))
  iso_open {X : Space k} {M N : QC X} (hM : M.IsBundle) (hN : N.IsBundle) (f : M ⟶ N) :
    HasOpen (fun p => IsIso ((pull p).map f))

end

/-! ## Sections -/

private lemma total_res {p : X ⟶ Y} {q : L ⟶ Y} {M : QC Y}
    (s : (p ◃ M).Sec) (f : L ⟶ X) (h : f ≫ p = q) :
    totalLift q (s.res f h) = f ≫ totalLift p s := by cases h; rfl

private lemma total_exists {p : X ⟶ Y} {M : QC Y} (f : X ⟶ M.total) (e : f ≫ M.totalProj = p) :
    ∃ s, totalLift p s = f := by cases e; exact ⟨M.taut.pull f, rfl⟩

private lemma total_ext {p : X ⟶ Y} {M : QC Y} {s t : (p ◃ M).Sec}
    (h : totalLift p s = totalLift p t) : s = t :=
  QC.Sec.ext fun _ x => by
    have e := congrArg (·.app x) h
    have e' := Sigma.mk.inj e
    exact e'.2.eq

variable {ι : Type} [Preorder ι] {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}
variable [SchemeTools k] [SectionTools k] [Nonempty ι] [IsDirectedOrder ι]

private lemma lift_anchor [Zariski X] (h : s.IsAffineLimit π) (p : s.Anchor π X)
    {M : QC X} (u : (p.base ◃ M).Sec) :
    ∃ (i : ι) (v : (p.atStage i ◃ M).Sec), v.res (π i) (p.base_comm i) = u := by
  have := SectionTools.total_zariski M
  obtain ⟨i, g, e, hg⟩ := (h.approx (affineApprox_total M)).lift_anchor p
    (totalLift p.base u) (𝟙 _) rfl
  obtain ⟨v, rfl⟩ := total_exists g (show g ≫ _ = p.atStage i from hg)
  exact ⟨i, v, total_ext ((total_res ..).trans e)⟩

namespace IsAffineLimit

variable (h : s.IsAffineLimit π)

include h

omit [Nonempty ι] in
public lemma lift_sec {i : ι} {M : QC (s.obj i)} (u : ((pull (π i)).obj M).Sec) :
    ∃ (j : ι) (a : i ≤ j) (v : ((pull (s.map a)).obj M).Sec), v.res (π j) (h.comm a) = u := by
  have := h.stage i
  obtain ⟨j, v, e⟩ := lift_anchor (h.tail i) (h.tailAnchor i) (M := M) u
  exact ⟨j, j.property, v, e⟩

omit [Nonempty ι] in
public lemma eq_sec {i : ι} {M : QC (s.obj i)} {u v : M.Sec} (e : u.pull (π i) = v.pull (π i)) :
    ∃ (j : ι) (a : i ≤ j), u.pull (s.map a) = v.pull (s.map a) := by
  have := h.stage i
  have := SectionTools.total_zariski M
  obtain ⟨j, a, ej⟩ := (h.approx (affineApprox_total M)).uniq (i := i)
    (totalLift (𝟙 _) u) (totalLift (𝟙 _) v) rfl (congrArg (totalLift (π i)) e)
  exact ⟨j, a, total_ext ej⟩

end IsAffineLimit

/-! ## Morphisms -/

section
omit [SchemeTools k] [SectionTools k]

private def toSec (E : Bund X) {N : QC X} (f : E.obj ⟶ N) :
    (homObj E N).Sec where
  eval x := f.appL x
  naturality φ h := by
    refine (E.obj.isBC φ h).ext ?_
    intro m
    exact (happ_map φ h (t := f.appL _) (E := E) (N := N) m).trans
      (f.naturality φ h m).symm

private def fromSec {E : Bund X} {N : QC X} (u : (homObj E N).Sec) : E.obj ⟶ N :=
  QC.Hom.mk' (fun x => u.eval x) (by
    intro _ _ x y φ h m
    change happ (u.eval y) _ = _
    rw [← u.naturality φ h]
    exact happ_map ..)

private def fromSec' (p : L ⟶ X) {E : Bund X} {N : QC X} (u : (p ◃ homObj E N).Sec) :
    p ◃ E.obj ⟶ p ◃ N :=
  fromSec (E := (Bund.pull p).obj E) u

private lemma res_from {p : L ⟶ X} {q : Y ⟶ X} {E : Bund X} {N : QC X}
    (u : (q ◃ homObj E N).Sec) (f : L ⟶ Y) (h : f ≫ q = p) :
    res f h (fromSec' q u) = fromSec' p (u.res f h) := by
  cases h; rfl

end

namespace IsAffineLimit

variable (h : s.IsAffineLimit π)
include h

private lemma lift_hom_anchor [Zariski X] (p : s.Anchor π X) {M N : QC X} (hM : M.IsBundle)
    (f : p.base ◃ M ⟶ p.base ◃ N) :
    ∃ (i : ι) (g : p.atStage i ◃ M ⟶ p.atStage i ◃ N),
      res (π i) (p.base_comm i) g = f := by
  let E : Bund X := ⟨M, hM⟩
  let u : (p.base ◃ homObj E N).Sec := toSec ((Bund.pull _).obj E) f
  obtain ⟨i, v, e⟩ := lift_anchor h p u
  exact ⟨i, fromSec' _ v, (res_from ..).trans (congrArg (fromSec' _) e)⟩

omit [Nonempty ι]

public lemma lift_hom {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle)
      (f : (pull (π i)).obj M ⟶ (pull (π i)).obj N) :
    ∃ (j : ι) (a : i ≤ j) (g : (pull (s.map a)).obj M ⟶ (pull (s.map a)).obj N),
      res (π j) (h.comm a) g = f := by
  have := h.stage i
  obtain ⟨j, g, e⟩ := lift_hom_anchor (h.tail i) (h.tailAnchor i) (N := N) hM f
  exact ⟨j, j.property, g, e⟩

public lemma eq_hom {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle) {f g : M ⟶ N}
      (e : (pull (π i)).map f = (pull (π i)).map g) :
    ∃ (j : ι) (a : i ≤ j), (pull (s.map a)).map f = (pull (s.map a)).map g := by
  let E : Bund (s.obj i) := ⟨M, hM⟩
  obtain ⟨j, a, ej⟩ := h.eq_sec (u := toSec E f) (v := toSec E g)
    (congrArg (toSec ((Bund.pull (π i)).obj E)) e)
  exact ⟨j, a, congrArg (fromSec' (s.map a)) ej⟩

/-! ## Detection of open properties -/

omit [SectionTools k] in
private lemma lift_open {i : ι} {P : ∀ {Y : Space k}, (Y ⟶ s.obj i) → Prop}
    (hp : HasOpen P) (hπ : P (π i)) :
    ∃ (j : ι) (a : i ≤ j), P (s.map a) := by
  obtain ⟨U, ho, hu⟩ := hp
  obtain ⟨j, a, hj⟩ := h.detectOpen i U ho ((hu _).mp hπ)
  exact ⟨j, a, (hu _).mpr hj⟩

public lemma lift_surjective {i : ι} {M N : QC (s.obj i)} (hN : N.IsFinite) {f : M ⟶ N}
      (hf : Surjective ((pull (π i)).map f)) :
    ∃ (j : ι) (a : i ≤ j), Surjective ((pull (s.map a)).map f) :=
  lift_open h (SectionTools.surjective_open hN f) hf

public lemma lift_hasRank {i : ι} {M : QC (s.obj i)} (hM : M.IsBundle) {n : ℕ}
      (hr : ((pull (π i)).obj M).HasRank n) :
    ∃ (j : ι) (a : i ≤ j), ((pull (s.map a)).obj M).HasRank n :=
  lift_open h (SectionTools.rank_open hM n) hr

public lemma lift_isIso {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle) (hN : N.IsBundle)
      {f : M ⟶ N} (hf : IsIso ((pull (π i)).map f)) :
    ∃ (j : ι) (a : i ≤ j), IsIso ((pull (s.map a)).map f) :=
  lift_open h (SectionTools.iso_open hM hN f) hf

/-! ## Isomorphisms -/

end IsAffineLimit

omit [SchemeTools k] [SectionTools k] in
private lemma res_iso_iff {p : Y ⟶ X} {q : L ⟶ X} {M N : QC X}
    (g : p ◃ M ⟶ p ◃ N) (f : L ⟶ Y) (e : f ≫ p = q) :
    IsIso (res f e g) ↔ IsIso ((pull f).map g) := by
  cases e; rfl

namespace IsAffineLimit

variable (h : s.IsAffineLimit π)
include h

public lemma lift_iso_anchor [Zariski X] (p : s.Anchor π X)
    {M N : QC X} (hM : M.IsBundle) (hN : N.IsBundle) (e : p.base ◃ M ≅ p.base ◃ N) :
    ∃ (i : ι) (d : p.atStage i ◃ M ≅ p.atStage i ◃ N),
      resIso (π i) (p.base_comm i) d = e := by
  obtain ⟨i, g, hg⟩ := h.lift_hom_anchor p hM e.hom
  have hi : IsIso ((pull (π i)).map g) := by
    rw [← res_iso_iff g _ (p.base_comm i), hg]
    infer_instance
  obtain ⟨j, a, hj⟩ := h.lift_isIso (hM.pull _) (hN.pull _) hi
  have := (res_iso_iff g _ (p.comm a)).mpr hj
  refine ⟨j, asIso (res _ (p.comm a) g), Iso.ext ?_⟩
  rw [resIso_hom, asIso_hom, res_res]
  exact (res_congr g (h.comm a) _).trans hg

omit [Nonempty ι] in
public lemma lift_iso {i : ι} {M N : QC (s.obj i)} (hM : M.IsBundle) (hN : N.IsBundle)
      (e : (pull (π i)).obj M ≅ (pull (π i)).obj N) :
    ∃ (j : ι) (a : i ≤ j) (d : (pull (s.map a)).obj M ≅ (pull (s.map a)).obj N),
      resIso (π j) (h.comm a) d = e := by
  have := h.stage i
  obtain ⟨j, d, eq⟩ := (h.tail i).lift_iso_anchor (h.tailAnchor i) hM hN e
  exact ⟨j, j.property, d, eq⟩

end IsAffineLimit
end OAI.NumberTheory.Langlands.AG.InvSystem
