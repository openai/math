module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect

/-!
# Comparing actual and evaluated wide systems

The identifications on E and B of the `Sheet.connect` comparison
are simply transports, and as such are natural with respect to all
structure and morphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open _root_.CategoryTheory CategoryTheory
open P4 Wide

namespace Retune

variable {V : Type} {A : Type*} [Category* A] [Preadditive A]
  {X X' Y Y' : Wide V A} (e : X = X') {a b : Pole V} {v : V} {k l k' l' : ℝ}

include e in
lemma high (a) : X.High a ↔ X'.High a := by cases e; rfl

def tunedE (a) : X.E a ≅ X'.E a :=
  eqToIso (congrArg (fun x => x.E a) e)

def tunedB (v k l) : (X.band v).B k l ≅ (X'.band v).B k l :=
  eqToIso (congrArg (fun x => (x.band v).B k l) e)

lemma inc (ha : X.High a) (h : a ≤ b) :
    X.inc ha h ≫ (tunedE e b).hom = (tunedE e a).hom ≫ X'.inc ((high e _).mp ha) h := by
  cases e
  simp [tunedE]

lemma tr (v) (h : k' ≤ k) (g : l' ≤ l) :
    (X.band v).tr h g ≫ (tunedB e v k' l').hom = (tunedB e v k l).hom ≫ (X'.band v).tr h g := by
  cases e
  simp [tunedB]

lemma read (v l) (ha : X.High a) (h : k ≤ -a v) :
    X.read v l ha h ≫ (tunedB e v k l).hom =
      (tunedE e a).hom ≫ X'.read v l ((high e _).mp ha) h := by
  cases e
  simp [tunedE, tunedB]

lemma onE [Nonempty V] (ha : X.High a) (h : (eqToHom e).Allows a a) :
    (eqToHom e).onE ha ((high e _).mp ha) h = (tunedE e a).hom := by
  cases e
  exact Hom.onE_id_self ..

lemma app (h : ((eqToHom e).localMap v).Allows k k) (j : ((eqToHom e).localMap v).Allows l l) :
    ((eqToHom e).localMap v).app h j = (tunedB e v k l).hom := by
  cases e
  exact Band.Hom.app_id_self ..

def Match (d : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  f ≫ eqToHom d = eqToHom e ≫ g

namespace Match
variable {e} {d : Y = Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} (s : Match e d f g)

lemma iff_rfl {f g : X ⟶ Y} : Match rfl rfl f g ↔ f = g := by simp [Match]

include s

lemma allowB (h : (g.localMap v).Allows k k') : (f.localMap v).Allows k k' := by
  cases e
  cases d
  rw [iff_rfl.mp s]
  exact h

lemma allows (h : g.Allows a b) : f.Allows a b := fun v => s.allowB (h v)

lemma fits {t} (h : g.Fits t) : f.Fits t := fun v k => s.allowB (h v k)

lemma app (h : (g.localMap v).Allows k k') (j : (g.localMap v).Allows l l') :
    (f.localMap v).app (s.allowB h) (s.allowB j) ≫ (tunedB d v k' l').hom =
      (tunedB e v k l).hom ≫ (g.localMap v).app h j := by
  cases e
  cases d
  cases iff_rfl.mp s
  simp [tunedB]

lemma onE (ha : X'.High a) (hb : Y'.High b) (h : g.Allows a b) :
    f.onE ((high e _).mpr ha) ((high d _).mpr hb) (s.allows h) ≫ (tunedE d b).hom =
      (tunedE e a).hom ≫ g.onE ha hb h := by
  cases e
  cases d
  cases iff_rfl.mp s
  simp [tunedE]

end Match
end Retune

namespace Sheet
variable {C : Context} (D E : Sheet C) (a b : Spokes) (M : FAb) {v : Place ℚ} {k l k' l' : ℝ}

/-- Actual-high is the same as source-high. -/
lemma high_iff (o) : (D.wide a M).High o ↔ (D.source a).High o :=
  Retune.high (D.wide_eq a M) o

/-- Identification of E with arithmetic evaluation. -/
def evalE (o) : (D.wide a M).E o ≅ (C.R.eval.obj M.obj).obj ((D.source a).E o) :=
  Retune.tunedE (D.wide_eq a M) o

/-- Identification of band with arithmetic evaluation. -/
def evalB (v k l) : ((D.wide a M).band v).B k l ≅
    (C.R.eval.obj M.obj).obj (((D.source a).band v).B k l) :=
  Retune.tunedB (D.wide_eq a M) v k l

@[reassoc] lemma inc_evalE {o p} (h : (D.wide a M).High o) (w : o ≤ p) :
    (D.wide a M).inc h w ≫ (D.evalE a M p).hom =
      (D.evalE a M o).hom ≫
        (C.R.eval.obj M.obj).map ((D.source a).inc ((D.high_iff a M o).mp h) w) :=
  Retune.inc (D.wide_eq a M) h w

@[reassoc] lemma tr_evalB (v) (h : k' ≤ k) (j : l' ≤ l) :
    ((D.wide a M).band v).tr h j ≫ (D.evalB a M v k' l').hom =
      (D.evalB a M v k l).hom ≫ (C.R.eval.obj M.obj).map (((D.source a).band v).tr h j) :=
  Retune.tr (D.wide_eq a M) v h j

@[reassoc] lemma read_evalB (v l) {o} (h : (D.wide a M).High o) (w : k ≤ -o v) :
    (D.wide a M).read v l h w ≫ (D.evalB a M v k l).hom =
      (D.evalE a M o).hom ≫
        (C.R.eval.obj M.obj).map ((D.source a).read v l ((D.high_iff a M o).mp h) w) :=
  Retune.read (D.wide_eq a M) v l h w

@[reassoc] lemma connect_onE {o} (h : (D.wide a M).High o) :
    (D.connect a M).hom.onE h ((D.high_iff a M o).mp h) ((D.fits_connect_hom a M).refl o) =
      (D.evalE a M o).hom :=
  Retune.onE (D.wide_eq a M) h _

@[reassoc] lemma connect_app (v k l) :
    ((D.connect a M).hom.localMap v).app
      ((D.fits_connect_hom a M v).refl k) ((D.fits_connect_hom a M v).refl l) =
      (D.evalB a M v k l).hom :=
  Retune.app (D.wide_eq a M) _ _

/-! Coefficient naturality -/

section
variable {M} {N : FAb} (f : M ⟶ N)

lemma match_coeff :
    Retune.Match (D.wide_eq a M) (D.wide_eq a N) (D.coeff a f)
      (pushNat (C.R.eval.map f.hom) (D.can a M) (D.can a N)) :=
  D.coeff_connect a f

@[reassoc] lemma coeff_evalE {o} (h : (D.source a).High o) :
    (D.coeff a f).onE ((D.high_iff a M o).mpr h) ((D.high_iff a N o).mpr h)
      ((D.coeff_fits a f).refl o) ≫ (D.evalE a N o).hom =
      (D.evalE a M o).hom ≫ (C.R.eval.map f.hom).app _ := by
  have H := (D.match_coeff a f).onE h h ((pushNat_fits _ _ _).refl o)
  rw [pushNat_onE _ _ _ h] at H
  exact H

@[reassoc] lemma coeff_evalB (v k l) :
    ((D.coeff a f).localMap v).app ((D.coeff_fits a f v).refl k) ((D.coeff_fits a f v).refl l) ≫
        (D.evalB a N v k l).hom =
      (D.evalB a M v k l).hom ≫ (C.R.eval.map f.hom).app _ := by
  have H := (D.match_coeff a f).app
    ((pushNat_fits _ _ _ v).refl k) ((pushNat_fits _ _ _ v).refl l)
  refine H.trans (congrArg (_ ≫ ·) ?_)
  exact Band.pushNat_app (C.R.eval.map f.hom)
    ((D.can a M).band v) ((D.can a N).band v) k l

end

/-! Replaying any raw morphism on sheets -/

section
variable {D E a b}

def replay (f : D.source a ⟶ E.source b) : D.wide a M ⟶ E.wide b M :=
  (D.connect a M).hom ≫ f.push _ (D.can a M) (E.can b M) ≫ (E.connect b M).inv

@[simp] lemma replay_id (D : Sheet C) (a : Spokes) :
    replay M (𝟙 (D.source a)) = 𝟙 _ := by
  rw [replay, Hom.push_id, Category.id_comp, Iso.hom_inv_id]

@[reassoc] lemma replay_replay {F c} (f : D.source a ⟶ E.source b) (g : E.source b ⟶ source F c) :
    replay M f ≫ replay M g = replay M (f ≫ g) := by
  unfold replay
  rw [Hom.push_comp _ _ (E.can b M)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

lemma match_replay (f : D.source a ⟶ E.source b) :
    Retune.Match (D.wide_eq a M) (E.wide_eq b M) (replay M f) (f.push _ (D.can a M) (E.can b M)) := by
  change replay M f ≫ (E.connect b M).hom =
    (D.connect a M).hom ≫ f.push _ _ _
  rw [replay, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma replay_allowB {f : D.source a ⟶ E.source b} (h : (f.localMap v).Allows k k') :
    ((replay M f).localMap v).Allows k k' :=
  (match_replay M f).allowB (h.push _ _ _)

lemma replay_fits {f : D.source a ⟶ E.source b} {t} (h : f.Fits t) :
    (replay M f).Fits t :=
  (match_replay M f).fits (h.push _ _ _)

end

/-! Naturality for restriction -/

abbrev srcShift : D.source a ⟶ E.source b :=
  Ribbon.res C (D.ribbon a) (E.ribbon b)

@[simp] lemma replay_srcShift :
    replay M (D.srcShift E a b) = D.shift E a b M := by
  unfold replay srcShift
  rw [← D.shift_connect_assoc, Iso.hom_inv_id, Category.comp_id]

lemma match_shift :
    Retune.Match (D.wide_eq a M) (E.wide_eq b M) (D.shift E a b M)
      ((D.srcShift E a b).push _ (D.can a M) (E.can b M)) :=
  D.shift_connect E a b M

variable {D E a b}

lemma shift_allowB (h : ((D.srcShift E a b).localMap v).Allows k k') :
    ((D.shift E a b M).localMap v).Allows k k' :=
  (D.match_shift E a b M).allowB (h.push _ _ _)

lemma shift_allows {o p} (h : (D.srcShift E a b).Allows o p) :
    (D.shift E a b M).Allows o p :=
  (D.match_shift E a b M).allows (h.push _ _ _)

lemma shift_fits {t} (h : (D.srcShift E a b).Fits t) :
    (D.shift E a b M).Fits t :=
  (D.match_shift E a b M).fits (h.push _ _ _)

@[reassoc] lemma shift_evalE {o p} (ho : (D.source a).High o) (hp : (E.source b).High p)
    (h : (D.srcShift E a b).Allows o p) :
    (D.shift E a b M).onE ((D.high_iff a M o).mpr ho) ((E.high_iff b M p).mpr hp)
        (shift_allows M h) ≫ (E.evalE b M p).hom =
      (D.evalE a M o).hom ≫ (C.R.eval.obj M.obj).map ((D.srcShift E a b).onE ho hp h) := by
  refine ((D.match_shift E a b M).onE ho hp (h.push _ _ _)).trans (congrArg (_ ≫ ·) ?_)
  exact (D.srcShift E a b).push_onE _ _ _ ho hp h

@[reassoc] lemma shift_evalB (h : ((D.srcShift E a b).localMap v).Allows k k')
    (j : ((D.srcShift E a b).localMap v).Allows l l') :
    ((D.shift E a b M).localMap v).app (shift_allowB M h) (shift_allowB M j) ≫
        (E.evalB b M v k' l').hom =
      (D.evalB a M v k l).hom ≫ (C.R.eval.obj M.obj).map (((D.srcShift E a b).localMap v).app h j) := by
  refine ((D.match_shift E a b M).app (h.push _ _ _) (j.push _ _ _)).trans (congrArg (_ ≫ ·) ?_)
  exact ((D.srcShift E a b).localMap v).push_app _ ((D.can a M).band v) ((E.can b M).band v) h j

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
