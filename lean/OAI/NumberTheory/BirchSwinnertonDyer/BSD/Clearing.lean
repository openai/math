module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SharpLink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Criterion

/-!
# Pair sheet on finite abelian labels

We isolate the width threshold for vanishing length; it is uniform also in spectators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject

namespace BSD.P2.Realization.Clearing
open SharedCat

variable (R : Realization) (M : ModuleCat ℤ) [Finite M]
variable {D E : R.Rect}

attribute [local instance 2000] Preorder.smallCategory
abbrev Front := LengthInf.Fin R.sat.RAb

@[instance_reducible]
def page : R.Rect ⥤ Front R :=
  ObjectProperty.lift _ (R.labelDiagram M) (fun D => by
    change ((R.label D).obj M).entropy ≠ ⊤
    rw [entropy_label]; simp)

def cast (x : Subobject ((page R M).obj D)) :=
  x.ambient.push (R.embed D M)

lemma cast_le (x y : Subobject ((page R M).obj D)) :
    cast R M x ≤ cast R M y ↔ x ≤ y :=
  (push_le_push_iff (R.embed D M)).trans (ambientOrderIso _).le_iff_le

lemma cast_inf (x y : Subobject ((page R M).obj D)) :
    cast R M (x ⊓ y) = cast R M x ⊓ cast R M y := by
  erw [cast,ambient_inf,push_inf]; rfl

lemma cast_size (x : Subobject ((page R M).obj D)) :
    esize (cast R M x) = ENNReal.ofReal (size x) := by
  erw [cast,esize_push_of_mono,LengthInf.ofReal_size]

lemma cast_surj (D) {y} (h : y ≤ cast R M (D := D) ⊤) :
    y ∈ Set.range (cast R M (D := D)) := by
  erw [cast,ambient_top,push_top] at h
  obtain ⟨x,r⟩ := (ambientOrderIso ((page R M).obj D)).surjective (y.pull (R.embed D M))
  exact ⟨x, (congrArg (push (R.embed D M)) r).trans (push_pull_of_le h)⟩

lemma cast_image (f : D ⟶ E) :
    cast R M (imageSubobject ((page R M).map f)) = R.labels D M := by
  erw [cast,ambient_image,← Subobject.image_comp]
  exact (congrArg (fun f => imageSubobject f) (R.labelDiagram_embed M f)).trans
    ((imageSubobject_mono _).trans (mk_arrow _))

lemma cast_inj (D) : Function.Injective (cast R M (D := D)) :=
  (push_injective (R.embed D M)).comp (ambientOrderIso _).injective

def full : Sheet R.Rect (Front R) where
  toFunctor := page R M
  mono f := (LengthInf.incl _).mono_of_mono_map
    (inferInstanceAs (Mono ((R.labelDiagram M).map f)))
  inf_cut {F D E} _ _ := by
    apply cast_inj R M _
    rw [cast_inf,cast_image,cast_image,cast_image,
      labels,labels,labels,R.field_inf,Probe.Stone.Privacy.group_inf (R.q_le_field _)]

variable (D) (i j : ℝ)

def pair (p : Pole × Pole) : R.Rect :=
  (D.update i p.1).update j p.2

lemma pair_inf (p q) :
    pair R D i j (p ⊓ q) = pair R D i j p ⊓ pair R D i j q := by
  ext1 k
  obtain rfl|n := eq_or_ne k j
  · simp [pair]
  obtain rfl|h := eq_or_ne k i
  · simp [pair,n]
  · simp [pair,n,h]

def duo : PairSheet (Front R) :=
  (full R M).reindex _ (pair_inf R D i j)

def rate :=
  (pair R D i j (R.ref,R.ref)).volume * Real.log (Nat.card M) / R.b ^ 2

lemma page_len :
    len ((page R M).obj D) = D.volume * Real.log (Nat.card M) := by
  change ((R.label D).obj M).entropy.toReal = _
  rw [entropy_label,vol_volume]
  exact ENNReal.toReal_ofReal (mul_nonneg (Box.volume_nonneg _) (Real.log_nonneg
    (by exact_mod_cast Nat.card_pos (α := M))))

variable {i j} (n : i ≠ j)
include n

lemma lengths :
    (duo R M D i j).HasLengths (rate R M D i j) := by
  intro p
  rw [show (duo R M D i j).obj p = (page R M).obj (pair R D i j p) from rfl, page_len]
  rw [rate,pair,pair, Box.volume_update, Box.update_comm _ n, Box.volume_update,
    Box.update_comm _ n]
  simp only [Box.ratio, Pole.mass_eq_width, width_ref,posPart_def]
  ring

lemma sharp [R.World] :
    (duo R M D i j).IsSharp (rate R M D i j) := by
  refine R.sharp D n M _ (lengths R M D n) zero_lt_one fun p => ?_
  refine ⟨cast R M (D := pair R D i j p), cast_le R M, fun _ => cast_surj R M _,
    fun x => by rw [one_mul]; exact cast_size .., fun q h => ?_⟩
  exact cast_image R M (homOfLE ((Monotone.of_map_inf (pair_inf R D i j)) h))

omit n
abbrev badge {p} : Subobject ((duo R M D i j).obj p) → Subobject (R.q.up.W M) := cast R M (D := pair R D i j p)

lemma cast_sup {E} (x y : Subobject ((page R M).obj E)) :
    cast R M (x ⊔ y) = cast R M x ⊔ cast R M y := by
  erw [cast,ambient_sup,push_sup]; rfl

lemma badge_sup {p} (x y : Subobject ((duo R M D i j).obj p)) :
    badge R M D (x ⊔ y) = badge R M D x ⊔ badge R M D y :=
  cast_sup R M (E := pair R D i j p) _ _

lemma cast_test (p) (x y : Tick) :
    badge R M D ((duo R M D i j).test p x y) =
      R.labels (pair R D i j (p - (x.pole,0))) M ⊔
      R.labels (pair R D i j (p - (0,y.pole))) M := by
  have a (q) (h : q ≤ p) :
      badge R M D ((duo R M D i j).cut h) = R.labels (pair R D i j q) M :=
    cast_image R M (homOfLE (Monotone.of_map_inf (pair_inf R D i j) h))
  rw [PairSheet.test_eq,badge_sup,a,a]


lemma badge_top (p) :
    badge R M D (⊤ : Subobject ((duo R M D i j).obj p)) =
      R.labels (pair R D i j p) M := by
  change cast R M (D := pair R D i j p) ⊤ = _
  erw [cast,ambient_top,push_top,imageSubobject_mono]
  exact mk_arrow _

open Rx
include n

lemma badge_bound [R.World] (p) (w : Profile)
    (g : (ofSeam w).Good) (c : (ofSeam w).Clear p)
    (y) (h : y ≤ R.labels (pair R D i j p) M)
    (k : ∀ x z, w.Qual x z → y ≤
      R.labels (pair R D i j (p - (x.pole,0))) M ⊔ R.labels (pair R D i j (p - (0,z.pole))) M) :
    (esize y).toReal ≤ rate R M D i j * (ofSeam w).B p := by
  rw [← badge_top] at h
  obtain ⟨t,rfl⟩ : y ∈ Set.range (@badge R M _ D i j p) :=
    cast_surj R M (pair R D i j p) h
  have le : t ≤ (duo R M D i j).vanish p w := PairSheet.le_vanish.mpr fun x z a =>
    (cast_le R M (D := pair R D i j p) _ _).mp (by
      exact (show badge R M D t ≤ badge R M D ((duo R M D i j).test p x z) by
        rw [cast_test]; exact k x z a))
  rw [← (sharp R M D n).toIsTight.kernel_length_good g c, PairSheet.kernel_ofSeam,
    show esize (badge R M D t) = ENNReal.ofReal (size t) from cast_size R M (D := pair R D i j p) t,
    ENNReal.toReal_ofReal (size_nonneg _)]
  exact size_mono le

end BSD.P2.Realization.Clearing

namespace BSD.P3.Raw.Sheet.Clearing
open SharedCat P2 P4 P2.Realization.Clearing

variable {C : Context} (D : Sheet C) (M : FAb)
variable {i j : ℝ}

abbrev inc := (D.labelIso.app M.obj).hom ≫ C.R.embed D.rect M.obj

variable {D} {M} {E : Sheet C}

lemma push_image (M : FAb) (d : D ≤ E) :
    (imageSubobject ((Sheet.inc d).app M.obj)).push (inc E M) = C.R.labels D.rect M.obj := by
  rw [inc,← image_comp,← Category.assoc]
  have x : (Sheet.inc d).app M.obj ≫ (E.labelIso.app M.obj).hom =
      (D.labelIso.app M.obj).hom ≫ (C.R.labelDiagram M.obj).map (homOfLE (rect_mono d)) :=
    NatTrans.congr_app (inc_label d) M.obj
  rw [x,Category.assoc,C.R.labelDiagram_embed,image_comp_epi,imageSubobject_mono]
  exact mk_arrow _

lemma push_top (D : Sheet C) (M : FAb) :
    (⊤ : Subobject (D.W.obj M.obj)).push (inc D M) = C.R.labels D.rect M.obj := by
  rw [Subobject.push_top,inc,image_comp_epi,imageSubobject_mono]; exact mk_arrow _

variable (D) (i j : ℝ)

abbrev pos := (D i, D j)
abbrev pair := P2.Realization.Clearing.pair C.R D.rect (realAxis i) (realAxis j)
lemma here : pair D i j (pos D i j) = D.rect := by
  simp [pair,P2.Realization.Clearing.pair,← D.rect_apply,-Sheet.rect_apply]

variable {D i j} (n : i ≠ j)
include n

lemma left (z) : pair D i j (pos D i j - (z,0)) = D.rect.update (realAxis i) (D i - z) := by
  rw [pair,P2.Realization.Clearing.pair,Box.update_comm _ (realAxis.injective.ne n)]
  simp [pos,← D.rect_apply,-Sheet.rect_apply]

omit n in lemma right (z) :
    pair D i j (pos D i j - (0,z)) = D.rect.update (realAxis j) (D j - z) := by
  simp [pair,P2.Realization.Clearing.pair,pos,← D.rect_apply,-Sheet.rect_apply]

variable (w : Spoke) (hi : i ∈ C.model.axes) (hj : j ∈ C.model.axes)
variable (hx : w.mass < D.width i) (hy : w.nu < D.width j)

omit n in lemma lower (hi : i ∈ C.model.axes) {x : Tick}
    (h : x.pole.width < D.width i) :
    ∃ E : Sheet C, D.Drop i x E ∧ E.rect = D.rect.update (realAxis i) (D i - x.pole) := by
  have p : 0 < (D i - x.pole).width := by rw [Pole.width_sub]; exact sub_pos.mpr h
  exact ⟨D.update hi p,rfl,D.update_rect ..⟩

include hi hj hx hy

lemma test (M : FAb) (x y) (q : w.profile.Qual x y) :
    (D.van M w i j).push (inc D M) ≤
      C.R.labels (pair D i j (pos D i j - (x.pole,0))) M.obj ⊔
      C.R.labels (pair D i j (pos D i j - (0,y.pole))) M.obj := by
  obtain ⟨E,e,ex⟩ := lower hi ((q.covers.width_le_mu w.profile_nonneg y.pole_pos).trans_lt hx)
  obtain ⟨F,f,fy⟩ := lower hj ((q.covers.width_le_nu w.profile_nonneg x.pole_pos).trans_lt hy)
  rw [left n,right,← ex,← fy,← push_image M e.le,← push_image M f.le,← push_sup]
  apply push_mono
  exact iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le q
    (iInf_le_of_le E (iInf_le_of_le F (iInf_le_of_le e (iInf_le _ f))))))

open Rx

abbrev rate (D : Sheet C) (i j) (M : FAb) :=
  P2.Realization.Clearing.rate C.R M.obj D.rect (realAxis i) (realAxis j)

omit hi hj hx hy in lemma charge_rate (D : Sheet C) (M : FAb) :
    D.charge M.obj = rate D i j M * (D.width i * D.width j) := by
  have e := lengths C.R M.obj D.rect (realAxis.injective.ne n) (pos D i j)
  change len ((page C.R M.obj).obj (pair D i j (pos D i j))) =
    rate D i j M * ((D.width i)⁺ * (D.width j)⁺) at e
  rw [page_len,here,rect_volume,posPart_eq_self.mpr (D.width_pos i).le,
    posPart_eq_self.mpr (D.width_pos j).le] at e
  exact e

lemma van_size (M : FAb) (c : (ofSeam w.profile).Clear (D i, D j)) :
    (esize (D.van M w i j)).toReal * (D.width i * D.width j) ≤
      D.charge M.obj * (ofSeam w.profile).B (D i, D j) := by
  rw [← esize_push_of_mono (inc D M),charge_rate n, mul_right_comm (rate ..)]
  refine mul_le_mul_of_nonneg_right (badge_bound C.R _ D.rect (realAxis.injective.ne n) _
    w.profile ?_ c _ ?_ (test n w hi hj hx hy M)) (mul_pos (D.width_pos i) (D.width_pos j)).le
  · exact ⟨⟨w.profile_nonneg,le_rfl⟩,⟨by simp,by simp⟩,w.smooth,w.compact⟩
  · change _ ≤ C.R.labels (pair D i j (pos D i j)) M.obj
    rw [here, ← push_top D]; exact push_mono _ le_top

end BSD.P3.Raw.Sheet.Clearing

end OAI.NumberTheory.BirchSwinnertonDyer
