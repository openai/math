module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Melody
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalLength

/-!
# Specializing Atlantic arrows on finite-precision sections

We act on the actual Laurent objects via `Acoustic.melody`. At a
given node, for arrows with appropriate integrality we then act on
the actual scalar sections, compatibly with all expansions. See
`Reading` below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Common P3 P3.Raw SharedCat Sound

lemma exists_laur (n : Node) : ∃ v, n ≤ .laur v :=
  match n with
  | .glob _ => ⟨_, .toLaur _ (.infinite ratInf)⟩
  | .laur _ => ⟨_,le_rfl⟩
  | .disc _ => ⟨_, .incl _⟩

structure Pearl (C : Context) where
  D : Sheet C
  a : Spokes
  ha : Valid C a

namespace Pearl

section
variable (C : Context) (M : FAb)

abbrev view := C.R.eval.obj M.obj

lemma rank_ok : RankTest (view C M) := by
  refine ⟨Real.log (Nat.card M.obj),fun f => ?_⟩
  refine (C.R.erk_eval_le _ f).trans ?_
  have e : C.R.rankA.raw f = Depth.RankCat.rk f := C.R.rankA_raw f
  rw [e,mul_comm]

abbrev phone := acousticListen C.tame .L (view C M) (rank_ok C M)

end

open Wide Wide.Hom Wide.Band.Hom

@[instance_reducible]
def lens (C : Context) (v : Place ℚ) : Wide (Place ℚ) (Curr C) ⥤ Curr C where
  obj U := (U.band v).L
  map f := (f.localMap v).mapL
  map_id _ := by rw [localMap_id, mapL_id]
  map_comp _ _ := by rw [localMap_comp, mapL_comp]

variable {C : Context} (X Y Z : Pearl C) (M : FAb) (v : Place ℚ)

abbrev rib := X.D.ribbon X.a
lemma valid : X.rib.Valid C := X.D.valid X.ha
abbrev atl := X.valid.atl

abbrev src := X.D.source X.a
abbrev W := X.D.wide X.a M
abbrev L := ((X.W M).band v).L

abbrev pushed := X.D.pushed X.a M

lemma can : X.atl.wide.CanPush (view C M) := X.D.can X.a M

abbrev cap := X.D.connect X.a M

abbrev dial : X.L M v ≅ ((X.pushed M).band v).L := (lens C v).mapIso (X.cap M)

def ray (f : X.atl ⟶ Y.atl) : X.L M v ⟶ Y.L M v :=
  (X.dial M v).hom ≫ (phone C M).melody (X.can M) (Y.can M) v f ≫ (Y.dial M v).inv

lemma ray_id : X.ray X M v (𝟙 X.atl) = 𝟙 _ := by
  rw [ray, Acoustic.melody_id, Category.id_comp, Iso.hom_inv_id]

variable (f : X.atl ⟶ Y.atl)

@[reassoc] lemma ray_comp (g : Y.atl ⟶ Z.atl) :
    X.ray Z M v (f ≫ g) = X.ray Y M v f ≫ Y.ray Z M v g := by
  unfold ray
  rw [Acoustic.melody_comp _ _ (Y.can M), Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

lemma ray_add (g : X.atl ⟶ Y.atl) :
    X.ray Y M v (f+g) = X.ray Y M v f + X.ray Y M v g := by
  unfold ray; rw [Acoustic.melody_add, Preadditive.add_comp, Preadditive.comp_add]

lemma ray_zero : X.ray Y M v 0 = 0 :=
  (AddMonoidHom.mk' _ (X.ray_add Y M v)).map_zero

lemma ray_sub (g : X.atl ⟶ Y.atl) :
    X.ray Y M v (f-g) = X.ray Y M v f - X.ray Y M v g :=
  (AddMonoidHom.mk' _ (X.ray_add Y M v)).map_sub f g

@[reassoc] lemma ray_dial :
    X.ray Y M v f ≫ (Y.dial M v).hom =
      (X.dial M v).hom ≫ (phone C M).melody (X.can M) (Y.can M) v f := by
  rw [ray,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma ray_smooth (w : X.src ⟶ Y.src)
    (h : X.atl.Lifts Y.atl w) :
    X.ray Y M v (X.atl.ofSmooth Y.atl w h) =
      ((Sheet.replay M w).localMap v).mapL := by
  rw [ray, Acoustic.melody_band _ _ _ _ _ (w.localMap v) (by rfl)]
  rw [Sheet.replay, localMap_comp, localMap_comp, mapL_comp, mapL_comp]
  rfl

/-! ### Depth -/

open Depth Subobject

abbrev depth := ((X.W M).band v).depth
abbrev metal := (X.atl.LA v).seq.map (view C M).obj

def spark : tape (X.metal M v) ≅ X.L M v :=
  (phone C M).stage X.atl (X.can M) v ≪≫ (X.dial M v).symm

lemma spark_above (k : ℤ) :
    imageSubobject (above _ k ≫ (X.spark M v).hom) = X.depth M v k := by
  rw [image_comp,spark,Iso.trans_hom,Subobject.push_comp,← image_comp,Acoustic.above_stage]
  apply le_antisymm
  · rw [push_le_iff_le_pull]
    exact mapL_depth _ ((X.D.fits_connect_inv _ _ v).refl _)
  · rw [Iso.symm_hom,← pull_iso]
    exact mapL_depth _ ((X.D.fits_connect_hom _ _ v).refl _)

lemma spark_below (k : ℤ) :
    kernelSubobject ((X.spark M v).inv ≫ below _ k) = X.depth M v k := by
  rw [kernel_comp, below, kernel_id_sub_of_idem (by rw [above_above,sup_idem]),
    ← push_iso, ← image_comp, spark_above]

abbrev grid : Mat (X.metal M v) (Y.metal M v) :=
  .of fun i j => (view C M).map (f.localMap v i j)

lemma lightshow : Plays (X.grid Y M v f)
    ((X.spark M v).hom ≫ X.ray Y M v f ≫ (Y.spark M v).inv) := by
  rw [spark, spark, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    ray_dial_assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]
  exact (phone C M).melody_play (X.can M) (Y.can M) v f

lemma ray_leak (k l : ℤ) :
    edefect ((X.depth M v k).push (X.ray Y M v f)) (Y.depth M v l) =
      leak ((X.spark M v).hom ≫ X.ray Y M v f ≫ (Y.spark M v).inv) k l := by
  rw [← X.spark_above,← Y.spark_below,← image_comp,← erk_comp_eq_edefect,leak]
  simp only [Category.assoc]

lemma ray_spill {x y : ℝ} {ε : ENNReal}
    (s : Soft (X.grid Y M v f) ⌊x⌋ ⌈y⌉ ε) :
    edefect ((X.depth M v x).push (X.ray Y M v f)) (Y.depth M v y) ≤ ε := by
  refine (edefect_mono (push_mono _ (((X.W M).band v).depth_anti (Int.floor_le x)))
    (((Y.W M).band v).depth_anti (Int.le_ceil y))).trans ?_
  apply (X.ray_leak Y M v f ..).le.trans
  exact (X.lightshow Y M v f).leak_le ((testGauge (view C M) (rank_ok C M)).quiet
    (test_covers _ _ _ _) (f.localMap v)) s

/-! ## Reading calculus -/

abbrev sec (n : Node) := n.panel.obj (X.W M)
abbrev j {n n' : Node} (e : n ≤ n') : X.sec M n ⟶ X.sec M n' := Node.jump (X.W M) e

def Reading {n} (x : X.sec M n ⟶ Y.sec M n) :=
  ∀ w (e : n ≤ .laur w), x ≫ Y.j M e = X.j M e ≫ X.ray Y M w f

variable {n n' : Node}

lemma read_id : X.Reading X M (𝟙 _) (𝟙 (X.sec M n)) := by
  intro _ _; rw [ray_id,Category.id_comp,Category.comp_id]

lemma read_zero : X.Reading Y M 0 (0 : X.sec M n ⟶ _) := by
  intro _ _; rw [ray_zero,zero_comp,comp_zero]

lemma read_ray : X.Reading Y M f (n := .laur v) (X.ray Y M v f) := by
  intro _ e
  cases e
  simp only [j,Node.jump_refl,Category.id_comp,Category.comp_id]

lemma read_smooth (w : X.src ⟶ Y.src) (h : X.atl.Lifts Y.atl w)
    (r : n.panel.Ready (Sheet.replay M w)) :
    X.Reading Y M (X.atl.ofSmooth Y.atl w h) (n.panel.map _ r) := by
  intro _ e
  rw [ray_smooth]
  exact Node.map_jump e r

namespace Reading

variable {X Y Z M f} {x : X.sec M n ⟶ Y.sec M n} (hx : X.Reading Y M f x)
include hx

lemma jump (e : n ≤ n') {y : X.sec M n' ⟶ Y.sec M n'} (hy : X.Reading Y M f y) :
    x ≫ Y.j M e = X.j M e ≫ y := by
  obtain ⟨w,t⟩ := exists_laur n'
  rw [← cancel_mono (Y.j M t), Category.assoc, Node.jump_jump, hx, Category.assoc,
    hy, Node.jump_jump_assoc]

lemma eq {y : X.sec M n ⟶ Y.sec M n} {g} (hy : X.Reading Y M g y) (e : f = g) :
    x = y := by
  obtain ⟨w,t⟩ := exists_laur n
  rw [← cancel_mono (Y.j M t),hx,hy,e]

lemma comp {g : Y.atl ⟶ Z.atl} {y} (hy : Y.Reading Z M g (n := n) y) :
    X.Reading Z M (f ≫ g) (x ≫ y) := by
  intro _ _
  rw [Category.assoc,hy,← Category.assoc,hx,Category.assoc,ray_comp]

lemma sub {g y} (hy : X.Reading Y M g y) :
    X.Reading Y M (f - g) (x - y) := by
  intro _ _
  rw [Preadditive.sub_comp,hx,hy,ray_sub,Preadditive.comp_sub]

end Reading

/-! ## Integrality and release -/

def Lands (n : Node) : Prop :=
  ∀ p : Nat.Primes, n.panel.Wants (.finite p) 0 → (Rays.atFinite f p).Allows 0 0

private lemma lyric (h : X.Lands Y f n) :
    ∃ g : n.panel.obj (X.pushed M) ⟶ n.panel.obj (Y.pushed M),
      ∀ w (e : n ≤ .laur w), g ≫ Node.jump _ e =
        Node.jump _ e ≫ (phone C M).melody (X.can M) (Y.can M) w f := by
  cases n with
  | laur v =>
    refine ⟨(phone C M).melody (X.can M) (Y.can M) v f,fun _ e => ?_⟩
    cases e
    rw [Node.jump_refl,Node.jump_refl,Category.id_comp,Category.comp_id]
  | disc p =>
    have r := (h p ⟨rfl,rfl⟩).push (view C M) ((X.can M).band _) ((Y.can M).band _)
    refine ⟨mapJ _ r, fun _ e => ?_⟩
    cases e
    rw [Node.jump_incl,Node.jump_incl,Acoustic.melody_finite _ _ _ _ f (by simp)]
    exact (jetι_mapL _ r).symm
  | glob S =>
    let k := (Set.toFinite (Splaces ℚ S)).toFinset
    have os : Place.infinite ratInf ∈ k := by simp [k]
    have off : f.AllowsOff k 0 0 := by
      intro v hv
      simp [k] at hv
      cases v with
      | infinite => exact (hv trivial).elim
      | finite p =>
        intro _
        simpa only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] using h p ⟨hv,rfl⟩
    have r := (phone C M).rhyme (X.can M) (Y.can M) f os off
    rw [show (k : Set _) = Splaces ℚ S by simp [k]] at r
    obtain ⟨g,e⟩ := r
    refine ⟨g,fun w _ => ?_⟩
    rw [Node.jump_laur,Node.jump_laur]
    exact e w

variable (h : X.Lands Y f n)

include h in
lemma reads : ∃ x, X.Reading Y M f (n := n) x := by
  obtain ⟨g,k⟩ := X.lyric Y M f h
  refine ⟨n.panel.map _ (n.panel.ready (X.D.fits_connect_hom _ _)) ≫ g ≫
    n.panel.map _ (n.panel.ready (Y.D.fits_connect_inv _ _)),fun _ e => ?_⟩
  rw [Category.assoc,Category.assoc,Node.map_jump,← Category.assoc g,k,
    Category.assoc,Node.map_jump_assoc]
  rfl

def release : X.sec M n ⟶ Y.sec M n :=
  (X.reads Y M f h).choose

lemma read_release : X.Reading Y M f (X.release Y M f h) :=
  (X.reads Y M f h).choose_spec

end Pearl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
