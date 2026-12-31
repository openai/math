module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cabin
public import OAI.NumberTheory.Langlands.BrewJunction
public import OAI.NumberTheory.Langlands.ScaleCloud
import OAI.NumberTheory.Langlands.Reach

/-!
# Cloud echoes and change of scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open Filter Wires
open scoped Ac

variable [ExtensionKit.{0,0}] {A : Cloud} {d : ℝ}

@[instance_reducible]
def radio (A : Cloud) (hd : 0 < d) : Cabin A.N A.S.Region :=
  ⟨(A.R.port hd).sys, fun r p => A.R.SupportsSb r p⟩

section Echo

variable [Serre.Available.{0}] [Brew] {I : Type} {U : UFrame I} {P : I → Cloud}
    (e : A.Emb (U.brew P)) (hd : 0 < d)

@[instance_reducible]
def echo : Gust (radio A hd)
    (fun i => (radio (P i) hd).pull (U.passTFun P e.F i)) :=
  ⟨e.junction hd⟩

theorem valid_echo : (echo e hd).Valid U := e.valid_junction hd

theorem guards_echo (hc : ∀ᶠ i in U.f, (radio (P i) hd).sys.Complete)
    {r s} (h : e.Carries r (U.cls s)) (ht : ∀ᶠ i in U.f, (P i).S.Tiny (s i)) :
    (echo e hd).Guards U r s := by
  intro X p hp
  exact UFrame.exists_bsub_support hd hc ht (h.supportsSb_sub hp)

end Echo

variable {a : ℝ} (ha : 0 < a) (hd : 0 < d)

private theorem cylQ (Z : A.N) {X} (p : Sb ((A.scale a ha).W.eval d X)) :
    (A.scale a ha).R.cyl Z p = A.R.cyl Z p := by
  obtain ⟨Y,f₀,rfl⟩ := (A.scale a ha).W.X_range_surj p
  let f := (A.scale a ha).W.coeff f₀ d
  exact ((A.scale a ha).R.cyl_range Z f).trans (A.R.cyl_range Z f).symm

private theorem moveQ (m : A.S.Move) {X} (p : Sb ((A.scale a ha).W.eval d X)) :
    (A.scale a ha).R.moveSb m p = A.R.moveSb m p := by
  obtain ⟨Y,f₀,rfl⟩ := (A.scale a ha).W.X_range_surj p
  let f := (A.scale a ha).W.coeff f₀ d
  exact ((A.scale a ha).R.moveSb_range m f).trans (A.R.moveSb_range m f).symm

/-- Retag a cut to a different width; arbitrary if the widths differ. -/
def shiftCut {w} (d : ℝ) {X} (p : Sb (A.W.eval w X)) : Sb (A.W.eval d X) :=
  if h : w = d then h ▸ p else ⊥

omit [ExtensionKit] in
@[simp] theorem shiftCut_self {X} (p : Sb (A.W.eval d X)) :
    shiftCut d p = p := dite_eq_left rfl

def scaleGauge (A : Cloud) {w} (hw : 0 < w) :
    Gauge (radio A hw) (radio (A.scale a ha) hd) := ⟨shiftCut _⟩

theorem good_scaleGauge {w} (hw : 0 < w) (eq : w = a*d) :
    (scaleGauge ha hd A hw).Good := by
  subst w
  refine ⟨⟨⟨RawPP.Hom.id _, fun Z _ p => (cylQ ha Z p).symm, ?_⟩,fun _ => shiftCut_self _⟩,
    fun q => ⟨q,shiftCut_self _⟩, ?_⟩
  · intro X p
    change ((len A.C).sb p)/a/d = ((len A.C).sb p)/(a*d)
    ring
  · intro X r p
    change (A.scale a ha).R.SupportsSb r (d := d) (shiftCut (A := A) (a*d) p) ↔ A.R.SupportsSb r p
    rw [shiftCut_self]
    unfold Wires.Running.SupportsSb
    refine forall_congr' fun m => forall_congr' fun n => imp_congr_right fun _ => ?_
    exact eq_iff_iff.mp (congrArg₂ Eq (moveQ (A := A) ha (d := d) m p) (moveQ (A := A) ha (d := d) n p))

section

variable [Serre.Available.{0}] [Brew] {I : Type} {U : UFrame I} {P : I → Cloud}
    {q : I → ℝ} {hq : ∀ i, 0 < q i}

variable (e : A.Emb (U.brew (fun i => (P i).scale (q i) (hq i))))
    {w : I → ℝ} (hw : ∀ i, 0 < w i)

@[instance_reducible]
def shortwave : Gust (radio A hd)
    (fun i => (radio (P i) (hw i)).pull (U.passTFun (fun i => (P i).scale (q i) (hq i)) e.F i)) :=
  (echo e hd).castWith (.id _) (fun i => (scaleGauge (hq i) hd _ (hw i)).pull _)

theorem valid_shortwave (h : ∀ᶠ i in U.f, w i = q i*d) :
    (shortwave hd e hw).Valid U :=
  Gust.valid_castWith (valid_echo ..) (Gauge.good_id _)
    (h.mono fun _ hi => (good_scaleGauge _ _ _ hi).pull _)

theorem guards_shortwave (h : ∀ᶠ i in U.f, w i = q i*d)
    (hc : ∀ᶠ i in U.f, (radio (P i) (hw i)).sys.Complete)
    {r s} (he : e.Carries r (U.cls s)) (ht : ∀ᶠ i in U.f, (P i).S.Tiny (s i)) :
    (shortwave hd e hw).Guards U r s := by
  refine Gust.guards_castWith (valid_echo ..) (Gauge.good_id _)
    (h.mono fun i hi => (good_scaleGauge _ _ _ hi).pull _)
    (guards_echo _ _ ?_ he ht)
  filter_upwards [h,hc] with i hi _
  exact (good_scaleGauge _ _ (hw i) hi).complete

theorem down_range {d' : ℝ} (hd' : 0 < d') (hdd : d' ≤ d)
    {w' : I → ℝ} (hw' : ∀ i, 0 < w' i)
    (h : ∀ᶠ i in U.f, w i = q i*d)
    (h' : ∀ᶠ i in U.f, w' i = q i*d')
    {X Y : A.N} {Z : ∀ i, (P i).N}
    (f : A.W.Mat Y X)
    (g : ∀ i, (P i).W.Mat (Z i) (U.pass (fun i => (P i).scale (q i) (hq i)) i (e.F X)))
    (hh : (shortwave hd e hw).rel (A.W.coeff f d).range
      (fun i => ((P i).W.coeff (g i) (w i)).range)) :
    (shortwave hd' e hw').rel (A.W.coeff f d').range
      (fun i => ((P i).W.coeff (g i) (w' i)).range) := by
  let x := fun i => shiftCut (q i*d) ((P i).W.coeff (g i) (w i)).range
  let y := fun i => shiftCut (q i*d') ((P i).W.coeff (g i) (w' i)).range
  change e.Echoes (A.W.coeff f d).range x at hh
  change e.Echoes (A.W.coeff f d').range y
  rw [← A.W.push_range _ hdd]
  refine (U.bsub_congr_ae _ _ _ ?_).trans (hh.down e hdd)
  filter_upwards [h,h'] with i hi hi'
  change y i = ((P i).W.down (mul_le_mul_of_nonneg_left hdd (hq i).le) _).push (x i)
  dsimp [x,y]
  rw [hi,hi',shiftCut_self,shiftCut_self,(P i).W.push_range]

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
