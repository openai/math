module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Prec.Fits

/-!
# Proof of explicit description of exponential-precision germs

We use the representative calculus from `Fits` (via zones on
sheafified ultraproducts internally), and supply the chart formulas.
Use the cofinality of concentric charts (`cofinal`).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk Probe P3 P3.Spec P3.Vol

def prec (i : Disk.Index) : Precision.Index := ⟨i.u, i.free⟩

def one (S : Probe.{0}) : S.Stone where
  X _ := Unit
  fwd _ := .id _
  fwd_id _ := rfl
  fwd_comp _ _ := rfl

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} (q : B.Privacy)

abbrev lens (i : Disk.Index) : Lens (gAlphabet q) i where
  Q := gPlaza ((prec i).site S)
  R := gAlphabet (⊤ : (one _).Privacy)
  seq := ⟨Up.val, Up.mkObj, fun _ => rfl, fun _ => rfl⟩
  join := Up.arrow
  run := Up.run
  run_spec := Up.arrow_run
  join_eq _ _ := Up.arrow_eq
  id _ := rfl
  comp := Up.arrow_comp
  silent := Up.silent_arrow
  loss {U V} a := by
    change Tendsto (fun n => S.loss (a n) / n) i.u (𝓝 (((prec i).site S).loss _))
    rw [Up.loss_arrow]
    exact (prec i).tendsto _

lemma loc_iff (i) {U : ((prec i).site S).C} (p : ∀ V, (V ⟶ U) → Prop) :
    Disk.Loc (lens q i) p ↔ Probe.Loc (fun a => p _ a) := by
  constructor
  · rintro ⟨s,h,hp⟩
    exact ((mem_top _).mp h).mono fun a ha => hp _ a ha
  · exact loc_sieve _

lemma len_eq (i) (Y : ((prec i).site S).RAb) :
    (lens q i).len Y = Y.entropy :=
  site_entropy (one _) _

abbrev canvas : Canvas (gBoard q ℂ) where
  C := Vol.Entire (Ban ℂ S)
  base := ⟨Vol.Entire.base, Vol.Entire.of, fun _ => rfl, fun _ => rfl⟩
  coeff f := Vol.Entire.Hom.series f
  inj _ _ := fun _ _ h => Vol.Entire.ext h
  full X Y a := by
    constructor
    · rintro ⟨f,rfl⟩ c
      exact (gWeigh_iff q).mpr (Vol.Entire.Hom.isEntire f c)
    · intro h
      exact ⟨⟨a, fun c => (gWeigh_iff q).mp (h c)⟩, rfl⟩
  coeff_id _ _ := rfl
  coeff_add _ _ := rfl
  coeff_comp f g n :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Vol.Entire.Hom.series f i ≫ Vol.Entire.Hom.series g j) n
  shift f := Formal.center (Vol.Entire.Hom.series f)
  shift_sum f := (Vol.Entire.Hom.isEntire f).hasSum_center

open Germ

abbrev disc (d : Closed) : Germ.Disk := ⟨d.c, d.r, d.nn⟩

abbrev chart {d} (p : Ports.Disk.Chart d) : Idx :=
  ⟨⟨d.c, p.r, p.pos.le⟩, p.pos, p.k, p.kpos⟩

lemma over {d} (p : Ports.Disk.Chart d) :
    (chart p).Over (disc d) := by
  simpa [Idx.Over, disc, chart] using p.slack

lemma step {d} (p r : Ports.Disk.Chart d) :
    (chart p).Steps (chart r) ↔ Shrinks p r := by
  simp [Idx.Steps, Idx.Over, Shrinks]

lemma cofinal (d : Closed) (P : Idx) (hp : P.Over (disc d)) :
    ∃ p : Ports.Disk.Chart d, P.Steps (chart p) := by
  obtain ⟨f,hc,_,h⟩ := Charts.exists_cofinal (disc d)
  obtain ⟨n,hn⟩ := (h _ hp).exists
  specialize hc n
  generalize f n = p at hn hc
  rcases p with ⟨⟨⟨c,r,_⟩,hr,k,hk⟩,he⟩
  change c = d.c at hc
  subst c
  exact ⟨⟨r,hr,k,hk,by simpa [Idx.Over, disc] using he⟩, hn⟩

variable {i : Ports.Disk.Index} {d : Closed} {p : Ports.Disk.Chart d}
  {X Y : Vol.Entire (Ban ℂ S)} {U : ((prec i).site S).C}

abbrev raw (x : Word (canvas q) (lens q i) p X U) : Prec.Word (chart p) X U := x

lemma enter_eq (r : Ports.Disk.Chart d) (x : Word (canvas q) (lens q i) p X U) :
    raw q (enter r x) = Prec.changeChart (chart r) (raw q x) := by
  funext n j
  change _ = ((jump (chart p) (chart r) _ _ X.base ≫ Ban.π _ j).hom (x n))
  rw [jump, jCut_π, recenter_concentric (P := chart p) (Q := chart r) rfl, basePoly]
  unfold raw enter
  split
  · rw [← Complex.ofReal_pow]
    rfl
  · rw [smul_zero]
    rfl

lemma move_eq (f : X ⟶ Y) (x : Word (canvas q) (lens q i) p X U) :
    raw q (move f x) = Prec.move f (raw q x) := by
  funext n j
  change _ = (jAt (chart p) _ f ≫ Ban.π _ j).hom (x n)
  rw [jAt, Jensen.jet_π, Ban.sum_hom, RAb.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Jensen.toe
  split
  · rfl
  · rfl

lemma rate_iff (x : Word (canvas q) (lens q i) p X U) (b) :
    Rate b x ↔ Prec.Rate _ b (raw q x) := Iff.rfl

lemma rate_enter {r : Ports.Disk.Chart d} (s : Shrinks p r)
    (x : Word (canvas q) (lens q i) p X U) (h : Rate 0 x) :
    Rate 0 (enter r x) := by
  let z : ℂ := ((r.r / p.r : ℝ) : ℂ)
  have hz : ‖z‖ ≤ 1 := by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg (div_nonneg r.pos.le p.pos.le)]
    rw [div_le_one p.pos]
    exact s.1.le.trans (mul_le_of_le_one_right p.pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  rcases h with ⟨t,ht,h⟩
  refine ⟨t,ht,h.mono fun n hn j => ?_⟩
  unfold enter
  split
  · exact X.base.gauge.mono_mem
      (mul_le_of_le_one_left (Real.exp_pos _).le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))
      (X.base.gauge.scalar_mem (z^j.val) (hn _))
  · exact (X.base.ball _).zero

abbrev put (x : Word (canvas q) (lens q i) p X U) (h : Rate 0 x) :=
  Prec.put (over p) (raw q x) h

abbrev water (i) : Water (canvas q) (lens q i) where
  O d := Germ.O (prec i) (disc d)
  put := put q
  add x y hx hy := by
    refine ⟨Prec.Rate.add (x := raw q x) (y := raw q y) hx hy, ?_⟩
    exact Prec.put_add _ _ _
  natural x hx a :=
    ⟨Prec.Rate.pull (x := raw q x) hx a, Prec.put_pull _ _ _⟩
  shrink {d p r X U} x hx s := by
    refine ⟨rate_enter q s x hx, ?_⟩
    unfold put
    simp only [enter_eq]
    exact Prec.put_jump (x := raw q x) _ _ ((step p r).mpr s) hx _
  killed {d p X U} x hx := by
    refine (Prec.put_killed chart over (cofinal d) (x := raw q x) (over p) hx).trans ?_
    rw [loc_iff]
    simp only [step, rate_iff, enter_eq]
    rfl
  represents d X U y := by
    rw [loc_iff]
    exact Prec.put_represents chart over (cofinal d) y
  acts {d p X Y U} x hx f := by
    rw [loc_iff]
    apply (Prec.put_acts (over p) (x := raw q x) hx f).mono
    intro V a
    rw [← move_eq]
    exact id

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof
