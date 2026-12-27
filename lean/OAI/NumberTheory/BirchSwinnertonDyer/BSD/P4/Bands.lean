module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WalkData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Concrete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Leg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shallows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut

/-!
# Scalar thin and thick leg rules

Implementation for Contact. Work on tiles with constant leg bands
on both axes. The thin or thick hypothesis gives exactly the
corresponding hypothesis in terms of winding and frequency on such
tiles, and then the roof-ring divisibility or joint legs coverage
applies via the edge kit.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

open Patch Space _root_.MeasureTheory MeasureTheory Filter

namespace Bands

variable {a b c d : ℝ} {s : Set (PhasePair p)} {J H : Finset ℤ}
variable {E : Cut Seam} {k l : ℕ}

private lemma bound {f t : ℝ} (x : f ∈ Set.Ico a b) (y : f+t ∈ Set.Ico c d) :
    |t| ≤ max (b-c) (d-a) :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans (by linarith [x.2,y.1]),
    le_trans (by linarith [x.1,y.2]) (le_max_right ..)⟩

lemma thin_compact (h : Leg.Thin E a b c d) (hab : a < b) : E.val.Compact := by
  have ha : a ∈ Set.Ico a b := ⟨le_rfl,hab⟩
  exact ⟨_,fun z nz => bound ha (h _ ha z ((E.2 z).lt_of_ne nz.symm)).2⟩

lemma thick_compact (h : Leg.Thick E a b c d k l) :
    ∃ F : Cut Seam, F ≤ E ∧ F.val.Compact ∧ Leg.Thick F a b c d k l := by
  let L := max (b-c) (d-a)
  refine ⟨⟨_,Seam.cut_nonneg E.2 L⟩,Seam.cut_le E.2 _,Seam.cut_compact ..,?_⟩
  exact fun f x z y => (h _ x _ y).trans (E.val.cut_eq (bound x y)).ge

structure Sheet (a b c d : ℝ) (s : Set (PhasePair p)) (J H : Finset ℤ) : Prop where
  m : MeasurableSet s
  x : ∀ z ∈ s, freqs p a b z.1 = J
  y : ∀ z ∈ s, freqs p c d z.2 = H

lemma tiles_sheet (p) (a b c d) :
    ∀ᶠ s : Set (PhasePair p) in tiles Set.univ, ∃ J H, Sheet a b c d s J H := by
  filter_upwards [tiles_basic Set.univ,
    tiles_simple Set.univ ((freqs p a b).comp _ measurable_fst),
    tiles_simple Set.univ ((freqs p c d).comp _ measurable_snd)] with s b x y
  obtain ⟨z,m⟩ := b.2.1
  exact ⟨_,_,b.1, fun _ e => x e m, fun _ e => y e m⟩

variable {z : PhasePair p} {w : WeilGroup p} {i j : ℤ}

private lemma bridge :
    freqVal z.1 j + (Phase.label z w).t = freqVal z.2 (j+w.deg) := by
  rw [Phase.label_t]; unfold freqVal; push_cast; ring

lemma Sheet.floor (t : Sheet a b c d s J H) (m : z ∈ s) (mj : j ∈ J) :
    freqVal z.1 j ∈ Set.Ico a b := by rw [← mem_freqs, t.x _ m]; exact mj

lemma Sheet.top (t : Sheet a b c d s J H) (m : z ∈ s) :
    freqVal z.1 j + (Phase.label z w).t ∈ Set.Ico c d ↔ j + w.deg ∈ H := by
  rw [bridge, ← mem_freqs, t.y _ m]

abbrev pack (p) (J : Finset ℤ) := ∏ j ∈ J, AInf.xi p j

lemma Sheet.thin (t : Sheet a b c d s J H) (h : Leg.Thin E a b c d) (hc : E.val.Compact) (k : ℕ) :
    (E.val.roof hc s).x (pack p J ^ k) ∣ (E.val.roof hc s).y (pack p H ^ k) := by
  rw [map_pow,map_pow]
  apply pow_dvd_pow_of_dvd
  rw [pack,map_prod,pack,map_prod]
  apply EdgeProfile.leg_dvd
  intro i mi j mj
  have pp : 0 ≤ (p : ℝ)^j := (zpow_pos (by exact_mod_cast p.2.pos) j).le
  constructor
  · rw [EdgeProfile.height_le]
    intro w _
    apply E.val.roof_le hc pp
    intro z m
    rcases le_or_gt (E.val.density z w) 0 with l|l
    · exact l.trans pp
    have x := (h _ (t.floor m mj) _ ((Seam.density_pos ..).mp l)).1
    rw [exp_freqVal, le_div_iff₀' (Real.exp_pos _)] at x
    exact x
  · obtain ⟨z,m,w,rfl,pos⟩ := (E.val.mem_roof_degrees hc).mp mi
    exact (t.top m).mp (h _ (t.floor m mj) _ ((Seam.density_pos ..).mp pos)).2

lemma Sheet.thick (t : Sheet a b c d s J H) (h : Leg.Thick E a b c d k l) (m : z ∈ s) :
    LegsCover E J H (k+l-1) z := by
  intro j mj i mi w e
  rcases Nat.eq_zero_or_pos (k+l) with ht|ht
  · simpa [ht,Seam.density] using mul_nonneg (Real.exp_nonneg z.1.time) (E.2 (Phase.label z w))
  have x := h _ (t.floor m mj) (Phase.label z w) ((t.top m).mpr (by simpa [e]))
  rw [exp_freqVal, ← mul_div_assoc, div_le_iff₀' (Real.exp_pos _)] at x
  rw [Nat.cast_sub ht, Nat.cast_one, Nat.cast_add]
  exact x

abbrev leg (p) (n : ℕ) (a b : ℝ) (k : ℕ) : PhInt p n :=
  Leg.xiA p n (k • Leg.band a b)

variable {n : ℕ}

lemma leg_eq (hab : a ≤ b) {θ : Phase p} (ht : freqs p a b θ = J) :
    leg p n a b k θ = PhInt.const n (pack p J ^ k) θ := by
  change WInt.map p n ((k • Leg.band a b).xi p θ) = WInt.map p n _
  rw [Leg.xi_nsmul _ (Leg.band_nonneg.mpr hab), SimpleFunc.pow_apply, Leg.xi_band _ hab, ← ht]
  rfl

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {Y : Space C T} {x y : PhInt p n →+* Map Y Y} {edge : Cut Seam → Cut T}
variable (O : EdgeOps edge x y) {wx wy : NNReal → Cut T}

lemma thin_ops (hab : a ≤ b) (hcd : c ≤ d) (t : Sheet a b c d s J H)
    {h : EdgeProfile p} (e : Eligible edge Y h s)
    {r : h.R} (hr : h.y (pack p H ^ k) = h.x (pack p J ^ k) * r) :
    O.proj s * y (leg p n c d k) = x (leg p n a b k) * O.act e r := by
  rw [O.proj_y_congr (fun _ m => leg_eq hcd (t.y _ m)),
    ← O.act_y e, hr, map_mul, O.act_x,
    ← O.proj_x_congr (fun _ m => leg_eq hab (t.x _ m)),
    (O.commute_proj_x ..).eq, mul_assoc, O.proj_mul_act]

lemma thick_ops (r : O.Rules wx wy) (hab : a ≤ b) (hcd : c ≤ d)
    (h : Leg.Thick E a b c d k l) (hc : E.val.Compact) (v) :
    ∃ vx vy, Y.shift (edge E) v = x (leg p n a b k) vx + y (leg p n c d l) vy := by
  rw [← Map.one_apply (Y.shift (edge E) v), ← O.proj.univ]
  refine event_glue O.proj .univ
    (fun f => ∃ vx vy, f (Y.shift (edge E) v) = x (leg p n a b k) vx + y (leg p n c d l) vy)
    ⟨0,0,by simp⟩ ?_ ?_
  · rintro _ _ ⟨a,b,e⟩ ⟨c,d,e'⟩
    exact ⟨a+c,b+d, by rw [Map.add_apply,e,e',map_add,map_add,add_add_add_comm]⟩
  filter_upwards [tiles_sheet p a b c d] with s hs
  obtain ⟨J,H,t⟩ := hs
  obtain ⟨u,w,e⟩ := r.legs E hc J H (k+l-1) k l (by omega) t.m
    (Eventually.of_forall fun _ m => t.thick h m) v
  rw [← map_pow,← map_pow, ← map_pow, ← map_pow] at e
  refine ⟨O.proj s u,O.proj s w,?_⟩
  conv_lhs => rw [← O.proj.mul_self s, Map.mul_apply,e,map_add]
  rw [← Map.mul_apply,← Map.mul_apply,
    ← O.proj_x_congr (fun _ m => leg_eq hab (t.x _ m)),
    ← O.proj_y_congr (fun _ m => leg_eq hcd (t.y _ m)),
    (O.commute_proj_x ..).eq,(O.commute_proj_y ..).eq]
  rfl

end Bands

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

namespace Sense

universe u
open Bands Limits

private lemma act_eq (lx : QSlot.Live S.mat [S.unet.c x] ps)
    (r : Obj S.P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
    (a) :
    testNat (S.pondAct x lx a) r = (testWAct (S.phaseActs.act x) r).atSlot
      (test_isSlot S.mat r ps) (test_nil _ (lx _ List.mem_cons_self)).complete a :=
  (testWAct_atSlot (S.phaseActs.act x) _ lx a).symm

lemma Wade.thin_impl (w : S.Wade x y E ps) (hne : x ≠ y)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : Leg.Thin E a b c d) (k : ℕ) :
    S.pondAct x w.left (leg p S.n a b k) ∣ S.pondAct y w.right (leg p S.n c d k) := by
  rcases hab.eq_or_lt with rfl|hlt
  · have e : leg p S.n a a k = 1 := by simp [leg]
    rw [e,map_one]
    exact one_dvd _
  have hc := thin_compact h hlt
  rw [← one_mul (S.pondAct y w.right _), ← (S.pondPair hne w.live).univ]
  refine event_glue _ .univ (fun f => S.pondAct x w.left (leg p S.n a b k) ∣
    f * S.pondAct y w.right (leg p S.n c d k)) (by simp)
    (fun _ _ x y => by rw [add_mul]; exact dvd_add x y) ?_
  filter_upwards [tiles_sheet p a b c d] with s hs
  obtain ⟨J,H,t⟩ := hs
  obtain ⟨r,hr⟩ := t.thin h hc k
  let K : S.phaseActs.EdgeSystem.{0} hne := R.edgeSystem 0 p S.n S.B hne
  obtain ⟨f,hf⟩ := K.act_exists w.live t.m hc w.seam (E.val.covers_roof hc s) r
  refine ⟨f,testNat_ext fun r' => ?_⟩
  let r := Obj.eval r'
  have hp : testNat (S.pondPair hne w.live s) r = _ := (K.proj_eq r w.live s).symm
  rw [End.mul_def,End.mul_def,testNat_comp,testNat_comp,act_eq,act_eq,hp,← hf]
  exact thin_ops _ hab hcd t _ hr

lemma thick_impl (hne : x ≠ y)
    (lx : QSlot.Live S.mat [S.unet.c x] ps) (ly : QSlot.Live S.mat [S.unet.c y] ps)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {k l : ℕ} (h : Leg.Thick E a b c d k l)
    (r : Obj S.P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
    (v : test (S.pond ps) r) :
    ∃ vx vy, (test (S.pond ps) r).shift (seamCut x y E) v =
      testNat (S.pondAct x lx (leg p S.n a b k)) r vx +
      testNat (S.pondAct y ly (leg p S.n c d l)) r vy := by
  obtain ⟨F,le,hc,hF⟩ := thick_compact h
  obtain ⟨G,e⟩ := exists_add_of_le le
  have plus : (seamCut x y (F+G) : Cut (SBase p I)) = seamCut x y F + seamCut x y G :=
    Subtype.ext (Twist.pair_add ..)
  rw [e,plus,shift_add,Map.mul_apply,act_eq,act_eq]
  let K : S.phaseActs.EdgeSystem.{u} hne := R.edgeSystem 0 p S.n S.B hne
  exact thick_ops _ ((K.kit r).rules (test_isSlot S.mat r ps)
    (test_nil _ (lx _ List.mem_cons_self)) (test_nil _ (ly _ List.mem_cons_self)))
    hab hcd hF hc _

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
