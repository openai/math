module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Cantle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Tassel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Shard.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IntegralBox
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Flag periods

Arithmetic and analytic calculations on flag cycles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open Esis Plate Esis.Polar MeasureTheory
open Book Plate.Sing

section

variable {X : Type} [TopologicalSpace X] {B : Scene X}
  {D t : ℕ}

private abbrev Line (t : ℕ) := Fin (t+1) → ℝ

private lemma slice_wedge (D t : ℕ) (z : ℂ) :
    Blade.eval (List.ofFn (fun i => flagDir D t (Pi.single i 1))) (dzw t z) = D := by
  let d : Fin (t+1) → ℂ := Fin.cons D (fun _ => 1)
  rw [dzw_wedge, Blade.eval_wedge]
  convert! (Matrix.det_diagonal : (Matrix.diagonal d).det = _) using 1
  · congr 1
    ext i j
    refine Fin.cases ?_ (fun ii => ?_) i <;>
      simp [flagDir,Pi.single_apply,d,Matrix.diagonal_apply, apply_ite Complex.ofReal, mul_ite]
  · rw [Fin.prod_univ_succ]
    simp [d]

private lemma slice_integral {f : ℝ → ℂ} (hf : Continuous f) (t : ℕ) :
    (∫ x : Line t in Set.Icc 0 1, f (x 0)) = ∫ s : ℝ in 0..1, f s := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,
    volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    ⟨by simp⟩
  exact integral_comp_eval hf.aestronglyMeasurable

variable [NeZero D] {b : Book D t B} {α : B.Form} {h : Tile D → ℚ}

private lemma slice_eval (fit : Fits b α h) (M : Label D) (x : Line t) :
    Blade.eval (List.ofFn (fun i => Pi.single i 1))
      ((Room _).pull B.toStage (fun y => b.ch M (flagChart D y)) α x) =
      dust D t * D * ice (t+2) (glint M h) (horizon D (x 0)) := by
  have hp : 0 < (flagChart D x).1.im := by simp [flagChart]
  rw [← (flagChart_smooth D t x).pull_pull (b.smoothAt M hp), Stage.pull_apply, flagChart_D,
    ← Book.pull, fit.chart M _ hp]
  erw [Blade.eval_pull, List.map_ofFn, map_smul, Function.comp_def, slice_wedge, smul_eq_mul]
  rw [mul_right_comm]
  rfl

theorem stripe (fit : Fits b α h) (M : Label D) :
    boxIntegral ((Room _).pull B.toStage (b.flag M) α) =
      -↑(psalm t M h) := by
  let f s := ice (t+2) (glint M h) (horizon D s)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s =>
    (ice_analytic (by omega) (glint_sum_zero fit.zero M) (by simp)).continuousAt.comp
      (horizon_deriv s).continuousAt
  have bas : ⇑(Pi.basisFun ℝ (Fin (t+1))) = (fun i => Pi.single i 1) :=
    funext fun i => by simp
  unfold boxIntegral flag
  simp only [bas, slice_eval fit]
  rw [integral_const_mul, slice_integral hf]
  exact horizon_ice t M fit.zero

end

section
variable {X : Type} [TopologicalSpace X] {B : Scene X} {D t : ℕ}
variable (b : Book D t B) (M : Label D)

lemma flag_cont : Continuous (b.flag M ∘ Box.toReal) :=
  (b.smooth_flag M).continuous.comp Box.continuous_toReal

private lemma increment {m : ℕ} (v : Box m) (i : Fin m) :
    Box.toReal (Function.update v i 1) = Box.toReal (Function.update v i 0) + Pi.single i 1 := by
  funext k
  by_cases h : k = i <;> simp [Box.toReal,h]

lemma flag_cycle : (Ch X).Cycle (cube (flag_cont b M)) := by
  apply Rolled.cycle _ _
  intro i v
  rw [Function.comp_apply,increment]
  exact b.periodic_flag M i _

def pennon : (Ch X).H := (Ch X).cl _ (flag_cycle b M)

end

open BSD.Common Edge Garden SmoothPage
open scoped BSD.Common.Analytic unitInterval

section

open UpperHalfPlane

def band (D : ℕ) (s : ℝ) : ℍ := ⟨horizon D s,by simp⟩

private lemma band_cont (D : ℕ) : Continuous (band D) := by
  rw [continuous_induced_rng]
  exact continuous_iff_continuousAt.mpr fun s => (horizon_deriv s).continuousAt

variable {D : ℕ} [NeZero D] {b : ℚ →+* ℂ}

private lemma Cantle.spin {γ : I → (QP.gm ℚ).space.pt b} (hg : Continuous γ)
    (he : γ 1 = γ 0) (hc : (Ch _).Cycle (edge hg))
    {F : ℍ → ℂ} {x : ℚ} (h : Cantle D F x)
    (e : ∀ s, (γ s).toMul.val = F (band D s)) :
    (bEval _ ℤ ((QP.gmMark b).winding ℤ) ((Ch _).cl _ hc) : ℚ) = x := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, x = n := ⟨_,h.choose_spec.1⟩
  obtain ⟨f,hf,ef,df⟩ := h.log
  congr 1
  let p : Path (γ 0) (γ 0) := ⟨⟨γ,hg⟩,rfl,he⟩
  refine Eq.trans ?_ ((QP.evalLoop_gm_winding (A:=ℤ) p (fun s => f (band D s))
    (hf.comp ((band_cont D).comp continuous_subtype_val))
    (fun s => ((e s).trans (ef _)).symm) n ?_).trans Int.cast_id)
  · obtain ⟨u,hu,eu⟩ := exists_bQ_cl ((QP.gmMark b).winding ℤ)
    rw [← eu,bEval_bQ_cl,bQ,DG.Hom.H_cl]
    exact (evalLoop_cl_q p u hu).symm
  · rw [df, Rat.cast_intCast,mul_comm]
    · rfl
    · simp [band,horizon]

open BSD.Modular GF Ell.Tate in
private lemma cantle_theta {P : Tile D} {c : ℕ} (hc : c.Coprime 6) (hP : c • P ≠ 0) :
    Cantle D (fun τ => thetaAt c τ (mark D P)) (cake 0 c (P 0)) := by
  have e τ : Y.per (τ:ℍ) (Ell.loc P τ) = mark D P := Y.Wave.per_loc _ _
  have ht : c • mark D P ≠ 0 := by
    rw [← map_nsmul,← (mark D).map_zero]
    exact (mark_injective D).ne hP
  convert cantle_tinsel hc hP using 1
  ext τ
  simpa only [e] using thetaAt_tinsel τ hc (Ell.loc P τ) (by rwa [e])

end

/-! Now over a shard and one marking. -/

attribute [local instance] kiteFact
variable {p : Nat.Primes} {s : Stair p} {g : Smoother s}
variable (r : Shard g) (M : Label (s.D 0)) (j : ℕ)

abbrev Slots :=
  Tray (s.base j) (display M (r.P 0) 0) × Tray (s.base j) (display M (r.P 0) 1)

variable {r M j}

def ticket (i : Slots r M j) : Tile (s.D j) := ![i.1.val,i.2.val]

lemma ticket_down (i : Slots r M j) : redTile (s.base j) (ticket i) = display M (r.P 0) := by
  funext k; fin_cases k
  · exact i.1.property
  · exact i.2.property

def badge (i : Slots r M j) : Tor := mark _ (ticket i)

lemma badge_mul (i : Slots r M j) : p.val^j • badge i = spot M (r.P 0) :=
  r.mark_high _ _ _ (ticket_down i)

lemma badge_injective : Function.Injective (badge (r:=r) (M:=M) (j:=j)) := by
  intro i k h
  have ht : ticket i = ticket k := mark_injective _ h
  exact Prod.ext (Subtype.ext (congrFun ht 0)) (Subtype.ext (congrFun ht 1))

lemma badge_surjective (x : Tor) (h : p.val^j • x = spot M (r.P 0)) :
    ∃ i : Slots r M j, badge i = x := by
  obtain ⟨v,hv,hv'⟩ := stair_lift (Nat.zero_le j) (display M (r.P 0)) x h
  let i : Slots r M j :=
    (⟨v 0,congrFun hv' 0⟩,⟨v 1,congrFun hv' 1⟩)
  have h : ticket i = v := by funext k; fin_cases k <;> rfl
  exact ⟨i, by rw [badge,h,hv]⟩

def rollMore (w y : ZMod (s.D 0)) (n : ℕ) (x : Tray (s.base j) w) :
    Equiv.Perm (Tray (s.base j) y) :=
  slide _ (n * s.D 0 * x.val) (by rw [map_mul, map_mul, map_natCast, map_natCast]; simp)

def extra (i : Slots r M j) (n : ℕ) : Slots r M j :=
  (i.1, rollMore _ _ n i.1 i.2)

lemma extra_y (i : Slots r M j) (n : ℕ) :
    (extra i n).2.val = i.2.val + n * s.D 0 * i.1.val := rfl

lemma extra_pow (i : Slots r M j) : extra i (p.val^j) = i := by
  have e : p.val^j * s.D 0 = s.D j := by
    rw [mul_comm]
    exact (s.gap (Nat.zero_le j)).symm
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [extra_y, ← Nat.cast_mul, e]
  simp

variable (t : ℕ) (b : ℚ →+* ℂ)
variable (i : Slots r M j)

private abbrev chart (D : ℕ) {t : ℕ} (v : Box (t+1)) := flagChart D v.toReal

private def plane (v : Box (t+1)) : (r.veil j t).space.pt b :=
  r.veilPt j b M (chart (s.D 0) v).1 (positions (chart (s.D 0) v).2) _ (badge_mul i)

private lemma plane_cont : Continuous (plane t b i) := by
  have hc : Continuous (chart (t:=t) (s.D 0)) :=
    (flagChart_smooth _ _).continuous.comp Box.continuous_toReal
  refine continuous_iff_continuousAt.mpr fun v =>
    (r.continuousAt_veilPt _ b M (flagChart_high _ v.toReal) _ _ (badge_mul i)).comp
      (f:=fun v => ((chart (s.D 0) v).1,positions (chart (s.D 0) v).2))
      (hc.fst.prodMk (continuous_positions.comp hc.snd)).continuousAt

private lemma plane_roll : Rolled (plane t b i ∘ Box.ins 0 1) := by
  intro k v
  simp only [Function.comp_apply, plane, chart, Box.ins_update]
  rw [increment, Fin.succAbove_zero, flagChart_lateral]
  simp [addL]

private lemma plane_lift (v) :
    (r.drape j t).hom.app b (plane t b i v) = (book (s.D 0) t b).flag M v.toReal := by
  rw [flag,book_ch]
  exact r.drape_veilPt _ _ _ (flagChart_high _ _) _ _ (badge_mul i)

private lemma plane_bij :
    Set.BijOn (fun i : Slots r M j => plane t b i 0) Set.univ
      ((r.drape j t).hom.app b ⁻¹' {(book (s.D 0) t b).flag M (Box.toReal 0)}) := by
  refine ⟨fun i _ => plane_lift t b i _, ?_, ?_⟩
  · exact fun i _ k _ h => badge_injective <|
      r.inj_veilPt _ b M (flagChart_high _ _) _ _ _ (badge_mul i) (badge_mul k) h
  · intro q h
    rw [flag,book_ch] at h
    obtain ⟨x,hx,e⟩ := (r.fiber_veilPt _ b M (flagChart_high _ _) _ q).mp h
    obtain ⟨i,rfl⟩ := badge_surjective x hx
    exact ⟨i,trivial,e⟩

private def deck (x : ℝ) : (r.visor 0 j).space.pt b :=
  shadePt b M (horizon (s.D 0) x) _ (badge_mul i)

private def slope : Whorl ((r.velvet j t).hom.app b) t where
  lift := plane t b i
  cont := plane_cont t b i
  strand := (r.disc (Nat.zero_le j)).hom.app b ∘ deck b i
  strand_cont := ((r.disc (Nat.zero_le j)).hom.continuous_app b).comp
    (continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_shadePt b M (by simp) _ (badge_mul i)).comp (horizon_deriv x).continuousAt)
  pull v := by
    rw [Shard.velvet,QP.comp_hom,Sch.comp_app,plane,r.hem_veilPt _ _ _ (flagChart_high _ _)]
    rfl
  roll := plane_roll t b i

private lemma shade (x : ℝ) (m : Label (s.D j))
    (hm : redLabel (s.base j) m = M) (hi : display m (r.P j) = ticket i) :
    deck b i x =
      (r.across (Nat.zero_le j)).hom.app b (rootPt b m (horizon (s.D 0) x)) := by
  symm
  apply (r.across_rootPt_iff _ b m M hm (by simp) _ (badge_mul i)).mpr
  rw [badge,← hi]; rfl

open Matrix in
private lemma display_shift (n : ℕ) (m : Label (s.D j)) (hi : display m (r.P j) = ticket i) :
    display (tag ((up (n*s.D 0))⁻¹) m) (r.P j) = ticket (extra i n) := by
  rw [tag,map_inv,map_inv,inv_inv,display_mul,hi]
  funext k
  fin_cases k <;>
    simp [display, up, vecMul, dotProduct, Fin.sum_univ_two, ticket, extra_y]
  · rfl
  · ring

private lemma slope_shift (n : ℕ) (x : ℝ) :
    (slope t b i).strand (x+n) = (slope t b (extra i n)).strand x := by
  obtain ⟨m,hm,hi⟩ := r.lift (Nat.zero_le j) M (ticket i) (ticket_down i)
  let γ := (up (n*s.D 0))⁻¹
  have hred : red (s.D 0) γ = 1 := by
    rw [show γ = _ from rfl,map_inv,inv_eq_one]
    ext k l
    fin_cases k <;> fin_cases l <;> simp [up]
  have hm' : redLabel (s.base j) (tag γ m) = M := by
    rw [redLabel_tag,tag,hred,hm]
    simp
  apply congrArg ((r.disc (Nat.zero_le j)).hom.app b)
  rw [shade b i _ m hm hi, shade b _ _ _ hm' (display_shift i n m hi),
      ← rootPt_switch b γ m (by simp),
      show mz γ (horizon (s.D 0) (x+n)) = horizon (s.D 0) x by simp [γ,inv_up,mz_up,horizon]; ring]

private def azimuth (k : Fin t) (u : I) (l : Fin t) : Row ℝ :=
  ![0, if l = k then u else 0]

private def rose (k : Fin t) (l : Fin t) : Row ℤ :=
  ![0, if l = k then 1 else 0]

private lemma slope_axis (k : Fin t) (u : I) :
    (slope t b i).lift (Box.ins 0 1 (Pi.single k u)) =
      r.veilPt j b M (horizon (s.D 0) 1) (fun l => proj (azimuth t k u l)) _ (badge_mul i) := by
  have q : chart (s.D 0) (Box.ins 0 1 (Pi.single k u)) =
      (horizon (s.D 0) 1, 0, fun l => if l = k then (u:ℝ) else 0) := by
    rw [chart,flagChart,Box.toReal_ins]
    simp [Box.toReal,Pi.single_apply,horizon,apply_ite Subtype.val]
  change plane _ _ _ _ = _
  rw [plane,q]; rfl

private lemma slope_marked {β}
    (read : ∀ k, r.LoopRead j t b k (β k)) : (slope t b i).Marked β i.1.val.val := by
  intro l k
  have hc : Continuous (azimuth t k) := by
    refine continuous_pi fun m => continuous_pi fun z => ?_
    fin_cases z <;> by_cases h : m = k <;> simp [azimuth,h] <;> fun_prop
  have hr m : azimuth t k 1 m = azimuth t k 0 m + rowCast ℝ (rose t k m) := by
    funext z
    fin_cases z <;> by_cases h : m = k <;> simp [azimuth,rose,h]
  refine (read l M _ (by simp) _ (ticket_down i) _ hc _ hr _
    (slope_axis t b i k) _ _).trans ?_
  by_cases h : l=k <;> simp [h,box,tile,rose,redTile,ticket]

variable {t b}

lemma film_savor (M : Label (s.D 0)) {d} (h : r.Film j t b d) :
    Savor p.val j (-cake t g.c (display M (r.P 0) 0))
      (bEval _ _ d (pennon (book (s.D 0) t b) M)) := by
  obtain ⟨β,hβ,read,rfl⟩ := h
  have e : s.D j = s.D 0 * p.val^j := s.gap (Nat.zero_le j)
  refine savor_of_winding j t e (s.base j) _ g.c g.coprime_p.symm (g.coprime j) _ ?_
  refine castCup_eval _ _ _ (flag_cycle _ _) (QP.gmMark b).deg_winding hβ
    (pow_pos p.property.pos j) (card_tray e _ _)
    (fun (w : Tray (s.base j) (display M (r.P 0) 0)) => w.val.val) (fun w => cake 0 g.c w.val)
    (slope t b) (plane_lift t b) (plane_bij t b)
    (fun i => slope_marked t b i read) ?_ ?_
  · intro w
    exact ⟨rollMore _ _ 1 w, fun y s' => by
      simpa only [Nat.cast_one,extra] using slope_shift t b (w,y) 1 s'⟩
  intro i
  have he : (slope t b i).strand (p.val^j:ℕ) = (slope t b i).strand 0 := by
    simpa only [zero_add,extra_pow] using slope_shift t b i (p.val^j) 0
  have hne : g.c • ticket i ≠ 0 := by
    obtain ⟨m,-,hi⟩ := r.lift (Nat.zero_le j) M (ticket i) (ticket_down i)
    rw [← hi, ← map_nsmul, ← (display m).map_zero]
    exact (display m).injective.ne (r.c_ne_zero j)
  rw [Nat.cast_pow] at he
  refine ⟨by rw [DG.Cycle,d_edge]; simp [he],
    Cantle.spin _ (by simp [he]) _ (cantle_theta g.coprime6 hne) ?_⟩
  intro x
  have hz : horizon (s.D 0) (0 + ↑(p.val^j : ℕ)*(x:ℝ)) = (band (s.D j) x : ℂ) := by
    rw [e]; simp [band,horizon]; ring
  rw [← hz]
  exact shadeUnit_pt _ g.coprime6 (r.c_ne_zero 0) b M (by simp) _ (badge_mul i)

lemma pennon_eval (M : Label (s.D 0))
    (a : Betti ((vine (s.D 0) t).space.pt b) ℤ_[p.val])
    (h : ∀ n, ∃ j, ∃ h : n ≤ j, ∃ d, r.Film j t b d ∧
      bCoeff _ (PadicInt.toZModPow n).toAddMonoidHom a =
        bCoeff _ (ZMod.castHom (pow_dvd_pow p.val h) _).toAddMonoidHom d) :
    (bEval _ _ a (pennon (book (s.D 0) t b) M) : ℚ_[p.val]) =
      ((-cake t g.c (display M (r.P 0) 0) : ℚ) : ℚ_[p.val]) := by
  refine savor_detect _ _ (fun n => ?_)
  obtain ⟨j,hn,d,hd,e⟩ := h n
  refine ⟨j,hn,_,film_savor M hd,?_⟩
  have he := congrArg (fun c => bEval _ _ c (pennon (book (s.D 0) t b) M)) e
  rw [bEval_bCoeff,bEval_bCoeff] at he
  exact he


lemma pennon_wind {D c : ℕ} [Tall D] {P : Tile D} (hc : c.Coprime 6) (hp : c • P ≠ 0)
    (b : ℚ →+* ℂ) (M : Label D) :
    (bEval _ ℤ (bPull ((unit c P).hom.continuous_app b) _ ((QP.gmMark b).winding ℤ))
      (pennon (book D 0 b) M) : ℚ) = cake 0 c (display M P 0) := by
  let A := book D 0 b
  let u := (unit c P).hom.app b
  have hu : Continuous u := (unit c P).hom.continuous_app b
  let γ (s : I) := u (A.flag M (fun _ => s.val))
  have hg : Continuous γ := hu.comp ((A.smooth_flag M).continuous.comp
    (continuous_pi (fun _ => continuous_subtype_val)))
  have he : γ 1 = γ 0 := by
    apply congrArg u
    convert! A.periodic_flag M 0 (fun _ => (0 : I).val) using 2
    ext i; fin_cases i; simp
  have cc : (Ch _).Cycle (edge hg) := by rw [DG.Cycle,d_edge,he,sub_self]
  have eq : (push hu).H (pennon (book D 0 b) M) = (Ch _).cl _ cc := by
    rw [pennon,DG.Hom.H_cl]
    apply DG.cl_congr
    rw [push_cube]
    apply cube_congr
    intro x
    exact congrArg (u ∘ A.flag M) (funext (fun k => by fin_cases k; rfl))
  have hn : c • display M P ≠ 0 := by
    rw [← map_nsmul, ← (display M).map_zero]
    exact (display M).injective.ne hp
  rw [bEval_bPull,eq]
  refine Cantle.spin hg he cc (cantle_theta hc hn) ?_
  intro s
  have em : A.flag M (fun _ => s.val) = rootPt b M (band D s) := by
    rw [flag,rootPt,book_ch]
    congr 1
    ext k; exact Fin.elim0 k
  dsimp only [γ]
  rw [em]
  exact unit_rootPt hc hp b M (band D s).im_pos

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment
