module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Music
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.WltAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoAPI

/-! Cohomological inputs for the upper bound. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

theorem low (v : (spec k).Inv p) (hf : Chart d f) (aff : IsAffine X.scm)
    (hA : Music p A) :
    (K! f A).GE d := by
  exact k_ge v hf aff hA.adic hA.lisse hA.single

theorem pulse_K [Algebra ℚ_[p] ℂ] (v : (spec k).Inv p) (hf : Compact f)
    (hA : Adic p A)
    {F : Type} [Field F] [Finite F] (r : spec F ⟶ spec k) :
    pulse p (K! f A) r = volume (pulse p A) f r := by
  have key : chi p (pb r (km f (𝟙 A))) =
      ∑ᶠ s : Samples f r, chi p (pb s.1 (𝟙 A)) := by
    exact trace_fiber v hf hA (deg_id _) r
  have := hf.ft.finite_samples r
  simp only [km_id,pb_id] at key
  rw [pulse,key,map_finsum]
  · rfl
  · exact Set.toFinite _

end BSD.Moon.Weights

end

/-! Two weight applications of WLT.

1. Burn-marked chart: trace discrepancy controls middle eigenvalues.
2. High eigenvalues controlled by a smaller chart.
-/

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

variable {I : Type} [Fintype I] {i : I} {s : I → X.Sec} {v : (spec k).Inv p}

/-- The WLT configuration. -/
structure Rip (v : (spec k).Inv p) (f : X ⟶ spec k) (A : Box X)
    (s : I → X.Sec) (i : I) (L : Type) [Field L] [Finite L] where
  r : spec L ⟶ spec k
  Y : Land
  g : Y ⟶ spec L
  j : Y ⟶ X
  a : I → L
  b : L
  coeff : a i = 1
  aff : IsAffine Y.scm
  frame : Frame g (fun k : {k // k ≠ i} => j.res (s k))
  cut : ∀ (S : Land) (t : S ⟶ spec L), Set.BijOn (· ≫ j)
    {y | y ≫ g = t}
    {x | x ≫ f = t ≫ r ∧ t.resSpec b + ∑ k, t.resSpec (a k) * x.res (s k) = 0}
  V : Box (spec L)
  adic : Adic p V
  single : V.Single (Fintype.card I)
  u : twist (v.pull r) (-1) (K! g (pull j A)) ⟶ pull r (K! f A)
  t : pull r (K! f A) ⟶ V
  c : V ⟶ twist (v.pull r) (-1) (K! g (pull j A))
  du : Deg 2 u
  dt : Deg 0 t
  dc : Deg (-1) c
  les : LES u t c

theorem rip (v : (spec k).Inv p) (i : I)
    (hf : Frame f s) (aff : IsAffine X.scm) (hA : Music p A) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), Nonempty (Rip v f A s i L) := by
  obtain ⟨L,_,_,r,Y,g,j,a,b,hc,-,hy,hg,cut,V,u,t,c,ad,si,du,dt,dc,les⟩ :=
    wlt v i hf aff hA.adic hA.lisse hA.single
  exact ⟨L,_,_,⟨r,Y,g,j,a,b,hc,hy,hg,cut,V,ad,si,u,t,c,du,dt,dc,les⟩⟩

namespace Rip

variable {L : Type} [Field L] [Finite L]
variable (D : Rip v f A s i L) (h : Music p A)

lemma level : Chart (Fintype.card I - 1) D.g := by
  classical
  simpa [Nat.card_eq_fintype_card] using D.frame.chart

include h
lemma piece : Adic p (K! D.g (pull D.j A)) :=
  (h.adic.pull D.j).K (v.pull D.r) D.frame.compact

abbrev pit :=
  twist (v.pull D.r) (-1) (K! D.g (pull D.j A))

lemma pit_cofin (x : (spec L).Pt) : Cofin p (D.pit.stalk x).H :=
  (cofin_Tate _ _ _).tensor ((D.piece h).cofin x)

variable [Algebra ℚ_[p] ℂ] {l w : ℤ} {z : ℂ}

lemma split (hz : Song p (pull D.r (K! f A)) l z) :
    Song p D.pit (l-2) z ∨ Song p D.V l z := by
  simpa using hz.either (D.pit_cofin h _) D.du D.dt D.les.middle

lemma echo (hf : Frame f s) {F : Type} [Field F] [Finite F]
    (r : spec F ⟶ spec L) :
    pulse p D.V r =
      volume (pulse p A) f (r ≫ D.r) -
        Nat.card F * volume (pulse p (pull D.j A)) D.g r := by
  let x := pt F
  have e : chi p (𝟙 (pull r (pull D.r (K! f A)))) =
      chi p (𝟙 (pull r D.pit)) + chi p (𝟙 (pull r D.V)) :=
    (D.les.pb D.du D.dt D.dc r).chi (x:=x) (D.pit_cofin h (r x))
      ((((h.adic.K v hf.compact).pull D.r).pull r).cofin x)
      ((D.adic.pull r).cofin x)
      (D.du.pb r) (D.dt.pb r) (D.dc.pb r)
      even_two (by decide) (by decide) (by simp) (by simp) (by simp)
  rw [pit,pull_twist,chi_twist_id _ _ (((D.piece h).pull r).primary x),neg_neg,zpow_one] at e
  rw [← pulse_K v hf.compact h.adic,
    ← pulse_K (v.pull D.r) D.frame.compact (h.adic.pull D.j)]
  simp only [pulse,pull_comp,e,map_add,map_mul,map_natCast,add_sub_cancel_left]

lemma center
    (hz : Song p (pull D.r (K! f A)) (Fintype.card I) z) :
    Song p D.V (Fintype.card I) z := by
  refine (D.split h hz).resolve_left fun hp => ?_
  apply (hp.detwist ((D.piece h).primary _)).active
  apply (low (v.pull D.r) D.level D.aff (h.pull D.j)).vanishes (by omega)

lemma high (hl : l ≠ Fintype.card I)
    (hz : Song p (K! f A) l z)
    (hb : ∀ z', Song p (K! D.g (pull D.j A)) (l-2) z' →
      ‖z'‖ ^ 2 ≤ (Nat.card L : ℝ) ^ (w + (l - 2))) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w + l) := by
  apply hz.bound_over D.r
  intro z' hz'
  rcases D.split h hz' with hp|hv
  · apply hp.bound_twist ((D.piece h).primary _)
    rwa [show w + l + 2 * (-1) = w + (l - 2) by omega]
  · exact (hv.active (D.single.vanishes hl _)).elim

end Rip

variable [Algebra ℚ_[p] ℂ] {z : ℂ} {w : ℤ}

/-- Burn controls middle eigenvalues, at unit constant (even if
energy estimates have a fixed-field-uniform constant loss). -/
theorem burn_bound (v : (spec k).Inv p) {r : ℕ} {M : ℝ}
    (hf : Frame f s) (aff : IsAffine X.scm) (h : Music p A)
    (hb : Burn d f i s (pulse p A) w r M)
    (hz : Song p (K! f A) (Fintype.card I) z) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ slope d w r := by
  obtain ⟨L,_,_,⟨D⟩⟩ := rip v i hf aff h
  apply hz.bound_over D.r
  intro z' hz'
  apply (D.center h hz').bound_trace (D.adic.cofin _) (D.single _) (M^r)
  intro F _ _ u
  change ‖pulse p D.V u‖ ^ 2 ≤ _
  rw [D.echo h hf]
  exact hb.bound hf D.r D.g D.j D.a D.b D.coeff D.cut (pulse_pull D.j) u

end BSD.Moon.Weights

end

/-! Upper bound on charts.

Start with the punctured line (middle eigenvalue 1). Multiply by
X repeatedly. Control the energy and hence the eigenvalues by WLT.
-/

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

variable [Algebra ℚ_[p] ℂ] {w : ℤ} {R M : ℝ} {z : ℂ}

/-- A frame marked with a pivot, middle eigenvalue, and energy bound. -/
def Beat (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (k : Type) [Field k] [Finite k]
    (d : ℕ) (w : ℤ) (M : ℝ) (z : ℂ) (r : ℕ) : Prop :=
  ∃ (Y : Land) (g : Y ⟶ spec k) (B : Box Y)
    (I : Type) (_ : Fintype I) (i : I) (s : I → Y.Sec),
    Frame g s ∧ IsAffine Y.scm ∧ Music p B ∧
    Burn d g i s (pulse p B) w r M ∧
    Song p (K! g B) (Fintype.card I) (z ^ r)

local instance aff_spec : IsAffine (spec k).scm :=
  inferInstanceAs (IsAffine (Spec (.of k)))

lemma Beat.start (v : (spec k).Inv p) :
    Beat p k d w M z 0 := by
  obtain ⟨Y,S,g,j,i,s,hg,hj,hi,cut,e,aff,aff',card⟩ := puncture (Y:=spec k)
  have hy := hg.pre_et hj.et hj.sepMap
  refine ⟨Y,j ≫ g,U p Y,Unit,_,(),_,hy,aff', Music.unit,Burn.start hy card (by simp),?_⟩
  obtain ⟨_,_,_,t⟩ := exists_K_triangle v hg.compact hj hi cut (primary_U p S)
  have ad := Music.unit (p:=p) (X:=S)
  have si : Song p (K! (i ≫ g) (pull i (U p S))) 0 1 := by
    rw [e,pull_U]
    exact Song.unit.iso _ ((K_id v).deg (primary_U p _)).inv₀
  rcases si.either ((ad.adic.K v hg.compact).cofin _) t.dg t.dh t.right with sg|sj
  · exact (sg.active ((low v hg.chart aff ad).vanishes (by simp) _)).elim
  · simpa [pull_U] using sj

lemma Beat.step (v : (spec k).Inv p)
    {t : Fin d → X.Sec} (hf : Frame f t) (aff : IsAffine X.scm)
    {N r : ℕ} (hc : Cost f t N)
    (h : Music p A) (hR : 0 ≤ R) (hp : Pitch p A w R)
    (hz : Song p (K! f A) d z)
    (beat : Beat p k d w ((N:ℝ)^2 * R) z r) :
    Beat p k d w ((N:ℝ)^2 * R) z (r+1) := by
  obtain ⟨Y,g,B,I,_,i,s,hg,aff',h',hb,sg⟩ := beat
  obtain ⟨P,a,b,sq⟩ := hg.sm.ft.pb f
  let C := pull a B ⊙[p] pull b A
  obtain ⟨s',hp',hb'⟩ :=
    hb.step (C:=pulse p C) hg hf hc sq hR hp
      (fun z => pulse_tensor (h'.adic.pull a) (h.adic.pull b) z)
  refine ⟨P,a ≫ g,C,_,_,.inl i,s',hp',sq.productAffine aff' aff,
    (h'.pull a).tensor (h.pull b),hb',?_⟩
  rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,pow_succ]
  exact (sg.tensor hz ((h'.adic.K v hg.compact).cofin _) ((h.adic.K v hf.compact).primary _)).iso _
    ((K_ext v hg.compact hf.compact sq).deg h'.adic.primary h.adic.primary).inv₀

theorem middle_bound (v : (spec k).Inv p)
    (hf : Chart d f) (aff : IsAffine X.scm)
    (h : Music p A) (hR : 0 ≤ R) (hp : Pitch p A w R)
    (hz : Song p (K! f A) d z) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w + d) := by
  obtain ⟨t,hf⟩ := hf
  obtain ⟨N,hc⟩ := exists_cost hf
  refine slope_limit (by exact_mod_cast Nat.card_pos) (fun r => ?_)
  have beat : Beat p k d w ((N:ℝ)^2 * R) z r :=
    Nat.rec (Beat.start v) (fun _ => Beat.step v hf aff hc h hR hp hz) r
  obtain ⟨_,_,_,_,_,_,_,hg,aff',h',hb,sg⟩ := beat
  rw [pow_right_comm,← norm_pow]
  exact burn_bound v hg aff' h' hb sg

theorem chart_bound (v : (spec k).Inv p)
    (hf : Chart d f) (aff : IsAffine X.scm)
    (h : Music p A) (hR : 0 ≤ R) (hp : Pitch p A w R)
    {i : ℤ} (hz : Song p (K! f A) i z) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w + i) := by
  induction d using Nat.strong_induction_on generalizing k X i z with
  | h d ih =>
    by_cases hi : i = d
    · subst i; exact middle_bound v hf aff h hR hp hz
    cases d with
    | zero =>
      exact ((hz.iso _ ((K_et v hf.et hf.sepMap).deg h.adic.primary)).active
        ((h.single.left hf.et).vanishes hi _)).elim
    | succ d =>
      obtain ⟨s,hf⟩ := hf
      obtain ⟨L,_,_,⟨D⟩⟩ := rip v 0 hf aff h
      refine D.high h (by simpa using hi) hz (fun z' hz' => ?_)
      exact ih _ (by simp) (v.pull D.r) D.level D.aff (h.pull D.j) (hp.pull D.j) hz'

end BSD.Moon.Weights

end

/-! Upper bound by chart dévissage. -/

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

open Land in
private lemma one_chart (hf : Ft f) [AlgebraicGeometry.IsIntegral X.scm] :
    ∃ (Y : Land) (j : Y ⟶ X) (d : ℕ),
      Op j ∧ Nonempty Y.scm ∧ Chart d (j ≫ f) ∧ IsAffine Y.scm := by
  let U := f.scm.smoothLocus
  have sm : SM (X.ι U ≫ f) := by
    rw [SM,comp_scm,ι_scm,← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_le_iff.mp (fun x _ => x.prop)
  obtain ⟨x,-⟩ := (X.cut U).top_surjective
    ⟨_,f.scm.genericPoint_mem_smoothLocus_of_perfectField⟩
  obtain ⟨Y,j,d,hj,⟨y,-⟩,hc,aff⟩ := sm.chart x
  exact ⟨Y,_,d,hj.comp (X.op_ι U),⟨y.top⟩,hc,aff⟩

variable [Algebra ℚ_[p] ℂ] {w i : ℤ} {R : ℝ} {z : ℂ}

lemma upper (v : (spec k).Inv p) (hf : Compact f)
    (h : Score p A) (hR : 0 ≤ R) (hp : Pitch p A w R)
    (hz : Song p (K! f A) i z) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w + i) := by
  refine Land.induct_cuts
    (fun t => Song p (K! (t ≫ f) (pull t A)) i z →
      ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w + i)) ?_ ?_ ?_ hz
  · intro Y t _ _ s
    have : Limits.IsZero (pull t A) := isZero_iff.mpr fun x => isEmptyElim x.top
    exact (s.active (isZero_iff_vanishes.mp (isZero_K this _) i _)).elim
  · intro Y U Z t ht j r hj hr e hU hZ s
    have c := hf.pre_imm ht
    have a := h.adic.pull t
    obtain ⟨_,_,_,τ⟩ := exists_K_triangle v c hj hr e a.primary
    rcases s.either (((a.pull j).K v (c.pre_op hj)).cofin _) τ.df τ.dg τ.middle with u | b
    · rw [sub_zero] at u
      exact hU u
    · rw [add_zero] at b
      exact hZ b
  · intro Y t ht hy _
    obtain ⟨U,j,hj,hu,l⟩ := h.adic.strat t hy
    obtain ⟨W,e,d,he,ne,hc,aff⟩ := one_chart ((hf.pre_imm ht).pre_op hj).ft
    exact ⟨W,e ≫ j,he.comp hj,ne,chart_bound v hc aff
      ⟨h.pull (e ≫ j ≫ t),l.pull e⟩ hR (hp.pull _)⟩

theorem upper_roots (v : (spec k).Inv p) (hf : Compact f)
    (hA : Adic p A) (hs : A.Single 0)
    (hd : ∀ x, Divisible (A.stalk x).H)
    (h : ∀ {L : Type} [Field L] [Finite L] (y : spec L ⟶ X),
      ‖algebraMap ℚ_[p] ℂ (chi p (𝟙 (pull y A)))‖ ^ 2 ≤
        R * (Nat.card L : ℝ)^w)
    (x : (spec k).Pt) (i : ℤ) (z : ℂ)
    (hz : z ∈ roots p x (K! f A) i) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w+i) := by
  refine upper v hf ⟨hA,hs,hd⟩ (abs_nonneg R) ?_
    ((Song.roots_iff ((hA.K v hf).cofin _) x).mp hz)
  intro F _ _ y
  exact (h y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))


/-! ## Lower bound -/

open Weight.Hex

private lemma dual {W : Type} [AddCommGroup W] [Module ℚ_[p] W] [Module.Finite ℚ_[p] W]
    {S : Module.End ℚ_[p] W} {P : ℂ → Prop}
    (h : ∀ z : ℂ, Tone S z → P z) :
    Sound P S.dualMap := by
  refine ⟨inferInstance, fun z hz => h z ?_⟩
  rw [Tone,Module.End.hasEigenvalue_iff_mem_spectrum,← evals.mem_spec,
    evals.eq,LinearMap.charpoly_baseChange] at hz ⊢
  rwa [← LinearMap.charpoly_toMatrix _ (Module.finBasis _ W).dualBasis,
    LinearMap.dualMap_def,LinearMap.toMatrix_transpose,
    Matrix.charpoly_transpose,LinearMap.charpoly_toMatrix] at hz

private lemma inverse_song {B : Box (spec k)} (hz : Song p B i z) :
    Tone (back p (pt k) B i) (z⁻¹) := by
  obtain ⟨x,hx,ne⟩ := Tone.iff.mp hz
  refine Tone.iff.mpr ⟨x,?_,ne⟩
  have e : back p (pt k) B i * phiN p (pt k) B i = 1 :=
    LinearMap.ext fun _ => (phiN_bijective ..).1 (by
      rw [← Module.End.mul_apply,← mul_assoc,back_spec]
      simp)
  rw [eq_inv_smul_iff₀ hz.ne_zero,← map_smul,← hx,
    ← Module.End.mul_apply, ← LinearMap.baseChange_mul,e, LinearMap.baseChange_one,
    Module.End.one_apply]

private lemma unit_bound (v : (spec k).Inv p) (hf : Compact f)
    (hz : Song p (K! f (U p X)) i z) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ)^i := by
  simpa using upper v hf Music.unit.toScore zero_le_one Pitch.unit hz

private lemma lower (v : (spec k).Inv p) (hf : SM f) (hp : Proper f) (i : ℤ) :
    Sound (fun z : ℂ => ‖z‖ ^ 2 ≤ (Nat.card k : ℝ)^(-i))
      (back p (pt k) (K! f (U p X)) i) := by
  obtain ⟨M⟩ := mirror hf.ft (pt k)
  apply (M.full v hp i).symm.sound
  refine M.induct v hf hp.compact (fun _ => True) ?_
    (fun A => Heard _ (turn p A i M.hr)) ?_ ?_ ?_
  · intro y
    obtain ⟨W,j,d,hj,e,hc,-⟩ := hf.chart y
    exact ⟨W,j,d,hj,e,hc,trivial⟩
  · intro A hz
    have := M.silent (p:=p) (i:=i) hz
    exact Heard.of_subsingleton
  · intro A B C a b c _ _ _ s
    exact heard_turn_exact s.df s.dg s.middle
  · intro Y t d ht _ ad g
    apply (g i).sound
    have h := ad.K v hp.compact
    have co : Cofin p ((twist v d (K! f (K! t (U p Y)))).stalk (pt k)).H :=
      (cofin_Tate v d (pt k)).tensor (h.cofin _)
    have := co.v_slice_finite (2*d-i)
    refine dual (fun z hz => Song.bound_twist hz (h.primary _) (fun z' hz' => ?_))
    rw [show -i + 2*d = 2*d - i by omega]
    have c := hp.compact.pre_imm ht
    exact unit_bound v c (hz'.iso _ ((K_comp v hp.compact c).deg (primary_U p Y)).inv₀)

theorem pure_roots (v : (spec k).Inv p) (hf : SM f) (hp : Proper f)
    (x : (spec k).Pt) (i : ℤ) (z : ℂ)
    (hz : z ∈ roots p x (K! f (U p X)) i) :
    ‖z‖ ^ 2 = (Nat.card k : ℝ) ^ i := by
  have s := (Song.roots_iff ((Music.unit.adic.K v hp.compact).cofin _) x).mp hz
  apply le_antisymm (unit_bound v hp.compact s)
  have h := (lower v hf hp i).tones z⁻¹ (inverse_song s)
  have zn := norm_pos_iff.mpr s.ne_zero
  have cp : 0 < (Nat.card k : ℝ) := by exact_mod_cast Nat.card_pos
  rwa [norm_inv, inv_pow, zpow_neg, inv_le_inv₀ (by positivity) (by positivity)] at h

end BSD.Moon.Weights

end
end OAI.NumberTheory.BirchSwinnertonDyer
