module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.ModularCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Frac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scale
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.MaskAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Analytic

/-!
# Frames on sheets

Reduce core points to sheets with a uniform compact bound.
Use label geometry to compare coframes and phase queries on those sheets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section
namespace BSD.Ad.Ell

open _root_.Matrix Matrix _root_.Filter Filter Topology
open RS.Modular
open scoped Real UpperHalfPlane MatrixGroups


/-- Point in ℍ, before reduction back to τ. -/
@[expose] def Sheet.point {H} (s : Sheet H) := s.γ • s.τ

/-- Reduce points on the core to uniformly bounded sheets. -/
lemma sheets_cover {L : ℝ} (hL : 2 ≤ L) :
    ∃ H, ∀ z ∉ arena.tail L, ∃ s : Sheet H, s.point = z := by
  obtain ⟨K,hK,h⟩ := arena.core (by rw [law.bottom]; linarith : arena.bottom < L)
  let U (H : ℝ) := ⋃ γ : SL(2,ℤ),
    (γ • ·) ⁻¹' {w : ℍ | w.im ∈ Set.Ioo 0.85 H ∧ |w.re| < 1}
  have hmono : Monotone U := fun _ _ he =>
    Set.iUnion_mono fun _ _ hw => ⟨⟨hw.1.1,hw.1.2.trans_le he⟩,hw.2⟩
  have hopen (H) : IsOpen (U H) := by
    refine isOpen_iUnion fun γ => IsOpen.preimage ?_
      (IsOpen.inter (isOpen_Ioo.preimage UpperHalfPlane.continuous_im)
        (isOpen_lt UpperHalfPlane.continuous_re.abs continuous_const))
    exact continuous_const_smul (γ : SL(2,ℝ))
  have hcov : K ⊆ ⋃ H, U H := by
    intro w _
    obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd w
    refine Set.mem_iUnion.mpr ⟨(γ • w).im+1, Set.mem_iUnion.mpr
      ⟨γ,⟨?_, lt_add_one _⟩, hγ.2.trans_lt (by norm_num)⟩⟩

    nlinarith only [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ, (γ • w).im_pos]
  obtain ⟨H,hH⟩ := hK.elim_directed_cover U hopen hcov hmono.directed_le
  refine ⟨H,fun z hz => ?_⟩
  obtain ⟨g,hg|⟨i,w,hw,e⟩⟩ := h z
  · obtain ⟨γ,⟨h₁,h₂⟩,h₃⟩ := Set.mem_iUnion.mp (hH hg)
    refine ⟨⟨γ • g • z, (γ * (g : SL(2,ℤ)))⁻¹,h₁.le,h₂.le,h₃.le⟩,?_⟩
    change (_ * _)⁻¹ • γ • (g : SL(2,ℤ)) • z = z
    rw [← mul_smul γ, inv_smul_smul]
  · exact (hz ⟨i,w,hw,g⁻¹,by rw [← e, inv_smul_smul]⟩).elim

/-- Compact set of frames needed for the heat estimate. -/
@[expose] def frames (H : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  (fun τ : ℍ => (labelSL τ.toSL2R).val) '' box H

lemma frames_compact (H) : IsCompact (frames H) :=
  (box_compact H).image (continuous_subtype_val.comp
    (continuous_labelSL.comp UpperHalfPlane.continuous_toSL2R))

lemma frames_det {H g} (hg : g ∈ frames H) : g.det = 1 := by
  obtain ⟨τ,-,rfl⟩ := hg
  exact (labelSL τ.toSL2R).property


namespace Sheet

variable {H : ℝ} (s : Sheet H)

/-- Element carrying i to the point. -/
def spin : SL(2,ℝ) := (s.γ : SL(2,ℝ)) * s.τ.toSL2R

lemma spin_smul : s.spin • UpperHalfPlane.I = s.point := by
  rw [spin, mul_smul, UpperHalfPlane.toSL2R_smul_I]
  rfl

def frame : Matrix (Fin 2) (Fin 2) ℝ := (labelSL s.τ.toSL2R).val

lemma frame_mem : s.frame ∈ frames H := ⟨_,s.mem,rfl⟩

/-- Integral relabeling. -/
def change : Matrix (Fin 2) (Fin 2) ℝ := (s.g : SL(2,ℝ)).val

lemma det_change : s.change.det = 1 := (s.g : SL(2,ℝ)).property

lemma change_spin : s.change * (labelSL s.spin).val = s.frame := by
  rw [spin,change,g, ← SpecialLinearGroup.coe_mul,map_mul,labelSL_intCast,map_inv]
  simp
  rfl

lemma fits (l : Layer) : FitsBands s.change l.bs l.bs :=
  FitsBands.unimodular s.g.val (by rw [s.g.property]; exact isUnit_one) l.band

lemma map_base (l : Layer) (d : l.D) :
    (s.fits l).map (l.base d) = l.labels s.g d := by
  rw [FitsBands.map_apply,l.labels_eq]
  rfl


lemma query (v : V) :
    ell s.τ v = √s.τ.im * ell UpperHalfPlane.I (s.frame⁻¹ *ᵥ v) := by
  have he : labelSL s.τ.toSL2R • (s.frame⁻¹ *ᵥ v) = v := by
    change s.frame *ᵥ _ = v
    rw [mulVec_mulVec,mul_nonsing_inv _ (by rw [frames_det s.frame_mem]; exact isUnit_one),
      one_mulVec]
  have hd : UpperHalfPlane.denom s.τ.toSL2R UpperHalfPlane.I = (√s.τ.im : ℂ)⁻¹ := by
    simp [UpperHalfPlane.denom]
  have h := ell_labelSL s.τ.toSL2R UpperHalfPlane.I (s.frame⁻¹ *ᵥ v)
  rwa [UpperHalfPlane.toSL2R_smul_I, he, hd, div_inv_eq_mul, mul_comm] at h

lemma norm_scale : ‖(√s.τ.im : ℂ)‖ ≤ √H := by
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt s.mem.2.1

lemma norm_τ : ‖(s.τ : ℂ)‖ ≤ boxL H := by
  simpa [ell_apply,norm_eq] using s.bound.bound ![0,1]

end Sheet
end BSD.Ad.Ell

end
end

/-!
# Readings of a step
-/

public section
noncomputable section
namespace BSD.Ad

lemma Band.decode_upper (b : Band) (k : ℤ) (x : b.Label) :
    (b.upper k).decode ((b.upper k).extract b x) = dyFloor k (b.decode x) := by
  have h (j) (hj : b.hi ≤ j) : dyFloor j (b.decode x) = 0 := by
    refine dyFloor_eq (zero_mem _) ?_
    rw [sub_zero]
    exact ⟨(b.decode_box x).1, (b.decode_box x).2.trans_le
      (zpow_le_zpow_right₀ (by norm_num) hj)⟩
  rw [extract,decode_encode,upper_hi,h _ le_rfl,sub_zero,upper_lo]
  rcases le_total b.hi k with e|e
  · rw [min_eq_right e,max_eq_right b.le,h _ le_rfl,h _ e]
  rw [min_eq_left e]
  rcases le_total b.lo k with e|e
  · rw [max_eq_right e]
  rw [max_eq_left e,dyFloor_same (b.decode_grid x),
    dyFloor_same (dyGrid_anti e (b.decode_grid x))]

namespace World
open Labels Info

variable (S : World) (I : Span)

private lemma same {X A B : Type} [Finite X] [Nonempty X] {f : X → A} {g : X → B}
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    S.read f I.lo I.hi = S.read g I.lo I.hi := by
  have d : Determines f g := fun {x y} => (h x y).mp
  have e : Determines g f := fun {x y} => (h x y).mpr
  have h₁ := S.dist_read_determines I.le d
  have h₂ := S.dist_read_determines I.le e
  rw [dist_comm] at h₂
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  linarith only [h₁,h₂]

variable {α : Type} [Finite α] (b : α → Band) (k : ℤ)

lemma read_stack {l u : ℝ} (hlu : l ≤ u) {b c d : α → Band} (h : Split b c d)
    {A B : Type} (f : Labels c → A) (g : Labels d → B) :
    S.read (fun x => (f (extract c b x), g (extract d b x))) l u =
      Sky.stack h (S.read f l u) (S.read g l u) := by
  have he := S.read_pre (Prod.map f g) h.equiv hlu
  rw [S.read_prod f g hlu] at he
  exact he

lemma stepBand_read :
    S.stepBand I b k = S.read (extract (above b k) b) I.lo I.hi := by
  have he := S.read_stack I.le (split_below b k) (fun _ => ()) id
  rw [S.read_id I.le,S.read_const _ I.le] at he
  exact he.symm.trans (same S I (by simp))

lemma stepBand_read_real :
    S.stepBand I b k = S.read (fun x i => dyFloor k (decode b x i)) I.lo I.hi := by
  rw [stepBand_read]
  refine same S I (fun x y => ?_)
  rw [funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  simp only [extract_apply,above,decode_apply,← Band.decode_upper]
  exact (Band.decode_injective _).eq_iff.symm

lemma stepBand_read_floor :
    S.stepBand I b k = S.read (fun x i => ⌊decode b x i / 2^k⌋) I.lo I.hi := by
  rw [stepBand_read_real]
  refine same S I (fun x y => ?_)
  rw [funext_iff,funext_iff]
  simp [dyFloor, show (2:ℝ)^k ≠ 0 by positivity]

lemma stepBand_read_zero :
    S.stepBand I b 0 = S.read (fun x i => ⌊decode b x i⌋) I.lo I.hi := by
  simpa using S.stepBand_read_floor I b 0

end World
end BSD.Ad

end
end

/-!
# Sheet identification

Use test uniqueness and frame transport to compare a classical contact
point with the view of a given activation.
-/

public section
noncomputable section
namespace BSD.Ad.Ell

open _root_.Matrix Matrix World
open scoped Real

namespace Layer

variable (l : Layer) (S : World)

abbrev Screen := S.Sky (Labels l.bs)

abbrev pull : l.D ≃ Labels l.bs := l.base
abbrev label {H} (s : Sheet H) : l.D ≃ Labels l.bs := l.labels s.g

variable {H : ℝ}

private def line (s : Sheet H) (d : Labels l.bs) : ℂ :=
  ell s.τ (Labels.frac l.bs d)

private structure Hit (s : Sheet H) (x : l.Screen S) (B : ℝ) : Prop where
  low : x.Lower 0
  test : x.test (l.line s) ≤ B
  near : dist x (S.stepBand .unit l.bs 0) ≤ √S.r + B

open _root_.Filter Filter in
private lemma unique {C ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ S : World, k₀ ≤ S.k → ∀ l : Layer, S.k = l.P^2 → 2*l.p ≤ l.h →
      ∀ (s : Sheet H) (x y : l.Screen S),
        Hit l S s x C → Hit l S s y C → dist x y ≤ ε*√S.r := by
  let B := max 1 (max C (boxL H))
  have cb : C ≤ B := le_max_of_le_right (le_max_left ..)
  obtain ⟨k,hk⟩ := Sky.unique_ell hε (le_max_left .. : 1 ≤ B)
  obtain ⟨k',hk'⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ)))
  refine ⟨max k k',fun S h l hp hn s x y hx hy => ?_⟩
  rw [max_le_iff] at h
  have e : S.r = Real.log S.k := max_eq_right (hk' _ h.2)
  rw [e]
  have he : l.line s = (fun d => (Labels.frac l.bs d 0 : ℂ)
      + s.τ * (Labels.frac l.bs d 1 : ℂ)) := funext fun _ => ell_apply _ _
  refine hk _ h.1 _ (by rw [hp,P, mul_comm 2, pow_mul]) _ hn s.τ
    (s.norm_τ.trans (le_max_of_le_right (le_max_right ..))) x y hx.low hy.low
    ?_ ?_ ?_ ?_
  · exact he ▸ hx.test.trans cb
  · exact he ▸ hy.test.trans cb
  · rw [← e]; exact hx.near.trans (add_le_add le_rfl cb)
  · rw [← e]; exact hy.near.trans (add_le_add le_rfl cb)

lemma step_label (s : Sheet H) :
    (S.stepBand .unit l.bs 0).perm (l.label s).symm = S.read (l.step s.g) 0 1 := by
  rw [S.stepBand_read_zero]
  rw [← S.read_pre _ _ Span.unit.le]
  have he : l.step s.g = fun d i => ⌊Labels.decode l.bs (l.label s d) i⌋ :=
    funext fun d => funext fun i => floors_apply _ _
  rw [he]; rfl

variable {l S} {s : Sheet H} {u : S.Sky l.D} {v : l.Room S} {C B : ℝ}

private lemma Contact.hit (h : l.Contact S s B u v) (hb : B ≤ C) :
    Hit l S s (u.perm (l.label s)) C where
  low := (Sky.lower_perm _).mpr (lower_of_mem_readHull h.mem)
  test := by
    rw [Sky.test_perm]
    have he : (fun i => l.line s (l.label s i)) =
        fun d => ell s.τ (frac (l.val s.g d)) :=
      funext fun i => congrArg (ell s.τ) (funext fun j => (frac_apply (l.val s.g i) j).symm)
    rw [he]
    exact h.test.trans hb
  near := by
    rw [← Sky.dist_perm (l.label s).symm, Sky.perm_symm_perm,step_label]
    exact h.near.trans (add_le_add (Real.sqrt_le_sqrt (le_max_right ..)) hb)


variable (l S)

/-- Sufficient conditions on an activation view x in original labels. -/
@[expose] def Aims (s : Sheet H) (x : l.Screen S) (B : ℝ) : Prop :=
  let y := x.perm (s.fits l).map.toEquiv
  y.Lower 0 ∧ dist y (S.stepBand .unit l.bs 0) ≤ √S.r + B ∧
    y.test (fun d => ell UpperHalfPlane.I (s.frame⁻¹ *ᵥ Labels.frac l.bs d)) ≤ B

variable {l S}

private lemma Aims.hit {x} (hx : l.Aims S s x B) (hb : B ≤ C)
    (hb' : (√H + 1) * B ≤ C) :
    Hit l S s ((x.perm l.pull.symm).perm (l.label s)) C := by
  let e := (s.fits l).map.toEquiv
  have he : l.pull.symm.trans (l.label s) = e := by
    ext d : 1
    obtain ⟨d,rfl⟩ := l.pull.surjective d
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (s.map_base l d).symm
  rw [← Sky.perm_trans,he]
  refine ⟨hx.1,?_,hx.2.1.trans (add_le_add le_rfl hb)⟩
  rw [show l.line s = fun d => (√s.τ.im:ℂ) *
      ell UpperHalfPlane.I (s.frame⁻¹ *ᵥ Labels.frac l.bs d) from
    funext fun d => s.query _]
  exact ((x.perm e).test_scale' (fun d => ell UpperHalfPlane.I
    (s.frame⁻¹ *ᵥ Labels.frac l.bs d)) _).trans ((mul_le_mul
      (add_le_add s.norm_scale le_rfl) hx.2.2 (Sky.test_nonneg ..) (by positivity)).trans hb')


open _root_.Filter Filter

lemma large_r (a : ℝ) : ∃ k₀, ∀ S : World, k₀ ≤ S.k → a ≤ S.r := by
  obtain ⟨k₀,h⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop a))
  exact ⟨k₀,fun S hk => le_max_of_le_right (h _ hk)⟩

private lemma margin (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ S : World, k₀ ≤ S.k → a ≤ ε * √S.r := by
  obtain ⟨k₀,h⟩ := large_r ((a/ε)^2)
  refine ⟨k₀,fun S hk => (div_le_iff₀' hε).mp ?_⟩
  apply (le_abs_self _).trans
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (h S hk)

/-- Every aiming point is matched via the knot relation to the trial. -/
@[expose] def Locks (l : Layer) (S : World) (H B ε : ℝ) : Prop :=
  ∀ (s : Sheet H) (x : l.Screen S), l.Aims S s x B →
    ∀ y, dist y (l.raw S s.point) ≤ 1 →
    ∀ K, l.Link S K →
    ∃ u v, K u v ∧ dist y v + dist u (x.perm l.pull.symm) ≤ ε * √S.r


theorem locks (H B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ S : World, k₀ ≤ S.k → ∀ l : Layer, S.k = l.P^2 → 2*l.p ≤ l.h →
      l.Locks S H B ε := by
  obtain ⟨A,_,k₁,h₁⟩ := knot_exit H
  let C := max A (max B ((√H+1)*B))
  obtain ⟨k₂,h₂⟩ := unique (H := H) (C := C) (half_pos hε)
  obtain ⟨k₃,h₃⟩ := margin (1+A) (half_pos hε)
  refine ⟨max k₁ (max k₂ k₃),fun S hk l he hw s x hx y hy K link => ?_⟩
  rw [max_le_iff,max_le_iff] at hk
  obtain ⟨u,v,hknot,hc⟩ := h₁ S hk.1 l he K link s
  refine ⟨u,v,hknot,?_⟩
  have h := h₂ S hk.2.1 l he hw s _ _ (hc.hit (le_max_left ..))
    (hx.hit (by simp [C]) (by simp [C]))
  rw [Sky.dist_perm] at h
  have hd := (dist_triangle_right ..).trans (add_le_add hy hc.close)
  linarith only [hd,h,h₃ S hk.2.2]

end Layer
end BSD.Ad.Ell

end
end

/-!
# Masked trial

Combine knot orientation and mask transfer. Double the wires.
This is the final per-band comparison space in which we will run heat.
-/

public section
noncomputable section
namespace BSD.Ad.Ell.Layer

open World Neb CAT
open scoped Real UpperHalfPlane

variable (l : Layer) (S : World)

abbrev Ink := l.D × l.A
abbrev Bit := Fin 2
abbrev Paper := S.Mix l.Ink Bit
abbrev Spread := S.Mix (l.Ink × l.Ink) (Bit × Bit)
abbrev Double := Fin 2 ⊕ Fin 2
abbrev duo := window Double l.h
abbrev Wide := S.Sky (Labels l.duo)

private def insert (x : S.Sky l.D) : l.Paper S :=
  (x.ten (S.beacon l.A 0)).fog _ 1

/-- Embed a view into the masked space. -/
def showOn (x : l.Screen S) : l.Paper S :=
  insert l S (x.perm l.pull.symm)

private def unpair : Labels l.duo ≃ l.D × l.D :=
  (Labels.bundle l.duo).toEquiv.symm.trans (Equiv.prodCongr l.pull.symm l.pull.symm)

/-- Doubled embedding. -/
def showTwo (x : l.Wide S) : l.Spread S :=
  (((x.perm l.unpair).ten ((S.beacon l.A 0).ten (S.beacon l.A 0))).perm
    (Equiv.prodProdProdComm ..)).fog _ 1


private lemma isometry_insert : Isometry (l.insert S) :=
  (Sky.isometry_fog _ _).comp (Sky.isTensor.isometry_left _)

lemma isometry_showTwo : Isometry (l.showTwo S) :=
  (Sky.isometry_fog _ _).comp ((Sky.isometry_perm _).comp
    ((Sky.isTensor.isometry_left _).comp (Sky.isometry_perm _)))

lemma preserves_showTwo : W.Preserves (l.showTwo S) :=
  (Sky.preserves_fog _ _).comp ((Sky.preserves_perm _).comp
    ((Sky.preserves_ten.preserves_left _).comp (Sky.preserves_perm _)))

lemma show_pair (x y : l.Screen S) :
    l.showTwo S (Sky.pairBand l.duo x y) = couple (l.showOn S x) (l.showOn S y) := by
  rw [showTwo,showOn,showOn,insert,insert,couple_fog]
  congr 1
  unfold Sky.pairBand
  dance [1,3,2,4]
  intros
  rfl

open RS RS.Modular

private lemma print_sheet :
    ∃ (f : l.Room S → l.Paper S), ∃ K, W.Contracts f ∧ l.Link S K ∧
      ∀ u v, K u v → f v = insert l S u := by
  let m := fun _ : l.X => l.transform⁻¹
  let g : l.Room S → l.Room S := wave m
  have hg : Isometry g := isometry_wave _
  have hp : W.Preserves g := preserves_wave _
  have hc : W.Contracts g := ⟨hg.lipschitzWith, fun H x => (j_wave ..).le⟩
  obtain ⟨K,F,kn,conv,center,hF,eq⟩ := S.mask l.X l.A Bit
  refine ⟨F ∘ g, fun u v => K (g v) u, hF.comp hc, ⟨?_,?_,?_⟩, fun _ _ h => eq h⟩
  · intro t u v u' v' ht h h'
    rw [hg.catMix]
    exact conv ht h h'
  · intro u v cu cv h
    rw [hp.map_center cv]
    exact center (hg.continuous.comp_continuousOn cv) cu h
  · intro t
    let σ := fun x => (Equiv.addRight (-t x)).prodCongr (Equiv.refl Bit)
    have hm : g (l.node S t) =
        (start S l.X l.A).wave (fun x => MatU.perm (σ x)) :=
      l.fourier_node S t σ (fun x a i => by simp [σ,sub_eq_add_neg])
    rw [hm]
    exact kn t

private lemma double_dist (x y : l.Paper S) :
    dist (couple x x) (couple y y) ≤ 2 * dist x y := by
  apply (dist_triangle _ (couple x y) _).trans
  rw [(isTensor_couple.isometry_right x).dist_eq,
    (isTensor_couple.isometry_left y).dist_eq,two_mul]

variable {l S}

/-- Masked doubled trial, per band. Same choice of map over all sheets. -/
lemma Locks.print {H L B ε p : ℝ} (lock : l.Locks S H B ε)
    {ψ} (hp : l.Hums S L p ψ) :
    ∃ f : l.Room S → l.Paper S, W.Contracts f ∧
      ∀ (s : Sheet H), s.point ∉ arena.tail L →
        ∀ x, l.Aims S s x B →
          let y := f (ψ s.point)
          dist (l.showTwo S (Sky.pairBand l.duo x x)) (couple y y) ≤
            2 * (ε * √S.r) := by
  obtain ⟨f,K,hf,link,h⟩ := print_sheet l S
  refine ⟨f,hf,fun s hs x hx => ?_⟩
  obtain ⟨u,v,hk,hd⟩ := lock s x hx _ (hp.core _ hs) K link
  dsimp only
  rw [show_pair,dist_comm]
  apply (double_dist ..).trans
  gcongr
  refine (dist_triangle _ (f v) _).trans ((add_le_add ?_ ?_).trans hd)
  · simpa using hf.lip.dist_le_mul (ψ s.point) v
  · rw [h _ _ hk, showOn, (l.isometry_insert S).dist_eq]

end BSD.Ad.Ell.Layer

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
