module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Spiral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Spiral forms generated over ordinary smooth by HolLog forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open Stage

/-- Ambient ordinary hol forms expressed as glides. -/
theorem exists_read_of_reg {f : K.X.space.pt r → ℂ}
    (hf : (K.dome r).HolAt (Salon ℂ) f x) :
    ∃ g : K.X.space.All → ℂ, (View.hol r).Reg g x ∧ (fun z => g ⟨r,z⟩) = f := by
  obtain ⟨g,e⟩ := (show Function.Injective (Sch.All.mk r) by
    intro a b h; cases h; rfl).surjective_comp_right f
  exact ⟨g,(K.X.reg_hol r g x).mpr (by rwa [show (fun z => g ⟨r,z⟩) = f from e]),e⟩

theorem glide_float_df {f : K.X.space.pt r → ℂ}
    (hf : (K.dome r).HolAt (Salon ℂ) f x) :
    ∃ a, K.Reads r a x ∧ K.glide r a = K.float r ((K.dome r).df f) := by
  obtain ⟨g,hg,rfl⟩ := K.exists_read_of_reg r hf
  exact ⟨_,.df hg,congrArg (K.float r) (K.X.slice_df r g)⟩

theorem glide_float_fn {f : K.X.space.pt r → ℂ}
    (hf : (K.dome r).HolAt (Salon ℂ) f x) :
    ∃ a, K.Reads r a x ∧ K.glide r a = K.float r ((K.dome r).fn f) := by
  obtain ⟨g,hg,rfl⟩ := K.exists_read_of_reg r hf
  exact ⟨_,.fn hg,rfl⟩

theorem spiral_glide {a} (h : K.Reads r a x) : K.Spiral r x (K.glide r a) := by
  obtain ⟨_,w⟩ := h
  induction w with
  | zero => rw [map_zero]; exact K.spiral_zero ..
  | fn hf _ => exact Spiral.plain (((K.X.reg_hol r ..).mp hf).smooth.good_fn)
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left_df hf _ ih =>
    rw [map_mul,glide,AlgHom.comp_apply,K.X.slice_df]
    exact (Spiral.plain (((K.X.reg_hol r ..).mp hf).smooth.good_df)).mul ih
  | left_dLog hf _ ih =>
    rw [map_mul]
    exact ((K.spiral_hook r hf).congr (K.glide_dLog r hf.reg).symm).mul ih
  | congr _ e ih => exact ih.congr ((K.twins_glide r).mpr e).symm

/-- Induction: it suffices to consider a holomorphic log form times
a plain smooth form. -/
theorem spiral_induction (P : (K.air r).Form → Prop)
    (base : ∀ a b, K.Reads r a x → (K.dome r).Good b x → P (K.glide r a * K.float r b))
    (add : ∀ b c, P b → P c → P (b+c))
    (congr : ∀ b c, P b → K.Twins r x b c → P c)
    {d} (hd : K.Spiral r x d) : P d := by
  suffices ∀ a, K.Reads r a x → P (K.glide r a * d) by
    simpa using this 1 .one
  induction hd with
  | plain hb => exact fun a ha => base _ _ ha hb
  | add _ _ ih ik => intro a ha; rw [mul_add]; exact add _ _ (ih _ ha) (ik _ ha)
  | left hf _ ih =>
    intro a ha
    have h := ih _ (ha.mul (.dLog hf))
    rw [map_mul, mul_assoc] at h
    exact congr _ _ h ((Twins.refl _).mul ((K.glide_dLog r hf.reg).mul (.refl _)))
  | congr _ e ih => exact fun a ha => congr _ _ (ih _ ha) ((Twins.refl _).mul e)

theorem shines_float {b} (h : (K.dome r).Holo b x) : K.Shines r x (K.float r b) := by
  induction h using Scene.holo_induction with
  | fn _ hf =>
    obtain ⟨a,ha,e⟩ := K.glide_float_fn r hf
    exact e ▸ K.shines_glide r ha
  | add _ _ _ _ ih ik => rw [map_add]; exact ih.add ik
  | more _ _ _ hf ih =>
    obtain ⟨a,ha,e⟩ := K.glide_float_df r hf
    rw [map_mul,← e]
    exact ih.mul (K.shines_glide r ha)
  | congr _ _ _ e ih => exact ih.congr e.twins

/-- Induction: enough to consider a shining form times
a plain smooth form of pure Left-degree zero. -/
theorem spiral_generate (P : (K.air r).Form → Prop)
    (zero : P 0)
    (add : ∀ b c, P b → P c → P (b+c))
    (congr : ∀ b c, P b → K.Twins r x b c → P c)
    (base : ∀ a b, K.Shines r x a → (K.dome r).Good b x →
      (K.dome r).Left 0 b → P (a * K.float r b))
    {d} (hd : K.Spiral r x d) : P d := by
  refine K.spiral_induction r P (fun a b ha hb => ?_) add congr hd
  obtain ⟨z,h⟩ := (K.dome r).exists_frame x
  obtain ⟨c,g,l,e⟩ := h.expand hb
  refine congr _ _ ?_ ((Twins.refl _).mul e.symm.twins)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_induction _ _ add zero fun i _ => ?_
  rw [map_mul,← mul_assoc]
  exact base _ _ ((K.shines_glide r ha).mul (K.shines_float r (h.holo_pword i))) (g i) (l i)

variable {a : (K.air r).Form} {p : ℤ}

variable {K r} in
theorem Shines.spiral (h : K.Shines r x a) : K.Spiral r x a :=
  let ⟨_,g,e⟩ := h; (K.spiral_glide r g).congr e

variable {K r} in
theorem Spiral.leftPart (h : K.Spiral r x a) (p) :
    K.Spiral r x ((K.air r).left p a) := by
  refine K.spiral_generate r (fun a => K.Spiral r x ((K.air r).left p a))
    (by rw [map_zero]; exact K.spiral_zero ..)
    (fun _ _ ha hb => by rw [map_add]; exact ha.add hb)
    (fun _ _ ha e => ha.congr (e.left p)) ?_ h
  intro b c hb hc l
  have f : (K.air r).Left 0 (K.float r c) := l.pull (K.rise_hol r)
  rw [f.part_mul_right]
  exact (hb.left _).spiral.mul (.plain hc)

/-- Local Dolbeault lemma for spirals, zeroth cohomology holomorphic log. -/
def Whorl (x : K.X.space.pt r) : Prop :=
  ∀ a, K.Spiral r x a → K.Twins r x ((K.air r).delbar a) 0 →
    ∃ b, K.Spiral r x b ∧ K.Shines r x (a - (K.air r).delbar b)

/-- Relative de Rham strictness: modulo Shines, all high Spiral cycles
have high Spiral primitives. -/
def Sweep (x : K.X.space.pt r) (p : ℤ) : Prop :=
  ∀ a, K.Spiral r x a → K.Tall r x p a → K.Shines r x ((K.air r).d a) →
    ∃ b, K.Spiral r x b ∧ K.Tall r x p b ∧ K.Shines r x (a - (K.air r).d b)

namespace Whorl

open Scene
variable {K r} (w : K.Whorl r x)
include w

theorem head (ha : K.Spiral r x a) (t : K.Tall r x p a)
    (g : K.Shines r x ((K.air r).d a)) :
    ∃ b, K.Spiral r x b ∧ K.Tall r x p b ∧
      K.Shines r x ((K.air r).left p a - (K.air r).delbar b) := by
  obtain ⟨b,hb,h⟩ := w _ (ha.leftPart p) (t.delbar_left ha.above g.glow)
  have k := h.left p
  rw [map_sub, (left_left ..).eq, ← delbar_left] at k
  exact ⟨_, hb.leftPart p, tall_left, k⟩

theorem step (h : K.Sweep r x (p+1)) : K.Sweep r x p := by
  intro a ha ta g
  obtain ⟨b,hb,tb,e⟩ := w.head ha ta g
  have gg : K.Shines r x ((K.air r).d (a - (K.air r).d b)) := by
    rw [map_sub]
    exact g.sub ((K.shines_zero ..).congr hb.above.d_d.symm)
  obtain ⟨c,hc,tc,f⟩ := h _ ((ha.sub hb.d).sub e.spiral)
    (ta.correct tb hb.above) (by rw [map_sub]; exact gg.sub e.d)
  refine ⟨_,hb.add hc,tb.add (tc.down (by omega)),?_⟩
  rw [map_add]
  convert f.add e using 1
  abel

theorem sweep (p) : K.Sweep r x p := by
  obtain ⟨n,v⟩ := (K.air r).cdim_bound
  obtain ⟨m,pm,nm⟩ : ∃ m : ℤ, p ≤ m ∧ ↑n < m := ⟨max p (n+1),by omega,by omega⟩
  induction p, pm using Int.leInductionDown with
  | base =>
    intro a _ t _
    refine ⟨0,K.spiral_zero ..,tall_zero,?_⟩
    rw [map_zero,sub_zero]
    exact (K.shines_zero ..).congr (t.zero (fun y => by have := v y; omega)).symm
  | pred _ _ ih => exact w.step (by simpa)

end Whorl

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
