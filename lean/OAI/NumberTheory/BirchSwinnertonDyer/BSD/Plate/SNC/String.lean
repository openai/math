module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Coil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dolbeault
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Expansion

/-!
# Local Dolbeault lemma for spiral forms by expansion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}
open Stage Scene

variable {I : Type} [Fintype I]

def mix (w : I → (K.air r).Form) (b : I → (K.dome r).Form) : (K.air r).Form :=
  ∑ i, w i * K.float r (b i)

def Playing (x : K.X.space.pt r) (w : I → (K.air r).Form) (a : (K.air r).Form) : Prop :=
  ∃ b : I → (K.dome r).Form, (∀ i, (K.dome r).Good (b i) x) ∧
    (∀ i, (K.dome r).Left 0 (b i)) ∧ K.Twins r x (K.mix r w b) a

structure Strings (x : K.X.space.pt r) (w : I → (K.air r).Form) : Prop where
  shines : ∀ i, K.Shines r x (w i)
  independent : ∀ᶠ y in K.skyline r x, LinearIndependent ℂ (fun i => w i y)
  generates : ∀ a, K.Reads r a x → K.Playing r x w (K.glide r a)

variable (w : I → (K.air r).Form) (b c : I → (K.dome r).Form)

theorem mix_zero : K.mix r w (fun _ => 0) = 0 := by simp [mix]

theorem mix_add :
    K.mix r w (fun i => b i + c i) = K.mix r w b + K.mix r w c := by
  simp only [mix,map_add,mul_add,Finset.sum_add_distrib]

theorem mix_sub :
    K.mix r w (fun i => b i - c i) = K.mix r w b - K.mix r w c := by
  simp only [mix,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem mix_mul (d) :
    K.mix r w (fun i => b i * d) = K.mix r w b * K.float r d := by
  simp only [mix,map_mul,Finset.sum_mul,mul_assoc]

theorem playing_zero (x) : K.Playing r x w 0 :=
  ⟨_,fun _ => (K.dome r).good_zero,fun _ => Tint.deg_zero ..,by rw [mix_zero]; exact .refl _⟩

variable {K r w b c} {a d : (K.air r).Form}

theorem mix_twins (h : ∀ i, (K.dome r).Agree x (b i) (c i)) :
    K.Twins r x (K.mix r w b) (K.mix r w c) :=
  twins_sum (fun i _ => (Twins.refl _).mul (h i).twins)

theorem mix_spiral (h : ∀ i, K.Spiral r x (w i)) (g : ∀ i, (K.dome r).Good (b i) x) :
    K.Spiral r x (K.mix r w b) :=
  Spiral.sum (fun i _ => (h i).mul (.plain (g i)))

theorem mix_shines (h : ∀ i, K.Shines r x (w i)) (g : ∀ i, (K.dome r).Holo (b i) x) :
    K.Shines r x (K.mix r w b) :=
  Shines.sum (fun i _ => (h i).mul (K.shines_float r (g i)))

theorem Playing.add (h : K.Playing r x w a) (k : K.Playing r x w d) :
    K.Playing r x w (a+d) :=
  let ⟨_,g,l,e⟩ := h; let ⟨_,g',l',e'⟩ := k
  ⟨_,fun i => (g i).add (g' i),fun i => (l i).add (l' i),by rw [mix_add]; exact e.add e'⟩

theorem Playing.congr (h : K.Playing r x w a) (f : K.Twins r x a d) :
    K.Playing r x w d :=
  let ⟨_,g,l,e⟩ := h; ⟨_,g,l,e.trans f⟩

theorem Playing.mul (h : K.Playing r x w a) {b}
    (gb : (K.dome r).Good b x) (lb : (K.dome r).Left 0 b) :
    K.Playing r x w (a * K.float r b) :=
  let ⟨_,g,l,e⟩ := h
  ⟨_,fun i => (g i).mul gb,fun i => (l i).mul lb,by rw [mix_mul]; exact e.mul (.refl _)⟩

theorem Strings.play (h : K.Strings r x w) (ha : K.Spiral r x a) :
    K.Playing r x w a :=
  K.spiral_generate r _ (K.playing_zero ..) (fun _ _ => Playing.add)
    (fun _ _ => Playing.congr)
    (fun _ _ ⟨_,g,e⟩ => ((h.generates _ g).congr e).mul) ha

theorem mix_free (h : ∀ i, K.Glow r x (w i))
    (ind : ∀ᶠ y in K.skyline r x, LinearIndependent ℂ (fun i => w i y))
    (g : ∀ i, (K.dome r).Good (b i) x) (l : ∀ i, (K.dome r).Left 0 (b i))
    (e : K.Twins r x (K.mix r w b) 0) (i) :
    (K.dome r).Agree x (b i) 0 := by
  apply (K.twins_float_iff r (g i) (K.dome r).good_zero).mp
  rw [map_zero]
  filter_upwards [eventually_all.mpr h,ind,e] with y h ind e
  rw [mix,Finset.sum_apply] at e
  exact ((K.air r).J y).split_zero ind (fun j _ => (h j).right)
    (fun j _ => ((l j).pull (K.rise_hol r)).apply y) e i (Finset.mem_univ i)

theorem delbar_mix (h : ∀ i, K.Glow r x (w i))
    (g : ∀ i, (K.dome r).Good (b i) x) :
    K.Twins r x ((K.air r).delbar (K.mix r w b))
      (K.mix r (fun i => (K.air r).odd (w i)) (fun i => (K.dome r).delbar (b i))) := by
  rw [mix,map_sum]
  refine twins_sum (fun i _ => ?_)
  refine ((h i).above.delbar_mul (K.above_float r (g i))).trans ?_
  exact (((h i).delbar.mul (.refl _)).add ((Twins.refl _).mul
    ((g i).delbar_above (.of_forall (K.rise_hol r))))).trans
    (by rw [zero_mul,zero_add]; exact .refl _)

namespace Strings

variable (h : K.Strings r x w)
include h

theorem glow (i) : K.Glow r x (w i) := (h.shines i).glow

theorem odd_glow (i) : K.Glow r x ((K.air r).odd (w i)) :=
  (h.glow i).mono fun _ => Holo.odd

theorem odd_independent :
    ∀ᶠ y in K.skyline r x, LinearIndependent ℂ (fun i => (K.air r).odd (w i) y) :=
  h.independent.mono fun _ k =>
    k.map' Blade.odd.toLinearMap
      (LinearMap.ker_eq_bot.mpr (Function.Involutive.injective Blade.odd_odd))

theorem closed (g : ∀ i, (K.dome r).Good (b i) x)
    (l : ∀ i, (K.dome r).Left 0 (b i))
    (e : K.Twins r x ((K.air r).delbar (K.mix r w b)) 0) (i) :
    (K.dome r).Agree x ((K.dome r).delbar (b i)) 0 :=
  mix_free h.odd_glow h.odd_independent (fun i => (g i).delbar) (fun i => (l i).delbar)
    ((delbar_mix h.glow g).symm.trans e) i

theorem delbar_odd_mix (g : ∀ i, (K.dome r).Good (b i) x) :
    K.Twins r x
      ((K.air r).delbar (K.mix r (fun i => (K.air r).odd (w i)) b))
      (K.mix r w (fun i => (K.dome r).delbar (b i))) := by
  simpa only [odd_odd] using delbar_mix h.odd_glow g

theorem whorl : K.Whorl r x := by
  intro a ha e
  obtain ⟨b,g,l,f⟩ := h.play ha
  have hc := h.closed g l (f.delbar.trans e)
  choose c gc s₀ using fun i => (g i).dolbeault (hc i)
  have hd i := (g i).holo_right_zero (hc i)
  have s i : (K.dome r).Agree x (b i - (K.dome r).delbar (c i)) ((K.dome r).right 0 (b i)) :=
    (s₀ i).mono fun _ hy => sub_eq_of_eq_add hy
  refine ⟨_,mix_spiral (fun i => (h.shines i).spiral.odd) gc,
    (mix_shines h.shines hd).congr ((mix_twins s).symm.trans ?_)⟩
  rw [mix_sub]
  exact f.sub (h.delbar_odd_mix gc).symm

end Strings

variable (K r) (v : I → K.X.Raw)

theorem mix_fn (f : I → K.X.space.All → ℂ) :
    K.mix r (fun i => K.glide r (v i))
        (fun i => (K.dome r).fn (fun z => f i ⟨r,z⟩)) =
      K.glide r (∑ i, f i • v i) := by
  rw [mix,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← K.X.mul_fn,map_mul]; rfl

theorem plays_expansion (f : I → K.X.space.All → ℂ) {a}
    (hf : ∀ i, (View.hol r).Reg (f i) x)
    (e : K.X.Match (K.D.punct (.hol r) x) a (∑ i, f i • v i)) :
    K.Playing r x (fun i => K.glide r (v i)) (K.glide r a) :=
  ⟨_,fun i => ((K.X.reg_hol r ..).mp (hf i)).smooth.good_fn,
    fun _ => left_fn ..,by rw [mix_fn,twins_glide]; exact e.symm⟩

omit [Fintype I] in
theorem independent_glide (h : LinearIndependent ℂ (fun i => v i (K.sky r y))) :
    LinearIndependent ℂ (fun i => K.glide r (v i) y) := by
  change LinearIndependent ℂ (fun i => K.X.slice r (v i) (K.rise r y)) at h
  apply h.map' (Blade.pull ((K.air r).D (K.dome r) (K.rise r) y)).toLinearMap
  refine LinearMap.ker_eq_bot.mpr fun a b e => Blade.alt_ext fun n u => ?_
  choose w hw using fun i => (K.rise_D r y).surjective (u i)
  rw [← show _ ∘ w = u from funext hw,← Blade.alt_pull,← Blade.alt_pull]
  exact congrArg (fun z => Blade.alt n z w) e

theorem strings_of_expansion (hv : ∀ i, K.Reads r (v i) x)
    (ind : ∀ᶠ z in K.D.punct (.hol r) x, LinearIndependent ℂ (fun i => v i z))
    (gen : ∀ a, K.Reads r a x → ∃ f : I → K.X.space.All → ℂ,
      (∀ i, (View.hol r).Reg (f i) x) ∧
      K.X.Match (K.D.punct (.hol r) x) a (∑ i, f i • v i)) :
    K.Strings r x (fun i => K.glide r (v i)) where
  shines i := K.shines_glide r (hv i)
  independent := ((K.punct_iff r).mp ind).mono fun _ => K.independent_glide r v
  generates a ha := let ⟨_,g,e⟩ := gen a ha; K.plays_expansion r v _ g e

theorem whorl [GoodBase R] (x : K.X.space.pt r) : K.Whorl r x := by
  obtain ⟨p,hp⟩ := K.D.exists_plaque ⟨r,x⟩
  exact Strings.whorl (K.strings_of_expansion r p.mono (p.valid_mono hp.mem)
    (by
      filter_upwards [(p.c.region_mem hp.mem).filter_mono (K.D.punct_le (.hol r) x),
        K.D.punct_inner (.hol r) x] with z hz iz
      exact p.independent_mono hz iz)
    (fun _ => p.expands hp.mem))

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
