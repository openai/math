module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Upright
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Reel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WordRefine

/-! # Matrix action on entries, and change of field -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open OrdFrame Digit Mixed Filter _root_.NumberField

variable {o : OrdFrame} {p : Nat.Primes} {F K : GField} {m l : Axes o}

local notation "A" => AinfC p
local notation "T" => AinfOrder p F
local notation "S" => AinfOrder p K

variable (p) in
def blocks (B : Mat F m l) : Typebar p (matrix B) where
  map n := (((B n).map (algebraMap (𝓞 F) T)).mulVecLin).restrictScalars A
  coe n x := by
    ext i
    change (∑ j, algebraMap (𝓞 F) T (B n i j) * algebraMap (𝓞 F) T (x j)) =
      algebraMap (𝓞 F) T (∑ j, B n i j * x j)
    simp

variable (p m) in
def crumbBar (h : F ≤ K) (z : 𝓞 K) : Typebar p (crumb h z m) where
  map n := LinearMap.pi fun j =>
    (LinearMap.mulRight A (algebraMap (𝓞 K) S z)).comp
      ((AinfOrder.map p (GField.incl h)).toLinearMap.comp (LinearMap.proj j))
  coe n x := by
    ext i
    change AinfOrder.map p (GField.incl h) (algebraMap (𝓞 F) T (x i)) * _ =
      algebraMap (𝓞 K) S (incl h (x i) * z)
    rw [AinfOrder.map_right,map_mul]

lemma blocks_same (B : Mat F m l) (i : ℕ) (z : blot p F l i) (I : Ideal T)
    (hx : ∀ j, z j ∈ I) (k) :
    (blocks p B).map i z k ∈ I := by
  change (∑ j, algebraMap (𝓞 F) T (B i k j) * z j) ∈ I
  exact Submodule.sum_mem I fun j _ => Ideal.mul_mem_left _ _ (hx j)

namespace Disk.Works

variable [Fire] [BoxBranchAPI] {L : Disk o p} {ι : F →+* Cp p} {τ : K →+* Cp p}
  {f g : Profile F.G} {B : Mat F m l} {a b : ℝ} {U W : Width o}
  (e : L.Works (bar ι f))
include e

lemma steers (e' : L.Works (bar ι g))
    (hb : Bound B (U.w - W.w)) (hab : a ≤ b) (hs : Steers ι B f g (b-a)) :
    ((L.seg a b).map (row U W B)).push (L.entry (bar ι f) m U a b) ≤
      L.entry (bar ι g) l W a b := by
  refine e.op_send e' (hb.fits (by linarith)) hab (blocks ..) ?_
  filter_upwards [hs] with i hi u hu z hz n
  change (∑ j, algebraMap (𝓞 F) T (B i n j) * z j) ∈ _
  exact Submodule.sum_mem _ fun j _ => hi u hu n j _ (hz j)

lemma plentiful (hb : Bound B (U.w-W.w)) (hab : a ≤ b)
    (hx : L.Fits (bar ι f) m U a b) (hy : L.Fits (bar ι f) l W a b)
    (hp : Plenty ι B f (b-a)) :
    L.entry (bar ι f) m U a b ⊓ ((L.seg a b).map (row U W B)).ker = ⊥ := by
  obtain ⟨k,hk,h⟩ := hp
  have g : L.Works (upright ι k 0) := ⟨e.ready,.mk .zero le_rfl hk⟩
  have ha := sub_nonneg.mpr hab
  obtain ⟨V,hx',hv,le⟩ := ((e.good.larger ha).and ((g.good.larger ha).and
    (larger_tendsto.eventually (eventually_ge_atTop W.w)))).exists
  symm
  apply eq_of_le_of_rk_ge bot_le
  change loss L (bar ι f) (matrix B) U W a b ≤ _
  rw [e.loss_exact e (hb.fits (by linarith)) hab hx hx' le hx' hy
    ((blocks ..).sends (Divides.refl _) (e.tag l hx' hab) (e.tag m hx' hab)
      (.of_forall fun _ _ _ _ h => blocks_same _ _ _ _ h))]
  refine (rk_mono (e.residual_le ι m hab hx' (blocks p B) g hv h)).trans ?_
  have hv := g.fit m hv hab
  rw [Fits,upright_size,mul_zero,mul_zero] at hv
  rw [hv]
  exact (len _).sb_nonneg _

lemma reeling (h : F ≤ K) (ext : τ.comp (GField.incl h) = ι)
    (e' : L.Works (bar τ (refineSlot h f))) (m : Axes o) (z : 𝓞 K)
    (U : Width o) (hab : a ≤ b) :
    ((L.seg a b).map (reel h z m U)).push (L.entry (bar τ (refineSlot h f)) m U a b) ≤
      L.entry (bar ι f) m U a b := by
  refine e'.op_send e (fits_crumb ..) hab (crumbBar ..) (.of_forall fun i u _ x hx n => ?_)
  change AinfOrder.map p (GField.incl h) (x n) * _ ∈ slotIdeal τ (refineSlot h f) 0 (b-a) i u
  rw [slotIdeal_extension h ext]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hx n))

end Disk.Works
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
