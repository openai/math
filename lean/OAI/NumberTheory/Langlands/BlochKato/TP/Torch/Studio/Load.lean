module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Watts

/-!
# Tape decode
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

def hue (F : GField) : 𝓞 F →+* K := F.emb.comp (algebraMap (𝓞 F) F)

lemma hue_mem (F : GField) (z) : hue F z ∈ F.subfield :=
  LField.emb_mem_subfield _

lemma hue_inj (F : GField) : Function.Injective (hue F) :=
  F.emb.injective.comp (FaithfulSMul.algebraMap_injective ..)

lemma cap_hue {F : GField} {z : 𝓞 F} {n : ℕ} {w ε : ℝ} (hε : 0 ≤ ε)
    (hz : house (z : F) ≤ Real.exp (n.factorial * (w+ε))) (x : PinPoint) :
    x.abv (hue F z) ≤ cap n (sky w) ε x := by
  by_cases h : x.rational = noon
  · rw [cap, sky_arch h, speck_arch h, mul_one]
    exact (pin_house h _).trans hz
  · apply (sealed _ h).trans
    rw [cap, sky_finite h, zero_add, Real.one_le_exp_iff]
    exact mul_nonneg (fac_pos _).le (mul_nonneg hε (speck_pos _).le)

namespace Slate

variable (R : Slate g μ) (F : GField) (W : (frame g).Width)

def loadSheet (n) : sheet F R.m n →+ Poly μ :=
  AddMonoidHom.mk' (fun v => R.pack n (hue F ∘ v)) fun _ _ => by
    rw [← map_add (R.pack n)]
    exact congrArg _ (funext fun _ => map_add (hue F) ..)

def load (n) (x : vec F R.m W n) : Poly μ :=
  R.loadSheet F n (writeSheet n x)

lemma load_inj (n) : Function.Injective (R.load F W n) := by
  intro x y h
  have he : hue F ∘ writeSheet n x = hue F ∘ writeSheet n y := R.pack_inj n h
  rw [← print_write n x, ← print_write n y]
  exact congrArg _ (funext fun j => hue_inj _ (congrFun he j))

variable {F W} {i : Pool}

lemma valid_loadSheet {x : Run i (sheet F R.m)} (h : Controlled W.w x) :
    Valid (R.pad F W) (alter (fun n => R.loadSheet F n) x) := by
  intro a
  refine mem_book.mpr ⟨mem_over.mpr (.of_forall fun _ => R.over_pack (fun _ => hue_mem ..)),
    (mem_bound omega_free).mpr ?_, (R.mem_rect_iff _).mpr (.of_forall fun _ => R.fits_pack ..)⟩
  intro ε hε
  obtain ⟨b,hb⟩ := h
  filter_upwards [hb,gauge_high b (lt_add_of_pos_right _ hε)] with n hn he
  exact R.bound_pack (fun _ j => cap_hue hε.le ((hn _ j).trans he) _)

lemma valid_load (x : Run i (vec F R.m W)) :
    Valid (R.pad F W) (alter (R.load F W) x) :=
  R.valid_loadSheet (Controlled.write x)

lemma sung_loadSheet {x : Run i (sheet F R.m)} (h : Controlled W.w x)
    {y : Run i (vec F R.m W)}
    (e : ∀ n j, printSheet W n (x n j) = y n j) :
    sing g (alter (fun n => R.loadSheet F n) x) = sing g (alter (R.load F W) y) := by
  have ht : Low g (x - alter writeSheet y) :=
    (h.sub (Controlled.write y)).error W (by
      intro n j
      change printSheet W n (x n j - writeSheet n (y n j)) = 0
      rw [map_sub, print_write,e, sub_self])
  refine sing_eq.mpr ((ht.post (fun n => R.loadSheet F n)).congr ?_)
  exact .of_forall fun n _ => map_sub (R.loadSheet F n) ..

variable (F W)

lemma load_ok : VoiceOK g (R.load F W) := by
  intro i x y
  rw [← R.sung_loadSheet ((Controlled.write x).add (Controlled.write y))
    (y := x + y) (by intro n j; rw [map_add,print_write,print_write]; rfl), ← map_add]
  exact congrArg _ (funext fun n => funext fun _ => map_add (R.loadSheet F n) ..)

def decoder : Tune (chorus g (vec F R.m W)) (song g (R.pad F W)) :=
  enter (R.load_ok F W).tune (by
    intro _ z
    obtain ⟨x,rfl⟩ := sing_onto z
    exact ⟨_,R.valid_load x,rfl⟩)


end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
