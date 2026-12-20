module

public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Poly.Many
public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.FParts
import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.Cat.NVol

set_option autoImplicit false

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter

namespace OAI.NumberTheory.BSD

open EP

/-! ## Tail under summing widths -/

theorem EP.tendsto_tail_sum {ι α : Type*} {s : ι → Scope} {l : Filter α}
    (u : Finset ι) {W : α → ι → Width}
    (h : ∀ i ∈ u, Tendsto (fun a => W a i) l (tail (s i))) :
    Tendsto (fun a => ∑ i ∈ u, W a i) l (tail (u.biUnion s)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.biUnion_empty]
    intro S hS
    obtain ⟨V, hv, hw⟩ := ((eventually_goodWidthIn ∅).and (show ∀ᶠ V in tail ∅, V ∈ S from hS)).exists
    rw [← hv.2.sum_single] at hw
    rw [Finset.sum_empty] at hw
    change ∀ᶠ _a in l, (0 : Width) ∈ S
    exact Eventually.of_forall (fun _ => hw)
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi, Finset.biUnion_insert]
    exact tendsto_tail_add (h i (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem FParts.eventually_tail_sum {ι : Type*} [Fintype ι] {s : ι → Scope} {t : Scope}
    (h : FParts s t) {P : Width → Prop} (hp : ∀ᶠ V in tail t, P V) :
    ∀ᶠ W in pi (fun i => tail (s i)), P (∑ i, W i) := by
  rw [← h.union] at hp
  exact (tendsto_tail_sum _ (fun i _ => tendsto_pi.mp tendsto_id i)).eventually hp

theorem FParts₂.eventually_tail_add {s t u : Scope} (h : FParts₂ s t u)
    {P : Width → Prop} (hp : ∀ᶠ V in tail u, P V) :
    ∀ᶠ U in tail s, ∀ᶠ V in tail t, P (U+V) :=
  EP.eventually_tail_add (by rwa [h.union])

namespace LexMod

variable [EulerAPI] [AG.stage.GradeAPI] {E : Geo} {C : Stage} [C.Tensor]

section
variable {s t u : Scope} {F : LexMod (widthChart E s) C}
  {G : LexMod (widthChart E t) C} {H : LexMod (widthChart E u) C}

theorem XP₂.volEuler_of_tens (x : IsBox₂ F G H) (h : FParts₂ s t u)
    (hf : F.HasGood) (hg : G.HasGood) (hh : H.HasGood)
    (he : ∀ᶠ U in tail s, ∀ᶠ V in tail t,
      (F.eval U ⊗ₒ G.eval V).vol = (F.eval U).vol * (G.eval V).vol) :
    Split s t H.volEuler F.volEuler G.volEuler := by
  apply split_of_tail
  filter_upwards [h.eventually_tail_add hh.eventually_volEuler, hf.eventually_good,
    he] with U ht hu he
  filter_upwards [ht, hg.eventually_good, he] with V ht hv he
  rw [ht, F.volEuler_eval hu, G.volEuler_eval hv, ← he]
  exact AdditiveInvariant.vol.iso (x.split h U V hu.valid hv.valid)

theorem XP₂.volEuler [C.TensorVol] (x : IsBox₂ F G H) (h : FParts₂ s t u)
    (hf : F.HasGood) (hg : G.HasGood) (hh : H.HasGood) :
    Split s t H.volEuler F.volEuler G.volEuler :=
  x.volEuler_of_tens h hf hg hh (Eventually.of_forall
    (fun _ => Eventually.of_forall fun _ => TensorVol.vol_tens ..))

end

section
variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, LexMod (widthChart E (s i)) C} {G : LexMod (widthChart E t) C}

theorem XP.volEuler_of_tensor (x : IsBox F G) (h : FParts s t)
    (hf : ∀ i, (F i).HasGood) (hg : G.HasGood)
    (he : ∀ᶠ W in pi (fun i => tail (s i)),
      (Obj.tensor (fun i => (F i).eval (W i))).vol = ∏ i, ((F i).eval (W i)).vol) :
    SplitMany s G.volEuler (fun i => (F i).volEuler) := by
  apply SplitMany.of_tail
  filter_upwards [h.eventually_tail_sum hg.eventually_volEuler,
    eventually_pi_tail (fun i => (hf i).eventually_good), he] with W ht hw he
  rw [ht]
  refine (AdditiveInvariant.vol.iso (x.split h W (fun i => (hw i).valid))).trans ?_
  rw [he]
  exact Finset.prod_congr rfl (fun i _ => ((F i).volEuler_eval (hw i)).symm)

theorem XP.volEuler [C.TensorVol] (x : IsBox F G) (h : FParts s t)
    (hf : ∀ i, (F i).HasGood) (hg : G.HasGood) :
    SplitMany s G.volEuler (fun i => (F i).volEuler) :=
  x.volEuler_of_tensor h hf hg (Eventually.of_forall fun _ => Obj.vol_tensor _)

end
end LexMod
end OAI.NumberTheory.BSD
