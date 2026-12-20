module

public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Topology
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Induction
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub

/-!
# Intertwining after specialization

A closed sub-ring relation.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

open Sheet Arr Filter Topology

variable {W : Coh} {v : W.Place} {h : ℝ} {A B : W.C.Ob}

/-- `k` in the local category intertwines the specializations of `f g`. -/
structure SpecIntertwines (v : W.Place) (h : ℝ) (A B : W.C.Ob)
    (k : W.C.Arr) (f g : W.G.Arr) : Prop where
  on : k :ₒ v.red h A ⟶ v.red h B
  left : v.Specializable h A A f
  right : v.Specializable h B B g
  eq : v.shadow h B B g ⊚ k = k ⊚ v.shadow h A A f

namespace SpecIntertwines
variable {k : W.C.Arr} {f g f' g' : W.G.Arr}

lemma mk' (hk : k :ₒ v.red h A ⟶ v.red h B) {s t}
    (hf : v.Specializes h A A f s) (hg : v.Specializes h B B g t) (he : t ⊚ k = k ⊚ s) :
    v.SpecIntertwines h A B k f g :=
  ⟨hk,hf.specializable,hg.specializable, by rw [hf.shadow, hg.shadow, he]⟩

variable [W.Strict]

lemma id (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hk : k :ₒ v.red h A ⟶ v.red h B) :
    v.SpecIntertwines h A B k (W.η.ob A).id (W.η.ob B).id :=
  mk' hk (v.specializes_id p a) (v.specializes_id p b) (by rwₒ [id_comp, comp_id])

lemma comp (s : v.SpecIntertwines h A B k f g)
    (t : v.SpecIntertwines h A B k f' g') (e : v.Extended) :
    v.SpecIntertwines h A B k (f ⊚ f') (g ⊚ g') := by
  have := s.on
  exact mk' s.on (s.left.specializes.comp t.left.specializes e)
    (s.right.specializes.comp t.right.specializes e)
    (by rwₒ [comp_assoc, t.eq, ← comp_assoc, s.eq, comp_assoc])

lemma sub (s : v.SpecIntertwines h A B k f g)
    (t : v.SpecIntertwines h A B k f' g') (e : v.Extended) :
    v.SpecIntertwines h A B k (f - f') (g - g') := by
  have := s.on
  exact mk' s.on (s.left.specializes.sub t.left.specializes e)
    (s.right.specializes.sub t.right.specializes e)
    (by rwₒ [sub_comp, t.eq, s.eq, comp_sub])

private lemma bound (s : v.SpecIntertwines h A B k f g)
    (l : v.Specializable h A A f') (r : v.Specializable h B B g')
    (e : v.Extended) :
    W.charge.arr (v.shadow h B B g' ⊚ k - k ⊚ v.shadow h A A f') ≤
      v.weight * h * dist g' g + v.weight * h * dist f f' := by
  have := s.on
  rwₒ [← sub_chain (g := v.shadow h B B g ⊚ k), ← sub_comp, s.eq, ← comp_sub]
  have la : W.charge.loc.Local (v.shadow h A A f - v.shadow h A A f').im :=
    Charge.loc_local.mpr ((v.tor_red l.nonneg A).strict.of_le (by wt))
  have lb : W.charge.loc.Local (v.shadow h B B g' - v.shadow h B B g).im :=
    Charge.loc_local.mpr ((v.tor_red l.nonneg B).strict.of_le (by wt))
  exact (W.charge.loc.arr_add_le (lb.comp_right k) (la.comp_left k)).trans
    (add_le_add
      ((W.charge.loc.arr_comp_le_left lb k).trans (r.specializes.arr_sub_le s.right.specializes e))
      ((W.charge.loc.arr_comp_le_right k la).trans (s.left.specializes.arr_sub_le l.specializes e)))

lemma isClosed (e : v.Extended) :
    IsClosed {x : W.G.Arr × W.G.Arr | v.SpecIntertwines h A B k x.1 x.2} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  change ∃ᶠ y in 𝓝 x, v.SpecIntertwines h A B k y.1 y.2 at hx
  obtain ⟨_,w⟩ := hx.exists
  have hk := w.on
  have l : v.Specializable h A A x.1 :=
    isClosed_iff_frequently.mp ((e.isClosed_specializable ..).preimage continuous_fst)
      x (hx.mono fun _ s => s.left)
  have r : v.Specializable h B B x.2 :=
    isClosed_iff_frequently.mp ((e.isClosed_specializable ..).preimage continuous_snd)
      x (hx.mono fun _ s => s.right)
  refine ⟨hk,l,r,?_⟩
  have hz : v.shadow h B B x.2 ⊚ k - k ⊚ v.shadow h A A x.1 = (v.red h A).zero (v.red h B) := by
    rwₒ [eq_zero_iff_im]
    symm
    apply v.eq_of_charge_red (A := B) l.nonneg (by wt) bot_le
    have t : Tendsto (fun y => v.weight * h * dist x.2 y.2 + v.weight * h * dist y.1 x.1)
        (𝓝 x) (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := x.2)).dist (continuous_snd.tendsto x)).const_mul (v.weight*h)).add
        (((continuous_fst.tendsto x).dist (tendsto_const_nhds (x := x.1))).const_mul (v.weight*h))
    rw [Charge.zero]
    exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds t
      (hx.mono fun _ s => bound s l r e)
  refine Arr.ext (by wt) (by wt) ?_
  intro i
  apply sub_eq_zero.mp
  rwₒ [← sub_apply, hz]
  rfl

end SpecIntertwines
end OAI.NumberTheory.BSD.RADCOM.Coh.Place

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

open Sheet Arr Ob

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ} {A B : W.C.Ob}
variable {α : Type*} [MeasurableSpace α] {G : Set (Set α)}

lemma Extended.specIntertwines_of_generateFrom (e : v.Extended)
    (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (L : Label (W.η.ob A).End α) (M : Label (W.η.ob B).End α)
    {k} (hk : k :ₒ v.red h A ⟶ v.red h B)
    (gen : MeasurableSpace.generateFrom G = ‹MeasurableSpace α›)
    (basic : ∀ s ∈ G, v.SpecIntertwines h A B k (L.proj s) (M.proj s))
    (s) : v.SpecIntertwines h A B k (L.proj s) (M.proj s) := by
  have i := SpecIntertwines.id p a b hk
  refine L.event_induction₂ M gen (fun x y => v.SpecIntertwines h A B k x.arr y.arr)
    ?_ ?_ (fun _ _ h => i.sub h e) (fun _ _ _ _ h t => h.comp t e) basic s
  · exact (SpecIntertwines.isClosed e).preimage
      ((Hom.continuous_arr.comp continuous_fst).prodMk
        (Hom.continuous_arr.comp continuous_snd))
  · rw [← sub_self 1, ← sub_self 1]
    exact i.sub i e

lemma Extended.specializable_of_generateFrom (e : v.Extended)
    (p : 0 ≤ h) (a : W.Bundle A)
    (L : Label (W.η.ob A).End α)
    (gen : MeasurableSpace.generateFrom G = ‹MeasurableSpace α›)
    (basic : ∀ s ∈ G, v.Specializable h A A (L.proj s))
    (s) : v.Specializable h A A (L.proj s) := by
  refine (e.specIntertwines_of_generateFrom p a a L L
    (k := (v.red h A).id) (by wt) gen ?_ s).left
  exact fun t ht => ⟨by wt,basic t ht,basic t ht,by rwₒ [id_comp, comp_id]⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
