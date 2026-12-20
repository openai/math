module

public import OAI.NumberTheory.BSD.C09.Chart.PiDefs
public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Finite products in a chart

* `OAI.NumberTheory.BSD.Chart.IsPi`: certification by integrality of evaluations & singles.
* `integral_into`, `integral_out`: test integrality entrywise.
* `extd_cutPi`: degree additivity.
* `OAI.NumberTheory.BSD.Palette.exists_isPi`: nonempty products exist (simultaneously
  in all charts on the palette).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Chart
variable {G : Stage} [G.Full] {P : Palette G} {D : Chart P}

namespace Chart

variable {ι : Type} {x y : P.Expr} {a : ι → P.Expr}
section
variable [Finite ι] {e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)}

lemma IsPi.integral_into (h : D.IsPi x a e) {f : P.obj y ⟶ₒ P.obj x} :
    D.Integral y x f ↔ ∀ i, D.Integral y (a i) (((Obj.eval _ i).comp e.hom).comp f) := by
  refine ⟨fun hf i => (h.eval i).comp hf, ?_⟩
  intro hf
  classical
  cases nonempty_fintype ι
  have hall := integral_sum (s := Finset.univ) (fun i _ => (h.single i).comp (hf i))
  convert hall using 1
  ext v
  simp only [Hom.sum_apply, Hom.comp_apply, Iso.hom_apply, eval_apply, ← map_sum,
    sum_single, e.symm_apply_apply]

lemma IsPi.integral_out [DecidableEq ι] (h : D.IsPi x a e) {f : P.obj x ⟶ₒ P.obj y} :
    D.Integral x y f ↔ ∀ i, D.Integral (a i) y
      (f.comp (e.symm.hom.comp (Obj.single (fun j => P.obj (a j)) i))) := by
  refine ⟨fun hf i => hf.comp (h.single i), ?_⟩
  intro hf
  cases nonempty_fintype ι
  have hall := integral_sum (s := Finset.univ) (fun i _ => (hf i).comp (h.eval i))
  convert hall using 1
  ext v
  simp only [Hom.sum_apply, Hom.comp_apply, Iso.hom_apply, eval_apply, ← map_sum,
    sum_single, e.symm_apply_apply]

lemma IsPi.integral_entries (h : D.IsPi x a e) {κ : Type} [Finite κ]
    {b : κ → P.Expr} {e' : P.obj y ≅ₒ G.pi fun j => P.obj (b j)}
    (h' : D.IsPi y b e') {f : P.obj x ⟶ₒ P.obj y} :
    D.Integral x y f ↔ ∀ j i, D.Integral (a i) (b j)
      ((e'.hom.comp (f.comp e.symm.hom)).entry j i) := by
  classical
  simp only [h'.integral_into, h.integral_out, Hom.entry_eq]
  rfl

end

/-- A split projection out of `U` gives degree additivity there. -/
lemma Integral.extd_split {f : P.obj x ⟶ₒ P.obj y} (hf : D.Integral x y f)
    {g : P.obj y ⟶ₒ P.obj x} (hg : D.Integral y x g) (h : Function.LeftInverse f g)
    (U : (P.obj x).Cut) (hU : g.map (f.map U) ≤ U) :
    (D.d x).extd U = (D.d x).extd (U ⊓ f.ker) + (D.d y).extd (f.map U) := by
  apply le_antisymm (hf.le_ker_add U)
  have hb : (U ⊓ f.ker) ⊓ g.map (f.map U) = ⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨hv, hv'⟩ := Cut.mem_inf.mp hv
    obtain ⟨w,-,rfl⟩ := Hom.mem_map.mp hv'
    have hw := Hom.mem_ker.mp (Cut.mem_inf.mp hv).2
    rw [h] at hw
    simp [hw]
  have ht : (U ⊓ f.ker) ⊔ g.map (f.map U) = U := by
    refine le_antisymm (sup_le inf_le_left hU) ?_
    intro v hv
    have hs : g (f v) ∈ g.map (f.map U) :=
      Hom.mem_map.mpr ⟨_, Hom.mem_map.mpr ⟨_,hv,rfl⟩, rfl⟩
    exact Cut.mem_sup.mpr ⟨v - g (f v), Cut.mem_inf.mpr
      ⟨U.sub_mem hv (hU hs), by rw [Hom.mem_ker, map_sub, h, sub_self]⟩, _, hs, sub_add_cancel ..⟩
  have h1 := (D.d x).supermod_extd (U ⊓ f.ker) (g.map (f.map U))
  rw [hb,ht,Degree.extd_bot,zero_add] at h1
  have h2 := hg.le_ker_add (f.map U)
  rw [Hom.ker_eq_bot.mpr h.injective, inf_bot_eq, Degree.extd_bot, zero_add] at h2
  exact (add_le_add le_rfl h2).trans h1

section
variable [Fintype ι] {e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)}

private lemma peel (h : D.IsPi x a e)
    (U : (i : ι) → (P.obj (a i)).Cut) (i : ι) :
    (D.d x).extd (e.symm.cut (Cut.pi U)) =
    (D.d x).extd (e.symm.cut (Cut.pi U) ⊓ ((Obj.eval _ i).comp e.hom).ker) +
      (D.d (a i)).extd (U i) := by
  classical
  have hm : ((Obj.eval _ i).comp e.hom).map (e.symm.cut (Cut.pi U)) = U i := by
    rw [Hom.comp_map, ← Iso.cut_eq_map, Iso.cut_symm_cut, Cut.eval_map_pi]
  rw [(h.eval i).extd_split (h.single i) _ _ _, hm]
  · intro v
    simp [Iso.hom_apply]
  · rw [hm, Hom.comp_map, ← Iso.cut_eq_map]
    apply e.symm.cut.monotone
    apply Hom.map_le.mpr
    intro v hv
    apply Cut.mem_pi.mpr
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simpa using hv
    · simp [hji]

lemma IsPi.extd_cutPi (h : D.IsPi x a e)
    (U : (i : ι) → (P.obj (a i)).Cut) :
    (D.d x).extd (e.symm.cut (Cut.pi U)) = ∑ i, (D.d (a i)).extd (U i) := by
  classical
  suffices ∀ s : Finset ι,
      (D.d x).extd (e.symm.cut (Cut.pi fun i => if i ∈ s then U i else ⊥)) =
      ∑ i ∈ s, (D.d (a i)).extd (U i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [peel h _ i, Finset.sum_insert hi, ← ih, add_comm,
        ite_eq_left (Finset.mem_insert_self ..)]
    congr 2
    ext v
    simp only [Cut.mem_inf, ← Iso.comap_eq_cut, Hom.mem_comap, Cut.mem_pi, Hom.mem_ker,
      Hom.comp_apply, eval_apply]
    constructor
    · rintro ⟨h1,h2⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simp [h2]
      · simpa [hj] using h1 j
    · intro h1
      have h2 : e.hom v i = 0 := by simpa [hi] using h1 i
      refine ⟨fun j => ?_,h2⟩
      rcases eq_or_ne j i with rfl | hj
      · simp [h2]
      · simpa [hj] using h1 j

lemma IsPi.extd_top (h : D.IsPi x a e) :
    (D.d x).extd ⊤ = ∑ i, (D.d (a i)).extd ⊤ := by
  simpa only [Cut.pi_top, map_top] using h.extd_cutPi (fun _ => ⊤)

end

lemma IsPi.reg_cutPi [Finite ι] {e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)}
    (h : D.IsPi x a e) (U : (i : ι) → (P.obj (a i)).Cut) :
    (D.d x).reg (e.symm.cut (Cut.pi U)) ↔ ∀ i, (D.d (a i)).reg (U i) := by
  cases nonempty_fintype ι
  rw [← Degree.extd_ne_bot, h.extd_cutPi]
  simp [WithBot.sum_eq_bot_iff]

lemma IsPi.d_cutPi [Fintype ι] {e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)}
    (h : D.IsPi x a e) {U : (i : ι) → (P.obj (a i)).Cut}
    (hr : ∀ i, (D.d (a i)).reg (U i)) :
    (D.d x).d (e.symm.cut (Cut.pi U)) = ∑ i, (D.d (a i)).d (U i) := by
  apply WithBot.coe_injective
  rw [← Degree.extd_eq _ ((h.reg_cutPi U).mpr hr), h.extd_cutPi, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun i _ => Degree.extd_eq _ (hr i)

end Chart

namespace Palette

variable (P)

private theorem step {ι : Type} [Finite ι] (a : ι → P.Expr) (i : ι)
    (x : P.Expr) (e : P.obj x ≅ₒ G.pi fun j : {j // j ≠ i} => P.obj (a j))
    (h : ∀ D : Chart P, D.IsPi x (fun j : {j // j ≠ i} => a j) e) :
    ∃ y e', ∀ D : Chart P, D.IsPi y a e' := by
  let ι' := {j // j ≠ i}
  let A := fun j => P.obj (a j)
  let B := fun j : ι' => A j.val
  let c : G.pi A ≅ₒ A i ×ₒ G.pi B := ⟨
    (Obj.eval _ i).prod (Hom.pi fun j => Obj.eval _ j.val),
    by classical exact (Equiv.piSplitAt i fun j => A j).bijective⟩
  let e' := (P.pairIso (a i) x).trans (((Iso.refl _).prod e).trans c.symm)
  have hsplit v : c (e' v) = ((P.pairIso _ _ v).1, e ((P.pairIso _ _ v).2)) :=
    c.apply_symm_apply _
  have hleft v : e' v i = P.fst _ _ v :=
    congrArg Prod.fst (hsplit v)
  have hright v (j : ι') : e' v j.val = e (P.snd _ _ v) j :=
    congrArg (fun p => p.2 j) (hsplit v)
  refine ⟨_, e', fun D => ⟨?_,?_⟩⟩
  · intro j
    by_cases hj : j = i
    · subst j
      convert D.integral_fst (a i) x using 1
      exact Hom.ext hleft
    · convert ((h D).eval ⟨j,hj⟩).comp (D.integral_snd (a i) x) using 1
      exact Hom.ext fun v => hright v ⟨j,hj⟩
  · intro _ j
    by_cases hj : j = i
    · subst j
      convert D.integral_inl (a i) x using 1
      apply Hom.ext
      intro v
      change e'.symm (Obj.single A i v) = (P.pairIso ..).symm (v,0)
      apply e'.injective
      apply c.injective
      rw [e'.apply_symm_apply, hsplit, Iso.apply_symm_apply]
      change (Obj.single A i v i, fun j : ι' => Obj.single A i v j.val) = (v,e 0)
      rw [map_zero,single_apply_same]
      congr 1
      exact funext fun j => single_apply_of_ne j.prop _
    · convert (D.integral_inr (a i) x).comp ((h D).single ⟨j,hj⟩) using 1
      apply Hom.ext
      intro v
      change e'.symm (Obj.single A j v) =
        (P.pairIso ..).symm (0,e.symm (Obj.single B ⟨j,hj⟩ v))
      apply e'.injective
      apply c.injective
      rw [e'.apply_symm_apply, hsplit, Iso.apply_symm_apply]
      change (Obj.single A j v i, fun l : ι' => Obj.single A j v l.val) = (0,e (e.symm _))
      rw [e.apply_symm_apply, single_apply_of_ne (Ne.symm hj)]
      congr 1
      funext l
      rcases eq_or_ne l ⟨j,hj⟩ with rfl | hl
      · simp
      · rw [single_apply_of_ne hl, single_apply_of_ne]
        exact fun h => hl (Subtype.ext h)

theorem exists_isPi {ι : Type} [Finite ι] [Nonempty ι] (a : ι → P.Expr) :
    ∃ x e, ∀ D : Chart P, D.IsPi x a e := by
  classical
  induction hcard : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    let i : ι := Classical.ofNonempty
    let ι' := {j // j ≠ i}
    by_cases h : Nonempty ι'
    · have hlt : Nat.card ι' < n := by
        cases nonempty_fintype ι
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      obtain ⟨x,e,he⟩ := ih _ hlt (fun j : ι' => a j.val) rfl
      exact step P a i x e he
    have hu (j : ι) : j = i := by
      by_contra hj
      exact h ⟨⟨j,hj⟩⟩
    let A := fun j => P.obj (a j)
    let e : A i ≅ₒ G.pi A := ⟨Obj.single A i, by
      refine ⟨fun x y hxy => ?_, fun f => ⟨f i,?_⟩⟩
      · simpa using congrArg (fun f : G.pi A => f i) hxy
      · funext j
        obtain rfl := hu j
        exact single_apply_same ..
      ⟩
    refine ⟨a i,e,fun D => ⟨?_,?_⟩⟩
    · intro j
      obtain rfl := hu j
      convert D.integral_id (a i) using 1
      exact Hom.ext (single_apply_same (A := A) i)
    · intro dec j
      obtain rfl := hu j
      cases Subsingleton.elim dec (fun x y => Classical.propDecidable (x = y))
      convert D.integral_id (a i) using 1
      exact Hom.ext e.symm_apply_apply

end Palette
end OAI.NumberTheory.BSD

/-! ## Finite direct sums of maps -/

namespace OAI.NumberTheory.BSD.Chart.IsPi
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full] {P : Palette G} {D : Chart P}
variable {ι : Type} [Finite ι] {x y : P.Expr} {a b : ι → P.Expr}
  {e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)}
  {e' : P.obj y ≅ₒ G.pi fun i => P.obj (b i)}

/-- Transport across an isometric identification. -/
lemma trans (ha : D.IsPi x a e) {c : P.obj y ≅ₒ P.obj x}
    (hc : D.Isom y x c) : D.IsPi y a (c.trans e) := by
  constructor
  · intro i
    exact (ha.eval i).comp hc.hom
  · intro _ i
    convert hc.symm_hom.comp (ha.single i) using 1
    apply Hom.ext
    intro v
    apply (c.trans e).injective
    simp [Iso.hom_apply]

section

variable (ha : D.IsPi x a e) (hb : D.IsPi y b e')
  {g : (i : ι) → P.obj (a i) ⟶ₒ P.obj (b i)}
  {f : P.obj x ⟶ₒ P.obj y}
  (h : ∀ v i, e' (f v) i = g i (e v i))
include ha hb h

lemma integral_pi (hg : ∀ i, D.Integral (a i) (b i) (g i)) :
    D.Integral x y f := by
  rw [hb.integral_into]
  intro i
  convert (hg i).comp (ha.eval i) using 1
  exact Hom.ext fun v => h v i

lemma satMono_pi (hg : ∀ i, D.SatMono (a i) (b i) (g i)) :
    D.SatMono x y f := by
  refine ⟨ha.integral_pi hb h (fun i => (hg i).integral), ?_, ?_⟩
  · intro v w hv
    apply e.injective
    funext i
    apply (hg i).injective
    rw [← h, ← h, hv]
  · cases nonempty_fintype ι
    have eq : f.range = e'.symm.cut (Cut.pi fun i => (g i).range) := by
      rw [← e'.comap_eq_cut]
      ext w
      rw [Hom.mem_comap, Iso.hom_apply, Cut.mem_pi, Hom.mem_range]
      simp only [Hom.mem_range]
      constructor
      · rintro ⟨v,rfl⟩ i
        exact ⟨_, (h v i).symm⟩
      · intro hw
        choose v hv using hw
        refine ⟨e.symm v, e'.injective ?_⟩
        funext i
        rw [h, e.apply_symm_apply]
        exact hv i
    rw [ha.extd_top, eq, hb.extd_cutPi]
    exact Finset.sum_congr rfl fun i _ => (hg i).eq

lemma strictEpi_pi (hg : ∀ i, D.StrictEpi (a i) (b i) (g i)) :
    D.StrictEpi x y f := by
  refine ⟨ha.integral_pi hb h (fun i => (hg i).integral), ?_, ?_⟩
  · intro w
    choose v hv using fun i => (hg i).surjective (e' w i)
    refine ⟨e.symm v, e'.injective ?_⟩
    funext i
    rw [h,e.apply_symm_apply]
    exact hv i
  · cases nonempty_fintype ι
    have eq : f.ker = e.symm.cut (Cut.pi fun i => (g i).ker) := by
      rw [← e.comap_eq_cut]
      ext v
      simp only [Hom.mem_ker, Hom.mem_comap, Cut.mem_pi, Iso.hom_apply]
      rw [← e'.injective.eq_iff, map_zero]
      exact funext_iff.trans (forall_congr' fun i => by rw [h]; rfl)
    rw [ha.extd_top, eq, ha.extd_cutPi, hb.extd_top, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hg i).eq

end

lemma isom_pi (ha : D.IsPi x a e) (hb : D.IsPi y b e')
    {c : (i : ι) → P.obj (a i) ≅ₒ P.obj (b i)}
    {f : P.obj x ≅ₒ P.obj y} (h : ∀ v i, e' (f v) i = c i (e v i))
    (hc : ∀ i, D.Isom (a i) (b i) (c i)) :
    D.Isom x y f :=
  SatMono.isom <| ha.satMono_pi hb h (fun i => (hc i).satMono)

lemma unique (ha : D.IsPi x a e)
    {d : P.obj y ≅ₒ G.pi fun i => P.obj (a i)}
    (hb : D.IsPi y a d) :
    D.Isom x y (e.trans d.symm) :=
  ha.isom_pi hb (by simp) (fun i => D.isom_refl (a i))

lemma strictEpi_eval (ha : D.IsPi x a e) (i : ι) :
    D.StrictEpi x (a i) ((Obj.eval _ i).comp e.hom) := by
  classical
  apply (ha.eval i).strictEpi_of_split (ha.single i)
  ext v
  simp [Iso.hom_apply]

lemma satMono_single [DecidableEq ι] (ha : D.IsPi x a e) (i : ι) :
    D.SatMono (a i) x (e.symm.hom.comp (Obj.single (fun j => P.obj (a j)) i)) := by
  apply (ha.single i).satMono_of_split (ha.eval i)
  ext v
  simp [Iso.hom_apply]

end OAI.NumberTheory.BSD.Chart.IsPi
