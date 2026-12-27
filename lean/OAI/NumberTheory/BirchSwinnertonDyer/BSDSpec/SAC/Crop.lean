module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSensors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.JointRules

/-!
Reconstruct a joint realization at any choice of slot representatives.
This file does the indexing — select the flags, transfer the entropy
condition and (for clean stocks) identify the sensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Ordinary

attribute [local instance 2000] Preorder.smallCategory

variable {w : Weights}

lemma Tickets.send_fst (r : Tickets) (m : Bookmarks) :
    (r.send m).1 = r.slot m.1 := rfl

lemma Tickets.send_geom (r : Tickets) (m : Bookmarks) :
    (r.send m).1.P.IsGeom := (r.page m.1).geom

lemma Tickets.send_hits (r : Tickets) (t : Slot) (z : P2.JetIndex)
    (h : r.slot t = z.1) : ∃ y, r.send ⟨t,y⟩ = z := by
  obtain ⟨v,x⟩ := z
  change _ = v at h
  subst v
  obtain ⟨y,rfl⟩ := (r.mark t).surjective x
  exact ⟨y,rfl⟩

theorem clean_stockOf {u} (J : P2.Joint u) (r : Tickets) : Clean (stockOf J r) := by
  intro s t h x
  obtain ⟨y,e⟩ := r.send_hits t (r.send ⟨s,x⟩) (((r.exact s t).mpr h).symm)
  exact ⟨y, fun B => congrArg (fun i => (J.j (poles B) i).level) e.symm⟩

namespace JointRules

structure Reps (r : Tickets) where
  keeps : Set Slot
  faithful : keeps.InjOn r.slot
  hits (v : P2.PencilSlot) : v.P.IsGeom → v ∈ r.slot '' keeps

theorem hasReps (r : Tickets) {I : Type} (s : I → Slot)
    (hd : Pairwise fun i k => ¬ (s i).Same (s k)) :
    ∃ R : Reps r, ∀ i, s i ∈ R.keeps := by
  have h : (Set.range s).InjOn r.slot := by
    rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ e
    exact congrArg s <| by_contra fun ne => hd ne ((r.exact _ _).mp e)
  obtain ⟨t,hst,_,e,ht⟩ := h.exists_subset_injOn_subset_range_eq (Set.subset_univ _)
  refine ⟨⟨t,ht,?_⟩, fun i => hst (Set.mem_range_self _)⟩
  rw [e, Set.image_univ]
  exact r.hits

theorem exists_reps (r : Tickets) : Nonempty (Reps r) :=
  let ⟨R,_⟩ := hasReps r (Empty.elim) (fun {i} => i.elim)
  ⟨R⟩

namespace Reps

variable {r : Tickets} (R : Reps r)

lemma pre (z : P2.JetIndex) (h : z.1.P.IsGeom) :
    ∃ m : Bookmarks, m.1 ∈ R.keeps ∧ r.send m = z := by
  obtain ⟨s,hs,e⟩ := R.hits _ h
  obtain ⟨x,hx⟩ := r.send_hits s z e
  exact ⟨⟨s,x⟩,hs,hx⟩

lemma inj {m n : Bookmarks} (hm : m.1 ∈ R.keeps) (hn : n.1 ∈ R.keeps)
    (e : r.send m = r.send n) : m = n := by
  rcases m with ⟨s,x⟩
  rcases n with ⟨t,y⟩
  have : s = t := R.faithful hm hn (congrArg Sigma.fst e)
  subst t
  have : x = y := (r.mark s).injective (eq_of_heq (Sigma.mk.inj e).2)
  rw [this]

end Reps

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
  {W : P2.Wire C}

theorem exists_back (j : Jets (wire W)) :
    ∃ b, Backed j b := by
  let mk (p : Pole) (m : Bookmarks) : P2.Score (Subobject (W.obj (poles p))) :=
    ⟨j.level p m.1 m.2, j.left _ _ _,
      top_unique (le_iSup_of_le 0 (j.full ..).ge),
      bot_unique (iInf_le_of_le _ (j.bound _ _ _ _ (lt_add_one _)).le)⟩
  have aux (q : P2.Pole) (m : Bookmarks) :
      ∃ x : P2.Score (Subobject (W.obj q)), ∀ p, poles p = q → mk p m ≍ x := by
    obtain ⟨p,rfl⟩ := poles_surjective q
    exact ⟨mk p m, fun a e => by rw [poles_injective e]⟩
  choose b h using aux
  exact ⟨b, fun p s x => congrArg P2.Score.level (eq_of_heq (h _ ⟨s,x⟩ p rfl))⟩

section
variable (j : Jets (wire W))

def back := (exists_back j).choose

lemma backed : Backed j (back j) := (exists_back j).choose_spec

lemma back_nonneg (p) (m) : 0 ≤ back j p m := by
  obtain ⟨p,rfl⟩ := poles_surjective p
  obtain ⟨s,x⟩ := m
  exact (P2.Score.const_le_iff _).mpr (by rw [← backed]; exact j.full ..)

lemma back_upper (p) (m) : back j p m ≤ P2.Score.const m.1.a := by
  obtain ⟨p,rfl⟩ := poles_surjective p
  obtain ⟨s,x⟩ := m
  refine (P2.Score.le_const_iff _).mpr (bot_unique <| iSup_le fun t =>
    iSup_le fun ht => ?_)
  rw [← backed]
  exact (j.bound _ _ _ _ ht).le

lemma back_restricts : W.Restricts (back j) where
  bounded _ _ := ⟨0,_,back_nonneg _ _ _,back_upper _ _ _⟩
  pull {p q} h m t := by
    obtain ⟨p,rfl⟩ := poles_surjective p
    obtain ⟨q,rfl⟩ := poles_surjective q
    obtain ⟨s,x⟩ := m
    rw [← backed, ← backed]
    exact j.restricts ((poles_le ..).mp h) _ _ _

end

namespace Reps

variable {r : Tickets}

open Classical in
def crop (R : Reps r) (j : Jets (wire W)) (p) (z : P2.JetIndex) :=
  if h : z.1.P.IsGeom then back j p (R.pre z h).choose else 0

variable (R : Reps r) (j : Jets (wire W))

lemma crop_send (p : P2.Pole) (m : Bookmarks) (hm : m.1 ∈ R.keeps) :
    R.crop j p (r.send m) = back j p m := by
  rw [crop, _root_.dite_eq_left (r.send_geom m)]
  obtain ⟨a,b⟩ := (R.pre _ (r.send_geom m)).choose_spec
  rw [R.inj a hm b]

lemma crop_level (B : Pole) (s : Slot) (x) (hs : s ∈ R.keeps) :
    j.level B s x = (R.crop j (poles B) (r.send ⟨s,x⟩)).level := by
  rw [R.crop_send _ _ _ hs, backed]

lemma crop_dummy (p z) (h : ¬ z.1.P.IsGeom) : R.crop j p z = 0 := _root_.dite_eq_right h

lemma nonneg (p z) : 0 ≤ R.crop j p z := by
  unfold crop
  split
  · exact back_nonneg _ _ _
  · exact le_rfl

lemma upper (p z) : R.crop j p z ≤ P2.Score.const z.1.a := by
  by_cases h : z.1.P.IsGeom
  · obtain ⟨m,hm,rfl⟩ := R.pre z h
    rw [R.crop_send _ _ _ hm]
    exact back_upper _ _ _
  · rw [R.crop_dummy _ _ _ h]
    exact P2.Score.const_mono (Rat.cast_nonneg.mpr z.1.pos.le)

lemma restricts : W.Restricts (R.crop j) where
  bounded _ _ := ⟨0,_,R.nonneg _ _ _,R.upper _ _ _⟩
  pull {p q} h z t := by
    unfold crop
    split
    · exact (back_restricts j).pull h _ _
    · change Subobject.pull (W.incl h) (if t ≤ 0 then ⊤ else ⊥) =
        (if t ≤ 0 then ⊤ else ⊥)
      split
      · exact Subobject.pull_top _
      · rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]
        exact W.mono _

-- Keep tensor notation definally compatible
set_option smartUnfolding false

variable [SymmetricCategory C] (hw : W.Standard)
variable {I : Type} [Finite I]

include hw in
lemma sensor (d : I → Pole) (x : Subobject (rectangle (wire W) d))
    (hx : P2.IsSensor (W.onRect (R.crop j) (poles ∘ d)) x) : Sensor j d x := by
  refine ((backed j).sensor hw ..).mpr (hx.transfer ?_)
  rintro ⟨i,c|z⟩
  · have a := P2.Readable.atom (W.onRect (back j) (poles ∘ d)) (i,.inl c)
    rw [P2.Wire.onRect_inl] at a ⊢
    exact a
  · rw [P2.Wire.onRect_inr]
    unfold crop
    split
    · rename_i h
      have a := P2.Readable.atom (W.onRect (back j) (poles ∘ d)) (i,.inr (R.pre z h).choose)
      rw [P2.Wire.onRect_inr] at a
      exact a
    · rw [P2.Score.cylinder_zero]
      exact .const _ _

lemma crop_keeps [Linear ℚ C] (hc : Clean (stock W hw j)) (s : Slot) (x) :
    ∃ y, ∀ B, j.level B s x = (R.crop j (poles B) y).level := by
  obtain ⟨t,ht,e⟩ := R.hits (r.slot s) (r.page s).geom
  obtain ⟨y,hy⟩ := hc s t ((r.exact s t).mp e.symm) x
  exact ⟨r.send ⟨t,y⟩, fun B => (hy B).trans (R.crop_level _ _ _ _ ht)⟩

lemma sensor_iff [Linear ℚ C] (hc : Clean (stock W hw j)) (d : I → Pole)
    (x : Subobject (rectangle (wire W) d)) :
    Sensor j d x ↔ P2.IsSensor (W.onRect (R.crop j) (poles ∘ d)) x := by
  refine ⟨fun hx => (((backed j).sensor hw ..).mp hx).transfer ?_, R.sensor j hw _ _⟩
  rintro ⟨i,c|⟨s,z⟩⟩
  · have a := P2.Readable.atom (W.onRect (R.crop j) (poles ∘ d)) (i,.inl c)
    rw [P2.Wire.onRect_inl] at a ⊢
    exact a
  · obtain ⟨y,hy⟩ := R.crop_keeps j hw hc s z
    have eq : back j (poles (d i)) ⟨s,z⟩ = R.crop j (poles (d i)) y := by
      apply P2.Score.ext
      rw [← backed]
      exact congrFun (hy (d i))
    have a := P2.Readable.atom (W.onRect (R.crop j) (poles ∘ d)) (i,.inr y)
    rw [P2.Wire.onRect_inr] at a ⊢
    rw [eq]
    exact a

include hw in
lemma entropy (h : EntropyLaw j) [Nonempty I] (D : I → P2.Pole) :
    P2.EntropyLaw (W.onRect (R.crop j) D) := by
  obtain ⟨d,rfl⟩ : ∃ d, poles ∘ d = D := by
    choose d e using fun i => poles_surjective (D i)
    exact ⟨d, funext e⟩
  refine .of_finite fun S _ x hx => ?_
  exact h I d S x (fun i => R.sensor j hw d _ (hx i))

end Reps
end JointRules
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
