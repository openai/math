module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Coordinating steps across a sublattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


namespace Step

open Set

variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]

def proj (F : Score X) (g : CompleteLatticeHom X Y) : Score Y where
  ge t := g (F.ge t)
  ge_eq t := by rw [F.ge_eq t]; simp_rw [map_iInf]
  iSup_ge_eq_top := by rw [← map_iSup]; simp
  iInf_ge_eq_bot := by rw [← map_iInf]; simp

theorem projFin {F : Score X} (h : F.FiniteStep) (g : CompleteLatticeHom X Y) :
    (proj F g).FiniteStep :=
  (Finite.image g h).subset (by rintro _ ⟨t,rfl⟩; exact mem_image_of_mem g (mem_range_self t))

theorem endpoints {F : Score X} (h : F.FiniteStep) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 < b ∧ F.ge a = ⊤ ∧ F.ge b = ⊥ := by
  obtain ⟨_,⟨t,rfl⟩,max⟩ := Finite.exists_maximalFor id _ h (range_nonempty _)
  obtain ⟨_,⟨u,rfl⟩,min⟩ := Finite.exists_minimalFor id _ h (range_nonempty _)
  refine ⟨t ⊓ 0, u ⊔ 1, inf_le_right, zero_lt_one.trans_le le_sup_right, ?_, ?_⟩
  · rw [← F.iSup_ge_eq_top]
    apply le_antisymm (le_iSup _ _)
    refine le_trans (iSup_le fun s => ?_) (F.ge_antitone inf_le_left)
    rcases le_total t s with l|l
    · exact F.ge_antitone l
    · exact max (mem_range_self s) (F.ge_antitone l)
  · rw [← F.iInf_ge_eq_bot]
    refine le_antisymm ((F.ge_antitone le_sup_left).trans (le_iInf fun s => ?_)) (iInf_le _ _)
    rcases le_total s u with l|l
    · exact F.ge_antitone l
    · exact min (mem_range_self s) (F.ge_antitone l)

structure Stage (X : Type*) [CompleteLattice X] where
  ok : X → Prop
  bot : ok ⊥
  top : ok ⊤
  sup {x y} : ok x → ok y → ok (x ⊔ y)
  inf {x y} : ok x → ok y → ok (x ⊓ y)

namespace Stage

variable (s : Stage X) {ι κ : Type*}

def Valid (f : ι → X) : Prop := (range f).Finite ∧ ∀ i, s.ok (f i)

def dual : Stage Xᵒᵈ := ⟨s.ok,s.top,s.bot,s.inf,s.sup⟩

theorem finSup {u : Set X} (h : u.Finite) (h' : ∀ x ∈ u, s.ok x) : s.ok (sSup u) := by
  induction u, h using Finite.induction_on with
  | empty => rw [sSup_empty]; exact s.bot
  | @insert x u _ _ ih =>
    rw [sSup_insert]
    exact s.sup (h' x (mem_insert ..)) (ih fun y hy => h' y (.inr hy))

theorem iSup {f : ι → X} (h : s.Valid f) (p : κ → ι → Prop) :
    s.Valid (fun t => ⨆ i, ⨆ (_ : p t i), f i) := by
  have : s.Valid (fun t => sSup (f '' {i | p t i})) := by
    refine ⟨(h.1.powerset.image sSup).subset ?_, fun t =>
      s.finSup (h.1.subset (image_subset_range ..)) ?_⟩
    · rintro _ ⟨t,rfl⟩; exact mem_image_of_mem _ (image_subset_range ..)
    · rintro _ ⟨i,_,rfl⟩; exact h.2 i
  simpa only [sSup_image, mem_ofPred_eq] using this

theorem iInf {f : ι → X} (h : s.Valid f) (p : κ → ι → Prop) :
    s.Valid (fun t => ⨅ i, ⨅ (_ : p t i), f i) :=
  s.dual.iSup (f := f) h p

theorem ge {F : Score X} (h : s.Valid F.gt) : s.Valid F.ge := by
  rw [funext F.ge_eq_iInf_gt]; exact s.iInf h _


theorem lift (g : CompleteLatticeHom X Y) (hg : ∀ y, ∃ x, s.ok x ∧ g x = y)
    {F : Score Y} (h : F.FiniteStep) :
    ∃ G : Score X, s.Valid G.ge ∧ proj G g = F := by
  obtain ⟨a,b,ha,hb,hu,hl⟩ := endpoints h
  choose f hf ef using hg
  let r t := if t ≤ a then (⊤ : X) else if b ≤ t then ⊥ else f (F.ge t)
  have vr : s.Valid r := by
    refine ⟨(((Finite.image f h).insert ⊥).insert ⊤).subset ?_, ?_⟩
    · rintro _ ⟨t,rfl⟩
      unfold r
      split_ifs
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (mem_image_of_mem _ (mem_range_self t)))
    · intro t; unfold r; split_ifs
      exacts [s.top,s.bot,hf _]
  have er (t) : g (r t) = F.ge t := by
    unfold r
    split_ifs with hx hy
    · rw [map_top, top_unique (hu.ge.trans (F.ge_antitone hx))]
    · rw [map_bot, bot_unique ((F.ge_antitone hy).trans hl.le)]
    · exact ef _
  let q t := ⨆ x, ⨆ (_ : t ≤ x), r x
  have eq (t) : g (q t) = F.ge t := by
    simp_rw [q, map_iSup, er]
    exact le_antisymm (iSup₂_le fun _ l => F.ge_antitone l) (le_iSup₂_of_le t le_rfl le_rfl)
  have mono : Antitone q := fun _ _ l =>
    iSup₂_le fun x l' => le_iSup₂_of_le x (l.trans l') le_rfl
  have hi : (⨆ t, q t) = ⊤ :=
    top_unique (le_iSup_of_le a <| le_iSup₂_of_le a le_rfl (by simp [r]))
  have lo : (⨅ t, q t) = ⊥ :=
    bot_unique (iInf_le_of_le b <| iSup₂_le fun t l => by
      rw [show r t = _ from ite_eq_right (ha.trans_lt (hb.trans_le l)).not_ge, ite_eq_left l])
  refine ⟨Score.ofAntitone q mono hi lo, s.iInf (s.iSup vr _) _, ?_⟩
  refine Score.ext (funext fun t => ?_)
  change g (⨅ x, ⨅ (_ : x < t), q x) = _
  simp_rw [map_iInf, eq]
  exact (F.ge_eq t).symm

end Stage
end Step
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
