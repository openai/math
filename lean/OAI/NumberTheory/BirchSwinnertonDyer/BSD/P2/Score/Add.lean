module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Levels
import Mathlib.Tactic.Linarith


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.P2.Score
open SharedCat

variable {L : Type*} [CompleteLattice L]
variable (f g : Score L)

def sumCut (t : ℝ) := ⨅ a, ⨅ b, ⨅ (_ : a + b < t), f.level a ⊔ g.level b

variable {f g} {x : L} {t a b : ℝ}

theorem le_sumCut_iff : x ≤ sumCut f g t ↔
    ∀ a b, a + b < t → x ≤ f.level a ⊔ g.level b := by
  simp [sumCut]

theorem inf_le_sumCut (hs : t ≤ a + b) :
    f.level a ⊓ g.level b ≤ sumCut f g t := by
  rw [le_sumCut_iff]
  intro c d h
  rcases le_total c a with ha|ha
  · exact inf_le_left.trans ((f.antitone ha).trans le_sup_left)
  · exact inf_le_right.trans ((g.antitone (by linarith)).trans le_sup_right)


theorem sumCut_le_sup (hs : a + b < t) : sumCut f g t ≤ f.level a ⊔ g.level b :=
  le_sumCut_iff.mp le_rfl _ _ hs

variable [HasGap L]

instance : Add (Score L) := ⟨fun f g => {
  level := sumCut f g
  left t := by
    refine le_antisymm (le_iInf₂ fun s h => le_sumCut_iff.mpr
      fun a b hab => sumCut_le_sup (hab.trans h)) (le_sumCut_iff.mpr ?_)
    intro a b h
    obtain ⟨s,h₁,h₂⟩ := exists_between h
    exact iInf₂_le_of_le s h₂ (sumCut_le_sup h₁)
  exhaustive := by
    apply top_unique
    rw [← (f ⊓ g).exhaustive]
    exact iSup_mono' fun _ => ⟨_,inf_le_sumCut le_rfl⟩
  separates := by
    apply bot_unique
    rw [← (f ⊔ g).separates]
    exact iInf_mono' fun a => ⟨a+a+1,sumCut_le_sup (by linarith)⟩
}⟩

theorem le_level_add_iff : x ≤ (f+g).level t ↔
    ∀ a b, a + b < t → x ≤ f.level a ⊔ g.level b := le_sumCut_iff

theorem level_add (f g : Score L) (t) :
    (f+g).level t = ⨅ a, ⨅ b, ⨅ (_ : a + b < t), f.level a ⊔ g.level b := rfl

theorem inf_le_level_add (hs : t ≤ a + b) :
    f.level a ⊓ g.level b ≤ (f+g).level t := inf_le_sumCut hs


theorem level_add_le_sup (hs : a + b ≤ t) :
    (f+g).level t ≤ f.level a ⊔ g.level b := by
  obtain ⟨_,_,_⟩ := gap L
  have ha : Tendsto (fun r => f.level r ⊔ g.level b) (𝓝[<] a)
      (𝓝 (f.level a ⊔ g.level b)) :=
    (f.tendsto_level_left a).sup_nhds tendsto_const_nhds
  refine ge_of_tendsto ha ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < a)
  exact sumCut_le_sup (by linarith)

theorem inf_le_strict_add (hs : t < a + b) :
    f.level a ⊓ g.level b ≤ (f+g).strict t :=
  (inf_le_level_add le_rfl).trans ((f+g).level_le_strict hs)

omit [HasGap L] in
theorem staircase_step [IsModularLattice L]
    (y u v u' v' : L) (hu : u' ≤ u) (hv : v ≤ v') (hc : u ⊓ v' ≤ y) :
    (u' ⊔ v') ⊓ (u ⊔ y ⊓ v) ≤ u' ⊔ y ⊓ v' := by
  rw [sup_inf_assoc_of_le _ (hu.trans le_sup_left)]
  refine sup_le_sup le_rfl (le_inf ?_ inf_le_left)
  rw [← inf_sup_assoc_of_le _ (inf_le_right.trans hv), inf_comm v' u]
  exact sup_le hc inf_le_left


/-- The join formula for strict levels. The nontrivial direction
uses the modular staircase lemma, with slack between the queried
threshold and the level being tested. -/
theorem strict_add_le_iff : (f+g).strict t ≤ x ↔
    ∀ a b, t < a+b → f.level a ⊓ g.level b ≤ x := by
  refine ⟨fun h _ _ hab => (inf_le_strict_add hab).trans h, fun h => ?_⟩
  obtain ⟨_,_,_⟩ := gap L
  refine iSup₂_le fun r hr => ?_
  change (f+g).level r ≤ x
  let δ := (r-t)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
  -- Start inside any one f-level.
  suffices h' : ∀ d, (f+g).level r ⊓ f.level d ≤ x by
    have lim := (tendsto_const_nhds (x := (f+g).level r)).inf_nhds f.tendsto_level_atBot
    simpa only [inf_top_eq] using le_of_tendsto lim (Eventually.of_forall h')
  intro d
  let Y := (f+g).level r ⊓ f.level d
  let a (n : ℕ) := d + n • δ
  let b (n : ℕ) := r - a n
  have chain (n : ℕ) : Y ≤ f.level (a n) ⊔ x ⊓ g.level (b n) := by
    induction n with
    | zero => simpa [a] using show Y ≤ f.level d ⊔ x ⊓ g.level (b 0) from
        inf_le_right.trans le_sup_left

    | succ n ih =>
      have he : a (n+1) = a n + δ := by unfold a; rw [succ_nsmul, add_assoc]
      have ha : a n ≤ a (n+1) := he.symm ▸ le_add_of_nonneg_right hδ.le
      have hb : b (n+1) ≤ b n := sub_le_sub_left ha _
      have hslack : t < a n + b (n+1) := by
        dsimp only [b]; rw [he]; dsimp only [δ]; linarith
      have hs : Y ≤ f.level (a (n+1)) ⊔ g.level (b (n+1)) :=
        inf_le_left.trans (level_add_le_sup (by dsimp only [b]; linarith))
      exact (le_inf hs ih).trans (staircase_step x _ _ _ _
        (f.antitone ha) (g.antitone hb) (h _ _ hslack))
  have hall (s : ℝ) : Y ≤ f.level s ⊔ x := by
    obtain ⟨n,hn⟩ := exists_lt_nsmul hδ (s-d)
    have ha : s ≤ a n := by dsimp only [a]; linarith
    exact (chain n).trans (sup_le_sup (f.antitone ha) inf_le_left)
  have lim := f.tendsto_level_atTop.sup_nhds (tendsto_const_nhds (x := x))
  simpa only [bot_sup_eq] using ge_of_tendsto lim (Eventually.of_forall hall)

theorem strict_add (f g : Score L) (t) :
    (f+g).strict t = ⨆ a, ⨆ b, ⨆ (_ : t < a+b), f.level a ⊓ g.level b :=
  eq_of_forall_ge_iff (by simp [strict_add_le_iff])


variable {k : Score L}

theorem le_add_iff : k ≤ f+g ↔
    ∀ a b t, a+b < t → k.level t ≤ f.level a ⊔ g.level b :=
  ⟨fun h _ _ t => le_level_add_iff.mp (h t) _ _,
   fun h t => le_level_add_iff.mpr fun _ _ => h _ _ t⟩

theorem add_le_iff : f+g ≤ k ↔
    ∀ a b t, t < a+b → f.level a ⊓ g.level b ≤ k.level t := by
  refine ⟨fun h a b t ht => (inf_le_level_add ht.le).trans (h t), fun h => ?_⟩
  rw [le_iff_slack]
  intro t s hs
  exact ((f+g).level_le_strict hs).trans (strict_add_le_iff.mpr fun _ _ => h _ _ t)

theorem add_le_iff' : f+g ≤ k ↔ ∀ a b, f.level a ⊓ g.level b ≤ k.level (a+b) :=
  ⟨fun h _ _ => (inf_le_level_add le_rfl).trans (h _),
   fun h => add_le_iff.mpr (fun _ _ _ ht => (h _ _).trans (k.antitone ht.le))⟩

theorem le_add_iff' : k ≤ f+g ↔ ∀ a b, k.level (a+b) ≤ f.level a ⊔ g.level b :=
  ⟨fun h _ _ => (h _).trans (level_add_le_sup le_rfl),
   fun h => le_add_iff.mpr (fun _ _ _ ht => (k.antitone ht.le).trans (h _ _))⟩


theorem add_eq_iff : f+g = k ↔
    ∀ a b t, (t < a+b → f.level a ⊓ g.level b ≤ k.level t) ∧
      (a+b < t → k.level t ≤ f.level a ⊔ g.level b) := by
  simp only [forall_and, ← add_le_iff, ← le_add_iff, le_antisymm_iff]

theorem add_eq_iff' : f+g = k ↔
    ∀ a b, f.level a ⊓ g.level b ≤ k.level (a+b) ∧
      k.level (a+b) ≤ f.level a ⊔ g.level b := by
  simp only [forall_and, ← add_le_iff', ← le_add_iff', le_antisymm_iff]

theorem add_mono {f' g' : Score L} (h : f ≤ f') (h' : g ≤ g') :
    f + g ≤ f' + g' :=
  add_le_iff'.mpr fun _ _ => (inf_le_inf (h _) (h' _)).trans (inf_le_level_add le_rfl)


theorem strict_add_le_sup (hs : a + b ≤ t) :
    (f+g).strict t ≤ f.strict a ⊔ g.strict b := by
  rw [strict_add_le_iff]
  intro c d h
  rcases lt_or_ge a c with ha|ha
  · exact inf_le_left.trans ((f.level_le_strict ha).trans le_sup_left)
  · exact inf_le_right.trans ((g.level_le_strict (by linarith)).trans le_sup_right)

theorem inf_strict_left_le (hs : t ≤ a + b) :
    f.strict a ⊓ g.level b ≤ (f+g).strict t := by
  obtain ⟨_,_,_⟩ := gap L
  refine le_of_tendsto ((f.tendsto_level_right a).inf_nhds tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : a < c)
  exact inf_le_strict_add (by linarith)

theorem inf_strict_right_le (hs : t ≤ a + b) :
    f.level a ⊓ g.strict b ≤ (f+g).strict t := by
  obtain ⟨_,_,_⟩ := gap L
  refine le_of_tendsto (tendsto_const_nhds.inf_nhds (g.tendsto_level_right b)) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : b < d)
  exact inf_le_strict_add (by linarith)

variable (f g)

@[simp] theorem op_add : (f+g).op = f.op + g.op := by
  symm
  rw [add_eq_iff']
  rintro c d
  simp only [level_op, neg_add]
  exact ⟨strict_add_le_sup le_rfl,
    (inf_le_inf le_rfl (g.strict_le_level _)).trans (inf_strict_left_le le_rfl)⟩


theorem add_comm_score : f + g = g + f := by
  rw [add_eq_iff']
  intro a b
  rw [add_comm a, inf_comm, sup_comm]
  exact ⟨inf_le_level_add le_rfl, level_add_le_sup le_rfl⟩

@[simp] theorem add_const (c) : f + const c = f.shift c := by
  rw [add_eq_iff']
  intro a b
  rw [level_shift, level_const]
  split
  · rw [inf_top_eq, sup_top_eq]
    exact ⟨f.antitone (by linarith),le_top⟩
  · rw [inf_bot_eq, sup_bot_eq]
    exact ⟨bot_le,f.antitone (by linarith)⟩

theorem const_add (c) : const c + f = f.shift c := by rw [add_comm_score, add_const]

instance : AddZeroClass (Score L) where
  add_zero f := by rw [zero_eq, add_const, shift_zero]
  zero_add f := by rw [zero_eq, const_add, shift_zero]


instance : AddCommMagma (Score L) where add_comm f g := add_comm_score f g
instance : AddLeftMono (Score L) := ⟨fun _ _ _ h => add_mono le_rfl h⟩
instance : AddRightMono (Score L) := ⟨fun _ _ _ h => add_mono h le_rfl⟩

@[simp] theorem const_add_const (a b) : (const a : Score L) + const b = const (a+b) := by
  rw [add_const, shift_const]

theorem Bounded.add {f g : Score L} (hf : f.Bounded) (hg : g.Bounded) : (f+g).Bounded := by
  obtain ⟨a,b,ha,hb⟩ := hf
  obtain ⟨c,d,hc,hd⟩ := hg
  exact ⟨a+c,b+d,by simpa using add_mono ha hc, by simpa using add_mono hb hd⟩

theorem add_shift_shift (c d) : f.shift c + g.shift d = (f+g).shift (c+d) := by
  rw [add_eq_iff']
  intro a b
  simp only [level_shift]
  exact ⟨inf_le_level_add (by linarith), level_add_le_sup (by linarith)⟩

theorem add_shift (c) : f + g.shift c = (f+g).shift c := by
  simpa using add_shift_shift f g 0 c

theorem shift_add (c) : f.shift c + g = (f+g).shift c := by
  simpa using add_shift_shift f g c 0


@[simp] theorem scale_add (c) : (f+g).scale c = f.scale c + g.scale c := by
  rcases le_or_gt c 0 with h | h
  · simp [scale_of_nonpos _ h]
  symm
  rw [add_eq_iff']
  intro a b
  simp only [level_scale _ h, add_div]
  exact ⟨inf_le_level_add le_rfl, level_add_le_sup le_rfl⟩

section map
variable {K : Type*} [CompleteLattice K] [HasGap K] (φ : L → K) (h : IsMap φ)

theorem map_add_ge (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    f.map φ h + g.map φ h ≤ (f+g).map φ h := by
  rw [add_le_iff']
  intro a b
  rw [level_map, level_map, level_map, ← hi]
  exact h.mono (inf_le_level_add le_rfl)

theorem map_add_le (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (f+g).map φ h ≤ f.map φ h + g.map φ h := by
  rw [le_add_iff']
  intro a b
  rw [level_map, level_map, level_map, ← hs]
  exact h.mono (level_add_le_sup le_rfl)


theorem map_add_of (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y)
    (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (f+g).map φ h = f.map φ h + g.map φ h :=
  le_antisymm (map_add_le f g φ h hs) (map_add_ge f g φ h hi)

theorem map_inf_of (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    (f ⊓ g).map φ h = f.map φ h ⊓ g.map φ h :=
  ext fun _ => hi _ _

theorem map_sup_of (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (f ⊔ g).map φ h = f.map φ h ⊔ g.map φ h :=
  ext fun _ => hs _ _

end map

end BSD.P2.Score

end OAI.NumberTheory.BirchSwinnertonDyer
