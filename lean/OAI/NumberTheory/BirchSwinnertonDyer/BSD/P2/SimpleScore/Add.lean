module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Levels
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith

/-!
Addition of simple scores, by finite joins. The modular staircase
and API are adaptations of [Score.Add](../Score/Add.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open Set Filter Topology

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (f g : SimpleScore L) {a b : ℝ}

open scoped Pointwise
variable {s r : Finset ℝ} {x : L} {t : ℝ}

variable {f g}

theorem Grid.capture₂ (hf : f.Grid s) (hg : g.Grid r) (a b) :
    f.level a ⊓ g.level b = ⊥ ∨
    ∃ p ∈ s ×ˢ r, a + b ≤ p.1 + p.2 ∧ f.level a ⊓ g.level b = f.level p.1 ⊓ g.level p.2 := by
  rcases hf.capture a with ha | ⟨c,hc,hac,ha⟩
  · simp [ha]
  rcases hg.capture b with hb | ⟨d,hd,hbd,hb⟩
  · simp [hb]
  exact Or.inr ⟨(c,d),Finset.mem_product.mpr ⟨hc,hd⟩,add_le_add hac hbd, by rw [ha,hb]⟩

def sumAtoms (hf : f.Grid s) (hg : g.Grid r) : SimpleScore L :=
  atoms (s ×ˢ r) (fun p => p.1+p.2) (fun p => f.level p.1 ⊓ g.level p.2) (by
    obtain ⟨a,ha⟩ := f.exhaustive
    obtain ⟨b,hb⟩ := g.exhaustive
    apply top_unique
    have hab : f.level a ⊓ g.level b = ⊤ := by rw [ha,hb,inf_idem]
    apply hab.ge.trans
    rcases hf.capture₂ hg a b with h | ⟨p,hp,_,h⟩
    · exact h.le.trans bot_le
    · exact h.le.trans (Finset.le_sup (f := fun p => f.level p.1 ⊓ g.level p.2) hp))

theorem level_sumAtoms_le_iff (hf : f.Grid s) (hg : g.Grid r) :
    (sumAtoms hf hg).level t ≤ x ↔ ∀ a b, t ≤ a+b → f.level a ⊓ g.level b ≤ x := by
  rw [sumAtoms, level_atoms_le_iff]
  refine ⟨fun h a b hab => ?_,fun h _ _ => h _ _⟩
  rcases hf.capture₂ hg a b with he | ⟨p,hp,hp',he⟩
  · exact he.le.trans bot_le
  · exact he.le.trans (h p hp (hab.trans hp'))

instance : Add (SimpleScore L) := ⟨fun f g => sumAtoms f.grid_grid g.grid_grid⟩

theorem level_add_le_iff :
    (f+g).level t ≤ x ↔ ∀ a b, t ≤ a+b → f.level a ⊓ g.level b ≤ x :=
  level_sumAtoms_le_iff ..

theorem inf_le_level_add (hs : t ≤ a+b) :
    f.level a ⊓ g.level b ≤ (f+g).level t := level_add_le_iff.mp le_rfl _ _ hs

theorem add_eq_sumAtoms (hf : f.Grid s) (hg : g.Grid r) : f+g = sumAtoms hf hg :=
  ext fun _ => eq_of_forall_ge_iff fun _ => level_add_le_iff.trans (level_sumAtoms_le_iff ..).symm

theorem Grid.add (hf : f.Grid s) (hg : g.Grid r) : (f+g).Grid (s+r) := by
  rw [add_eq_sumAtoms hf hg, sumAtoms]
  apply (grid_atoms ..).mono
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
  exact Finset.add_mem_add h₁ h₂

theorem level_add_le_sup (hs : a+b ≤ t) :
    (f+g).level t ≤ f.level a ⊔ g.level b := by
  rw [level_add_le_iff]
  intro c d h
  rcases le_or_gt a c with ha|ha
  · exact inf_le_left.trans ((f.antitone ha).trans le_sup_left)
  · exact inf_le_right.trans ((g.antitone (by linarith)).trans le_sup_right)

theorem inf_le_strict_add (hs : t < a + b) :
    f.level a ⊓ g.level b ≤ (f+g).strict t :=
  (inf_le_level_add le_rfl).trans ((f+g).level_le_strict hs)

theorem strict_add_le_iff : (f+g).strict t ≤ x ↔
    ∀ a b, t < a+b → f.level a ⊓ g.level b ≤ x := by
  refine ⟨fun h _ _ hab => (inf_le_strict_add hab).trans h, fun h => ?_⟩
  exact (strict_le_iff ..).mpr fun _ ht =>
    level_add_le_iff.mpr fun _ _ h' => h _ _ (ht.trans_le h')

variable {k : SimpleScore L}

theorem add_le_iff : f+g ≤ k ↔
    ∀ a b t, t < a+b → f.level a ⊓ g.level b ≤ k.level t := by
  refine ⟨fun h a b t ht => (inf_le_level_add ht.le).trans (h t), fun h => ?_⟩
  rw [le_iff_slack]
  intro t s hs
  exact ((f+g).level_le_strict hs).trans (strict_add_le_iff.mpr fun _ _ => h _ _ t)

theorem add_le_iff' : f+g ≤ k ↔ ∀ a b, f.level a ⊓ g.level b ≤ k.level (a+b) :=
  ⟨fun h _ _ => (inf_le_level_add le_rfl).trans (h _),
   fun h => add_le_iff.mpr (fun _ _ _ ht => (h _ _).trans (k.antitone ht.le))⟩

theorem add_mono {f' g' : SimpleScore L} (h : f ≤ f') (h' : g ≤ g') :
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
  obtain ⟨c,hc,hc' : a < c⟩ := ((f.right a).and self_mem_nhdsWithin).exists
  rw [← hc]
  exact inf_le_strict_add (by linarith)

theorem inf_strict_right_le (hs : t ≤ a + b) :
    f.level a ⊓ g.strict b ≤ (f+g).strict t := by
  obtain ⟨c,hc,hc' : b < c⟩ := ((g.right b).and self_mem_nhdsWithin).exists
  rw [← hc]
  exact inf_le_strict_add (by linarith)

section
variable (f g)

theorem add_comm_score : f + g = g + f := by
  suffices h : ∀ f g : SimpleScore L, f+g ≤ g+f from le_antisymm (h _ _) (h _ _)
  intro f g
  rw [add_le_iff']
  intro a b
  rw [add_comm a,inf_comm]
  exact inf_le_level_add le_rfl

@[simp] theorem add_const (c) : f + const c = f.shift c := by
  apply le_antisymm
  · rw [add_le_iff']
    intro a b
    rw [level_shift,level_const]
    split
    · rw [inf_top_eq]; exact f.antitone (by linarith)
    · rw [inf_bot_eq]; exact bot_le
  · intro a
    simpa using inf_le_level_add (f := f) (g := const c) (sub_add_cancel a c).ge

theorem const_add (c) : const c + f = f.shift c := by rw [add_comm_score, add_const]

instance : AddZeroClass (SimpleScore L) where
  add_zero f := by rw [zero_eq, add_const, shift_zero]
  zero_add f := by rw [zero_eq, const_add, shift_zero]

instance : AddCommMagma (SimpleScore L) where add_comm f g := add_comm_score f g
instance : AddLeftMono (SimpleScore L) := ⟨fun _ _ _ h => add_mono le_rfl h⟩
instance : AddRightMono (SimpleScore L) := ⟨fun _ _ _ h => add_mono h le_rfl⟩

@[simp] theorem const_add_const (a b) : (const a : SimpleScore L) + const b = const (a+b) := by
  rw [add_const, shift_const]

theorem add_shift_shift (c d) : f.shift c + g.shift d = (f+g).shift (c+d) := by
  apply le_antisymm
  · rw [add_le_iff']
    intro a b
    simp only [level_shift]
    exact inf_le_level_add (by linarith)
  · intro t
    rw [level_shift,level_add_le_iff]
    intro a b h
    simpa using inf_le_level_add (f := f.shift c) (g := g.shift d)
      (show t ≤ a+c+(b+d) by linarith)

theorem add_shift (c) : f + g.shift c = (f+g).shift c := by
  simpa using add_shift_shift f g 0 c

theorem shift_add (c) : f.shift c + g = (f+g).shift c := by
  simpa using add_shift_shift f g c 0

@[simp] theorem scale_add (c) : (f+g).scale c = f.scale c + g.scale c := by
  rcases le_or_gt c 0 with h | h
  · simp [scale_of_nonpos _ h]
  apply le_antisymm
  · intro t
    rw [level_scale _ h,level_add_le_iff]
    intro a b hab
    have ht : t ≤ a*c+b*c := by rwa [← add_mul,← div_le_iff₀ h]
    simpa [level_scale _ h,h.ne'] using inf_le_level_add (f := f.scale c) (g := g.scale c) ht
  · rw [add_le_iff']
    intro a b
    simp only [level_scale _ h,add_div]
    exact inf_le_level_add le_rfl

end

omit [BoundedOrder L] in
theorem staircase_step [IsModularLattice L]
    (y u v u' v' : L) (hu : u' ≤ u) (hv : v ≤ v') (hc : u ⊓ v' ≤ y) :
    (u' ⊔ v') ⊓ (u ⊔ y ⊓ v) ≤ u' ⊔ y ⊓ v' := by
  rw [sup_inf_assoc_of_le _ (hu.trans le_sup_left)]
  refine sup_le_sup le_rfl (le_inf ?_ inf_le_left)
  rw [← inf_sup_assoc_of_le _ (inf_le_right.trans hv), inf_comm v' u]
  exact sup_le hc inf_le_left

section Modular
variable [IsModularLattice L]

theorem le_level_add_iff : x ≤ (f+g).level t ↔
    ∀ a b, a+b < t → x ≤ f.level a ⊔ g.level b := by
  refine ⟨fun h _ _ hab => h.trans (level_add_le_sup hab.le),fun h => ?_⟩
  obtain ⟨s,hs,hst : s < t⟩ := (((f+g).left t).and self_mem_nhdsWithin).exists
  rw [← hs]
  let y := (f+g).level s
  obtain ⟨r,hr,hrt⟩ := exists_between hst
  obtain ⟨d,hd⟩ := f.exhaustive
  let δ := r-s
  have hδ : 0 < δ := sub_pos.mpr hr
  let a (n : ℕ) := d + n • δ
  let b (n : ℕ) := r - a n
  have chain (n : ℕ) : x ≤ f.level (a n) ⊔ y ⊓ g.level (b n) := by
    induction n with
    | zero => simp [a,hd]
    | succ n ih =>
      have he : a (n+1) = a n + δ := by unfold a; rw [succ_nsmul, add_assoc]
      have ha : a n ≤ a (n+1) := he.symm ▸ le_add_of_nonneg_right hδ.le
      have hb : b (n+1) ≤ b n := sub_le_sub_left ha _
      have hslack : s ≤ a n + b (n+1) := by
        dsimp only [b]; rw [he]; dsimp only [δ]; linarith
      exact (le_inf (h (a (n+1)) (b (n+1)) (by dsimp only [b]; linarith)) ih).trans
        (staircase_step y _ _ _ _ (f.antitone ha) (g.antitone hb) (inf_le_level_add hslack))
  obtain ⟨c,hc⟩ := f.separates
  obtain ⟨n,hn⟩ := exists_lt_nsmul hδ (c-d)
  have ha : f.level (a n) = ⊥ := bot_unique ((f.antitone
    (show c ≤ a n by dsimp only [a]; linarith)).trans hc.le)
  have h := chain n
  rw [ha,bot_sup_eq] at h
  exact h.trans inf_le_left

theorem le_add_iff : k ≤ f+g ↔
    ∀ a b t, a+b < t → k.level t ≤ f.level a ⊔ g.level b :=
  ⟨fun h _ _ t => le_level_add_iff.mp (h t) _ _,
   fun h t => le_level_add_iff.mpr fun _ _ => h _ _ t⟩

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

variable (f g)

@[simp] theorem op_add : (f+g).op = f.op + g.op := by
  symm
  rw [add_eq_iff']
  rintro c d
  simp only [level_op, neg_add]
  exact ⟨strict_add_le_sup le_rfl,
    (inf_le_inf le_rfl (g.strict_le_level _)).trans (inf_strict_left_le le_rfl)⟩

end Modular

theorem level_add_induction (p : L → Prop) (hbot : p ⊥)
    (hsup : ∀ x y, p x → p y → p (x ⊔ y))
    (hat : ∀ a b, t ≤ a+b → p (f.level a ⊓ g.level b)) :
    p ((f+g).level t) := by
  rw [add_eq_sumAtoms f.grid_grid g.grid_grid,sumAtoms,level_atoms]
  exact Finset.sup_induction hbot (fun _ hx _ => hsup _ _ hx) fun _ h => hat _ _ (Finset.mem_filter.mp h).2

variable (f g)
section map
variable {K : Type*} [Lattice K] [BoundedOrder K] (φ : L → K) (h : IsMap φ)

theorem map_add_ge (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    f.map φ h + g.map φ h ≤ (f+g).map φ h := by
  rw [add_le_iff']
  intro a b
  rw [level_map, level_map, level_map, ← hi]
  exact h.mono (inf_le_level_add le_rfl)

theorem map_add_le (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (f+g).map φ h ≤ f.map φ h + g.map φ h := by
  intro t
  rw [level_map]
  apply level_add_induction (fun x => φ x ≤ _)
  · rw [h.bot]; exact bot_le
  · intro x y hx hy; rw [hs]; exact sup_le hx hy
  · intro a b hab
    refine le_trans ?_ (inf_le_level_add hab)
    rw [level_map,level_map]
    exact le_inf (h.mono inf_le_left) (h.mono inf_le_right)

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

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
