module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Desk
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# The mesh theorem

Identify the regions and kernels of any absolute face in the common
Laurent object. Finish the assembly of the rectangular mesh with
radial kernels, including the pair rescalings for use away from
the coefficient characteristic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Radial
variable {W : Coloring}
open scoped FastTower FastRoll
variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Fintype I]
variable [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
variable [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]

namespace Desk
variable (G : Desk I p W C)
variable {S U : Set I} {x y : Offset I p} {t : Prop}
variable {q r : Shape I} {e f : Edge I} {a b : ℝ} {i j : I}
-- allowing uniform ambient assumptions

private theorem inf_front (l : q.Lit e) (ha : 0 < a) (h : q ≤ r)
    (g : q.lo e.i = r.lo e.i) :
    G.box q ⊓ G.J r e a ≤ G.J q e a := by
  have d := (G.interp (l.up h) ha).disjoint.mono_left (G.box_mono (Shape.front_mono h g ha))
  rw [← (G.interp l ha).symm.sup_eq,sup_inf_assoc_of_le _ (G.J_mono l h),d.eq_bot,sup_bot_eq]

theorem reflect (l : q.Lit e) (ha : 0 < a) (h : q ≤ r) :
    G.box q ⊓ G.J r e a = G.J q e a := by
  refine le_antisymm ?_ (le_inf G.J_le (G.J_mono l h))
  let m := r.set e.i (q e.i)
  have u : q ≤ m := Shape.set_self.ge.trans (Shape.set_mono h le_rfl)
  have v : m ≤ r := Shape.set_le (h _)
  refine le_trans (le_inf inf_le_left ?_) (G.inf_front l ha u (by simp [m,Shape.lo]))
  rw [← G.J_rev, ← G.J_rev (q := m)]
  exact (inf_le_inf_right _ (G.box_mono u)).trans (G.inf_front
    (Shape.lit_rev.mpr (l.up u)) ha v (by simp [m,Shape.lo,e.ne.symm]))

/-! ## Nominal faces -/

abbrev scene (t S n) := Shape.scene t G.basic S n

def jump (t : Prop) (S : Set I) (n : ℕ) : Offset I p := fun i =>
  if t ∧ i ∈ S then ((n : ℝ) • (G.tile i).mark,0) else 0

lemma jump_off
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C] [HasCountableLimits C]
    [HasFilteredColimitsOfSize.{0,0} C] [Fintype I] [Abelian C] [SubobjectComplete C]
    [AB5OfSize.{0,0} C] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    (G : Desk I p W C) {S : Set I} {t : Prop} {i : I}
    (hi : i ∉ S) (n) : G.jump t S n i = 0 :=
  _root_.ite_eq_right (fun h => hi h.2)

lemma jump_constant
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C] [HasCountableLimits C]
    [HasFilteredColimitsOfSize.{0,0} C] [Fintype I] [Abelian C] [SubobjectComplete C]
    [AB5OfSize.{0,0} C] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    (G : Desk I p W C) {t : Prop}
    (h : ¬ t) (S : Set I) (n) : G.jump t S n = 0 := by
  funext i; simp [jump,h]

lemma fits_jump
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C] [HasCountableLimits C]
    [HasFilteredColimitsOfSize.{0,0} C] [Fintype I] [Abelian C] [SubobjectComplete C]
    [AB5OfSize.{0,0} C] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    (G : Desk I p W C)
    (t : Prop) (S : Set I) (n) : G.Fits (G.scene t S n) (G.jump t S n) := by
  constructor
  · intro i
    by_cases hi : i ∈ S <;> by_cases ht : t <;>
      simp [jump,hi,ht,scene,Shape.scene,Shape.lo,basic,Nominal.band]
  · intro i hi
    rw [Shape.active_scene] at hi
    simp [jump,hi,scene,Shape.scene,Shape.lo,basic,Nominal.band,
      div_mul_cancel₀ _ (G.tile i).cost_pos.ne']

lemma jump_delay (t S n) : ∃ m, Below (G.row S) (G.jump t S n) (delay p t S m) := by
  by_cases h : t
  · obtain ⟨m,hm⟩ := delay_bound h (fun _ hi => (G.jump_off hi n).le)
    exact ⟨m,.of_le hm⟩
  · exact ⟨0,.of_le (by rw [G.jump_constant h,delay_zero])⟩

lemma delay_jump (t S n) : ∃ m, Below (G.row S) (delay p t S n) (G.jump t S m) := by
  by_cases h : ¬ t
  · exact ⟨0,.of_le (by rw [G.jump_constant h, delay_constant (.inl h)])⟩
  rw [not_not] at h
  choose k hk using fun i => Tile.exists_stop
    (portion_on (f := tide p n) (K := (G.tile i).sector))
  let m := Finset.univ.sup k
  refine ⟨m,?_,fun hi => by rw [G.jump_off hi,delay_off hi]⟩
  intro i hi
  rw [jump,_root_.ite_eq_left ⟨h, hi⟩, delay_on h hi]
  change portion (tide p n) (G.plate i).1 ≤
    portion ((G.tile i).stop m.cast_nonneg) (G.plate i).1
  rw [G.event]
  change portion _ (G.tile i).sector ≤ portion _ (G.tile i).sector
  rw [((G.tile i).stop_on _).portion_eq (G.tile i).measurable_sector]
  exact (hk i).trans ((G.tile i).stop_mono
    (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))))

lemma scene_swap {α : Type*} [CompleteLattice α]
    (T : Offset I p → α)
    (h : ∀ {x y}, Below (G.row S) x y → Good S (G.pay y) → T x ≤ T y) :
    ⨆ n, T (delay p t S n) = ⨆ n, T (G.jump t S n) := by
  apply le_antisymm <;> apply iSup_le <;> intro n
  · obtain ⟨m,g⟩ := G.delay_jump t S n
    exact le_iSup_of_le m (h g ((G.N.good S).offset (fun _ hi => G.jump_off hi m)))
  · obtain ⟨m,g⟩ := G.jump_delay t S n
    exact le_iSup_of_le m (h g ((G.N.good S).day ..))

lemma dom_upper (t S) (B : Subobject G.L → Prop) (h : Antitone B) :
    (∀ n, B (G.dom S (delay p t S n))) ↔
    (∀ n, B (G.box (G.scene t S n))) := by
  have w := G.scene_swap (t := t) (S := S)
    (α := OrderDual Prop) (fun x => B (G.dom S x))
      (fun g k => h (G.dom_mono Subset.rfl g k))
  change (⨅ n, B _) = (⨅ n, B _) at w
  simp only [iInf_Prop_eq] at w
  rw [w]
  exact forall_congr' fun _ => by rw [(G.fits_jump ..).box_eq, Shape.active_scene]

lemma face_box (t S) :
    imageSubobject (G.insertFace t S) = ⨆ n, G.box (G.scene t S n) := by
  apply eq_of_forall_ge_iff
  intro T
  rw [image_insert, iSup_le_iff, iSup_le_iff]
  exact G.dom_upper _ _ (· ≤ T) fun _ _ => le_trans

lemma face_J (hi : e.i ∈ S) (hj : e.j ∈ S) :
    (G.dust t S e a).push (G.insertFace t S) = ⨆ n, G.J (G.scene t S n) e a := by
  rw [dust_insert,G.scene_swap (fun x => G.knot S x e a) (fun g k => G.knot_mono Subset.rfl g k hi hj)]
  refine iSup_congr fun n => ?_
  have l : (G.scene t S n).Lit e := by rw [Shape.Lit,Shape.active_scene]; exact ⟨hi,hj⟩
  rw [(G.fits_jump ..).J_eq l,Shape.active_scene]

private abbrev far (I : Type) (n : ℕ) : Shape I := Shape.rays (fun _ => -(n : ℝ))

private lemma scene_far
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C] [HasCountableLimits C]
    [HasFilteredColimitsOfSize.{0,0} C] [Fintype I] [Abelian C] [SubobjectComplete C]
    [AB5OfSize.{0,0} C] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    (G : Desk I p W C)
    (n) : G.scene True univ n = far I n := by
  funext i
  simp [scene,Shape.scene,basic,Nominal.band,far]

lemma cover : ⨆ x, G.box (Shape.rays x) = ⊤ := by
  have h := G.face_box True univ
  rw [G.insert_top, Subobject.image_eq_top_iff.mpr inferInstance] at h
  rw [← top_le_iff,h]
  exact iSup_le fun n => by rw [G.scene_far]; exact le_iSup_of_le _ le_rfl

private lemma union_far (e a) : G.K e a = ⨆ n, G.J (far I n) e a := by
  have h := G.face_J (e := e) (t := True) (a := a) (mem_univ _) (mem_univ _)
  rw [G.insert_top,Subobject.push_id] at h
  simpa only [scene_far] using h

/-- Reflection: the local kernel is exactly the intersection
with the global radial kernel. -/
theorem trace (l : q.Lit e) (ha : 0 < a) :
    G.box q ⊓ G.K e a = G.J q e a := by
  choose k hk using fun i => exists_nat_gt (-q.lo i)
  let n := Finset.univ.sup k
  have h : q ≤ far I n := Shape.le_rays.mpr fun i =>
    neg_le.mp ((hk i).le.trans (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))))
  have m : Monotone (far I) := fun _ _ u => Shape.rays_anti fun _ => neg_le_neg (Nat.cast_le.mpr u)
  have d : Monotone (fun j => G.J (far I j) e a) := fun _ _ u => G.J_mono Shape.lit_rays (m u)
  rw [G.union_far,Subobject.inf_iSup_of_monotone d]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le n (G.reflect l ha h).ge)
  exact (inf_le_inf_left _ (d (le_max_left j n))).trans
    (G.reflect l ha (h.trans (m (le_max_right j n)))).le

/-- Absolute rectangle structure on `G.L`. -/
def mesh : Mesh I G.L where
  box := G.box
  K := G.K
  mono := G.box_mono
  split hi _ ha := G.split hi ha
  cover := G.cover
  fill := G.fill
  weight := G.weight
  nonneg := mul_nonneg G.sound.nn (Finset.prod_nonneg fun _ _ => (Tile.cost_pos _).le)
  size h := G.size h
  anti _ _ _ h := G.B.dust_mono h
  rev _ _ := G.B.dust_swap
  triangle := by
    rintro ⟨i,j,h⟩ ⟨_,k,n⟩ ⟨_,_,m⟩ hi hj hk a b ha hb
    cases hi; cases hj; cases hk
    exact G.sound.dust_triangle (P := G.row univ) (G.N.good _)
      trivial trivial trivial h n m (G.event _) ha.le hb.le
  mark l _ _ ha hb := by rw [G.trace l (add_pos ha hb)]; exact G.mark l ha hb
  interp l _ ha := by rw [G.trace l ha]; exact G.interp l ha
  leaf l k h _ _ ha hb := by
    rw [G.trace k hb, G.trace (k.front h ha) hb, G.trace l ha]
    exact G.leaf l k h ha _

lemma face_eq (t S) :
    imageSubobject (G.insertFace t S) = G.mesh.face t G.basic S :=
  G.face_box t S

lemma dust_face (hi : e.i ∈ S) (hj : e.j ∈ S) (ha : 0 < a) :
    (G.dust t S e a).push (G.insertFace t S) = G.mesh.face t G.basic S ⊓ G.mesh.K e a := by
  rw [G.face_J hi hj, ← G.face_eq,G.face_box,inf_comm,Subobject.inf_iSup_of_monotone
    (fun _ _ k => G.box_mono (Shape.scene_mono k))]
  exact iSup_congr fun _ => (G.trace (by simpa [Shape.Lit] using And.intro hi hj) ha).symm.trans
    (inf_comm _ _)

/-! ## Pair rescaling -/

open WeilGroup

abbrev changePair (e : Edge I) (w : WeilGroup p) : Desk I p W C :=
  { G with
    tile := fun i => if e.Away i then G.tile i else (G.tile i).shift w
    event := by
      intro i
      split
      · exact G.event i
      · rw [G.event]
        exact Subtype.ext ((G.tile i).shift_sector w).symm }

private lemma width_scale (s : Span) (ha : 0 < a) :
    (s.scale ha).width = a * s.width := by cases s <;> simp [Span.scale]

variable (w : WeilGroup p)

lemma shift_change
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C] [HasCountableLimits C]
    [HasFilteredColimitsOfSize.{0,0} C] [Fintype I] [Abelian C] [SubobjectComplete C]
    [AB5OfSize.{0,0} C] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    (G : Desk I p W C) {q : Shape I} {e : Edge I} {a : ℝ} (w : WeilGroup p)
    (ha : 0 < a) (h : a = (deck w).R) :
    (G.changePair e w).shift (q.scale e ha) = G.shift q := by
  subst a
  funext i
  unfold shift
  rw [Shape.active_scale]
  simp only [Shape.lo, Shape.scale]
  split
  · rfl
  simp only [Span.lo_scale, width_scale]
  rw [mul_comm _ (q i).lo,← neg_mul, mul_smul, Tile.shift_mark,
    mul_comm _ (q i).width, ← add_mul, mul_assoc, Tile.shift_cost]

lemma rescale (ha : 0 < a) (h : a = (deck w).R) :
    G.mesh.Rescale (G.changePair e w).mesh e ha := by
  subst a
  constructor
  · intro q
    change (G.changePair e w).box _ = G.box _
    rw [box,Shape.active_scale,G.shift_change w ha rfl]
    rfl
  · intro r
    change G.B.dust True (G.row univ) G.N.D e.i e.j
      (if e.Away e.i then _ else _) (if e.Away e.j then _ else _) _ = G.K e r
    rw [_root_.ite_eq_right (fun h => h.1 rfl),_root_.ite_eq_right (fun h => h.2 rfl)]
    exact G.B.dust_shift w
  · intro f r h
    change G.B.dust True (G.row univ) G.N.D f.i f.j
      (if e.Away f.i then _ else _) (if e.Away f.j then _ else _) _ = G.K f r
    rw [_root_.ite_eq_left h.1,_root_.ite_eq_left h.2]

private lemma power_iso
    {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C] [LengthInf C] [LengthInf.Continuous C]
    [Replete C] [CountableAB4Star C]
    {A : C} {n : ℕ} (h : IsIso (n • 𝟙 A)) (k : ℕ) :
    IsIso ((n ^ k) • 𝟙 A) := by
  induction k with
  | zero => rw [pow_zero,one_smul]; infer_instance
  | succ k ih =>
    rw [pow_succ, mul_smul, show n^k • n • 𝟙 A = (n^k • 𝟙 A) ≫ (n • 𝟙 A) by
      rw [Preadditive.nsmul_comp, Category.id_comp]]
    infer_instance

theorem large (hi : IsIso ((p.1 : ℕ) • 𝟙 G.L)) : G.mesh.Large := by
  intro e b
  have hp : 1 < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt b hp
  obtain ⟨w,hw⟩ := deg_surjective (p := p) k
  have h : ((p.1 ^ k : ℕ) : ℝ) = (deck w).R := by
    rw [TimeType.R, deck_t, hw, Int.cast_natCast, Real.exp_nat_mul, Phase.period,
      Real.exp_log (zero_lt_one.trans hp), Nat.cast_pow]
  exact ⟨p.1 ^ k,h.symm ▸ TimeType.R_pos _, _, by rwa [Nat.cast_pow], power_iso hi _,
    G.rescale w _ h⟩

end Desk
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
