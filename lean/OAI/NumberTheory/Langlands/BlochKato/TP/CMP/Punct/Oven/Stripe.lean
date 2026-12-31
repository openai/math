module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave.Tile.Wind

/-!
# Total-sector projections
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

structure Stripe {v : Place ℚ} (O : Octave K v) where
  tile : ℕ → O.Tile

end Oven

namespace Oven.Stripe

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {A B : Finset ℕ} {i j k l : ℕ} {a b r t : ℝ} {d e : ℕ → Paint K} {x : F.Y}

/-- Partial projection. -/
def band (A) := ∏ i ∈ Finset.erase A F.z, (S.tile i).key i

abbrev all := S.band F.I

theorem step (hi : i ∉ A) (iz : i ≠ F.z) :
    S.band (insert i A) = (S.tile i).key i * S.band A := by
  unfold band
  rw [erase_insert_of_ne iz, prod_insert (notMem_mono (erase_subset ..) hi)]

@[simp] theorem plus : S.band (insert F.z A) = S.band A := by simp [band]

theorem through (hi : i ∈ A) (iz : i ≠ F.z) :
    S.band A ≤ (S.tile i).key i := by
  rw [←insert_erase hi, step _ (notMem_erase _ _) iz]
  exact Key.mul_left ..

theorem anti (p : A ⊆ B) : S.band B ≤ S.band A := by
  induction A using Finset.induction with
  | empty => rw [Key.le]; simp [band]
  | @insert i A hi ih =>
    rcases insert_subset_iff.mp p with ⟨u,v⟩
    by_cases e : i = F.z
    · rw [e,plus]; exact ih v
    rw [step _ hi e]
    exact Key.le_mul (S.through u e) (ih v)

theorem tuned (p : A ⊆ F.I) : (S.band A).Tuned A := by
  induction A using Finset.induction with
  | empty => simpa [band] using (Key.tuned_one (F := F) (A := ∅))
  | @insert i A hi ih =>
    rcases insert_subset_iff.mp p with ⟨u,v⟩
    by_cases e : i = F.z
    · rw [e,plus]; exact (ih v).mono (subset_insert ..)
    rw [step _ hi e]
    exact ((S.tile i).tuned ⟨u,e⟩ (mem_insert_self ..)).mul ((ih v).mono (subset_insert ..))

theorem fits (p : A ⊆ F.I) (z : F.z ∈ A) : (S.band A).Fits A := S.tuned p le_rfl z

theorem keeps (go : F.Good A d) (z : F.z ∈ A) : (S.band A).Keeps (F.box A d) :=
  S.fits go.sub z go

theorem sharp (go : F.Good A d) (z : F.z ∈ A)
    (hx : x ∈ F.box A d) (hy : S.all.op x = 0) : (S.band A).op x = 0 := by
  suffices h : ∀ B, A ⊆ B → B ⊆ F.I → (S.band B).op x = 0 → (S.band A).op x = 0 from
    h _ go.sub le_rfl hy
  intro B
  induction B using strongInductionOn with
  | _ B ih =>
    intro p q y
    by_cases e : A = B
    · rwa [e]
    obtain ⟨i,u,v⟩ := exists_of_ssubset (show A ⊂ B from ⟨p,fun f => e (Subset.antisymm p f)⟩)
    have iz := Ne.symm (ne_of_mem_of_not_mem z v)
    rw [←insert_erase u,step _ (notMem_erase _ _) iz,Key.mul_apply] at y
    have g := subset_erase.mpr (And.intro p v)
    have l := (erase_subset i B).trans q
    exact ih _ (erase_ssubset u) g l
      (key_inj ⟨go.widen g l,notMem_erase _ _,q u,iz⟩ (g z)
        (S.keeps (go.widen g l) (g z) (F.box_widen g hx)) y)

theorem reflect (go : F.Good A d) (z : F.z ∈ A)
    (hx : x ∈ F.box A d) (p : F.Site) (hp : p ≤ F.box A d)
    (k : (S.band A).Keeps p) (h : S.all.op x ∈ S.all.part p) :
    (S.band A).op x ∈ p := by
  obtain ⟨y,u,v⟩ := h
  have := S.sharp go z (Submodule.sub_mem _ hx (hp u)) (by rw [map_sub,v,sub_self])
  rw [map_sub,sub_eq_zero] at this
  rw [this]; exact k u

abbrev pane (A d) := S.all.part (F.box A d)
abbrev link (A d i j) := (S.tile i).cable (S.tile j) A d i j
abbrev net (A d i j r) := S.all.part (S.link A d i j r)
abbrev post (i : ℕ) := (S.tile i).post i

theorem pane_solid (h : F.Good A d) : Solid (S.pane A d) := h.solid.map _

variable (m : F.Pair A d i j)
include m

theorem net_solid : Solid (S.net A d i j r) := (cable_solid m).map _

theorem net_le : S.net A d i j r ≤ S.pane A d := S.all.mono (cable_box m)

theorem pair : S.all ≤ (S.tile i).key i * (S.tile j).key j :=
  Key.le_mul (S.through m.left.axis.1 m.left.ne) (S.through m.right.axis.1 m.right.ne)

theorem through_net
    (hx : ((S.tile i).key i * (S.tile j).key j).op x ∈ S.link A d i j r) :
    S.all.op x ∈ S.net A d i j r := by
  rw [←Key.through (S.pair m)]
  exact Key.mem_part _ hx

theorem reflects_net (hx : x ∈ F.box A d) (h : S.all.op x ∈ S.net A d i j r) :
    (S.band A).op x ∈ S.link A d i j r :=
  S.reflect m.left.toGood m.left.perm hx _ (cable_box m)
    (cable_keeps m (S.fits m.left.sub m.left.perm)) h

theorem net_zero (h : r ≤ 0) : S.net A d i j r = S.pane A d := by
  unfold net link
  rw [cable_zero m h,←Key.part_mul,(Key.le _ _).mp (S.pair m)]

omit m in
theorem net_anti (h : a ≤ b) : S.net A d i j b ≤ S.net A d i j a :=
  Key.mono _ (cable_anti h)

omit m in
theorem symm : S.net A d i j r = S.net A d j i r := by
  unfold net link; rw [cable_symm]

theorem tri (l : F.Pair A d i k) (s : F.Pair A d j k) (p : 0 ≤ a) (q : 0 ≤ b) :
    S.net A d i j (a+b) ≤ S.net A d i k a ⊔ S.net A d j k b := by
  by_cases y : 0 < a+b
  · have e := S.through l.right.axis.1 l.right.ne
    rintro _ ⟨x,hx,rfl⟩
    rw [←Key.through e]
    unfold net Key.part
    rw [←Submodule.map_sup]
    exact ⟨_,triangle m l s p q y (Key.mem_part _ hx),rfl⟩
  rw [S.net_zero l (by linarith : a ≤ 0)]
  exact (S.net_le m).trans le_sup_left

theorem corner (p : 0 ≤ a) (q : 0 ≤ b) (hp : 0 < a+b) :
    S.net A d i j (a+b) ≤ S.pane A (d - S.post i a) ⊔ S.pane A (d - S.post j b) := by
  unfold pane Key.part
  rw [←Submodule.map_sup]
  exact S.all.mono (Octave.Tile.corner m p q hp)

omit m

variable (o : F.Opening A i d) (y : F.girth d i = r * (S.tile i).mass)
include o y

theorem split (z : F.z ∈ A) :
    S.pane A d ⊔ S.pane (insert i A) (d - S.post i r) = S.pane (insert i A) d ∧
    Disjoint (S.pane A d) (S.pane (insert i A) (d - S.post i r)) := by
  have e := (post_exact o z y).2
  constructor
  · unfold pane post Key.part
    rw [←Submodule.map_sup,e]
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨x,hx,rfl⟩,g⟩
  have t : F.z ∈ insert i A := mem_insert_of_mem z
  have h := o.active.less ((S.tile i).post_pass o.ne o.active.sub (mem_insert_self ..) t r)
  have u := S.reflect o.active t (F.box_widen (subset_insert ..) hx) _
    (le_sup_right.trans (le_of_eq e)) (S.keeps h t) g
  rw [step _ o.fresh o.ne,Key.mul_apply] at u
  rw [←Key.through (S.anti o.sub), post_inj o z y (S.keeps o.toGood z hx) u,map_zero]
  exact Submodule.zero_mem _

variable (n : F.Flag A d j)
include n

theorem complement :
    S.pane A d ⊔ S.net (insert i A) d i j r = S.pane (insert i A) d ∧
    Disjoint (S.pane A d) (S.net (insert i A) d i j r) := by
  have g := activation o n
  constructor
  · apply le_antisymm (sup_le (Key.mono _ (F.box_widen (subset_insert ..))) (S.net_le g))
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,a,_,b,rfl⟩ := Submodule.mem_sup.mp (cable_cover o y n (U := S.tile j) hx)
    rw [map_add]
    exact Submodule.add_mem_sup (Key.mem_part _ a) (S.through_net g b)
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨x,hx,rfl⟩,f⟩
  have u := S.reflects_net g (F.box_widen (subset_insert ..) hx) f
  rw [step _ o.fresh o.ne,Key.mul_apply] at u
  have h := cable_inj o y n (U := S.tile j) (S.keeps n.toGood n.perm hx)
    (by rwa [Key.mul_apply,Key.after (S.through n.here n.ne)])
  rw [Key.after (S.through n.here n.ne)] at h
  rw [←Key.through (S.anti o.sub),h,map_zero]
  exact Submodule.zero_mem _

/-- Opening through another link. -/
theorem across (p : F.Pair A d k l) :
    S.net (insert i A) d k l t ≤ S.net A d k l t ⊔ S.net (insert i A) d i j r := by
  have g := activation o n
  apply Submodule.map_le_iff_le_comap.mpr
  apply cable_le (((S.net_solid p).sup (S.net_solid g)).shut.comap _)
  rintro R U w f e z _ ⟨x,hx,rfl⟩
  let u := (R.wire U w).toll k l
  have o' : F.Opening A i (d-u) := {o with toGood := (p.pay _).left.toGood}
  have y' : F.girth (d-u) i = r * (S.tile i).mass := by
    rw [o.girth_sub o.fresh ((p.toll _).free o.fresh),sub_zero,y]
  have n' : F.Flag A (d-u) j := {n with toGood := o'.toGood}
  obtain ⟨_,a,v,b,rfl⟩ := Submodule.mem_sup.mp (cable_cover o' y' n' (U := S.tile j) hx)
  rw [map_add,Submodule.mem_comap,map_add]
  apply Submodule.add_mem_sup (Key.mem_part _ (spawn f e z (Key.mem_part _ a)))
  apply S.through_net g
  rw [Key.swap]
  have ax₁ := p.left.axis
  have ax₂ := p.right.axis
  apply cable_keeps g (((R.tuned ax₁ p.left.here).mul (U.tuned ax₂ p.right.here))
    (subset_insert ..) g.left.perm)
  exact cable_mono le_rfl (Eventually.of_forall (sub_le_self d ((R.wire U w).toll_nonneg k l))) b

omit n in
theorem separate (p : F.Pair A d k l) :
    S.net (insert i A) d k l t ≤ S.net A d k l t ⊔ S.net (insert i A) (d - S.post i r) k l t := by
  have z := p.left.perm
  have p' : F.Pair (insert i A) d k l :=
    ⟨(activation o p.left).right,(activation o p.right).right,p.ne⟩
  have q := p'.change (o.active.less ((S.tile i).post_pass' (activation o p.left).left r))
  apply Submodule.map_le_iff_le_comap.mpr
  apply cable_le (((S.net_solid p).sup (S.net_solid q)).shut.comap _)
  rintro R U w f e h _ ⟨x,hx,rfl⟩
  let u := (R.wire U w).toll k l
  have o' : F.Opening A i (d-u) := {o with toGood := (p.pay _).left.toGood}
  have y' : F.girth (d-u) i = r * (S.tile i).mass := by
    rw [o.girth_sub o.fresh ((p.toll _).free o.fresh),sub_zero,y]
  obtain ⟨_,a,_,b,rfl⟩ := Submodule.mem_sup.mp ((post_exact o' z y').2.ge hx)
  rw [sub_right_comm] at b
  rw [map_add,Submodule.mem_comap,map_add]
  exact Submodule.add_mem_sup
    (Key.mem_part _ (spawn f e h (Key.mem_part _ a))) (Key.mem_part _ (spawn f e h (Key.mem_part _ b)))

omit o y n

end Oven.Stripe

namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

/-- Comparison at every base; stable by translation. -/
def Lower (A : Finset ℕ) (d e : ℕ → Paint K) : Prop :=
  ∀ c, F.box A (c+d) ≤ F.box A (c+e)

variable {F}

section
omit [Stabilizers K]

theorem Lower.of_le (h : d ≤ e) : F.Lower A d e :=
  fun _ => F.box_mono le_rfl (Eventually.of_forall (add_le_add le_rfl h))

theorem Lower.air (hi : i ∈ A) : F.Lower A (F.air i a) (F.air i b) :=
  fun _ => by rw [F.box_air hi,F.box_air hi]

theorem Lower.add {d' e'} (h : F.Lower A d e) (g : F.Lower A d' e') :
    F.Lower A (d+d') (e+e') := by
  intro c
  rw [←add_assoc,←add_assoc]
  apply (g _).trans
  rw [add_right_comm _ d,add_right_comm _ e]
  exact h _

theorem lower_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ → Paint K)
    (h : ∀ i ∈ s, F.Lower A (f i) (g i)) :
    F.Lower A (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simpa using (Lower.of_le (F := F) (A := A) (le_refl 0))
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ x => h _ (Finset.mem_insert_of_mem x)))

theorem Lower.box (h : F.Lower B d e) (p : A ⊆ B) : F.box A d ≤ F.box B e :=
  (F.box_widen p).trans (by simpa using h 0)
end

variable [F.Oiled] {O : Octave K F.v} (S : Stripe O) {r : ℝ}
open Octave.Tile

theorem Lower.pane (h : F.Lower B d e) (p : A ⊆ B) : S.pane A d ≤ S.pane B e :=
  Key.mono _ (h.box p)

theorem Lower.net (h : F.Lower B d e) (p : A ⊆ B) :
    S.net A d i j r ≤ S.net B e i j r := by
  apply Key.mono
  refine cable_le cable_shut fun _ _ _ f g y => le_trans ?_ (spawn f g y)
  exact Key.mono _ ((F.box_widen p).trans (by
    rw [sub_eq_add_neg,sub_eq_add_neg,add_comm d,add_comm e]; exact h _))

theorem Stripe.net_air (hi : i ∈ A) (a) (k l r) :
    S.net A (d+F.air i a) k l r = S.net A d k l r := by
  have h (x y) :
      S.net A (d+F.air i x) k l r ≤ S.net A (d+F.air i y) k l r :=
    ((Lower.of_le le_rfl).add (Lower.air hi)).net S le_rfl
  simpa using le_antisymm (h a 0) (h 0 a)

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
