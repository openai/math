module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Mesh
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave.Trill.Lane

/-!
# Arithmetic comparison on panels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven.Mesh

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} {J : Finset ℕ} {h : ℝ}
  (M : F.Mesh O J h)
  {s : Finset ℕ} {i j : ℕ}

variable {ℓ : ℕ}

theorem dip (r : Tape M.C → Finset ℕ → Labels → Prop)
    (h : ∀ u s g,
      (∀ i ∈ s, ∀ j ∈ s,
        O.color (g i * (g j)⁻¹) = (M.tile (u i)).hue / (M.tile (u j)).hue) →
      r u s g) :
    M.panel.Dips r := by
  intro u X p b
  exact ⟨_,(M.S u).tinted_le,rfl,
    fun _ t => h _ _ _ fun _ hi _ hj => (M.S u).tinted_color t hi hj,
    fun _ => (M.S u).tinted_hush (M.room.mono p) (fun _ => M.bare u b)⟩

theorem spin {χ : AbsGal ℚ → (ZMod ℓ)ˣ} (p : O.Sings χ) :
    Nonempty (M.panel.Spin χ) := by
  obtain ⟨f,t⟩ := p.2
  refine ⟨fun a => f (M.tile a).hue, M.dip _ ?_⟩
  intro u s g e i hi j hj
  rw [t,e i hi j hj,map_div,div_eq_mul_inv]

variable [NeZero ℓ]

theorem timing {χ : AbsGal ℚ → ZMod ℓ} (p : O.Tick χ) :
    Nonempty (M.panel.Timing χ) := by
  obtain ⟨f,a,b,t⟩ := p
  have sub (x y) : f (x/y) = f x - f y := by
    rw [eq_sub_iff_add_eq,←a,div_mul_cancel]
  let pulse (c : M.C × ℤ) : ℤ := (f c.1.2).val + c.2
  have z : f 1 = 0 := by simpa using sub 1 1
  have g (m : ℤ) : f (O.φ ^ m) = m := by
    induction m using Int.induction_on with
    | zero => simp [z]
    | succ _ ih => rw [zpow_add,zpow_one,a,ih,b]; push_cast; rfl
    | pred _ ih => rw [zpow_sub,zpow_one,←div_eq_mul_inv,sub,ih,b]; push_cast; rfl
  have e (c) : f (M.tile c).hue = pulse c := by simp [pulse,hue,tile,a,g]
  refine ⟨pulse,fun _ _ => (add_assoc ..).symm, M.dip _ ?_⟩
  intro u s g h i hi j hj
  rw [t,h i hi j hj,sub,e,e,Int.cast_sub]

abbrev blank : M.C × ℤ := ((0,1),0)
abbrev steady : Tape M.C := fun _ => M.blank

variable {κ : AbsGal ℚ → ZMod ℓ} (t : O.Trill κ)

include t

omit [F.Oiled] [NeZero ℓ] in
private theorem flush (X : Fan) (l : X.leaves = {j}) (c : ZMod ℓ) (a x)
    (e : ∀ Y, Y ≤ X.test → Y.face = X.face →
      (∀ g ∈ Y.labels, κ (g X.root * (g j)⁻¹) = c) →
      x ∈ F.noise Y (F.spray Y.face a)) :
    x ∈ F.paid X.face a j X.root (Rail.voice K (t.lane (-c)) (X.win j)) := by
  let Y : Test := ⟨X,fun _ => t.lane (-c)⟩
  have h : F.noise Y (F.spray Y.face a) ≤ F.arm Y a j := by
    refine F.noise_le fun i hi => ?_
    obtain rfl := mem_singleton.mp (l ▸ (show i ∈ X.leaves from hi))
    exact le_rfl
  apply h
  refine e Y ⟨le_rfl,by simp [X.test_labels]⟩ rfl ?_
  intro g hg
  obtain ⟨u,v⟩ : O.color (g j * (g X.root)⁻¹) = 1 ∧ κ (g j * (g X.root)⁻¹) = -c :=
    hg _ (l.symm ▸ mem_singleton_self _)
  have k : κ 1 = 0 := by simpa using t.adds 1 1 (map_one _) (map_one _)
  have f := t.adds (g j * (g X.root)⁻¹) (g j * (g X.root)⁻¹)⁻¹ u (by rw [map_inv,u,inv_one])
  rw [mul_inv_cancel,k,v,mul_inv_rev,inv_inv] at f
  exact neg_add_eq_zero.mp f.symm |>.symm

theorem laned (p : 1 < #J) : M.panel.Laned κ := by
  obtain ⟨i,j,hi,hj,l⟩ : ∃ i j, i ∈ J ∧ j ∈ J ∧ i < j := by
    obtain ⟨i,j,hi,hj,g⟩ := one_lt_card_iff.mp p
    exact g.lt_or_gt.elim
      (fun h => ⟨_,_,hi,hj,h⟩) (fun h => ⟨_,_,hj,hi,h⟩)
  have k : Face J {i,j} := ⟨by simp, insert_subset hi (singleton_subset_iff.mpr hj)⟩
  have b : F.Beat {i,j} j i := ⟨M.room.mono k.sub,by simp,by simp,l.ne'⟩
  have r : ({i,j} : Finset ℕ).min' k.ne = i := by
    rw [min'_insert _ _ (singleton_nonempty _),min'_singleton,min_eq_left l.le]
  refine ⟨i,j,k,M.steady,l,?_⟩
  intro c _ a _ x _ e
  change ((M.S M.steady).band {i,j}).op x = 0
  rw [←Key.through ((M.S M.steady).band_pair b)]
  refine (congrArg _ (t.notice (b.paid_pair a) (T := M.tile M.blank)
    (by simp [hue]) (-c) ?_)).trans (map_zero _)
  intro H
  obtain ⟨n,h⟩ := (M.high M.steady k j H).exists
  let X := (M.dial.star k.ne M.steady n).val
  have g : X.root = i := r
  have u : X.leaves = {j} := by
    rw [Fan.leaves,g]
    exact erase_insert (by simpa using l.ne : i ∉ ({j} : Finset ℕ))
  have w := flush t X u c a x (fun Y hi f y => e n Y hi f (by rwa [g] at y))
  rw [g] at w
  exact ⟨X.win j,fun _ hx _ hy => (h _ hx _ hy).le, (b.pay_perm _).ge w⟩

end Oven.Mesh
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
