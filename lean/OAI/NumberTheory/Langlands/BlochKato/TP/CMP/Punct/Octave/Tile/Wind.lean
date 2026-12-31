module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave.Tile.Wing
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Opening

/-!
# Cable and post leaf interpolation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Octave.Tile

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} [F.Oiled] {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}

variable {p : F.Site} {x : F.Y} {r : ℝ}

theorem decompose (ax : F.OpenAxis i) (hx : (T.key i).op x ∈ p)
    (h : ∀ R, T.Apart R → (R.key i).op x ∈ p) : x ∈ p := by
  rw [← sum ax O T.level T.deck x]
  apply Submodule.sum_mem
  intro b _
  by_cases e : T.bit = b
  · subst b; exact hx
  exact h _ (apart e T.deck)

theorem post_reflect (m : F.Flag A d i) (hr : 0 ≤ r) (hx : x ∈ F.box A d)
    (y : (T.key i).op x ∈ F.box A (d - T.post i r)) :
    x ∈ F.box A (d - T.post i r) := by
  let s : ℝ≥0 := ⟨r,hr⟩
  apply decompose m.axis y
  intro R h
  exact off (T := R) m (T.tower_tight.smul s)
    (R.drum_carries.skew (T.tower_carries.smul s) h.symm.base)
    (Key.mem_part _ hx)

variable (o : F.Opening A i d) (z : F.z ∈ A)
    (y : F.girth d i = r * T.mass)

include o y

omit [F.Oiled] in
theorem post_pos : 0 < r :=
  pos_of_mul_pos_left (y ▸ o.width_pos) T.mass_pos.le

include z

theorem post_exact :
    Disjoint (F.box A d) (F.box (insert i A) (d - T.post i r)) ∧
    F.box A d ⊔ F.box (insert i A) (d - T.post i r) = F.box (insert i A) d :=
  o.open_exact (T.twig o.ne o.fresh z (post_pos o y).le) (by rw [y]; exact T.price o.ne _)

theorem post_inj (hx : x ∈ F.box A d)
    (g : (T.key i).op x ∈ F.box (insert i A) (d - T.post i r)) : x = 0 :=
  show x ∈ (⊥ : F.Site) from
    disjoint_iff_inf_le.mp (post_exact o z y).1 ⟨hx,
      post_reflect ⟨o.active,Finset.mem_insert_of_mem z, Finset.mem_insert_self ..,o.ne⟩
        (post_pos o y).le (F.box_widen (Finset.subset_insert ..) hx) g⟩

omit y in
theorem key_inj (hx : x ∈ F.box A d) (g : (T.key i).op x = 0) : x = 0 :=
  post_inj o z (r := F.girth d i / T.mass) (div_mul_cancel₀ _ T.mass_pos.ne').symm hx
    (by rw [g]; exact Submodule.zero_mem _)

omit z

variable (n : F.Flag A d j)

include n

omit y [F.Oiled] [Stabilizers K] in
theorem activation : F.Pair (insert i A) d i j :=
  ⟨⟨o.active,Finset.mem_insert_of_mem n.perm,Finset.mem_insert_self ..,o.ne⟩,
    ⟨o.active,Finset.mem_insert_of_mem n.perm,Finset.mem_insert_of_mem n.here,n.ne⟩,
    by rintro rfl; exact o.fresh n.here⟩

omit y in
private theorem fee (R S : O.Tile) (w) :
    F.Twig A i ((R.wire S w).toll i j) ∧
    F.Price i ((R.wire S w).toll i j) (w.mass / Fintype.card O.G) :=
  ⟨(R.wire S w).tight.twig F.oil o.fresh n.here o.ne, by
    rw [← O.price (R.mix S) w]
    exact (R.wire S w).cost.price F (activation o n).ne⟩

theorem cable_cover :
    F.box (insert i A) d ≤ F.box A d ⊔
      (T.cable U (insert i A) d i j r).comap (T.key i * U.key j).op := by
  apply o.cover _ (cable_shut.comap _)
  intro b bp x hx
  have p := add_pos o.width_pos bp
  have h : r * T.mass < F.girth d i + b := by rw [← y]; exact lt_add_of_pos_right _ bp
  rw [← sub_add_cancel x ((U.key j).op x)]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_right
    rw [Submodule.mem_comap,Key.mul_apply,map_sub,(U.key j).idem,sub_self,map_zero]
    exact Submodule.zero_mem _
  apply patch n.axis
  intro t _
  obtain ⟨w,g,Y,m,v⟩ := T.upper (post_pos o y).le h t
  refine ⟨Y,m,fun R f z => ?_⟩
  obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp <|
    o.high (fee o n T R w).1 (fee o n T R w).2 p g hx
  rw [map_add]
  apply Submodule.add_mem_sup (R.fits n (o.vary p) hu)
  rw [Submodule.mem_comap,Key.mul_apply,Key.after (f.le n.axis)]
  exact spawn T.refl f (v _ z) (Key.mem_part _ hv)

omit o n y in
private theorem charge (m : F.Pair A d i j)
    (hp : 0 < r) {R : O.Tile} (f : R.Sub U)
    {Y : Set ℝ} {w} (h : T.Slim Y r w) (z : R.zone ⊆ Y)
    (hx : x ∈ F.box A d)
    (g : (T.key i * U.key j).op x ∈ T.cable U A d i j r) :
    (R.key j).op x ∈ F.box A (d - (T.wire R w).toll i j) := by
  apply decompose (T := T) m.left.axis
  · have e := cable_restrict m f (Key.mem_part _ g)
    rw [Key.mul_apply,Key.swap, Key.through (f.le m.right.axis)] at e
    exact (h.short z hp.le).contact m hp e
  · intro S u
    exact (h.obscure z u).absent m (Key.mem_part _ hx)

theorem cable_inj
    (hx : x ∈ F.box A d)
    (g : (T.key i * U.key j).op x ∈ T.cable U (insert i A) d i j r) :
    (U.key j).op x = 0 := by
  let q := F.box (insert i A) d ⊓
    (T.cable U (insert i A) d i j r).comap (T.key i * U.key j).op
  have nib (R : O.Tile) a : (R.key j).Keeps (F.nib (insert i A) d A a) :=
    (R.fits (activation o n).right).nib o.active (Finset.subset_insert ..) _
  rw [← LinearMap.mem_ker]
  refine o.tight q _ (fun a => nib U a) ?_ ⟨hx,F.box_widen (Finset.subset_insert ..) hx,g⟩
  rintro b bn p a x ⟨u,v⟩
  have hp := post_pos o y
  have h : F.girth d i + b < r * T.mass := by rw [← y]; exact add_lt_of_neg_right _ bn
  rw [Submodule.mem_comap]
  apply patch n.axis
  intro t _
  obtain ⟨w,e,Y,m,z⟩ := T.lower p.le h t
  refine ⟨Y,m,fun R f s =>
    o.low (fee o n T R w).1 (fee o n T R w).2 p e a ⟨R.fits n (o.vary p) u,?_⟩⟩
  obtain ⟨_,⟨j₁,j₂⟩,_,l,rfl⟩ := Submodule.mem_sup.mp v
  rw [map_add]
  exact Submodule.add_mem_sup (charge (activation o n) hp f z s j₁ j₂) (nib R a l)

end Octave.Tile
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
