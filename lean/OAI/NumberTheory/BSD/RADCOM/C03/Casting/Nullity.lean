module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Fork

/-!
# Rank-nullity

Mass is modular; additivity for direct sums implies rank-nullity
for projections by comparing a chip with its join with the kernel.
Then use graphs for general wires.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
open OAI.NumberTheory.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
open Wire

variable [Polished S.X] [Cell.ExactTheory]

lemma comap_mul (g : Wire A κ τ) (f : Wire A ι κ) (z : Chip S A τ) :
    comap (g * f) z = comap f (comap g z) := by
  apply read_injective
  rw [read_comap, read_comap, read_comap, (model S A).play_mul, Submodule.comap_comp]

lemma comap_one [DecidableEq ι] (x : Chip S A ι) :
    comap (1 : Wire A ι ι) x = x := by
  apply read_injective
  rw [read_comap,(model S A).play_one,Submodule.comap_id]

lemma map_inf_comap (f : Wire A ι κ) (x : Chip S A ι) (y : Chip S A κ) :
    map f (x ⊓ comap f y) = map f x ⊓ y := by
  apply read_injective
  rw [read_map,read_inf,read_inf,read_map,read_comap]
  apply le_antisymm
  · rintro _ ⟨v,⟨a,b⟩,rfl⟩
    exact ⟨⟨v,a,rfl⟩,b⟩
  · rintro _ ⟨⟨v,a,rfl⟩,b⟩
    exact ⟨v,⟨a,b⟩,rfl⟩

lemma comap_map_sup (f : Wire A ι κ) (x : Chip S A ι) (y : Chip S A κ) :
    comap f (map f x ⊔ y) = x ⊔ comap f y := by
  apply le_antisymm
  · rw [← read_le,read_comap,read_sup,read_sup,read_map,read_comap]
    intro v hv
    obtain ⟨_,⟨u,hu,rfl⟩,w,hw,h⟩ := Submodule.mem_sup.mp hv
    refine Submodule.mem_sup.mpr ⟨u,hu,v-u,?_,add_sub_cancel ..⟩
    rwa [Submodule.mem_comap,map_sub,← h,add_sub_cancel_left]
  · exact sup_le ((gc f ..).mp le_sup_left) ((gc f).monotone_u le_sup_right)

variable {l : ι → τ} {r : κ → τ} (h : Fork l r)
include h

lemma comap_back (x : Chip S A ι) : comap (back A l) x = pair h x ⊤ := by
  classical
  rw [pair_eq]
  set p := back A l
  apply le_antisymm
  · rw [← read_le,read_comap,read_sup,read_map,read_map,read_top]
    intro v hv
    let m := model S A
    refine Submodule.mem_sup.mpr ⟨_,⟨m.play p v,hv,rfl⟩,_,⟨m.play (back A r) v,trivial,rfl⟩,?_⟩
    have e := congrArg (fun f => m.play f v) (h.split (A := A))
    simp only [map_add,m.play_mul,m.play_one] at e
    exact e
  · rw [← gc p, (gc p).l_sup, ← map_mul, ← map_mul]
    unfold p
    rw [h.ll,h.lr,map_zero,map_one,sup_bot_eq]

lemma nullity_back (z : Chip S A τ) (x : Chip S A ι) :
    z.mass - (z ⊓ comap (back A l) x).mass =
      (map (back A l) z).mass - (map (back A l) z ⊓ x).mass := by
  have a := mass_val z (comap (back A l) x)
  have b := mass_val (map (back A l) z) x
  rw [← comap_map_sup, comap_back h, comap_back h, mass_pair, mass_pair] at a
  rw [comap_back h]
  linarith only [a,b]

lemma mass_section [DecidableEq ι] (c : Wire A ι τ) (e : back A l * c = 1)
    (x : Chip S A ι) : (map c x).mass = x.mass := by
  have a := nullity_back h (map c x) ⊥
  rw [← map_mul,← map_inf_comap,← comap_mul,e,map_one,comap_one,inf_bot_eq,(gc c).l_bot] at a
  simpa using a

lemma nullity_via [DecidableEq ι] (c : Wire A ι τ) (e : back A l * c = 1)
    (x : Chip S A ι) (y : Chip S A κ) :
    x.mass - (x ⊓ comap (back A r * c) y).mass =
      (map (back A r * c) x).mass - (map (back A r * c) x ⊓ y).mass := by
  rw [comap_mul,map_mul,← mass_section h c e x, ← mass_section h c e (x ⊓ _), map_inf_comap]
  exact nullity_back h.swap _ _

omit h in
theorem rank_nullity (f : Wire A ι κ) (x : Chip S A ι) (y : Chip S A κ) :
    x.mass - (x ⊓ comap f y).mass = (map f x).mass - (map f x ⊓ y).mass := by
  classical
  have h := Fork.sum (ι := ι) (κ := κ)
  let c : Wire A ι (ι ⊕ κ) := fwd A Sum.inl + fwd A Sum.inr * f
  have e : back A (Sum.inl : _ → ι ⊕ κ) * c = 1 := by
    unfold c
    rw [Matrix.mul_add, ← Matrix.mul_assoc, h.ll, h.lr,
      Matrix.zero_mul, add_zero]
  have a := nullity_via h c e x y
  have e' : back A (Sum.inr : _ → ι ⊕ κ) * c = f := by
    unfold c
    rw [Matrix.mul_add, ← Matrix.mul_assoc, h.rl, h.rr, Matrix.one_mul, zero_add]
  rwa [e'] at a

end OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
