module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.CostPages
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout.CompleteLayout

/-!
# Evaluation layouts

Use an array of multipliers: each line block realized as image of a
reduced wire by a column. To compare unary PP lengths, we will not need
any cost, clipping or monotonicity hypotheses besides monotonicity under
padding, volume and box intersections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Script ED

variable {P R V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [CommRing R]

/-- Data for a point layout. -/
structure Puppet (P R V : Type) [CommRing R] where
  W : (Bool → P) → AddSubgroup R
  h : V → ℝ
  coeff : Bool → (l : Lens V) → l.Index → R

namespace Puppet

variable (F : Puppet P R V)

def column (i : Bool) (l : Lens V) : R →+ (l.Index → R) where
  toFun x j := F.coeff i l j * x
  map_add' x y := by funext; simp [mul_add]
  map_zero' := by funext; simp

def layout : Layout P V R where
  W := F.W
  Γ i l p := F.column i l '' F.W (p - charge F.h i l)

variable [Division] [TorsionData] {E : Point} [Module E.R R]

structure Basic (E : Point) [Module E.R R] (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  compact (p) : E.Compact (F.W p : Set R)
  size (p) : E.h (F.W p : Set R) {0} = ENNReal.ofReal (Poles.vol p * f)
  meet (p q : Box) : F.W (embed (p ⊓ q)) = F.W (embed p) ⊓ F.W (embed q)
  pad (p) : Monotone (fun s => F.W (fat p s))
  equiv (i) {l : Lens V} : l.Valid → E.Equivar (F.column i l)
  inj (i) {l : Lens V} : l.Valid → Function.Injective (F.column i l)

structure Proper : Prop where
  meet (p q) : F.W (p ⊓ q) = F.W p ⊓ F.W q
  bound {i} {l : Lens V} : l.Valid → ∀ j p, ∀ z ∈ F.W p,
    F.coeff i l j * z ∈ F.W (p + charge F.h i l)

variable {F} {f : ℝ}

lemma Basic.light (hf : F.Basic E f) (p) : Light E (F.W p : Set R) :=
  ⟨(F.W p).zero_mem, (F.W p).sub_mem, hf.compact p, by rw [mass, hf.size]; exact ENNReal.ofReal_ne_top⟩

lemma Basic.price_eq (hf : F.Basic E f) (p) :
    price E (F.W p : Set R) = Poles.vol p * f := by
  rw [price, mass, hf.size, ENNReal.toReal_ofReal (mul_nonneg _ hf.nonneg)]
  exact finprod_nonneg (fun _ => le_max_right _ _)

variable [Algebra K0 R]

lemma Basic.sound (hf : F.Basic E f) (hs : Soft E K0 R) :
    F.layout.Sound hs.felt F.h f where
  nonneg := hf.nonneg
  nice p := hs.nice.mpr (hf.light p)
  size p := (hs.size _).trans (hf.price_eq _)
  good i _ hl p := (hf.light _).image (hf.equiv i hl).linear
  rank i _ hl p := by
    rw [←hf.price_eq]
    exact congrArg ENNReal.toReal
      (mass_image E _ (hf.equiv i hl) (map_zero _) (hf.inj i hl) _)
  meet := hf.meet
  w_fat := hf.pad
  col_fat i {_} _ p := by
    intro s t h
    apply Set.image_mono
    intro x hx
    simp only [SetLike.mem_coe, fat] at hx ⊢
    rw [add_sub_right_comm] at hx ⊢
    exact hf.pad _ h hx

lemma Proper.proper [IsOrderedAddMonoid P] (hp : F.Proper) (hf : F.Basic E f) (hs : Soft E K0 R) :
    F.layout.Proper hs.felt F.h f where
  toSound := hf.sound hs
  inf := hp.meet
  mono _ _ _ := by
    have hm : Monotone F.W := fun a b h => inf_eq_left.mp
      (by rw [←hp.meet, inf_eq_left.mpr h])
    intro p q h
    exact Set.image_mono (hm (sub_le_sub_right h _))
  bound := by
    intro i l p x hl
    rintro ⟨z, hz, rfl⟩ j
    simpa only [sub_add_cancel] using! hp.bound (i := i) hl j _ z hz

variable (F)

def Shifts (p : Bool → P) (a : R) : Prop :=
  ∀ q, ∀ x ∈ F.W q, a*x ∈ F.W (p+q)

def token (i : Bool) : (b : Option (Lens V)) → Block.Coord b → R
  | none, _ => 1
  | some l, j => F.coeff i l j

omit [Division] [TorsionData] [Algebra K0 R] in
lemma apply_block (s : ℝ) (b : Block P V) {a z : R}
    (ha : F.Shifts (b.pole - b.col.elim 0 (charge F.h b.axis)) a)
    (hz : z ∈ F.W (fun _ => Poles.strip s)) :
    (fun j => F.token b.axis b.col j * a * z) ∈ F.layout.token s b := by
  have h : a*z ∈ F.W (b.pad s - b.col.elim 0 (charge F.h b.axis)) :=
    by rw [Block.pad, add_sub_right_comm]; exact ha _ _ hz
  rcases b with ⟨i, p, q, _|l⟩
  · change a*z ∈ F.W (_ - 0) at h
    change 1*a*z ∈ F.W _
    simpa using h
  · exact ⟨_, h, funext fun _ => (mul_assoc _ _ _).symm⟩

omit [Division] [TorsionData] in
lemma hit (c : Champ P V) (x : c.Index → R) (inv : R)
    (eqn : ∀ i, ∑ j, c.eqn i j • x j = 0)
    (inv_id : x c.sel * inv = 1)
    (inv_cost : F.Shifts (-(fun i => Poles.point (c.t i))) inv)
    (block : ∀ i, let b := c.block i; ∃ a,
      F.Shifts (b.pole - b.col.elim 0 (charge F.h b.axis)) a ∧
      ∀ j, x ⟨i, j⟩ = F.token b.axis b.col j * a) :
    F.layout.Hit c := by
  intro s _ y hy
  let z := inv * y ()
  have hz : z ∈ F.W (fun _ => Poles.strip s) := by
    have e : embed (P:=P) (tile c.t (both s)) =
        (fun i => Poles.point (c.t i)) + (fun _ => Poles.strip s) := by
      funext i
      simp [tile, embed, Poles.point, Poles.strip, ←map_add]
    change y () ∈ F.W _ at hy
    simpa [e] using inv_cost _ _ hy
  refine ⟨fun j => x j * z, ⟨?_, ?_⟩, by simp [z, ←mul_assoc, inv_id]⟩
  · intro i
    obtain ⟨_, ha, e⟩ := block i
    simp_rw [e]
    exact F.apply_block _ _ ha hz
  · intro i
    simp_rw [←smul_mul_assoc, ←Finset.sum_mul, eqn, zero_mul]

variable {F}
variable {A : Type} [AddCommGroup A] [Module ℝ A]

lemma Proper.runs (hp : F.Proper)
    (j : A → P) (H : A) (hj : ∀ a r, j (a + r • H) = j a + Poles.strip r)
    (x : Bool → V → Mark R)
    (hx : ∀ i (l : Lens V), l.Valid → eval (x i l.v) l = F.coeff i l) :
    Runs H F.h x (fun p => F.W (j ∘ p)) (fun i l p => F.layout.Γ i l (j ∘ p)) where
  action := by
    intro p i l z hl hz
    have e : j ∘ (p + Pi.single i (l.cost F.h • H)) = j ∘ p + charge F.h i l := by
      funext k
      obtain rfl | h := eq_or_ne k i
      · simp [charge, hj]
      · simp [charge, h]
    rw [hx _ _ hl, e]
    exact ⟨z, by rw [add_sub_cancel_right]; exact hz, rfl⟩
  bound := by
    rintro p i l _ hl ⟨z, hz, rfl⟩ k
    simpa only [sub_add_cancel] using! hp.bound (i:=i) hl k _ z hz

end Puppet
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
