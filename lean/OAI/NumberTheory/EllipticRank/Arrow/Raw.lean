module
public import OAI.NumberTheory.EllipticRank.Ambient.Scenery
public import OAI.NumberTheory.EllipticRank.Arrow.Lane

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Scenery
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems
set_option synthInstance.maxSize 4096

variable (s : Scenery) (r : Shard)

/-- Padded. -/
abbrev Stereo := s.stage.S r

/-- Unpadded: row × stock (in reverse order). -/
abbrev Raw : Shape (s.stage.g r) :=
  .of _ fun a : s.stock.slot × s.Rows => s.stock.color a.1

/-- Pad projection. -/
def pick (j : s.Pad) : (s.Stereo r).Hom (s.Raw r) where
  toFun x z := x (z.1,j,z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack : (s.Stereo r).Iso (.pi fun _ : s.Pad => s.Raw r) where
  toFun x j := s.pick r j x
  invFun v z := v z.2.1 (z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem raw_vol : (s.Raw r).vol = s.dial.width := by
  have h := Shape.vol_eq_of_iso (s.pack r)
  rw [Shape.vol_pi,Stage.vol,finsum_eq_sum_of_fintype,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin] at h
  exact mul_left_cancel₀ s.stage.ratio_pos.ne' h.symm

/-- Pad injection. -/
def poke (j : s.Pad) : (s.Raw r).Hom (s.Stereo r) where
  toFun x z := if z.2.1 = j then x (z.1,z.2.2) else 0
  map_add' _ _ := by
    funext z; by_cases h : z.2.1 = j <;> simp [h]
  map_smul' _ _ := by
    funext z; by_cases h : z.2.1 = j <;> simp [h]

theorem pick_coord (j x i t) :
    (s.Raw r).coord (s.pick r j x) (i,t) = (s.Stereo r).coord x (i,j,t) := rfl

theorem poke_coord (j x i k t) :
    (s.Stereo r).coord (s.poke r j x) (i,k,t) =
      if k=j then (s.Raw r).coord x (i,t) else 0 := by
  change Layer.get _ _ (if k=j then x (i,t) else 0) = _
  split; · rfl
  exact map_zero _

theorem pick_poke (j) :
    (s.pick r j).comp (s.poke r j) = LinearMap.id := by
  apply LinearMap.ext
  intro x; apply (s.Raw r).coord.injective
  funext t; obtain ⟨i,t⟩ := t
  rw [LinearMap.comp_apply,pick_coord,poke_coord,ite_eq_left rfl,LinearMap.id_apply]

abbrev Beam := Matrix s.Rows s.Rows ℤ

/-- Row matrix action. -/
def strut (M : s.Beam) : (s.Raw r).Hom (s.Raw r) :=
  Stage.taps _ (fun z j => (z.1,j)) (fun z => M z.2) fun _ _ _ => rfl

theorem strut_coord (M x i j) :
    (s.Raw r).coord (s.strut r M x) (i,j) =
      ∑ᶠ k, M j k • (s.Raw r).coord x (i,k) := by
  simp [strut,Stage.taps]

theorem strut_one [DecidableEq s.Rows] :
    s.strut r 1 = LinearMap.id := by
  let := Fintype.ofFinite s.Rows
  apply LinearMap.ext
  intro x; apply (s.Raw r).coord.injective
  funext t; obtain ⟨i,j⟩ := t
  rw [strut_coord]; simp [Matrix.one_apply,finsum_eq_sum_of_fintype,ite_smul]

theorem strut_add (M N) :
    s.strut r (M+N) = s.strut r M + s.strut r N := by
  let := Fintype.ofFinite s.Rows
  apply LinearMap.ext
  intro x; apply (s.Raw r).coord.injective
  funext t; obtain ⟨i,j⟩ := t
  simp -proj only [LinearMap.add_apply,map_add,Pi.add_apply,strut_coord,Matrix.add_apply,
    add_smul,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

theorem strut_mul [Fintype s.Rows] (M N) :
    s.strut r (M*N) = (s.strut r M).comp (s.strut r N) := by
  apply LinearMap.ext
  intro x; apply (s.Raw r).coord.injective
  funext t; obtain ⟨i,j⟩ := t
  simp -proj only [LinearMap.comp_apply,strut_coord,finsum_eq_sum_of_fintype,
    Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,mul_smul]
  exact Finset.sum_comm

/-- Implement strut on a single pad pair by lane action. -/
def block (j k : s.Pad) (M : s.Beam) : s.stage.D → s.stage.D → ℤ :=
  fun z t => if z.1=j then if t.1=k then M z.2 t.2 else 0 else 0

theorem block_eq (j k M) :
    s.stage.laneMul r (s.block j k M) =
      (s.poke r j).comp ((s.strut r M).comp (s.pick r k)) := by
  let := Fintype.ofFinite s.Rows
  apply LinearMap.ext
  intro x; apply (s.Stereo r).coord.injective
  funext z; obtain ⟨i,l,u⟩ := z
  simp -proj only [LinearMap.comp_apply,Stage.laneMul_coord,poke_coord,strut_coord,pick_coord,
    finsum_eq_sum_of_fintype]
  change (∑ᶠ k1 : s.Pad × s.Rows, s.block j k M (l,u) k1 • (s.Stereo r).coord x (i,k1)) = _
  rw [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_prod_type]
  by_cases h : l=j
  · rw [Finset.sum_eq_single k]
    · simp [block,h]
    · intro b _ hb; simp [block,hb]
    · simp
  · simp [block,h]

end OAI.NumberTheory.EllipticRank.Casting.Scenery
