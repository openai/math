module

public import OAI.NumberTheory.Langlands.BZ.Geo.GeoRect
public import OAI.NumberTheory.Langlands.SmRep.MackeyBasic

/-!
# Subgroups for one layer of the geometric lemma

Row parabolic `P` (`a,b`); column parabolic `Q` (`c,d`). In column order (`A,C,B,D`):

* `H` is the intersection of the two, after conjugation by the grid permutation.
* `S` is the 4-block upper parabolic, also the preimage in `Q` of the
  column parabolic product `R`.
* `H` has everything that `S` has except the `C × B` rectangle.
  This rectangle thus gives a chart for `H\S`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Geo

open Langlands

open Langlands.MGL Langlands.SmRep _root_.Topology

variable {K : Type} [NontriviallyNormedField K] {a b c d : ℕ}
  (g : Blocks.Grid a b c d) (h : c+d=a+b)

def rotHom : P K h →ₜ* MGL (a+b) K where
  toFun q := rot g h q.1
  map_one' := by simp [rot]
  map_mul' := by simp [rot,mul_assoc]
  continuous_toFun := by unfold rot; fun_prop

def H : Subgroup (P K h) := (P K (row a b)).comap (rotHom g h).toMonoidHom

def S : Subgroup (P K h) :=
  ((P K g.ac).prod (P K g.bd)).comap (proj h).toMonoidHom

lemma H_le_S : H (K := K) g h ≤ S g h :=
  fun q hq ↦ ((rot_mem g h q).mp hq).1

lemma closed_H : IsClosed (H (K := K) g h : Set (P K h)) :=
  (Blocks.bin _ _ (row a b)).isClosed_parabolic.preimage (rotHom g h).continuous

lemma closed_S : IsClosed (S (K := K) g h : Set (P K h)) :=
  ((Blocks.bin _ _ g.ac).isClosed_parabolic.prod
    (Blocks.bin _ _ g.bd).isClosed_parabolic).preimage (proj h).continuous

section
variable [LocalFld K]

instance : LocallyCompactSpace (H (K := K) g h) := (closed_H g h).locallyCompactSpace
instance : LocallyCompactSpace (S (K := K) g h) := (closed_S g h).locallyCompactSpace

instance : SigmaCompactSpace (H (K := K) g h) := (closed_H g h).sigmaCompactSpace
instance : SigmaCompactSpace (S (K := K) g h) := (closed_S g h).sigmaCompactSpace
end

def hp : H (K := K) g h →ₜ* P K (row a b) :=
  ((rotHom g h).comp (H g h).subtypeₜ).codRestrict _ fun x ↦ x.property

abbrev hq : H (K := K) g h →ₜ* P K h := (H g h).subtypeₜ

def hs : H (K := K) g h →ₜ* S (K := K) g h :=
  (hq g h).codRestrict _ fun x ↦ H_le_S g h x.property

abbrev sq : S (K := K) g h →ₜ* P K h := (S g h).subtypeₜ

lemma closed_sq : IsClosedEmbedding (sq (K := K) g h) :=
  (closed_S g h).isClosedEmbedding_subtypeVal

lemma closed_hs : IsClosedEmbedding (hs (K := K) g h) := by
  apply IsClosedEmbedding.of_comp_iff (closed_sq g h) |>.mp
  exact (closed_H g h).isClosedEmbedding_subtypeVal

lemma square_H : MackeySquare (inc (row a b)) (inc h) (w g h) (hp (K := K) g h) (hq g h) where
  comm x := by
    change w g h * x.1.1 * (w g h)⁻¹ * w g h = w g h * x.1.1
    simp
  onto p q e := by
    have er : rot g h q.1 = p.1 := by
      change w g h * inc h q * _ = _
      rw [← e, mul_inv_cancel_right]
      rfl
    have hq' : q ∈ H g h := show rot g h q.1 ∈ P K (row a b) from er.symm ▸ p.property
    exact ⟨⟨q,hq'⟩, Subtype.ext er, rfl⟩

/-- Column product parabolic embedded via block diagonal. -/
def rh : R K g →ₜ* H (K := K) g h :=
  ((bl h).comp (incl g)).codRestrict _ (rot_bl_mem g h)

abbrev rs : R K g →ₜ* S (K := K) g h := (hs g h).comp (rh g h)

lemma proj_rh (r : R K g) : proj (row a b) (hp g h (rh g h r)) =
    (block₂ _ _ g.ab (ab g r), block₂ _ _ g.cd (cd g r)) :=
  proj_rot_bl g h r

def us : U K h →ₜ* S (K := K) g h :=
  (up h).codRestrict _ (by
    intro v
    change proj h (up h v) ∈ (P K g.ac).prod (P K g.bd)
    rw [proj_up]
    exact Subgroup.one_mem _)

lemma lift_R (s : S (K := K) g h) : ∃ r, incl g r = proj h s.1 :=
  let m := proj h s.1
  have p : m.1 ∈ P K g.ac ∧ m.2 ∈ P K g.bd := s.property
  ⟨(⟨_,p.1⟩,⟨_,p.2⟩),rfl⟩

lemma square_S : MackeySquare (sq g h) (bl h) 1 (rs (K := K) g h) (incl g) where
  comm r := by rw [mul_one, one_mul]; rfl
  onto s m e := by
    rw [mul_one, one_mul] at e
    change s.1 = _ at e
    obtain ⟨r,hr⟩ := lift_R g h s
    rw [e,proj_bl] at hr
    subst m
    exact ⟨r, Subtype.ext e.symm, rfl⟩

lemma doubleCoset_S : doubleCoset (sq (K := K) g h) 1 (bl h) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨z,e⟩ := up_bl h q
  exact ⟨us g h (rad h z),proj h q, by rw [mul_one]; exact e⟩

/-! ### Translation chart -/

variable (K) in
abbrev X := Multiplicative (Mat K g.C g.B)

def xu : X K g →ₜ* U K h where
  toFun x := rad h (put g.ac g.bd x.toAdd)
  map_one' := by change rad h (put _ _ 0) = 1; rw [put_zero, rad_zero]
  map_mul' x y := by rw [show Multiplicative.toAdd (x * y) = x.toAdd + y.toAdd from rfl, put_add, rad_add]
  continuous_toFun := (radHom h).continuous.comp
    (continuous_ofAdd.comp ((continuous_put g.ac g.bd).comp continuous_toAdd))

abbrev xs : X K g →ₜ* S (K := K) g h := (us g h).comp (xu g h)

/-- Complementary translations: matrices with bottom-left rectangle zero. -/
def wh (z : Mat K c d) (hz : BL g.ac g.bd z = 0) : H (K := K) g h :=
  ⟨up h (rad h z), (rot_up_mem g h z).mpr hz⟩

lemma proj_wh {z : Mat K c d} (hz : BL g.ac g.bd z = 0) :
    proj (row a b) (hp g h (wh g h z hz)) =
    (rad₂ _ _ g.ab (TL g.ac g.bd z), rad₂ _ _ g.cd (BR g.ac g.bd z)) :=
  proj_rot_up g h hz

lemma hs_wh {z : Mat K c d} (hz : BL g.ac g.bd z = 0) :
    hs g h (wh g h z hz) = us g h (rad h z) := rfl

lemma split_rad {z : Mat K c d} {x : X K g} (hz : BL g.ac g.bd z = x.toAdd) :
    ∃ y, BL g.ac g.bd y = 0 ∧ rad h z = rad h y * xu g h x := by
  refine ⟨z - put g.ac g.bd x.toAdd, by rw [BL_sub, BL_put, hz, sub_self], ?_⟩
  exact (congrArg (rad h) (sub_add_cancel _ _)).symm.trans (rad_add h _ _)

lemma split_u (v : U K h) :
    ∃ z, BL g.ac g.bd z = 0 ∧ ∃ x, v = rad h z * xu g h x := by
  obtain ⟨y,rfl⟩ := rad_surj h v
  obtain ⟨z,hz,e⟩ := split_rad g h (z := y) (x := .ofAdd _) rfl
  exact ⟨z,hz,_,e⟩

lemma doubleCoset_H : doubleCoset (hs (K := K) g h) 1 (xs g h) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro s
  obtain ⟨z,e⟩ := bl_up h s.1
  obtain ⟨r,hr⟩ := lift_R g h s
  obtain ⟨y,hy,x,ex⟩ := split_u g h (rad h z)
  refine ⟨rh g h r * wh g h y hy, x, ?_⟩
  rw [mul_one, map_mul]
  apply Subtype.ext
  rw [← hr,ex,map_mul, ← mul_assoc] at e
  exact e

lemma disjoint_H (s : H (K := K) g h) (x : X K g)
    (e : hs g h s = xs g h x) : s = 1 ∧ x = 1 := by
  have hm : up h (rad h (put g.ac g.bd x.toAdd)) ∈ H g h := by
    change (xs g h x).1 ∈ H g h
    rw [← e]
    exact s.2
  have hx := (rot_up_mem g h _).mp hm
  rw [BL_put] at hx
  have hx' : x = 1 := congrArg Multiplicative.ofAdd hx
  subst x
  exact ⟨(closed_hs g h).injective (by rw [e,map_one,map_one]), rfl⟩

lemma comm_xs (x : X K g) (z : Mat K c d) :
    xs g h x * us g h (rad h z) = us g h (rad h z) * xs g h x := by
  change us g h (rad h (put g.ac g.bd x.toAdd)) * _ = _ * us g h (rad h _)
  rw [← map_mul, ← map_mul, ← rad_add, ← rad_add, add_comm z]

/-- Levi action on chart coordinates. -/
def act (r : R K g) (x : X K g) : X K g :=
  .ofAdd ((cd g r).1.val * x.toAdd * (ab g r).2⁻¹.val)

lemma act_xs (r : R K g) (x : X K g) :
    ∃ z, BL g.ac g.bd z = 0 ∧
      xs g h (act g r x) * rs g h r =
        us g h (rad h z) * rs g h r * xs g h x := by
  let y := put g.ac g.bd x.toAdd
  let t := r.1.1.val * y * r.2.1⁻¹.val
  have ht : BL g.ac g.bd t = (act g r x).toAdd := by
    rw [show t = r.1.1.val * put g.ac g.bd x.toAdd * r.2⁻¹.1.val from rfl,
      BL_biact, BL_put, map_inv]
    rfl
  have eq : rs g h r * xs g h x = us g h (rad h t) * rs g h r :=
    Subtype.ext (Subtype.ext (block₂_mul_rad₂ h y (incl g r)))
  refine ⟨put g.ac g.bd (act g r x).toAdd - t, ?_, ?_⟩
  · rw [BL_sub,ht,BL_put,sub_self]
  · rw [mul_assoc,eq, ← mul_assoc, ← map_mul, ← rad_add, sub_add_cancel]
    rfl

end OAI.NumberTheory.Langlands.BZ.Geo
