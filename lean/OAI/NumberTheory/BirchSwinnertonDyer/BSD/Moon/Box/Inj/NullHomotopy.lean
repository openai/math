module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Inj

/-!
# Termwise injectives are homotopy-injective
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

namespace Inj

variable {X : Land} {A B I : Box X} {k : ℤ}

/-- A homogeneous raw map into an injective, vanishing on the kernel
of a homogeneous closed map, factors through that map. -/
theorem factor (q : I.Inj) {i} {u : A.raw B} (d : u.Closed i)
    {v : A.raw I} (dv : (A.raw I).Deg k v) (e : ∀ x a, u x a = 0 → v x a = 0) :
    ∃ g : B.raw I, (B.raw I).Deg (k-i) g ∧ g.comp u = v := by
  have e' : ∀ x a, d.rangeRestrict x a = 0 → v x a = 0 :=
    fun x a z => e x a (congrArg Subtype.val z)
  obtain ⟨w,h⟩ := d.epic_rangeRestrict.exists_desc d.closed_rangeRestrict.deg v e'
  have dw : (d.range.sub.raw I).Deg (k-i) w :=
    d.epic_rangeRestrict.deg d.closed_rangeRestrict.deg
      (by rw [h,sub_add_cancel]; exact dv)
  obtain ⟨g,dg,rfl⟩ := q.extend_deg d.range.closed_ι.deg d.range.monic_ι dw
  exact ⟨g,dg,by simpa only [raw.comp_assoc,d.ι_comp_rangeRestrict] using h⟩

-- Building a homotopy, one input degree at a time. The invariant is
-- that in the current degree the equation already holds on cycles.

private def Good (k : ℤ) (f : A.raw I) (i : ℤ) (h : A.raw I) : Prop :=
  (A.raw I).Deg (k-1) h ∧
    ∀ x a, (A.stalk x).Deg i a → (A.stalk x).Cycle a →
      (I.stalk x).d (h x a) = f x a

private def Follows (k : ℤ) (f : A.raw I) (i : ℤ) (h j : A.raw I) : Prop :=
  ∀ x a, (A.stalk x).Deg i a →
    j x ((A.stalk x).d a) = tw k (f x a - (I.stalk x).d (h x a))

private theorem step (q : I.Inj) (acy : ∀ x, (A.stalk x).Acyclic)
    {f : A.raw I} (c : f.Closed k)
    (i) (h) (t : Good k f i h) :
    ∃ j, Good k f (i+1) j ∧ Follows k f i h j := by
  let v := tw k ((f - I.differential.comp h).comp (A.singlepart i))
  have dv : (A.raw I).Deg k v :=
    ((raw.deg_comp (c.deg.sub ((raw.deg_comp I.closed_differential.deg t.1).cast (by omega)))
      (A.deg_singlepart i)).cast (add_zero _)).tw k
  have z x a (e : (A.stalk x).Cycle a) : v x a = 0 := by
    simp [v,t.2 x _ ((A.stalk x).deg_part i a) (e.part i)]
  obtain ⟨j,dj,eq⟩ := q.factor A.closed_differential dv z
  have r : Follows k f i h j := by
    intro x a da
    change j.comp A.differential x a = _
    rw [eq]
    simp [v,da.eq]
  refine ⟨j, ⟨dj, ?_⟩,r⟩
  intro x b db eb
  obtain ⟨a,da,rfl⟩ := (acy x eb).lift_deg db
  rw [r x a (da.cast (by omega)),map_tw,map_sub,DG.d_d,sub_zero,
      (raw.cycle_iff' c.deg).mp c.cyc,tw_tw]

private theorem chain (q : I.Inj) (acy : ∀ x, (A.stalk x).Acyclic)
    {f : A.raw I} (c : f.Closed k) :
    ∃ h : ℤ → A.raw I, (∀ i, (A.raw I).Deg (k-1) (h i)) ∧
      ∀ i, Follows k f i (h i) (h (i+1)) := by
  obtain ⟨b,g⟩ := A.exists_rawGE
  choose! succ good fol using step q acy c
  let j : ℕ → A.raw I := Nat.rec 0 (fun n => succ (b-1+n))
  have t : ∀ n, Good k f (b-1+(n:ℕ)) (j n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨DG.deg_zero ..,fun x a da _ => by rw [g x (by omega) da]; simp⟩
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact good _ _ ih
  refine ⟨fun i => j (i-b+1).toNat, fun _ => (t _).1, ?_⟩
  intro i
  by_cases hi : i < b
  · intro x a da
    rw [g x hi da]
    simp
  let n := (i-b+1).toNat
  dsimp only
  rw [show (i+1-b+1).toNat = n+1 by omega]
  have r : Follows k f (b-1+n) (j n) (j (n+1)) := fol _ _ (t n)
  rw [show b-1+(n:ℤ) = i by omega] at r
  exact r

theorem nullHomotopy (q : I.Inj) (acy : ∀ x, (A.stalk x).Acyclic)
    {f : A.raw I} (c : f.Closed k) : (A.raw I).Boundary f := by
  obtain ⟨h,dh,r⟩ := chain q acy c
  refine ⟨splice h dh, ?_⟩
  rw [d_formula,(deg_splice h dh).odd]
  refine raw.ext' fun x a => ?_
  induction a using DG.induction with
  | add _ _ p q => rw [map_add,p,q,map_add]
  | deg i a da =>
    simp only [raw.sub_apply,DG.iHom.sub_apply,raw.comp_apply,DG.iHom.comp_apply,
      differential_apply,raw.tw_apply,DG.iHom.tw_apply]
    rw [splice_apply _ _ _ _ da, splice_apply _ _ _ _ da.d,
        r i x a da,tw_sub_one,tw_tw,sub_neg_eq_add,add_sub_cancel]

theorem kzero (q : I.Inj) (acy : ∀ x, (A.stalk x).Acyclic)
    (y : (A.raw I).H) : y = 0 := by
  induction y using DG.induction with
  | add _ _ p q => rw [p,q,add_zero]
  | deg _ _ d =>
    obtain ⟨f,c,df,rfl⟩ := d.exists_cl
    exact (DG.cl_eq_zero _).mpr (q.nullHomotopy acy ⟨df,c⟩)

end Inj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
