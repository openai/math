module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Feed

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open Casing
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X Z : Sounding C s}
  {x y : Caps s} {p p' j H H' : Cut T}
  {W : Weather T}
variable {B : Type} [Fintype B]


variable {k : Cut T}
open scoped ENNReal
variable {R : Beacon B C s} {r : C → ℝ≥0∞}

@[reassoc] lemma Panel.pref_antitone (P : Panel C T) (h : j ≤ k) :
    P.pref k ≫ P.pref j = P.pref j := by
  rw [pref,pref,mask_mask]
  exact mask_ext (fun i _ => and_iff_right_of_imp (fun a => a.trans_le (h i)))

namespace Buoy

variable (M : Buoy X) (v : s.Channel)

private lemma tr (hp : p' ≤ p) (hj : j ≤ k) :
    M.raw v p k ≫ M.take v p' j = X.tr v hp hj := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,raw_mat,take_mat,Sounding.tr,dotMap_lit,← DSeq.mat_comp,lit_eq]
  exact P4.Wide.Band.Coords.incl_proj_tr ..

@[reassoc] theorem tr_boundary (hp : p ≤ p') (hj : j ≤ k) (past : M.Past j) :
    X.tr v (Cut.neg_le_neg hp) hj ≫ M.boundary v p' j =
    M.boundary v p k ≫ M.face j := by
  have f : M.raw v (-p) k ≫ (M.area v).tail (-p').val = M.raw v (-p) k := by
    refine comp_mask_eq.mpr (fun i _ _ e =>
      le_trans (neg_le_neg (hp i)) (comp_mask_eq.mp (M.raw_tail ..) _ _ _ e))
  rw [boundary,boundary,face,← M.tr]
  simp only [Category.assoc,take_raw_assoc,reassoc_of% f,M.pref_project _ past,
    pref_antitone _ hj]

@[reassoc] lemma in_boundary (hp : p ≤ p') (past : M.Past j) :
    X.tr v (Cut.neg_le_neg hp) le_rfl ≫ M.boundary v p' j = M.boundary v p j := by
  rw [tr_boundary _ _ hp _ past]
  simp only [boundary,face,Category.assoc,pref_idem]

end Buoy

private lemma suffix (v : s.Channel) (hp : p ≤ k) (hk : k ≤ j)
    {r : X.B v p j ⟶ X.B v k j}
    (rt : X.tr v hp le_rfl ≫ r = 𝟙 _)
    {d : X.B v p j ⟶ X.B v p j} (e : d ≫ X.tr v le_rfl hk = 0) :
    d ≫ r ≫ X.tr v hp le_rfl = d := by
  refine Hom.cell_ext (fun i => ?_)
  have a := congrArg (fun f => Hom.cell f i) rt
  have b := congrArg (fun f => Hom.cell f i) e
  simp only [Hom.cell_comp,Sounding.tr_cell,Hom.cell_id,Hom.cell_zero] at *
  obtain ⟨_,q⟩ := ((X.band v i).concat (Int.cast_le.mpr (hp i))
    (Int.cast_le.mpr (hk i))).kernel _ b
  rw [← q,Category.assoc,reassoc_of% a]

variable {q : Spool r R.M.Y j} {q' : Spool r R.M.Y k}

namespace Feed
variable (f : Feed R H j q) (f' : Feed R H k q') (m : Cabin r R H)

include f m in
/-- Original prefix gauge at a larger presenting pole. -/
lemma boundary_paid (hp : s.alpha H j ≤ p) :
    (m.prim.bar s.arch (-p) j).Fare plain (R.M.boundary s.arch p j ≫ q.s) := by
  let v := s.arch
  let i := -(s.alpha H j)
  let x := s.triple p (-j) (-j)
  have e : -p ≤ i := Cut.neg_le_neg hp
  have hi : i ≤ j := s.alpha_neg m.pos f.fits
  have t : Tall H x := Sea.tunnel hp
  have past := f.past m
  have c := R.M.single past (e.trans hi) (m.prim.high t)
  -- Lift initial restriction and subtract.
  obtain ⟨l,b,a⟩ := (m.prim.seat t v x.arch_neg (Sea.gap hp)).section'
  let n := R.X.tr v (le_refl (-p)) hi
  let w := R.X.readA (m.prim.high t) j
  let d := 𝟙 _ - n ≫ l ≫ w
  have cheap : (m.prim.bar v (-p) j).Fare (m.prim.bar v (-p) j) d :=
    (Fare.id _).sub ((m.prim.tr ..).comp (b.comp (m.prim.read t v x.arch_neg _)))
  obtain ⟨r,rc,rt⟩ := m.prim.ret v e hi
  have key : d ≫ n = 0 := by
    dsimp only [d,w,n]
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,Category.assoc,
      Sounding.readA,Sounding.read_tr,a,Category.comp_id,sub_self]
  have d_eq : d ≫ R.M.boundary v p j = R.M.boundary v p j := by
    dsimp only [d,w]
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,Category.assoc,c.kill,
      Limits.comp_zero,Limits.comp_zero,sub_zero]
  rw [← d_eq,← suffix v e hi rt key]
  simp only [Category.assoc]
  rw [R.M.in_boundary_assoc v hp past]
  exact cheap.comp (rc.comp (f.home_paid m))


include f in
/-- A lifting of the displayed prefix to a presenting band,
or indeed up to any longer band, by reading the same section.
-/
def enter (hp : s.alpha H j ≤ p) (k : Cut T) :
    dot T q.disk ⟶ R.X.B s.arch (-p) k :=
  f.leg ≫ R.X.readA f.high k ≫ R.X.tr s.arch (Cut.neg_le_neg hp) le_rfl

@[reassoc]
lemma enter_boundary (hp : s.alpha H j ≤ p) (pk : R.M.Past k) :
    f.enter hp k ≫ R.M.boundary s.arch p k = q.t ≫ R.M.face k := by
  rw [enter,Category.assoc,Category.assoc,R.M.in_boundary _ hp pk,
    R.M.read_boundary _ pk,reassoc_of% f.lift,Buoy.face]

lemma enter_paid (hp : s.alpha H j ≤ p) (k) :
    plain.Fare (m.prim.bar s.arch (-p) k) (f.enter hp k) :=
  (f.leg_paid m).comp ((m.prim.read (s.carry_tall m.pos f.fits) s.arch
    (Caps.arch_neg _) _).comp (m.prim.tr ..))

include f m

include f' in
/-- π_k S_j on disks (here even if k and j are unrelated). -/
theorem project : Good (q.t ≫ q'.s) := by
  let p := max (s.alpha H j) (s.alpha H k)
  have hp : s.alpha H j ≤ p := fun _ => le_max_left ..
  rw [← q'.pref_s,← Category.assoc, ← f.enter_boundary hp (f'.past m),Category.assoc]
  exact plain_iff.mp ((f.enter_paid m hp k).comp (f'.boundary_paid m (fun _ => le_max_right ..)))

include f' in
/-- π_{j,k} on disks. -/
theorem transition (le : k ≤ j) : Good (q.t ≫ R.M.face j ≫ q'.s) := by
  -- Via common archimedean pole.
  let p := max (s.alpha H j) (s.alpha H k)
  have hp : s.alpha H j ≤ p := fun _ => le_max_left ..
  rw [← Category.assoc,← f.enter_boundary hp (f.past m),Category.assoc,
    ← q'.pref_s, ← R.M.tr_boundary_assoc _ le_rfl le (f'.past m)]
  exact plain_iff.mp ((f.enter_paid m hp j).comp ((m.prim.tr ..).comp
    (f'.boundary_paid m (fun _ => le_max_right ..))))

end Feed

namespace Wave
variable {A : Type} [Fintype A] {R' : Beacon B C s}
  {U : Wave A W R R'} (launch : U.Launched)
  (m : Cabin r R H) (n : Cabin r R' H')

include launch m n

private lemma middle_price {z : Spool r R'.M.Y j}
    (f : Feed R H j q) (g : Feed R' H' j z)
    (hj : W.base ≤ j) :
    Good (q.t ≫ R.M.face j ≫ U.coeff.right j ≫ z.s) := by
  obtain ⟨p,p',o,h,h'⟩ := W.next (s.alpha H j) (s.alpha H' j)
  obtain ⟨t,t',w,_⟩ := Weather.raised (s:=s) o hj H H'
  have b := U.coeff.boundary s.arch (Caps.pick_arch _) (Caps.pick_arch _)
    (Weather.triple o w o) hj (g.past n)
  have cost := infinity launch m.toRig n.toRig o hj (f.past m) (g.past n)
  apply (plain_iff.mp ((f.enter_paid m h j).comp (cost.comp (g.boundary_paid n h')))).red
  rw [← f.enter_boundary_assoc h (f.past m)]
  simp only [red_comp]
  rw [reassoc_of% b]

/-- π'_k U S_j at arbitrary eligible cuts. -/
theorem sharp {z : Spool r R'.M.Y k}
    (f : Feed R H j q) (g : Feed R' H' k z) :
    Good (q.t ≫ U.coeff.port ≫ z.s) := by
  let l := max W.base (max j k)
  have jl : j ≤ l := fun _ => le_max_of_le_right (le_max_left ..)
  have kl : k ≤ l := fun _ => le_max_of_le_right (le_max_right ..)
  have bl : W.base ≤ l := fun _ => le_max_left ..
  obtain ⟨q₀,⟨f₀⟩⟩ := m.feed (f.fits.trans jl)
  obtain ⟨z₀,⟨g₀⟩⟩ := n.feed (g.fits.trans kl)
  have prefix_s : R'.M.Y.pref l ≫ z.s = z.s := by
    rw [← z.pref_s,pref_antitone_assoc _ kl]
  apply ((f.project f₀ m).comp ((middle_price launch m n f₀ g₀ bl).comp
    (g₀.transition g n kl))).red
  simp only [Category.assoc,Buoy.face,Spool.collect_assoc]
  rw [Swell.right]
  simp only [Buoy.face,Category.assoc,pref_idem_assoc,red_comp]
  rw [pref_pref_assoc U.coeff.port_pw (W.safe bl)]
  simp only [← red_comp,prefix_s]

end Wave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
