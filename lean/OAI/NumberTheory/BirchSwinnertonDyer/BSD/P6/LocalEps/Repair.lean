module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods.PeriodsBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Fundamental
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Inflate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

namespace Coord
variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)


/-- Coordinates of a vector of periods, in the étale basis. -/
def row : Periods p V ≃ₗ[BDR p] (c.ι → BDR p) :=
  (Periods.pureBasis c.b).equivFun

lemma row_apply (x : Periods p V) (i : c.ι) :
    c.row x i = x (c.b.coord i) := Periods.pureBasis_repr ..

lemma row_smul (a : ℚ_[p]) (x) : c.row (a • x) = a • c.row x :=
  map_smul (c.row.restrictScalars ℚ_[p]) _ _

lemma row_fil (n : ℤ) (x) :
    (∀ i, c.row x i ∈ BDR.fil p n) ↔ x ∈ Periods.fil p V n := by
  simp_rw [row_apply]
  exact Periods.coord_fil_iff ..

lemma row_gal (g : Gp p) (x) :
    c.row (Periods.gal (base p) V g x) = c.etAct g (fun i => g • c.row x i) := by
  funext i
  rw [etAct_apply,row_apply,Periods.gal_apply]
  have e : (c.b.coord i).comp (V.ρ g) = ∑ j, c.ρ g i j • c.b.coord j := by
    apply c.b.ext
    intro j
    simp [LinearMap.sum_apply,ρ,LinearMap.toMatrix_apply,Basis.repr_self,Finsupp.single_apply]
  rw [e,map_sum]
  have e' : (base p).iota g = g := by simp
  rw [e',Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,row_apply,smul_comm]

abbrev Clear := c.ι → B.Mer p

def view : c.Clear →ₗ[ℚ_[p]] Periods p V where
  toFun x := c.row.symm (fun i => B.see p (x i))
  map_add' x y := by apply c.row.injective; ext i; simp
  map_smul' a x := by apply c.row.injective; rw [row_smul]; ext i; simp

lemma row_view (x : c.Clear) (i) : c.row (c.view x) i = B.see p (x i) := congrFun (c.row.apply_symm_apply _) _

lemma view_inj : Function.Injective c.view :=
  fun _ _ h => funext fun i => B.see_inj p (by rw [← c.row_view,← c.row_view,h])

def low : c.Clear →L[ℚ_[p]] (c.ι → B.Tip p) where
  toFun x i := B.L p (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := by ext; simp
  cont := by fun_prop

def hi : c.Clear →L[ℚ_[p]] (c.ι → B.Tip p) where
  toFun x i := B.R p (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := by ext; simp
  cont := by fun_prop

def regl : (c.ι → B.Core p) →L[ℚ_[p]] c.Clear where
  toFun x i := B.put p (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := by ext; simp
  cont := continuous_pi fun i => (B.isometry_put p).continuous.comp (continuous_apply i)

lemma low_inj : Function.Injective c.low := fun _ _ h =>
  funext fun i => B.L_inj p (congrFun h i)

lemma regl_inj : Function.Injective c.regl := fun _ _ h =>
  funext fun i => (B.isometry_put p).injective (congrFun h i)

lemma regl_range (x : c.Clear) :
    c.view x ∈ Periods.fil p V 0 ↔ ∃ y, c.regl y = x := by
  rw [← c.row_fil]
  simp_rw [row_view,BDR.mem_fil,zpow_zero,div_one,B.see_range]
  exact ⟨fun h => ⟨fun i => (h i).choose,funext fun i => (h i).choose_spec⟩,
    by rintro ⟨y,rfl⟩ i; exact ⟨_,rfl⟩⟩

def mer (g : Gp p) (x : c.Clear) : c.Clear := c.etAct g (fun i => B.merGal g (x i))

lemma view_mer (g : Gp p) (x) :
    c.view (c.mer g x) = Periods.gal (base p) V g (c.view x) := by
  apply c.row.injective
  funext i
  rw [row_view,c.row_gal]
  simp [mer,row_view,etAct_apply,B.see_gal]

lemma low_mer (g : Gp p) (x) :
    c.low (c.mer g x) = c.diag g (c.low x) := by
  funext i
  simp [low,mer,diag,etAct_apply,B.L_gal]

lemma hi_mer (g : Gp p) (x) :
    c.hi (c.mer g x) = c.diag g (c.hi x) := by
  funext i
  simp [hi,mer,diag,etAct_apply,B.R_gal]

lemma regl_mer (g : Gp p) (x) : c.regl (c.diag g x) = c.mer g (c.regl x) := by
  funext i
  simp [regl,mer,diag,etAct_apply,B.merGal_put]

lemma mer_regl_fix (g : Gp p) (x) :
    c.mer g (c.regl x) = c.regl x ↔ c.diag g x = x := by rw [← regl_mer,c.regl_inj.eq_iff]

abbrev tip := pt Band.c

/-- Meromorphic module, with H'-descent. -/
def ClearD : Submodule ℚ_[p] c.Clear :=
  (c.D tip).comap c.low.toLinearMap

lemma mem_ClearD (x) :
    x ∈ c.ClearD ↔ ∀ g ∈ H' p, c.mer g x = x := by
  change c.low x ∈ c.D tip ↔ _
  rw [mem_D]
  simp_rw [← low_mer, c.low_inj.eq_iff]

def lD : c.ClearD →L[ℚ_[p]] c.D tip :=
  (c.low.comp c.ClearD.subtypeL).codRestrict _ fun x => x.property

def rD : c.ClearD →L[ℚ_[p]] c.D tip :=
  (c.hi.comp c.ClearD.subtypeL).codRestrict _ fun x g hg => by
    change c.diag g (c.hi x) = c.hi x
    rw [← hi_mer,(c.mem_ClearD _).mp x.property _ hg]

def vD : c.ClearD →ₗ[ℚ_[p]] Periods p V := c.view.comp c.ClearD.subtype

lemma vD_inj : Function.Injective c.vD := fun _ _ h => Subtype.ext (c.view_inj h)
lemma lD_inj : Function.Injective c.lD := fun _ _ h => Subtype.ext (c.low_inj (congrArg Subtype.val h))

lemma mer_pair (x y : c.Clear) : dist x y = max (dist (c.low x) (c.low y)) (dist (c.hi x) (c.hi y)) := by
  refine eq_of_forall_ge_iff fun a => ?_
  by_cases ha : 0 ≤ a
  · rw [max_le_iff, dist_pi_le_iff ha,dist_pi_le_iff ha,dist_pi_le_iff ha,← forall_and]
    exact forall_congr' fun i => max_le_iff
  · exact iff_of_false (fun h => ha (dist_nonneg.trans h)) (fun h => ha (le_trans (by positivity) h))

lemma continuous_mer (g : Gp p) : Continuous (c.mer g) := by
  have h : Isometry fun x => (c.low x, c.hi x) :=
    Isometry.of_dist_eq fun x y => (c.mer_pair x y).symm
  apply h.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, low_mer,hi_mer]
  fun_prop

def merL (g : Gp p) : c.Clear →L[ℚ_[p]] c.Clear where
  toFun := c.mer g
  map_add' x y := c.low_inj (by rw [low_mer,map_add,diag_add,map_add,low_mer,low_mer])
  map_smul' x y := c.low_inj (by rw [low_mer,map_smul,diag_smul,map_smul,low_mer];rfl)
  cont := c.continuous_mer _

def gD (g : Gp p) : c.ClearD →L[ℚ_[p]] c.ClearD :=
  ((c.merL g).comp c.ClearD.subtypeL).codRestrict _ fun x => by
    change c.low (c.mer g x) ∈ c.D tip
    rw [low_mer]
    exact (c.gal g (c.lD x)).property

lemma vD_gD (g x) :
    c.vD (c.gD g x) = Periods.gal (base p) V g (c.vD x) := by
  change c.view (c.mer g x) = Periods.gal (base p) V g (c.view x)
  exact c.view_mer ..

def inD : c.D (core p) →L[ℚ_[p]] c.ClearD :=
  (c.regl.comp (c.D _).subtypeL).codRestrict _ fun x =>
    (c.mem_ClearD _).mpr fun g hg => (c.mer_regl_fix _ _).mpr (x.property g hg)

lemma inD_inj : Function.Injective c.inD :=
  fun _ _ h => Subtype.ext (c.regl_inj (congrArg Subtype.val h))

lemma inD_range (x : c.ClearD) :
    c.vD x ∈ Periods.fil p V 0 ↔ ∃ y, c.inD y = x := by
  change c.view x ∈ _ ↔ _
  rw [regl_range]
  refine ⟨?_,by rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩⟩
  rintro ⟨y,hy⟩
  exact ⟨⟨y,fun g hg => (c.mer_regl_fix _ _).mp
    (by rw [hy]; exact (c.mem_ClearD _).mp x.property g hg)⟩,Subtype.ext hy⟩

lemma gD_inD (g x) : c.gD g (c.inD x) = c.inD (c.gal g x) :=
  Subtype.ext (c.regl_mer g x).symm
lemma lD_gD (g x) : c.lD (c.gD g x) = c.gal g (c.lD x) := Subtype.ext (c.low_mer _ x)
lemma rD_gD (g x) : c.rD (c.gD g x) = c.gal g (c.rD x) := Subtype.ext (c.hi_mer _ x)

lemma lD_inD (x) : c.lD (c.inD x) = c.res (core_lo p) x :=
  Subtype.ext (funext fun i => B.L_put (x.val i))
lemma rD_inD (x) : c.rD (c.inD x) = c.phi (core_hi p) x :=
  Subtype.ext (funext fun i => B.R_put (x.val i))

end Coord
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

lemma Act.correct {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [IsUltrametricDist E] [CompleteSpace E]
    (A : Act (Gp p) E) (B : Act (Gp p) F) {J b} (s : (A.sub (H' p)).Soft J b)
    (f : E →+ F) (hf : Topology.IsEmbedding f) (he : ∀ g x, f (A.a g x) = B.a g (f x))
    (y : F) (hy : ∀ g ∈ H' p, ∃ x, f x = B.a g y - y) :
    ∃ z, ∀ g ∈ H' p, B.a g (y - f z) = y - f z := by
  choose t ht using fun g : H' p => hy g g.property
  let u : C(H' p,E) := ⟨t, hf.continuous_iff.mpr (by
    have h : f ∘ t = ((B.sub (H' p)).δ y) := funext ht
    rw [h]; exact ContinuousMap.continuous _)⟩
  have hu (g) : f (u g) = (B.sub (H' p)).δ y g := ht g
  obtain ⟨z,hz,-⟩ := s.solve le_rfl 2 one_lt_two u (fun g h => hf.injective <| by
    rw [hu,map_add,hu, show (A.sub _).a g = A.a g from rfl, he,hu]
    exact (B.sub _).cross_delta ..)
  refine ⟨z,fun g hg => ?_⟩
  have h := hu ⟨g,hg⟩
  rw [← hz] at h
  change f (A.a g z - z) = B.a g y - y at h
  rw [map_sub,he] at h
  rw [map_sub]
  rw [show B.a g (f z) = B.a g y - y + f z from (sub_eq_iff_eq_add.mp h)]
  abel

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

lemma regl_isometry : Isometry c.regl := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  refine eq_of_forall_ge_iff fun a => ?_
  by_cases ha : 0 ≤ a
  · rw [pi_norm_le_iff_of_nonneg ha,pi_norm_le_iff_of_nonneg ha]
    exact forall_congr' fun i => by change ‖B.put p _‖ ≤ _ ↔ _; rw [B.norm_put]
  · exact iff_of_false (fun h => ha ((norm_nonneg _).trans h)) (fun h => ha ((norm_nonneg _).trans h))

lemma see_mod (y : Periods p V) :
    ∃ x, c.view x - y ∈ Periods.fil p V 0 := by
  have h (i) : ∃ x, B.see p x - c.row y i ∈ BDR.fil p 0 := by
    obtain ⟨z,hz,hf,h⟩ := BDR.fundamental_surj (c.row y i)
    obtain ⟨x,hx⟩ := B.see_preimage z hz
    exact ⟨x,by rwa [hx,hf,BDR.mem_fil,zpow_zero,div_one]⟩
  choose x hx using h
  refine ⟨x,(c.row_fil ..).mp fun i => ?_⟩
  rw [map_sub,Pi.sub_apply,row_view]
  exact hx _

variable [IsModuleTopology ℚ_[p] V]

lemma continuous_mer' : Continuous fun z : Gp p × c.Clear => c.mer z.1 z.2 := by
  have h : Isometry fun x => (c.low x, c.hi x) :=
    Isometry.of_dist_eq fun x y => (c.mer_pair x y).symm
  apply h.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, low_mer,hi_mer]
  have a : Continuous (Prod.fst : Gp p × c.Clear → _) := continuous_fst
  have e := ((c.continuous_diag' (J:=tip)).comp
    (a.prodMk (c.low.continuous.comp continuous_snd))).prodMk
    ((c.continuous_diag' (J:=tip)).comp (a.prodMk (c.hi.continuous.comp continuous_snd)))
  exact e

def merAct : Act (Gp p) c.Clear where
  a g := { toFun := c.mer g
           map_add' := (c.merL g).map_add
           map_zero' := (c.merL g).map_zero }
  one x := c.low_inj (by change c.low (c.mer 1 x) = _; rw [low_mer,diag_one])
  mul g h x := c.low_inj (by
    change c.low (c.mer (g*h) x) = c.low (c.mer g (c.mer h x))
    rw [low_mer,diag_mul,low_mer,low_mer])
  continuous := c.continuous_mer'

lemma correctClear (y : c.Clear)
    (hy : ∀ g ∈ H' p, c.view (c.mer g y) - c.view y ∈ Periods.fil p V 0) :
    ∃ x : c.ClearD, ∃ z, x.val = y - c.regl z := by
  obtain ⟨z,hz⟩ := Act.correct (c.diagAct _) c.merAct (c.diagSoft _ _)
    c.regl.toLinearMap.toAddMonoidHom c.regl_isometry.isEmbedding c.regl_mer y
    (fun g hg => (c.regl_range _).mp (by rw [map_sub]; exact hy g hg))
  exact ⟨⟨_,(c.mem_ClearD _).mpr hz⟩,z,rfl⟩

omit [IsModuleTopology ℚ_[p] V] in
lemma gal_fil {y : Periods p V} {n : ℤ} (hy : y ∈ Periods.fil p V n) (g : Gp p) :
    Periods.gal (base p) V g y ∈ Periods.fil p V n := by
  intro l
  rw [Periods.gal_apply]
  exact BDR.smul_mem_fil _ (hy _)

/-- Lift an H'-invariant principal part to a meromorphic invariant. -/
lemma see_mod_D (y : Periods p V)
    (hy : ∀ g ∈ H' p, Periods.gal (base p) V g y - y ∈ Periods.fil p V 0) :
    ∃ x, c.vD x - y ∈ Periods.fil p V 0 := by
  obtain ⟨a,ha⟩ := c.see_mod y
  let D := Periods.fil p V 0
  have h (g) (hg : g ∈ H' p) : c.view (c.mer g a) - c.view a ∈ D := by
    have e := D.sub_mem (D.add_mem (gal_fil ha g) (hy _ hg)) ha
    rwa [map_sub,sub_add_sub_cancel,sub_sub_sub_cancel_right,← view_mer] at e
  obtain ⟨x,z,hx⟩ := c.correctClear a h
  refine ⟨x,?_⟩
  change c.view x - y ∈ _
  rw [hx,map_sub,sub_right_comm]
  exact D.sub_mem ha ((c.regl_range _).mpr ⟨_,rfl⟩)

lemma gamma_all (x) (h : c.gD (gamma p) x = x) (g) : c.gD g x = x := by
  refine Subtype.ext (show c.merAct.a g x = x.val from
    cyc_ind (P:= fun g => c.merAct.a g x = x.val) ?_ (c.merAct.one _) ?_ ?_ g)

  · exact isClosed_eq (Act.continuous_app _ continuous_id continuous_const) continuous_const
  · have h' : c.merAct.a (gamma p) x = x.val := congrArg Subtype.val h
    intro g e
    rw [c.merAct.mul,h',e]
  · intro g k hk e
    have h' : c.merAct.a k x = x.val := (c.mem_ClearD _).mp x.property k hk
    rw [c.merAct.mul,h',e]

end Coord
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
