module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box.Boxes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Crystalline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Passage.Row

@[expose] public section
noncomputable section

/-!
## Period columns and the horizontal short exact sequence

Here `Full` is the representation with period-ring coefficients
without descent by H', and `Big` also extends coefficients by R.
The column maps use the agreement between H'-invariants in Big and
`Box R (c.D J)`. In particular a cocycle with those coefficients
may be handled by soft descent before passing to the small module.
`bridgeIn`, `bridgeGap` resolve the étale family by two such modules,
horizontally. `bridgeSec` supplies a continuous section coming from
a single choice over Qp; this choice will make our comparison
strictly natural with respect to coefficient change.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

namespace Coord

open Passage Band

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

section

variable (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

-- A type synonym keeps the instance search local in downstream box calculations.
def Full (J : Band) := c.ι → B p J

section
variable (J : Band)

instance : NormedAddCommGroup (c.Full J) :=
  (inferInstance : NormedAddCommGroup (c.ι → B p J))
instance : NormedSpace ℚ_[p] (c.Full J) :=
  (inferInstance : NormedSpace ℚ_[p] (c.ι → B p J))
instance : CompleteSpace (c.Full J) :=
  (inferInstance : CompleteSpace (c.ι → B p J))
instance : IsUltrametricDist (c.Full J) :=
  (inferInstance : IsUltrametricDist (c.ι → B p J))
instance : Module (B p J) (c.Full J) :=
  (inferInstance : Module (B p J) (c.ι → B p J))
instance : IsBoundedSMul (B p J) (c.Full J) :=
  (inferInstance : IsBoundedSMul (B p J) (c.ι → B p J))
instance : SMulCommClass ℚ_[p] (B p J) (c.Full J) :=
  (inferInstance : SMulCommClass ℚ_[p] (B p J) (c.ι → B p J))
end
abbrev Big (J : Band) := Box R (c.Full J)

variable {J : Band}

def fullSub : c.D J →L[ℚ_[p]] c.Full J := (c.D J).subtypeL

def diagL (g : Gp p) : c.Full J →L[ℚ_[p]] c.Full J where
  toFun := c.diag g
  map_add' := c.diag_add _
  map_smul' := c.diag_smul _
  cont := c.continuous_diag _

lemma diagL_one (x : c.Full J) : c.diagL 1 x = x := c.diag_one _
lemma diagL_mul (g h) (x : c.Full J) :
    c.diagL (g*h) x = c.diagL g (c.diagL h x) := c.diag_mul ..

def includeD : Box R (c.D J) →L[R] c.Big R J :=
  Box.right p R c.fullSub

lemma norm_includeD (x : Box R (c.D J)) : ‖c.includeD R x‖ = ‖x‖ :=
  Box.right_preserve _ _ _ (fun _ => rfl) x

lemma includeD_tmul (r) (x : c.D J) :
    c.includeD R (Box.tmul r x) = Box.tmul r (c.fullSub x) := Box.right_tmul ..

def fullScalar (z : B p J) : c.Full J →L[ℚ_[p]] c.Full J :=
  z • .id _ _

private def boxScalar (J : Band) : B p J →+ c.Big R J →+ c.Big R J :=
  AddMonoidHom.mk' (fun z => (Box.right p R (c.fullScalar z)).toLinearMap.toAddMonoidHom) <|
  fun x y => AddMonoidHom.ext fun t => by
    change Box.right p R _ t = Box.right p R (c.fullScalar x) t +
      Box.right p R (c.fullScalar y) t
    induction t using Box.induction with
    | tmul => rw [Box.right_tmul,Box.right_tmul,Box.right_tmul,
        ← Box.tmul_add]; simp [fullScalar,add_smul]
    | add _ _ i j => rw [map_add,map_add,map_add,i,j]; abel
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)


variable {R}

def twRight {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
    (z : R) (f : X →L[ℚ_[p]] X) : Box R X →L[R] Box R X :=
  z • Box.right p R f

def bigGal (w : R) (g : Gp p) : c.Big R J →L[R] c.Big R J :=
  twRight (tw p w g) (c.diagL g)

lemma bigGal_apply (w : R) (g) (x : c.Big R J) :
    c.bigGal w g x = tw p w g • Box.right p R (c.diagL g) x := rfl

lemma bigGal_tmul (w : R) (g r) (x : c.Full J) :
    c.bigGal w g (Box.tmul r x) = Box.tmul (tw p w g * r) (c.diagL g x) := by
  rw [bigGal_apply,Box.right_tmul,Box.smul_t]; rfl

lemma bigGal_low (w : R) {g} (h : g ∈ H' p) (x : c.Big R J) :
    c.bigGal w g x = Box.right p R (c.diagL g) x := by
  rw [bigGal_apply,tw_H' _ _ h,one_smul]

lemma exact_bigGal (w : R) (x : c.Big R J) :
    (∀ g ∈ H' p, c.bigGal w g x = x) ↔ ∃ y, c.includeD R y = x := by
  constructor
  · intro h
    apply Box.right_preserve_mem p R _ (fun _ => rfl)
    intro d
    refine ⟨⟨(Box.probe p d x : c.Full J), ?_⟩, rfl⟩
    intro g hg
    change c.diagL g (Box.probe p d x) = (Box.probe p d x : c.Full J)
    rw [← Box.probe_right, ← bigGal_low _ w hg,h g hg]
  · rintro ⟨y,rfl⟩ g hg
    rw [bigGal_low _ _ hg]
    induction y using Box.induction with
    | tmul r z =>
      rw [includeD_tmul,Box.right_tmul,show c.diagL g (c.fullSub z) = c.fullSub z from z.property g hg]
    | add _ _ i j => rw [map_add,map_add,i,j]
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma includeD_v (w : R) (x) :
    c.includeD R (c.v w J x) = c.bigGal w (gamma p) (c.includeD R x) - c.includeD R x := by
  rw [v_apply,map_sub,map_smul,bigGal_apply,tw_gamma]
  have h := Box.right_square (R:=R) p (a:=c.fullSub) (b:=c.gal (gamma p))
    (c:=c.diagL (gamma p)) (d:=c.fullSub) (fun _ => rfl) x
  unfold includeD
  rw [h]

variable [CompleteSpace R] (w : R) (hw : ‖w‖ < 1)

lemma bigGal_contract [NormOneClass R] (hc : c.Integral) (hw : ‖w‖ < 1)
    (g) (x : c.Big R J) :
    ‖c.bigGal w g x‖ ≤ ‖x‖ := by
  have h : ‖tw p w g‖ = 1 := by simpa using norm_tw_mul p w hw g 1
  rw [bigGal_apply]
  refine (norm_smul_le ..).trans ?_
  rw [h,one_mul]
  exact Box.right_shrink p R _ (fun y => (c.norm_diag hc g y).le) _

variable [IsModuleTopology ℚ_[p] V]

def bigAct (w : R) (hw : ‖w‖ < 1) (J : Band) : Act (Gp p) (c.Big R J) where
  a g := (c.bigGal w g).toLinearMap.toAddMonoidHom
  one x := by
    change c.bigGal w 1 x = x
    induction x using Box.induction with
    | tmul => rw [bigGal_tmul,tw_H' _ _ ((H' p).one_mem),one_mul,diagL_one]
    | add _ _ i j => rw [map_add,i,j]
    | closed => exact isClosed_eq (by fun_prop) continuous_id
  mul g h x := by
    change c.bigGal w _ x = c.bigGal w g (c.bigGal w h x)
    induction x using Box.induction with
    | tmul => rw [bigGal_tmul,bigGal_tmul,bigGal_tmul,tw_mul _ hw,mul_assoc,diagL_mul]
    | add _ _ i j => rw [map_add,map_add,map_add,i,j]
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  continuous :=
    ((continuous_tw p hw).comp continuous_fst).smul
      (Box.right_family p R c.diagL c.continuous_diag')

lemma big_soft (J : Band) :
    Nonempty (((c.bigAct w hw J).sub (H' p)).Soft J 1) :=
  ⟨{
    w := c.boxScalar R J
    one x := by
      change Box.right p R (c.fullScalar 1) x = x
      induction x using Box.induction with
      | tmul => simp [fullScalar]
      | add _ _ i j => rw [map_add,i,j]
      | closed => exact isClosed_eq (by fun_prop) continuous_id
    action g z x := by
      change c.bigGal w g (Box.right p R (c.fullScalar z) x) =
        Box.right p R (c.fullScalar (g.val • z)) (c.bigGal w g x)
      rw [bigGal_low _ _ g.property,bigGal_low _ _ g.property]
      exact Box.right_square p (fun y => c.diag_smulB g z y) x
    nonneg := zero_le_one
    norm z x := by
      rw [one_mul]
      exact Box.right_bound p R (c.fullScalar z) (norm_nonneg _) (norm_smul_le z) x
  }⟩

def line (w : R) (hw : ‖w‖ < 1) (J : Band) :
    Line p R (Box R (c.D J)) (c.Big R J) where
  A := c.bigAct w hw J
  lin g := map_smul (c.bigGal w g)
  v := (c.v w J).toLinearMap
  i := (c.includeD R).toLinearMap
  norm := c.norm_includeD R
  exact := c.exact_bigGal w
  comm := c.includeD_v w
  soft := ⟨J,c.big_soft w hw J⟩

lemma line_tight [NormOneClass R] (hc : c.Integral) (J : Band) :
    (c.line w hw J).A.Tight := c.bigGal_contract w hc hw

end


variable {I J : Band}

def fullPhi : c.Full (core p) →L[ℚ_[p]] c.Full (pt Band.c) where
  toFun x i := B.turn p (x i)
  map_add' _ _ := funext fun _ => map_add (B.turn p) _ _
  map_smul' _ _ := funext fun _ => map_smul (B.turn p) _ _
  cont := by
    change Continuous (fun x : c.ι → B.Core p => fun i => B.turn p (x i))
    exact continuous_pi fun i => (B.continuous_phi _).comp (continuous_apply i)

def fullRes : c.Full (core p) →L[ℚ_[p]] c.Full (pt Band.c) where
  toFun x i := B.left p (x i)
  map_add' _ _ := funext fun _ => map_add (B.left p) _ _
  map_smul' _ _ := funext fun _ => map_smul (B.left p) _ _
  cont := by
    change Continuous (fun x : c.ι → B.Core p => fun i => B.left p (x i))
    exact continuous_pi fun i => (B.continuous_res _).comp (continuous_apply i)

def gap : c.Full (core p) →L[ℚ_[p]] c.Full (pt Band.c) :=
  c.fullPhi - c.fullRes

lemma gap_apply (x i) : c.gap x i = B.turn p (x i) - B.left p (x i) := rfl

def embed (J : Band) : (c.ι → ℚ_[p]) →L[ℚ_[p]] c.Full J where
  toFun x i := x i • (1 : B p J)
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' _ _ := funext fun _ => mul_smul ..
  cont := by
    change Continuous (fun x : c.ι → ℚ_[p] => fun i => x i • (1 : B p J))
    fun_prop

lemma embed_apply (x i) : c.embed J x i = x i • (1 : B p J) := rfl

lemma full_bound (x : c.Full J) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖x i‖ ≤ a) : ‖x‖ ≤ a := (pi_norm_le_iff_of_nonneg ha).mpr h

lemma bound_coord (x : c.Full J) (i) : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i

lemma norm_embed (J : Band) (x) : ‖c.embed J x‖ = ‖x‖ := by
  apply le_antisymm
  · refine c.full_bound _ (norm_nonneg _) (fun i => ?_)
    simpa [embed_apply,norm_smul] using norm_le_pi_norm x i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [embed_apply,norm_smul] using c.bound_coord (c.embed J x) i

lemma gap_contract (x) : ‖c.gap x‖ ≤ ‖x‖ := by
  refine c.full_bound _ (norm_nonneg _) (fun i => ?_)
  rw [gap_apply]
  apply le_trans _ (c.bound_coord x i)
  exact cap_sub ((B.norm_phi ..).trans_le (B.norm_res ..)) (B.norm_res ..)

lemma gap_exact (x) : c.gap x = 0 ↔ ∃ y, c.embed _ y = x := by
  constructor
  · intro h
    have e (i) : B.turn p (x i) = B.left p (x i) :=
      sub_eq_zero.mp (congrFun h i)
    choose y hy using fun i => B.turn_fixed _ (e i)
    exact ⟨y,funext fun i => (hy i).symm⟩
  · rintro ⟨y,rfl⟩
    exact funext fun i => by
      rw [gap_apply,embed_apply,map_smul,map_smul,map_one,map_one,sub_self]
      rfl

lemma gap_diag (g x) : c.gap (c.diagL g x) = c.diagL g (c.gap x) := by
  change c.fullPhi _ - c.fullRes _ = c.diagL g (c.fullPhi x - c.fullRes x)
  rw [map_sub]
  exact congrArg₂ (fun y z : c.Full _ => y-z)
    (c.diag_phi (core_hi p) x g).symm (c.diag_res (core_lo p) x g).symm

lemma diag_embed (J : Band) (g x) :
    c.diagL g (c.embed J x) = c.embed J (c.etAct g x) := by
  apply funext; intro i
  change c.etAct g (fun j => g • (x j • (1 : B p J))) i = _
  rw [embed_apply,etAct_apply,etAct_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm g,smul_one,smul_eq_mul, mul_smul]

lemma gap_split (η : ℝ) (hη : 1 < η) :
    ∃ s : c.Full (pt Band.c) →L[ℚ_[p]] c.Full (core p),
      (∀ x, c.gap (s x) = x) ∧ ‖s‖ ≤ η := by
  have h (x : c.Full (pt Band.c)) : ∃ y, c.gap y = x ∧ ‖y‖ ≤ 1 * ‖x‖ := by
    choose y hy ey using fun i => B.turn_solve (x i)
    rw [one_mul]
    exact ⟨y,funext ey,c.full_bound _ (norm_nonneg _)
      (fun i => (hy i).trans (c.bound_coord x i))⟩
  obtain ⟨s,hs,ns⟩ := exists_lift p (.id _ _) c.gap 1 zero_le_one h η hη
  exact ⟨s,hs,by simpa using ns⟩

@[no_expose] def splitGap := (c.gap_split 2 one_lt_two).choose

lemma gap_splitGap : ∀ x, c.gap (c.splitGap x) = x :=
  (c.gap_split 2 one_lt_two).choose_spec.1

variable (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

def bridgeGap : c.Big R (core p) →L[R] c.Big R (pt Band.c) :=
  Box.right p R c.gap

def bridgeIn (J : Band) : (c.ι → R) →L[R] c.Big R J :=
  (Box.right p R (c.embed J)).comp (Box.fromPi p R c.ι)

def bridgeSec : c.Big R (pt Band.c) →L[R] c.Big R (core p) :=
  Box.right p R c.splitGap

lemma bridge_sec (x) : c.bridgeGap R (c.bridgeSec R x) = x :=
  Box.right_left _ _ c.gap_splitGap x

lemma bridge_contract (x) : ‖c.bridgeGap R x‖ ≤ ‖x‖ :=
  Box.right_shrink _ _ _ c.gap_contract x

lemma bridge_simple (r : R) (x : c.ι → ℚ_[p]) :
    c.bridgeIn R J (fun i => x i • r) = Box.tmul r (c.embed J x) := by
  rw [bridgeIn,ContinuousLinearMap.comp_apply,Box.fromPi_simple,Box.right_tmul]

lemma bridge_gal (w : R) (g x) :
    c.bridgeGap R (c.bigGal w g x) = c.bigGal w g (c.bridgeGap R x) := by
  rw [bigGal_apply,bigGal_apply,map_smul]
  exact congrArg (tw p w g • ·) (Box.right_square p (c.gap_diag g) x)

lemma bridge_gap_tmul (r : R) (x) :
    c.bridgeGap R (Box.tmul r x) = Box.tmul r (c.gap x) := Box.right_tmul ..

lemma bridge_include (x) :
    c.bridgeGap R (c.includeD R x) = c.includeD R (c.u 1 x) := by
  induction x using Box.induction with
  | tmul r z =>
    rw [includeD_tmul,bridge_gap_tmul,u_apply,one_smul,Box.right_tmul,Box.right_tmul,
      map_sub,includeD_tmul,includeD_tmul]
    exact map_sub (Box.mkL p r) (c.fullPhi (c.fullSub z)) (c.fullRes (c.fullSub z))
  | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

lemma u_contract (x : Box R (c.D (core p))) : ‖c.u 1 x‖ ≤ ‖x‖ := by
  rw [← c.norm_includeD R, ← c.bridge_include]
  exact (c.bridge_contract ..).trans_eq (c.norm_includeD ..)

lemma bridge_onto (η : ℝ) (hη : 1 < η) (x) :
    ∃ y, c.bridgeGap R y = x ∧ ‖y‖ ≤ η * ‖x‖ := by
  obtain ⟨s,hs,ns⟩ := c.gap_split η hη
  exact ⟨Box.right p R s x, Box.right_left p R hs x,
    Box.right_bound p R s (zero_lt_one.trans hη).le
      (s.le_of_opNorm_le ns) x⟩

variable [CompleteSpace R]

lemma norm_bridgeIn (J : Band) (x) :
    ‖c.bridgeIn R J x‖ = ‖x‖ :=
  (Box.right_preserve p R (c.embed J) (c.norm_embed _) _).trans (Box.norm_fromPi ..)

lemma bridge_exact (x) :
    c.bridgeGap R x = 0 ↔ ∃ y, c.bridgeIn R _ y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := Box.right_preserve_mem p R _ (c.norm_embed _) x (fun d =>
      (c.gap_exact _).mp (by
        rw [← Box.probe_right]
        change Box.probe p d (c.bridgeGap R x) = 0
        rw [h,map_zero]))
    obtain ⟨y,rfl⟩ := Box.fromPi_surjective p R _ y
    exact ⟨y,hy⟩
  · rintro ⟨y,rfl⟩
    induction y using Box.simple_repr p R with
    | simple =>
      rw [bridge_simple,bridge_gap_tmul,(c.gap_exact _).mpr ⟨_,rfl⟩,Box.tmul_zero]
    | add _ _ i j => rw [map_add,map_add,i,j,add_zero]

variable [IsModuleTopology ℚ_[p] V] {R} (w : R) (hw : ‖w‖ < 1)

lemma bridge_etGal (hw : ‖w‖ < 1) (g x) :
    c.bridgeIn R J ((c.et w hw).ρ g x) = c.bigGal w g (c.bridgeIn R J x) := by
  induction x using Box.simple_repr p R with
  | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
  | simple r x =>
    rw [et_ρ,map_smul,bigGal_apply]
    have h : c.etAct g (fun i => x i • r) = fun i => c.etAct g x i • r := by
      ext
      simp [etAct_apply,Finset.sum_smul,mul_smul]
    rw [h,bridge_simple,bridge_simple,Box.right_tmul,diag_embed]

end Coord
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

namespace Coord

open Passage Band

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

variable [IsModuleTopology ℚ_[p] V]
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
  {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S] [CompleteSpace S]

def etRow (w : R) (hw : ‖w‖ < 1) :
    Row p R (Box R (c.D (core p))) (Box R (c.D (pt Band.c)))
      (c.Big R (core p)) (c.Big R (pt Band.c)) (c.ι → R) where
  l := c.line w hw _
  r := c.line w hw _
  ρ := (c.et w hw).ρ
  cont := (c.et w hw).cont
  u := (c.u 1).toLinearMap
  i := c.bridgeIn R _
  g := c.bridgeGap R
  s := c.bridgeSec R
  igal := c.bridge_etGal w hw
  ggal := c.bridge_gal R w
  iu := c.bridge_include R
  norm := c.norm_bridgeIn R _
  contract := c.bridge_contract R
  ex := c.bridge_exact R
  gs := c.bridge_sec R
  onto := c.bridge_onto R

def comparison (w : R) (hw : ‖w‖ < 1) :
    Trio.Hom (c.cube 1 w) (c.et w hw).liveTrio :=
  (c.etRow w hw).ladder.cmp

lemma comparison_quasi (w : R) (hw : ‖w‖ < 1) : (c.comparison w hw).Quasi :=
  (c.etRow w hw).ladder.quasi

section natural
variable (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
  {w : R} {w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (hs : σ w = w') {J : Band}
def bigCoeff :
    CRep.SHom σ.toRingHom (c.line w hw J).rep (c.line w' hw' J).rep where
  hom := (Box.coeff σ hσ).toLinearMap
  cont := (Box.coeff σ hσ).continuous
  comm g x := by
    change Box.coeff σ hσ (c.bigGal w g x) = c.bigGal w' g (Box.coeff σ hσ x)
    subst w'
    rw [bigGal_apply,Box.coeff_smul,tw_map p hw σ hσ hw',bigGal_apply,Box.coeff_right]

lemma bigCoeff_i (x) :
    Box.coeff σ hσ (c.bridgeIn R J x) =
      c.bridgeIn S J (c.etCoeff σ hσ hw hw' hs x) := by
  induction x using Box.simple_repr p R with
  | simple r y =>
    have e : c.etCoeff σ hσ hw hw' hs (fun i => y i • r) =
        (fun i => y i • σ r) := funext fun _ => map_smul σ _ _
    rw [bridge_simple,e,bridge_simple,Box.coeff_tmul]
  | add _ _ i j => rw [map_add,map_add,i,j,←map_add,←map_add]

lemma comparison_natural :
    (c.etMap σ hσ hw hw' hs).comp (c.comparison w hw) =
      (c.comparison w' hw').comp (c.cubeMap σ hσ (map_one σ) hs) :=
  (c.etRow w hw).natural (c.etRow w' hw') (c.etCoeff σ hσ hw hw' hs)
    (c.cubeMap σ hσ (map_one σ) hs)
    (c.bigCoeff σ hσ hw hw' hs) (c.bigCoeff σ hσ hw hw' hs)
    (c.bigCoeff_i σ hσ hw hw' hs)
    (Box.coeff_right p σ hσ c.fullSub) (Box.coeff_right p σ hσ c.fullSub)
    (Box.coeff_right p σ hσ c.splitGap) (fun _ => rfl)

end natural

lemma comparison_read (w : R) (hw : ‖w‖ < 1) (x : (c.cube 1 w).Z)
    (y : (c.et w hw).liveTrio.Z) :
    (c.comparison w hw).h1 ((c.cube 1 w).q1 x) = (c.et w hw).liveTrio.q1 y ↔
      ∃ b, c.bridgeGap R b = c.includeD R x.val.2 ∧
        (∀ g ∈ H' p, c.bridgeIn R (core p) (y.val (fun _ => g)) +
          (c.bigGal w g b - b) = 0) ∧
        c.bridgeIn R (core p) (y.val (fun _ => gamma p)) + (c.bigGal w (gamma p) b - b)
          = c.includeD R x.val.1 :=
  (c.etRow w hw).readout x y

def bigTip (w : R) (hw : ‖w‖ < 1) :
    CRep.SHom (RingHom.id R) (c.et w hw) (c.line w hw (pt Band.c)).rep where
  hom := (c.bridgeIn R _).toLinearMap
  comm := c.bridge_etGal w hw
  cont := (c.bridgeIn R _).continuous

lemma et_bound_impl [NormOneClass R] (hc : c.Integral) (w : R) (hw : ‖w‖ < 1)
    (e : (c.cube 1 w).H1 ≃ₗ[R] (c.et w hw).liveTrio.H1)
    (he : ∀ x, e x = (c.comparison w hw).h1 x)
    (η : ℝ) (hη : 1 < η) (hv : Function.Bijective (c.v w (pt Band.c)))
    (hb : ∀ x, ‖x‖ ≤ η * ‖c.v w (pt Band.c) x‖) :
    (∀ x, ‖x‖ ≤ η^2 * ‖(c.et w hw).liveTrio.d0 x‖) ∧
    (∀ y, ∃ x, (c.et w hw).liveTrio.d1 x = y ∧ ‖x‖ ≤ η^2 * ‖y‖) ∧
    (∀ x, ∃ y, c.proj 1 w (e.symm ((c.et w hw).liveTrio.q1 x)) = c.qv w (core p) y ∧
      ‖y‖ ≤ η^2 * ‖x‖) ∧
    (∀ y, ∃ x, c.proj 1 w (e.symm ((c.et w hw).liveTrio.q1 x)) = c.qv w (core p) y ∧
      ‖x‖ ≤ η^2 * ‖y‖) := by
  let F := c.etRow w hw
  have l : F.l.A.Tight := c.line_tight w hw hc _
  have r : F.r.A.Tight := c.line_tight w hw hc _
  have eq (x : (c.et w hw).liveTrio.Z) (y : (c.cube 1 w).Z)
      (h : F.ladder.cmp.h1 (F.ladder.total.q1 y) = F.T.q1 x) :
      c.proj 1 w (e.symm ((c.et w hw).liveTrio.q1 x)) = c.qv w _ y.val.1 := by
    have h' : e ((c.cube 1 w).q1 y) = (c.et w hw).liveTrio.q1 x :=
      (he _).trans h
    rw [← h',e.symm_apply_apply,proj_q1]
  refine ⟨F.bound_zero (c.bigTip w hw) (c.norm_bridgeIn R _) r η hη hb,
    F.bound_one l r η hη hv.2 hb, ?_, ?_⟩
  · intro x
    obtain ⟨y,h,n⟩ := F.bound_out l η hη x
    exact ⟨_,eq x y h,n⟩
  · intro a
    obtain ⟨x,y,rfl,h,n⟩ := F.bound_in l η hη hv.2 hb a
    exact ⟨x,eq x y h,n⟩

end Coord
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
