module

public import OAI.NumberTheory.Langlands.AG.WP.Basic

import OAI.NumberTheory.Langlands.IsBC.Ker

/-! # Coordinates in weighted projective bundles -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP.Vec

variable {k : Type} [CommRing k] {X : Space k}
  {I : Type} {E : I → QC X} {A B : CommAlgCat.{0} k}
  {x : X A} {y : X B}

def map (φ : A ⟶ B) (h : X.map φ x = y) (z : Vec E x) : Vec E y where
  u := φ z.u
  v i := ((E i).isBC φ h).lift ((φ.hom : A →+* B).toSemilinearMap.comp (z.v i))

def scale (w : Weights I) (s : A) (z : Vec E x) : Vec E x where
  u := s * z.u
  v i := s ^ w.b i • z.v i

variable (w : Weights I)
variable (φ : A ⟶ B) (h : X.map φ x = y)

@[simp] lemma map_u (z : Vec E x) : (z.map φ h).u = φ z.u := rfl
@[simp] lemma map_v (z : Vec E x) (i) (v) :
    (z.map φ h).v i ((E i).map φ h v) = φ (z.v i v) :=
  ((E i).isBC φ h).lift_apply _ v

lemma map_eq_iff (z : Vec E x) (z' : Vec E y) :
    z.map φ h = z' ↔ z'.u = φ z.u ∧ ∀ i v, z'.v i ((E i).map φ h v) = φ (z.v i v) := by
  constructor
  · rintro rfl; exact ⟨rfl,map_v _ _ _⟩
  · rintro ⟨h₁,h₂⟩
    apply Vec.ext h₁.symm
    funext i
    exact ((E i).isBC φ h).ext fun v => (map_v φ h z i v).trans (h₂ i v).symm

lemma coord_pair (z : Vec E x) (i) (a) (v) :
    z.coord w i (a,v) = z.u ^ w.b i * a + z.v i v := rfl

lemma map_coord (z : Vec E x) (i) (p) :
    (z.map φ h).coord w i ((block (E i)).map φ h p) = φ (z.coord w i p) := by
  rcases p with ⟨a,v⟩
  change _ = φ.hom (z.coord w i (a,v))
  change (z.map φ h).coord w i (φ a,(E i).map φ h v) = _
  rw [coord_pair,coord_pair,map_u,map_v,map_add,map_mul,map_pow]

lemma scale_coord (z : Vec E x) (i) (s) (p) :
    (z.scale w s).coord w i p = s ^ w.b i * z.coord w i p := by
  rcases p with ⟨a,v⟩
  rw [coord_pair,coord_pair,mul_add,← mul_assoc, ← mul_pow]
  rfl

lemma scale_tensor (z : Vec E x) (s) (l) (t) :
    WordTensor.eval ((z.scale w s).coord w) l t =
      s ^ w.wt l * WordTensor.eval (z.coord w) l t := by
  induction l with
  | nil =>
    rw [show w.wt [] = 0 from rfl,pow_zero,one_mul]
    rfl
  | cons i l ih =>
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂,mul_add]
    | tmul =>
      rw [WordTensor.eval_tmul,WordTensor.eval_tmul,scale_coord,ih]
      simp only [Weights.wt,List.map_cons,List.sum_cons,pow_add]
      ac_rfl

variable [Finite I]

lemma eval_apply (z : Vec E x) (a) :
    z.eval w a = ∑ t : w.Word, z.u ^ w.slack t * WordTensor.eval (z.coord w) t.val (a t) := by
  rw [eval, LinearMap.sum_apply]; rfl

lemma eval_map (z : Vec E x) (a) :
    (z.map φ h).eval w ((forms w E).map φ h a) = φ (z.eval w a) := by
  change _ = φ.hom (z.eval w a)
  rw [eval_apply,eval_apply,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_u,map_mul,map_pow]
  congr 1
  exact WordTensor.eval_map (fun i => (block (E i)).mapL φ h)
    _ _ (z.map_coord w φ h) _ _

lemma eval_scale (z : Vec E x) (s) (a) :
    (z.scale w s).eval w a = s ^ w.D * z.eval w a := by
  rw [eval_apply,eval_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [z.scale_tensor, show (z.scale w s).u = s*z.u from rfl, mul_pow,
    mul_mul_mul_comm, ← pow_add, Weights.slack, Nat.sub_add_cancel t.property]

variable {w} {z : Vec E x}

lemma regular_of_eval {a} (ha : IsUnit (z.eval w a)) : z.Regular w := by
  rcases ha with ⟨u,hu⟩
  intro b
  refine ⟨(b * (u⁻¹).val) • a, ?_⟩
  rw [map_smul, smul_eq_mul, ← hu]; simp

lemma Regular.map (hz : z.Regular w) : (z.map φ h).Regular w := by
  obtain ⟨a,ha⟩ := hz 1
  apply regular_of_eval (a := (forms w E).map φ h a)
  rw [eval_map,ha]; simp

lemma Regular.scale (hz : z.Regular w) {s} (hs : IsUnit s) :
    (z.scale w s).Regular w := by
  obtain ⟨a,ha⟩ := hz 1
  apply regular_of_eval (a := a)
  rw [eval_scale,ha,mul_one]
  exact hs.pow _

lemma regular_of_u (hu : IsUnit z.u) : z.Regular w := by
  apply regular_of_eval (a := (U w E).app x (1 : A))
  rw [eval_U,mul_one]; exact hu.pow _

-- Cone to bundle.

def raw (z : Vec E x) (hz : z.Regular w) : Ambient w E A :=
  ⟨x, (z.eval w).ker, (HasRank.self A).equiv ((z.eval w).quotKerEquivOfSurjective hz).symm⟩

lemma map_raw (hz : z.Regular w) :
    (Ambient w E).map φ (z.raw hz) = (z.map φ h).raw (hz.map φ h) := by
  subst y
  rw [Grass.map_eq_iff]
  refine ⟨rfl, QuotientPoint.ext ?_⟩
  exact ((forms w E).isBC φ (x := x) rfl).spanMap_ker (QC.unit_isBC_aux φ)
    (z.eval_map w φ rfl) hz

/-- Homogeneous coordinates define a point. -/
def pt (z : Vec E x) (hz : z.Regular w) : space w E A := by
  refine ⟨z.raw hz, fun B _ φ => ?_⟩
  rw [map_raw φ rfl]
  refine ⟨B,𝟙 _,fun _ _ e => e, ?_⟩
  rw [Space.map_id]
  exact ⟨z.map φ rfl,hz.map φ rfl,rfl⟩

lemma map_pt (hz : z.Regular w) :
    (space w E).map φ (z.pt hz) = (z.map φ h).pt (hz.map φ h) :=
  Subtype.ext (map_raw φ h hz)

@[simp] lemma π_pt (hz : z.Regular w) : (π w E).app (z.pt hz) = x := rfl

lemma pt_eq_pt {z' : Vec E x} (hz : z.Regular w) (hz' : z'.Regular w)
    (he : (z.eval w).ker = (z'.eval w).ker) : z.pt hz = z'.pt hz' :=
  Subtype.ext (congrArg (Grass.Point.mk x) (QuotientPoint.ext he))

lemma pt_scale (hz : z.Regular w) {s} (hs : IsUnit s) :
    (z.scale w s).pt (hz.scale hs) = z.pt hz := by
  apply pt_eq_pt
  ext
  rw [LinearMap.mem_ker, LinearMap.mem_ker, eval_scale]
  exact (hs.pow _).mul_right_eq_zero

lemma pt_of_rep (p : space w E A) (z : Vec E p.val.base) (h : Rep w p.val z) :
    z.pt h.1 = p :=
  Subtype.ext (congrArg (Grass.Point.mk _) (QuotientPoint.ext h.2))

def frame (z : Vec E x) (hz : z.Regular w) : (line w E).Frame (z.pt hz) :=
  ⟨(z.eval w).quotKerEquivOfSurjective hz⟩

@[simp] lemma frame_q (hz : z.Regular w) (a : (forms w E).obj x) :
    (z.frame hz).coeff ((q w E).app (z.pt hz) a) = z.eval w a := rfl

end OAI.NumberTheory.Langlands.AG.WP.Vec
