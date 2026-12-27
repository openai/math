module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetPuff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Rain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-!
# Jet rows as echoes

After rotation and reduction modulo ξ, a representative
of the jet row is an echo. This uses Galois stability
of frame jets. We also do columns (as rows for the dual letter).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving

open P3 Common.Hodge Rigid Disk
open Bead (Spec)

variable {p : Nat.Primes} {n : ℕ} {s : Spec} {q : Phase p}
open Module
open scoped _root_.Matrix

def wisps (n : ℕ) {ι : Type} (u : ι → Brume p) (i : ι) : CA p n :=
  CA.simple (Brume.red p n (u i))

/-- Lift if available. -/
def note (x : Cp p) : AInf p :=
  Function.invFun (legCp p 0) x

private lemma leg_phi (i : ℤ) (x : AInf p) :
    legCp p i ((AInf.phi ^ i) x) = legCp p 0 x := by
  rw [legCp_apply,legCp_apply,AInf.leg_apply,AInf.leg_apply]
  simp

private lemma leg_note (i : ℤ) {x : Cp p} {y} (e : legCp p i y = x) :
    legCp p i ((AInf.phi ^ i) (note x)) = x := by
  obtain ⟨y,rfl⟩ := (AInf.phi ^ i).surjective y
  rw [leg_phi] at e ⊢
  exact Function.invFun_eq ⟨_,e⟩

private lemma leg_gal (i : ℤ) (g : Gp p) (x : AInf p) :
    legCp p i (g • x) = galtCp g (legCp p i x) := by
  rw [legCp_apply,legCp_apply,AInf.leg_smul]; rfl

private lemma chimes_core {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : Rotation p n ι} {M : Matrix Unit ι (Cp p)} {u : ι → Brume p}
    (e : ∀ q, Ringing s q → ∀ i, legCp p (freq p s.lo q) (Brume.eval q (u i)) = M () i)
    (f : ∀ q, Ringing s q → ∃ T : MIso ι ι (AInf p),
      R.twist.map (CA.eval q) = T.map (WInt.map p n) ∧
      M * T.val.map (legCp p (freq p s.lo q)) = M.map (galtCp q.adjust⁻¹)) :
    Chimes s R (note ∘ M ()) (wisps n u) := by
  intro j
  refine xi_dvd fun q r => ?_
  obtain ⟨T,w,h⟩ := f q r
  let i := freq p s.lo q
  have w' (k) : R.twist.val k j q = WInt.map p n (T.val k j) :=
    congrArg (fun B => B.val k j) w
  have h' : AInf.xi p i ∣ (∑ k, Brume.eval q (u k) * T.val k j) -
      q.adjust⁻¹ • ((AInf.phi ^ i) (note (M () j))) := by
    rw [← AInf.leg_eq_zero]
    refine Subtype.ext ?_
    rw [← legCp_apply,map_sub,leg_gal,leg_note i (e q r j), map_sum]
    refine sub_eq_zero.mpr ?_
    simp only [map_mul,i,e q r]
    exact congrFun (congrFun h ()) j
  rw [CA.sub_apply,echo_ring r,ca_apply,WInt.smul_map]
  rw [← CA.eval_apply,map_sum]
  simpa [wisps,Brume.red_apply,w'] using map_dvd (WInt.map p n) h'

variable (A : Primary)

abbrev Row (l : Dual ℚ_[p] (A.dR p)) := (A.jetRow 0 1 l).map (θCp p)
abbrev Col (v : A.dR p) := (A.jetCol 0 1 v).map (θCp p)

variable {c : ℝ} {T : MIso A.obj.ι A.obj.ι (AInf p)}
  (h : Rotate.Before (A.obj.matRep p) c q T) (r : Ringing s q) (d : After s c)

include h r d

private lemma col_gal (v : A.dR p) :
    T.val.map (legCp p (freq p s.lo q)) * (Col A v).map (galtCp q.adjust⁻¹) = Col A v := by
  let i := freq p s.lo q
  have e : 1 + i = freq p c q := (add_comm _ _).trans (r.after d).symm
  rw [Col, ← A.jetCol_period zero_lt_one i, e, zero_add]
  exact (A.isFrame p (freq p c q)).mul_jets_gal_cp
    (show i < _ from e ▸ by omega) _ (congrArg MIso.val h) (fun _ => v)

omit h r d in
private lemma pair_gal (l : Dual ℚ_[p] (A.dR p)) (v : A.dR p) (g : Gp p) :
    (Row A l * Col A v).map (galtCp g) = Row A l * Col A v := by
  rw [Row,Col, ← Matrix.map_mul]
  ext
  rw [Matrix.map_apply,Matrix.map_apply,A.jetRow_col zero_lt_one]
  simp

private lemma row_gal (l : Dual ℚ_[p] (A.dR p)) :
    Row A l * T.val.map (legCp p (freq p s.lo q)) = (Row A l).map (galtCp q.adjust⁻¹) := by
  let g := q.adjust⁻¹
  let L := Row A l * T.val.map (legCp p (freq p s.lo q))
  let R := (Row A l).map (galtCp g)
  have e (v : A.dR p) :
      L * (Col A v).map (galtCp g) = R * (Col A v).map (galtCp g) := by
    unfold L R
    rw [ ← Matrix.map_mul,pair_gal]
    rw [Matrix.mul_assoc,col_gal A h r d]
  obtain ⟨b,_⟩ := (A.betaDR p).exists_adapted
  let B := ((A.jetIso (show (0 : ℤ) < 1 from zero_lt_one) b).map (θCp p)).map (galtCp g)
  have m : L * B.val = R * B.val := by
    ext i j
    simpa only [Col,Matrix.mul_apply,Matrix.map_apply,A.jetCol_basis zero_lt_one] using!
      congrFun (congrFun (e (b j)) i) ()
  change L = R
  simpa only [Matrix.mul_assoc,MIso.val_inv,Matrix.mul_one] using congrArg (· * B.inv) m

omit h r d

variable {A} {u : A.obj.ι → Brume p}

private lemma read_row {l}
    (hu : Vapor.RepRow A s.lo s.hi 1 s.hi l u) (e : Ringing s q) (j) :
    legCp p (freq p s.lo q) (Brume.eval q (u j)) = Row A l () j := by
  have w := congrFun (congrFun (Vapor.eval_row_short (τ := 1) A le_rfl
    (s.short.trans (add_le_add le_rfl (Day.log_two p))) l q _ e.mem) ()) j
  rw [Matrix.map_apply,← hu,Vapor.eval_of,legJ_apply,Matrix.map_apply] at w
  have z := congrArg Jet.θ w
  rw [Jet.θ_algebraMap,Jet.θ_algebraMap] at z
  exact z

private lemma read_col {v}
    (hu : Vapor.RepCol A s.lo s.hi 1 s.hi v u) (e : Ringing s q) (j) :
    legCp p (freq p s.lo q) (Brume.eval q (u j)) = Col A v j () := by
  have w := congrFun (congrFun (Vapor.eval_col_short (τ := 1) A le_rfl
    (s.short.trans (add_le_add le_rfl (Day.log_two p))) v q _ e.mem) j) ()
  rw [Matrix.map_apply,← hu,Vapor.eval_of,legJ_apply,Matrix.map_apply] at w
  have z := congrArg Jet.θ w
  rw [Jet.θ_algebraMap,Jet.θ_algebraMap] at z
  exact z

lemma chimes_row {l} (hu : Vapor.RepRow A s.lo s.hi 1 s.hi l u) (a : After s c) :
    Chimes s ((Letter.plus A).rotation p n c) (note ∘ Row A l ()) (wisps n u) := by
  refine chimes_core (fun _ e => read_row hu e) fun q e => ?_
  obtain ⟨T,hT⟩ := Rotate.before_exists c q (A.rotation_dr p)
  exact ⟨T, Rotate.twist_eval c q _ hT, row_gal A hT e a l⟩

lemma chimes_col {v} (hu : Vapor.RepCol A s.lo s.hi 1 s.hi v u) (a : After s c) :
    Chimes s ((Letter.minus A).rotation p n c) (note ∘ (Col A v)ᵀ ()) (wisps n u) := by
  refine chimes_core (fun _ e => read_col hu e) fun q e => ?_
  obtain ⟨T,hT⟩ := Rotate.before_exists c q (A.rotation_dr p)
  refine ⟨T.dual, congrArg MIso.dual (Rotate.twist_eval c q _ hT), ?_⟩
  let B := T.map (legCp p (freq p s.lo q))
  have g : B.val * (Col A v).map (galtCp q.adjust⁻¹) = Col A v := col_gal A hT e a v
  change (Col A v)ᵀ * B.invᵀ = ((Col A v).map (galtCp q.adjust⁻¹))ᵀ
  rw [← Matrix.transpose_mul]
  exact congrArg Matrix.transpose (by rw [← B.inv_val_mul ((Col A v).map _), g])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
