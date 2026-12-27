module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Left

/-!
# From field uniqueness to solution uniqueness

Once the column construction furnishes a unique J-equivariant isometric
embedding, conjugation recovers full equivariance. Also a competing
solution gives such an embedding into the periodic union. Thus we recover
exactly a unique solution, as needed in the residue case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {g : WeilGroup p}
  {H K : Level p}
  {D : Board W (k0 p)}

def line (H : Level p) : stage H →+* L p := Subfield.inclusion (stage_sub H)

lemma jointly_line (z : L p) : ∃ H x, line H x = z := by
  obtain ⟨H,h⟩ := exists_stage z.2
  exact ⟨H,⟨z.1,h⟩,rfl⟩

def leftAct (g : WeilGroup p) : L p →+* L p := (Left.shift (gal g)).toRingHom

lemma leftNorm (g : WeilGroup p) (z : L p) : ‖leftAct g z‖ = ‖z‖ := by
  change ‖gal g • z.val‖ = ‖z.val‖
  simpa using dist_smul (gal g) z.val 0

lemma leftConj (g : WeilGroup p) (σ : J p) (z) :
    leftAct g (leftAct σ.val z) = leftAct (adj g σ).val (leftAct g z) := by
  apply Subtype.ext
  change gal g • gal σ.val • z.val = gal (adj g σ).val • gal g • z.val
  rw [adj_val,← mul_smul,← mul_smul,← map_mul,← map_mul,inv_mul_cancel_right]

lemma leftInv (g : WeilGroup p) (z) : leftAct g⁻¹ (leftAct g z) = z := by
  apply Subtype.ext
  change gal g⁻¹ • gal g • z.val = _
  rw [map_inv,inv_smul_smul]

lemma leftTwist (hg : Cross W g H K) (x : stage H) (y : stage K)
    (hy : y.val = twist g x) :
    line K y = leftAct g (line H x) ^ power g :=
  Subtype.ext (hy.trans (twist_eq hg.deg x))

namespace Face

/-- Ties the actual field to the periodic part by a J-equivariant isometric embedding. -/
structure Tie (e : Face D) (P : L p →+* e.sea) : Prop where
  norm (z) : ‖P z‖ = ‖z‖
  inertia (σ : J p) (z) : P (leftAct σ.val z) = σ • P z

variable {e : Face D} {P : L p →+* e.sea}

lemma Tie.conj (h : e.Tie P) (hg : Goes W g) :
    e.Tie ((e.actSea hg).comp (P.comp (leftAct g⁻¹))) := by
  constructor
  · intro z
    exact (e.act_norm hg _).trans ((h.norm _).trans (leftNorm ..))
  · intro σ z
    apply Subtype.ext
    change e.act g (P (leftAct g⁻¹ (leftAct σ.val z))).val = e.act σ.val (e.act g _)
    rw [leftConj,h.inertia,e.smul_coe,e.interlace hg,adj_adj_inv]
    rfl

lemma Tie.lift (h : e.Tie P) (H : Level p) :
    ∃ s : stage H →+* Scroll p, ∀ x, e.i H (s x) = (P (line H x)).val := by
  apply lift_hom (e.i H) (e.i H).injective (e.sea.subtype.comp (P.comp (line H)))
  intro x
  apply (e.sea_stage H (P (line H x))).mp
  intro σ mem
  rw [← h.inertia]
  exact congrArg _ (Subtype.ext (x.2.2 σ mem))

lemma solution_of_tie (h : e.Tie P) (uniq : ∀ Q, e.Tie Q → Q = P) :
    ∃ s, Solution D s := by
  choose s hs using h.lift
  refine ⟨s, ⟨?_,?_⟩⟩
  · intro H n x ho
    rw [← e.le H,hs]
    exact ((h.norm _).trans ((order_iff ..).mp ho)).le
  · intro g H K c x y eq
    have hg : Goes W g := ⟨c.mem,c.deg⟩
    have act z : e.act g (P z).val = (P (leftAct g z)).val := by
      have v := DFunLike.congr_fun (uniq _ (h.conj hg)) (leftAct g z)
      rw [RingHom.comp_apply,RingHom.comp_apply,leftInv] at v
      exact congrArg Subtype.val v
    apply (e.i K).injective
    change e.i K (mv D g H K _) = _
    rw [← e.law c,hs,hs,act,leftTwist c x y eq,map_pow]
    rfl

variable (e) {s : Script p (k0 p)}

lemma solution_lands (hs : Solution D s) (H) (x : stage H) :
    e.i H (s H x) ∈ e.sea := by
  obtain ⟨m,pos,pure,hx⟩ := (eventually_pos.and
    ((e.normal H).and (eventually_fixed (stage_sub H x.2)))).exists
  exact (e.sea_iff ..).mpr ⟨m,pos,pure.on_script hs x hx⟩

lemma tie_of_solution (hs : Solution D s) :
    ∃ P, e.Tie P ∧ ∀ H x, e.i H (s H x) = (P (line H x)).val := by
  let v H := ((e.i H).comp (s H)).codRestrict _ (e.solution_lands hs H)
  obtain ⟨P,hP⟩ := glue line jointly_line v (by
    intro H K h x
    let y : stage K := ⟨x.val,stage_anti h x.2⟩
    refine ⟨y,rfl,Subtype.ext ?_⟩
    change e.i K (s K y) = e.i H (s H x)
    rw [← hs.law (cross_one W h) x y (twist_one _).symm]
    exact e.res h _)
  have eq H x : (P (line H x)).val = e.i H (s H x) :=
    congrArg Subtype.val (hP H x)
  refine ⟨P,⟨?_,?_⟩,fun H x => (eq H x).symm⟩
  · intro z
    by_cases hz : z = 0
    · simp [hz]
    obtain ⟨H,x,rfl⟩ := jointly_line z
    obtain ⟨n,hn⟩ := discrete x.2 (fun g => hz (Subtype.ext g))
    change ‖(P _).val‖ = ‖x.val‖
    rw [eq,e.norm (hs.exact x hn),(order_iff ..).mp hn]
  · intro σ z
    obtain ⟨H,x,rfl⟩ := jointly_line z
    let y : stage (turn σ.val H) := ⟨_,stage_smul σ.val x.2⟩
    apply Subtype.ext
    change (P (line _ y)).val = _
    rw [eq,e.smul_coe,eq]
    have c := e.accepts.cross_adj σ H
    have law : mv D σ.val _ _ _ = _ :=
      hs.law c x y (twist_deg_zero σ.property.1 _).symm
    rw [← law,← e.law c]
    simp [power,σ.property.1]

lemma solved (h : ∃! P, e.Tie P) : Solved D := by
  obtain ⟨P,hP,uniq⟩ := h
  obtain ⟨s,hs⟩ := solution_of_tie hP uniq
  have eq t (ht : Solution D t) :
      ∀ H x, e.i H (t H x) = (P (line H x)).val := by
    obtain ⟨Q,hQ,l⟩ := e.tie_of_solution ht
    exact uniq Q hQ ▸ l
  exact ⟨s,hs,fun t ht => funext fun H => RingHom.ext fun x =>
    (e.i H).injective ((eq _ ht H x).trans (eq _ hs H x).symm)⟩

end Face

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
