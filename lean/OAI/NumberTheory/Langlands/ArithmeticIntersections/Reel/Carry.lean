module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Rolling
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Spools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Returns
public import OAI.NumberTheory.Langlands.Base.Refuge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Singleton

/-!
# Transport of literal archives and their markings
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Filter

section
variable [GoodModelAPI] [OrbitAPI]

namespace ReelCase

variable [LMS.RevalueAPI.{0}] {R : Arith} [R.Full] {p : ℕ} [Fact (Nat.Prime p)]
  {v : R.Place} [v.Central] {f : ReelCase p v}

theorem center (hf : f.Valid) :
    ∃ d : Shelf p v.L, (mk d).Valid ∧ (mk d).generators = f.generators := by
  let diag := (Map.id R).diagonal (Map.id_strong R) (reg_of_coherent R)
  have h := Map.id_place v
  let br := diag.place h
  let q := fun a X => (diag.bridge (f.bundle a X)).via (B' := f.bundle a X) (.refl _)
  let d := project br (fun _ => hf) q
  let g := mk d
  have k : Tack br (fun _ => f) g q := tack_project br _ q
  have hg := k.valid (fun _ => hf)
  refine ⟨d, hg, ?_⟩
  have imp (a : PosReal) (X : Block) (F : Twist p X X) (good : F.Good)
      (c : ℝ) (hc : 0 ≤ c) (hb : F.Bound c) : f.imprint a F c = g.imprint a F c := by
    have e := (spools_diagonal diag h br f g a X (.refl _)).mp
      (k.spools (fun _ => hf) hg a X) F c good hc hb
    exact (Map.id_lat _).symm.trans e
  funext e S U
  have eq (r) (hr : Request.Good r S U) : f.stroke r = g.stroke r := by
    funext z
    have c := hr.info.toClean
    unfold stroke paint fill
    apply congrArg lim
    apply Filter.map_congr
    filter_upwards [mem_inf_of_left (mem_principal_self _)] with y hy
    exact imp _ _ _ (Request.good_frame c hy) _ (Request.cost_nonneg c)
      (Request.bound_frame c hy)
  have meq : f.Mark S U = g.Mark S U := by
    funext A x
    apply propext
    constructor
    · intro k
      cases k with
      | of_request hr pos =>
        rw [eq _ hr]
        exact .of_request (d := g) hr pos
    · intro k
      cases k with
      | of_request hr pos =>
        erw [← eq _ hr]
        exact .of_request (d := f) hr pos
  unfold generators gens
  rw [meq]

end ReelCase

theorem carrying : CarryingAPI where
  diagonal d _ _ := ReelCase.diagonal d
  center := ReelCase.center
  carry br hf :=
    let ⟨g, hg, k⟩ := rolling.carry br hf
    ⟨g, hg, k.along⟩
  cross {R S _ _ _ _ _ _ m} h hs f hf := by
    let diag := m.diagonal hs (reg_of_coherent S)
    let br := diag.place h
    obtain ⟨g, hg, k⟩ := rolling.carry br (fun _ => hf)
    exact ⟨g, hg, (ReelCase.diagonal diag h br f g).mp k.along⟩

end

theorem returning [CarryingAPI] [Base.HaveRefuge] : ReturningAPI where
  fromExtension {B C _} h _ ht hs _ _ m p hm across := by
    have := h.full
    obtain ⟨F⟩ := h.returns m hm ht hs
    have t := h.large.cof_gt
    obtain ⟨r, hr, k⟩ := ((p.returning F t).and (across.returning F t)).exists
    let d := r.toMap.diagonal r.strong (reg_of_coherent _)
    exact ⟨_, _, hr.toRelay d, inferInstance, (k hr).along d⟩
  back {B _} h b _ U _ small := by
    have := h.full
    obtain ⟨d⟩ := Base.HaveRefuge.of_ec B h U small
    obtain ⟨_, hr, ⟨q, hq, ⟨diag⟩⟩, k⟩ := (d.eventually.and (d.eventually_home.and
      (Archive.Across.roundTrip b d.ret d.big))).exists
    exact ⟨q, hq, (k (d.preserves.seq hr)).along diag⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
