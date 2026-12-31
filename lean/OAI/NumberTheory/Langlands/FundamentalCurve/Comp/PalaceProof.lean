module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PalaceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pennant
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.HarborTangent
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Harbor.HarborFiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas

/-! Proof of frame clearance. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Tower Tower.Level

variable [HavePin] [HaveMixed] [HaveCanSpec] [EvalRank]

omit [HaveMixed] [HaveCanSpec] in
private theorem transverse_top {R : Arith} {v : R.Place} (e : v.Eval)
    [v.canSpec.Good] (A : R.Bundle) (X Y : A.Cut) {M : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → e.overlap v.canSpec t A X Y ≤ M) :
    rk (X ⊔ Y) = A.rank := by
  refine le_antisymm ((rk_mono le_top).trans_eq (Sb.rk_top _)) ?_
  by_contra! hx
  let t := (max M 0 + 1) / (A.rank - rk (X ⊔ Y))
  have hp := sub_pos.mpr hx
  have ht : 0 ≤ t := by unfold t; positivity
  have h' := (e.overlap_anti v.canSpec t A (X' := X ⊔ Y) (Y' := X ⊔ Y) le_sup_left le_sup_right).trans (h t ht)
  rw [e.overlap_self, max_eq_left ht, div_mul_cancel₀ _ hp.ne'] at h'
  linarith [le_max_left M 0]

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
  {a : ℝ} {t : Tape B.P a} {l : t.Label L.K} (hl : L.IsTape l)


include hl

private theorem transverse {w : ℝ} (h : t.mult = 1) (x : L.CompactPt) (f g : Profile L.K)
    (hw : f.mass + g.mass ≤ w) :
    (t.T w).rank - rk (L.tanKernel x.pt l w f ⊓ l.kernel w g) = f.mass + g.mass := by
  have hf : f.mass ≤ w := (le_add_of_nonneg_right g.mass_nonneg).trans hw
  have hg : g.mass ≤ w := (le_add_of_nonneg_left f.mass_nonneg).trans hw
  have hw' := f.mass_nonneg.trans hf
  have hc := hl.contactLaws
  have ht : rk (l.kernel w g ⊔ L.tanKernel x.pt l w f) = (t.T w).rank :=
    transverse_top x.eval _ _ _ (fun _ => (L.mixedLaw hl _ x.eval x rfl).bound
      ((add_comm g.mass _).trans_le hw))
  have hm := rk_sup_add_rk_inf (l.kernel w g) (L.tanKernel x.pt l w f)
  have cf := hc.codim w hw' f
  have cg := hc.codim w hw' g
  rw [min_eq_right hf,h,one_mul] at cf
  rw [min_eq_right hg,h,one_mul] at cg
  rw [ht, inf_comm, hc.rk_tanKernel _ hw'] at hm
  linarith only [cf,cg,hm]

set_option backward.isDefEq.respectTransparency.types false in
omit [HaveCanSpec] [EvalRank] in
private theorem deposit (x : L.CompactPt) {r : Nat.Primes} (hx : x.label = some r)
    (e : B.P.Eval r) {w : NNReal} {f g : Profile L.K} (hf : f.mass ≤ w) (hg : g.mass ≤ w)
    {d : ℝ} (hd : 0 ≤ d) (hp : Pressure (L.compactPt (some r) e) (f.fiber x) g d) :
    e.gap (B.P.sp r (-d) 0 _ (L.tanKernel x.pt l w f))
      (l.spKernel r w (-d) 0 g) = 0 := by
  obtain ⟨b,hb⟩ := f.fiber_bdd x
  have hh := hl.pinLaws (x.endDate hf) (fun y => (le_abs_self _).trans (hb y))
  rw [hx] at hh
  let X := B.P.sp r (-d) 0 _ (L.tanKernel x.pt l w f)
  let Y := l.spKernel r w (-d) 0 g
  suffices h : e.Q (-d) 0 (X := t.T w) X ≤ e.Q (-d) 0 Y by
    have hz := (e.Q (-d) 0).gap_app (X := (t.T w).inB) X Y
    exact hz.symm.trans (gap_eq_zero.mpr h)
  unfold X Y
  rw [hl.tanKernel_eq_arc x hf, hx, Tape.Label.spKernel]
  erw [← hl.onWires.incl_kernel]
  exact hh.eval e hg hd hp

private theorem palace [IsCompactLie L.K] [Fintype L.K] (h : t.mult = 1)
    {r : Nat.Primes} (ha : a < logPrime r) (u : Harbor L r) : Palace l u.sea := by
  refine ⟨u.continuous_sea, u.uniform, ?_⟩
  intro v N hv hs
  obtain ⟨f,rfl,-,hf⟩ := u.get_manifest hv hs
  have hc := hl.contactLaws
  refine ⟨fun w => L.tanKernel u.x.pt l w f, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro w hw
    have hw' := f.mass_nonneg.trans hw
    rw [hc.rk_tanKernel _ hw', hc.codim w hw', h, one_mul, min_eq_right hw]
  · intro w hw
    exact hc.clear_tanKernel _ (f.mass_nonneg.trans hw) _
  · intro p hp hpr a w hfa hw
    exact hl.tangent_radix u.x hp (by simpa [u.label]) (w := ⟨a, f.mass_nonneg.trans hfa⟩)
      (v := ⟨w, (f.mass_nonneg.trans hfa).trans hw⟩) hw hfa
  · intro w hw m hm
    exact hl.invariant_tangent ⟨w, f.mass_nonneg.trans hw⟩ u.x m (fun I s _ => hm I s) _
  · intro w g hg
    exact transverse hl h u.x f g hg
  · intro w I e hw d hd hwd
    obtain ⟨hg,hp⟩ := u.pressure ha hv hs hf e I 1 hd (by simpa)
    exact deposit hl u.x u.label e (w := ⟨w, f.mass_nonneg.trans hw⟩) hw (hg.trans hw) hd hp


omit [HaveCanSpec] [EvalRank] in
private theorem marks [IsCompactLie L.K] [Fintype L.K]
    {r : Nat.Primes} (ha : a < logPrime r) (u : Harbor L r) (hr : r ∈ t.uses) :
    ∃ K, Marks l u.sea K := by
  classical
  let v (i j : L.K) := if i = j then (1:ℝ) else 0
  let N := 1 / (Nat.card L.K : ℝ)
  have p : (0:ℝ) < Nat.card L.K := Nat.cast_pos.mpr Nat.card_pos
  have n : N ≤ 1 := (div_le_iff₀ p).mpr (by simpa using
    (show (1:ℝ) ≤ Nat.card L.K by exact_mod_cast Nat.card_pos (α := L.K)))
  have hs i : ∑ j, v i j = Nat.card L.K * N := by
    simp [v, N]
  have hv i : 0 ≤ v i := by
    intro j
    change (0:ℝ) ≤ if i = j then 1 else 0
    split <;> simp
  choose f m s b using (fun i => u.get_manifest (hv i) (hs i))
  refine ⟨fun i => L.tanKernel u.x.pt l 1 (f i),
    ⟨fun i => hl.contactLaws.clear_tanKernel _ zero_le_one _,?_,?_⟩⟩
  · intro i j ne
    have two : (2:ℝ) ≤ Nat.card L.K := by
      let : Nontrivial L.K := ⟨_,_,ne⟩
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (show 2 ≤ Fintype.card L.K from Fintype.one_lt_card)
    have eq z i (h : f i z ≠ 0) : u.pennant (z • u.x) = i := by simpa [v,eq_comm] using s i z h
    apply hl.contactLaws.split
    · rw [m,m]
      dsimp [N]
      rwa [← add_div, div_le_iff₀ p, one_mul, one_add_one_eq_two]
    · rw [Set.disjoint_left]
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,k⟩
      have : w • u.x = z • u.x := CompactPt.ext k
      apply ne
      rw [← eq _ _ hz, ← eq _ _ hw, this]
  · intro I e g d hd h
    have w : I.age * logPrime r ≤ 1 := sub_nonneg.mp
      ((mul_nonneg_iff_of_pos_left I.band.lower_pos).mp (hd.trans h))
    rw [← thinKernel hl hr I g w]
    let i := g * u.sea e
    obtain ⟨hg,hp⟩ := u.pressure ha (hv i) (hs i) (b i) e I g hd (by simpa [v,i])
    exact deposit hl u.x u.label e (w := 1) ((m _).trans_le n) (hg.trans n) hd hp

omit hl in
public theorem palaceAPI
    (pitch : ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K),
      T.PitchRigidity q) : PalaceAPI where
  at_prime {B} _ {T} _ q g {a t l} h full one {r} hp hw z := by
    obtain ⟨he,⟨u⟩⟩ := exists_harbor q (pitch q) hp z
    have hl : (lie q).IsTape l :=
      (isTape_lie _).mpr ⟨full, T.motion q, Tower.Valid.level q, T.proj_motion q, h⟩
    let : Fintype (lie q).K := g
    let : IsCompactLie (lie q).K := inferInstanceAs (IsCompactLie q.G)
    obtain ⟨_,w⟩ := marks hl hw u (h.subset hp)
    refine ⟨he, ⟨_,_,_,_,_,hl,h.subset hp,w⟩, ?_⟩
    intro s f
    obtain ⟨v,rfl⟩ := f.pennant
    exact palace hl one hw v

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
