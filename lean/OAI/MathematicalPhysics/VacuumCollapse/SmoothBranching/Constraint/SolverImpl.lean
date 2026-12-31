module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract

/-!
# Putting together the supported solver

We solve in cofactor-momentum variables and conjugate by the change of variables.
For the Lipschitz bounds it is useful that 'small enough' can be decided at a fixed
low order, for the change of variables as well as for the solver itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

section

noncomputable section
open PDE Set

/-! ## Auxiliary -/

variable {Λ₀ : ℝ} {w : Pair} {m : ℕ} {b δ ε : ℝ}

lemma take_small (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ r > 0, r ≤ δ ∧ K * r ≤ ε := by
  have h := add_pos_of_pos_of_nonneg zero_lt_one hK
  let r := min δ (ε / (1 + K))
  have hr : 0 < r := lt_min hδ (div_pos hε h)
  exact ⟨r, hr, min_le_left .., (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hr.le).trans
    ((le_div_iff₀' h).mp (min_le_right ..))⟩

lemma self_mem (h : 0 ≤ b) : PairBall m (w - w) b :=
  (sub_self w).symm ▸ PairBall.zero_of_nonneg h

namespace Est

variable {G : Type} [Sub G] {F : Pair → G} {ball : G → ℝ → Prop} {C : Rate}

lemma regular (h : Est m w δ F ball C) (hδ : 0 < δ)
    (hw : Valid w) (hb : PairBall m w b) :
    ∃ K, ball (F w) K :=
  ⟨_, h.bound hw.1 (self_mem hδ.le) hb⟩

lemma map_small (h : Est m w δ F ball C)
    (mono : ∀ {g : G} {x y : ℝ}, ball g x → x ≤ y → ball g y)
    (hm : 6 ≤ m) (hδ : 0 < δ) (hw : Valid w) (hb : PairBall m w b) (hε : 0 < ε) :
    ∃ r > 0, ∀ {v}, IsSymm v → PairBall m (v - w) r → ball (F v - F w) ε := by
  obtain ⟨r, hr, hle, hrε⟩ := take_small hε (C.nonneg (add_nonneg hδ.le hb.nonneg)) hδ
  refine ⟨r, hr, fun {_} hv ha => ?_⟩
  have ha' := ha.mono hle
  exact mono (h.lip hv hw.1 (ha'.lower hm) (self_mem hδ.le)
    (ha'.of_sub_right hb) (hb.mono (le_add_of_nonneg_left hδ.le)) ha) hrε

end Est

lemma encoded_regular [Change.API] (hm : 6 ≤ m) (hw : Valid w) (hb : PairBall m w b) :
    ∃ K, PairBall m (encode w) K := by
  obtain ⟨_, hδ, h⟩ := Change.API.estimate_encode hw (hb.lower hm)
  obtain ⟨_, he⟩ := h m hm
  exact he.regular hδ hw hb

/-! ## Modified residual estimates in raw variables -/

lemma residual_estimate [Change.API] (Λ₀ : ℝ) (hw : Valid w) (hb : PairBall 6 w b) :
    ∃ δ > 0, ∀ m : ℕ, 6 ≤ m → ∃ C : Rate, EstΛ (m + 1) Λ₀ w δ Res (HBall m) C := by
  obtain ⟨s, hs, stable⟩ := Change.API.stable hw hb
  obtain ⟨e, he, henc⟩ := Change.API.estimate_encode hw hb
  obtain ⟨_, hb'⟩ := encoded_regular le_rfl hw hb
  obtain ⟨n, hn, low⟩ := Change.API.estimate_N Λ₀ (Change.encode_valid hw) hb'
  obtain ⟨_, enc6⟩ := henc 6 le_rfl
  obtain ⟨r, hr, feed⟩ := enc6.map_small PairBall.mono le_rfl he hw hb hn
  let δ := min s (min e (min r n))
  refine ⟨δ, lt_min hs (lt_min he (lt_min hr hn)), ?_⟩
  have ⟨hδs, hδe, hδr, hδn⟩ : δ ≤ s ∧ δ ≤ e ∧ δ ≤ r ∧ δ ≤ n := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  have prep (Λ : ℝ) {v} (hv : IsSymm v) (ha : PairBall 6 (v - w) δ) :
      Res Λ v = L (encode v) + N Λ (encode v) ∧
      IsSymm (encode v) ∧ PairBall 6 (encode v - encode w) n :=
    let vv := stable hv (ha.mono hδs)
    ⟨Change.API.identity Λ vv (ha.of_sub_right hb), (Change.encode_valid vv).1,
      feed hv (ha.mono hδr)⟩
  -- With domains now fixed, compose the polynomial bounds.
  intro m hm
  have hm' := Nat.le_succ m
  obtain ⟨A, hA⟩ := henc _ (hm.trans hm')
  obtain ⟨B, hB⟩ := low m hm
  obtain ⟨K, hK, bound⟩ := L_bound m (by omega)
  refine ⟨Rate.const K hK.le * A + B.comp A * (1 + A), ⟨?_, ?_⟩⟩
  · intro Λ v p hΛ hv ha hvp
    obtain ⟨eqn, huv, hu⟩ := prep Λ hv ha
    rw [eqn]
    have ev := hA.bound hv (ha.mono hδe) hvp
    refine (bound ev).add' ((hB.bound (hΛ.trans hδn) huv hu (ev.lower hm')).mono ?_)
    exact le_mul_of_one_le_right (B.nonneg ev.nonneg) (le_add_of_nonneg_right ev.nonneg)
  · intro Λ Λ' v v' p a hΛ hΛ' hv hv' ha ha' hvp hvp' sep diff
    obtain ⟨eqn, huv, hu⟩ := prep Λ hv ha
    obtain ⟨eqn', huv', hu'⟩ := prep Λ' hv' ha'
    have ev := hA.bound hv (ha.mono hδe) hvp
    have ev' := hA.bound hv' (ha'.mono hδe) hvp'
    have ed := hA.lip hv hv' (ha.mono hδe) (ha'.mono hδe) hvp hvp' diff
    rw [eqn, eqn', add_sub_add_comm, ← L_sub (by omega) ev ev', Rate.add_apply,
      Rate.mul_apply, Rate.mul_apply, add_mul, mul_assoc _ _ a, mul_assoc _ _ a]
    refine (bound ed).add' (hB.lip (hΛ.trans hδn) (hΛ'.trans hδn) huv huv' hu hu'
      (ev.lower hm') (ev'.lower hm') ?_ ((ed.lower hm').mono ?_))
    · exact sep.trans (le_mul_of_one_le_left diff.nonneg
        (le_add_of_nonneg_right ev.nonneg))
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) diff.nonneg

public theorem makeResidual [Change.API] : Residual.API where
  stable w hw h := by
    obtain ⟨_, hb⟩ := h
    obtain ⟨δ, hδ, stable⟩ := Change.API.stable hw hb
    exact ⟨δ, hδ, fun _ => stable⟩
  estimate Λ₀ _ hw h := h.elim fun _ => residual_estimate Λ₀ hw
  map_small Λ₀ {m} hm _ hw _ hb _ hε := by
    have hm' := hm.trans (Nat.le_succ m)
    obtain ⟨δ, hδ, h⟩ := residual_estimate Λ₀ hw (hb.lower hm')
    obtain ⟨C, he⟩ := h m hm
    obtain ⟨r, hr, hle, hrε⟩ := take_small hε (C.nonneg (add_nonneg hδ.le hb.nonneg)) hδ
    refine ⟨r, hr, fun {_ _} hΛ hv ha => ?_⟩
    have ha' := ha.mono hle
    have h₀ : |Λ₀ - Λ₀| ≤ δ := by simpa using hδ.le
    exact (he.lip (hΛ.trans hle) h₀ hv hw.1 (ha'.lower hm') (self_mem hδ.le)
      (ha'.of_sub_right hb) (hb.mono (le_add_of_nonneg_left hδ.le)) hΛ ha).mono hrε
  regular Λ {m} hm _ hw _ hb := by
    obtain ⟨δ, hδ, h⟩ := residual_estimate Λ hw (hb.lower (hm.trans (Nat.le_succ m)))
    obtain ⟨_, he⟩ := h m hm
    have h₀ : |Λ - Λ| ≤ δ := by simpa using hδ.le
    exact ⟨_, he.bound h₀ hw.1 (self_mem hδ.le) hb⟩

/-! ## Solver in cofactor-momentum variables -/

public theorem makeEncoded [Change.API] [Param.API] : Encoded.API where
  full Λ₀ w D hw h hc hd := by
    obtain ⟨_, hb⟩ := h
    have h6 := hb.lower (Nat.le_succ 6)
    obtain ⟨_, _, hp⟩ := Param.API.full (Change.API.lowerOrder Λ₀ hw h6) hc hd
      (show 0 < (1 : ℝ) / 4 by positivity)
    exact Contract.solve hb (Change.API.operator Λ₀ hw h6) (fun _ h => hc.closed h) hp
  directed Λ₀ w 𝒟 hw h hc := by
    obtain ⟨_, hb⟩ := h
    have h6 := hb.lower (Nat.le_succ 6)
    obtain ⟨a, ha, _, _, hp⟩ := Param.API.directed (Change.API.lowerOrder Λ₀ hw h6) hc
      (show 0 < (1 : ℝ) / 4 by positivity)
    exact ⟨a, ha, Contract.solve hb (Change.API.operator Λ₀ hw h6) (fun _ h => hc.closed h) hp⟩

/-! ## Conjugating the solver -/

variable {𝒟 : Set (Set (V 3))} {E : Set (V 3) → Set (V 3)}
  {corr : ℝ → Pair → Source → Pair}

/-- Ensuring proximity to the base also at the output. -/
lemma shrink (sol : Contract.Solution N Λ₀ w 𝒟 E δ corr) (hδ : 0 < δ)
    (hb : PairBall 7 w b) (hε : 0 < ε) :
    ∃ r > 0, r ≤ δ ∧ r ≤ ε ∧ ∀ {D Λ v f}, D ∈ 𝒟 →
      |Λ - Λ₀| ≤ δ →
      Contract.Input w D δ v f → PairBall 7 (v - w) r → HBall 6 f r →
      PairBall 7 (v + corr Λ v f - w) ε := by
  obtain ⟨C, est⟩ := sol.estimate 6 le_rfl
  obtain ⟨r, hr, hle, hrε⟩ := take_small hε
    (add_nonneg (C.nonneg (add_nonneg hδ.le hb.nonneg)) zero_le_one)
    (lt_min hδ hε)
  rw [add_mul, one_mul] at hrε
  refine ⟨r, hr, (le_min_iff.mp hle).1, (le_min_iff.mp hle).2,
    fun {_ Λ v f} hD hΛ i hv hf => ?_⟩
  have bound := est.bound hD hΛ i (i.near.of_sub_right hb)
    (i.small.mono (le_add_of_nonneg_right hb.nonneg)) hf
  rw [add_comm v, add_sub_assoc]
  exact (bound.add hv).mono hrε

/-- New data, before decoding. -/
def trial (corr : Pair → Source → Pair) (v : Pair) (f : Source) : Pair :=
  encode v + corr (encode v) f

/-- Input accepted by all steps. -/
structure Ready (Λ₀ : ℝ) (w : Pair) (corr : ℝ → Pair → Source → Pair) (e c d : ℝ)
    (D : Set (V 3)) (Λ : ℝ) (v : Pair) (f : Source) : Prop where
  start : PairBall 6 (v - w) e
  param : |Λ - Λ₀| ≤ c
  feed : Contract.Input (encode w) D c (encode v) f
  in_ball : PairBall 6 (encode v - encode w) d
  valid : Valid (trial (corr Λ) v f)
  out_ball : PairBall 6 (trial (corr Λ) v f - encode w) d

/-- Estimates through the three steps, at one level. -/
lemma estimates {e c d : ℝ} {A C B : Rate}
    (henc : Est (m + 1) w e encode (PairBall (m + 1)) A)
    (solve : Contract.Estimates N Λ₀ (encode w) 𝒟 c corr m C)
    (hdec : Est (m + 1) (encode w) d decode (PairBall (m + 1)) B)
    (ready : ∀ {D Λ v f}, D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → Input w D δ v f → Ready Λ₀ w corr e c d D Λ v f) :
    ∃ R, Estimates Λ₀ w 𝒟 δ (fun Λ v f => decode (trial (corr Λ) v f)) m R := by
  -- High norm bounds after encoding and solving, respectively.
  let Q := A + Rate.X
  let S := Q + C.comp Q * Q
  have prep {D Λ v f p} (hD : D ∈ 𝒟) (hΛ : |Λ - Λ₀| ≤ δ) (i : Input w D δ v f)
      (hv : PairBall (m + 1) v p) (hf : HBall m f p) :
      PairBall (m + 1) (encode v) (Q p) ∧ HBall m f (Q p) ∧
      PairBall (m + 1) (trial (corr Λ) v f) (S p) := by
    have h := ready hD hΛ i
    have he := henc.bound i.valid.1 h.start hv
    have he' := he.mono (le_add_of_nonneg_right hv.nonneg)
    have hf' := hf.mono (le_add_of_nonneg_left he.nonneg)
    exact ⟨he', hf', he'.add (solve.bound hD h.param h.feed he' hf' hf')⟩
  refine ⟨B.comp S * (A + C.comp Q * (1 + A)), ⟨?_, ?_⟩⟩
  · intro D Λ v f p a hD hΛ i hv hf ha
    obtain ⟨ve, fe, te⟩ := prep hD hΛ i hv hf
    have h := ready hD hΛ i
    have bound := solve.bound hD h.param h.feed ve fe ha
    have diff : PairBall (m + 1) (trial (corr Λ) v f - encode v)
        ((A p + C (Q p) * (1 + A p)) * a) := by
      rw [trial, add_sub_cancel_left]
      have nn := A.nonneg hv.nonneg
      exact bound.mono (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_of_le nn (le_mul_of_one_le_right (C.nonneg ve.nonneg)
          (le_add_of_nonneg_right nn))) ha.nonneg)
    have le : Q p ≤ S p :=
      le_add_of_nonneg_right (mul_nonneg (C.nonneg ve.nonneg) ve.nonneg)
    have decoded := hdec.lip h.valid.1 h.feed.symm h.out_ball h.in_ball te (ve.mono le) diff
    rw [Change.decode_encode i.valid] at decoded
    rw [Rate.mul_apply, mul_assoc]
    exact decoded
  · intro D Λ Λ' v v' f f' p a hD hΛ hΛ' i i' hv hf hv' hf' sep av af
    obtain ⟨ve, fe, te⟩ := prep hD hΛ i hv hf
    obtain ⟨ve', fe', te'⟩ := prep hD hΛ' i' hv' hf'
    have h := ready hD hΛ i
    have h' := ready hD hΛ' i'
    have ae := henc.lip i'.valid.1 i.valid.1 h'.start h.start hv' hv av
    rw [Rate.mul_apply, mul_assoc]
    refine hdec.lip h'.valid.1 h.valid.1 h'.out_ball h.out_ball te' te ?_
    rw [trial, trial, add_sub_add_comm, Rate.add_apply, Rate.mul_apply, add_mul, mul_assoc]
    have ha : a ≤ (1 + A p) * a := le_mul_of_one_le_left av.nonneg
      (le_add_of_nonneg_right (A.nonneg hv.nonneg))
    exact ae.add (solve.lip hD h.param h'.param h.feed h'.feed ve fe ve' fe' (sep.trans ha)
      (ae.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) av.nonneg))
      (af.mono ha))

/-- Transfer an encoded solver to a raw solver, recording the conjugacy on valid input. -/
public theorem solver_conj [Change.API] (hw : Valid w) (hb : PairBall 7 w b) {c : ℝ}
    (sol : Contract.Solution N Λ₀ (encode w) 𝒟 E c corr) (hc : 0 < c) :
    ∃ δ > 0, ∃ z, Solves Λ₀ w 𝒟 E δ z ∧
      ∀ {D Λ v f}, D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → Input w D δ v f →
        |Λ - Λ₀| ≤ c ∧ Contract.Input (encode w) D c (encode v) f ∧
          encode (z Λ v f) = encode v + corr Λ (encode v) f := by
  have hw' := Change.encode_valid hw
  have h67 := Nat.le_succ 6
  obtain ⟨_, hb'⟩ := encoded_regular h67 hw hb
  obtain ⟨e, he, henc⟩ := Change.API.estimate_encode hw (hb.lower h67)
  obtain ⟨d, hd, hdec⟩ := Change.API.estimate_decode hw' (hb'.lower h67)
  obtain ⟨s, hs, stable⟩ := Change.API.stable hw' (hb'.lower h67)
  -- Choose radius by continuity at the steps.
  obtain ⟨r, hr, hrc, hrd, ball⟩ := shrink sol hc hb' (lt_min hd hs)
  obtain ⟨_, h7⟩ := henc 7 h67
  obtain ⟨t, ht, into⟩ := h7.map_small PairBall.mono h67 he hw hb hr
  let δ := min t (min r e)
  have ⟨hδt, hδr, hδe⟩ : δ ≤ t ∧ δ ≤ r ∧ δ ≤ e := by rw [← le_min_iff, ← le_min_iff]
  have ready {D Λ v f} (hD : D ∈ 𝒟) (hΛ : |Λ - Λ₀| ≤ δ) (i : Input w D δ v f) :
      Ready Λ₀ w corr e c d D Λ v f := by
    have ev := into i.valid.1 (i.near.mono hδt)
    have hf := i.small.mono hδr
    have feed : Contract.Input (encode w) D c (encode v) f :=
      ⟨(Change.encode_valid i.valid).1, ev.mono hrc, hf.mono hrc, i.support⟩
    have param := (hΛ.trans hδr).trans hrc
    have out := (ball hD param feed ev hf).lower h67
    exact ⟨(i.near.lower h67).mono hδe, param, feed, (ev.lower h67).mono (le_min_iff.mp hrd).1,
      stable (feed.symm.add (sol.symm hD param feed)) (out.mono (min_le_right ..)),
      out.mono (min_le_left ..)⟩
  refine ⟨δ, lt_min ht (lt_min hr he), fun Λ v f => decode (trial (corr Λ) v f),
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro D Λ v f hD hΛ i
    exact Change.decode_valid (ready hD hΛ i).valid
  · intro D Λ v f hD hΛ i x hx
    have h := ready hD hΛ i
    apply sol.support hD h.param h.feed
    intro h0
    apply hx
    change dec (trial (corr Λ) v f x) - v x = 0
    rw [trial, Pi.add_apply, h0, add_zero, sub_eq_zero]
    exact congrFun (Change.decode_encode i.valid) x
  · intro D Λ v f hD hΛ i
    have h := ready hD hΛ i
    obtain ⟨_, dec6⟩ := hdec 6 le_rfl
    have reg := dec6.bound h.valid.1 h.out_ball (h.out_ball.of_sub_right (hb'.lower h67))
    rw [Change.API.identity Λ (Change.decode_valid h.valid) reg,
      Change.encode_decode h.valid,
      Change.API.identity Λ i.valid ((i.near.of_sub_right hb).lower h67)]
    exact sol.eqn hD h.param h.feed
  · intro m hm
    have hm' := hm.trans (Nat.le_succ m)
    obtain ⟨_, h1⟩ := henc _ hm'
    obtain ⟨_, h2⟩ := sol.estimate m hm
    obtain ⟨_, h3⟩ := hdec _ hm'
    exact estimates h1 h2 h3 ready
  · intro D Λ v f hD hΛ i
    have h := ready hD hΛ i
    exact ⟨h.param, h.feed, Change.encode_decode h.valid⟩

lemma solver_of_encoded [Change.API] (hw : Valid w) (hb : PairBall 7 w b)
    (hs : Encoded.HasSolver Λ₀ (encode w) 𝒟 E) : HasSolver Λ₀ w 𝒟 E := by
  obtain ⟨c, hc, _, sol⟩ := hs
  obtain ⟨δ, hδ, z, h, _⟩ := solver_conj hw hb sol hc
  exact ⟨δ, hδ, z, h⟩

public theorem makeSolver [Change.API] [Encoded.API] : API where
  full Λ₀ w D hw h hc hd := by
    obtain ⟨_, hb⟩ := h
    exact solver_of_encoded hw hb (Encoded.API.full Λ₀ _ D (Change.encode_valid hw)
      (encoded_regular (Nat.le_succ 6) hw hb) hc hd)
  directed Λ₀ w 𝒟 hw h hc := by
    obtain ⟨_, hb⟩ := h
    obtain ⟨a, ha, sol⟩ := Encoded.API.directed Λ₀ _ 𝒟 (Change.encode_valid hw)
      (encoded_regular (Nat.le_succ 6) hw hb) hc
    exact ⟨a, ha, solver_of_encoded hw hb sol⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.makeResidual
  SmoothBranching.Constraint.makeEncoded SmoothBranching.Constraint.makeSolver

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
