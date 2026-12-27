module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Atom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact

/-!
# Wide calculation
Start with bounded-below slopes and wide equality by the section image
calculation. Descend in width via the exact two-prime complex. Pass to
general coefficients by truncation and conclude the grade formulas.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape
variable [Shifts A] [H.Good A] {T : Tape A} [T.Good]
    {X : A.C} [Neutral X] {s : Cut X} {F : Level}

variable {q : Profile} {w v l : ℝ}

/-- Predicted degree for `sweep`. -/
def forecast (T : Tape A) (w : ℝ) (q : Profile) (s : Cut X) : ℝ :=
  cutDeg (T.kernel w q) * (mass X - size s) + q.nu * cutDeg s

lemma cost_wall (T : Tape A) [T.Good] (X : A.C) [Neutral X] (h : Safe F w q) :
    cutDeg (T.wall w q X) = cutDeg (T.kernel w q) * mass X := by
  rw [wall, cylL, (T.rational_safe h).cutDeg_tensor_top X, deg_eq_zero]; ring

lemma degreeExcess_zero_left (T : Tape A) [T.Good] (h : Safe F w q) (s : Cut X) :
    T.degreeExcess w 0 q s = cutDeg (T.sweep w q s) - T.forecast w q s := by
  rw [degreeExcess, induced_zero, T.cost_wall X h,
    kernel_zero, cutDeg_top, deg_eq_zero, Profile.nu_zero, forecast]
  ring

lemma Core.sweep_upper (hs : T.Core F s) (rs : Rational s)
    (h : Safe F w q) (r : Rational (T.sweep w q s)) :
    cutDeg (T.sweep w q s) ≤ T.forecast w q s := by
  rw [← sub_nonpos, ← T.degreeExcess_zero_left h]
  exact hs.degreeExcess_nonpos rs h.inc (by rwa [induced_zero])

/-! ### Descent to equality on a whole slot -/

omit [Shifts A] [H.Good A] in
/-- Two-prime calculation on lattices in the quotient slots.
Use subdegree exchange on one of the two radices; the second's
contribution on the intersection is given by the pullback square. -/
private lemma account {W U V : A.C} {a b : W ⟶ U} {c d : U ⟶ V}
    (pb : IsPullback a b c d) [Mono d] [Mono c] (rank : mass U = mass V)
    (L : Subobject W) (M : Subobject U) (N : Subobject V)
    (ha : M.pull a = L) (hb : M.pull b = L)
    (hc : N.pull c = M) (hd : N.pull d = M)
    (h : subdeg L + subdeg N ≤ 2 * subdeg M) :
    subdeg L + subdeg N = 2 * subdeg M ∧ M.push c ⊔ M.push d = N := by
  have : Mono a := pb.mono_fst_of_mono inferInstance
  have e := subdeg_exchange c M (M.push d)
  have mapA : L.push a ≤ M :=
    Subobject.push_le_iff_le_pull.mpr ha.ge
  rw [← Subobject.push_pull_of_isPullback pb.flip, hb,
    inf_eq_right.mpr mapA, subdeg_push_mono, subdeg_push_mono] at e
  have incl : M.push c ⊔ M.push d ≤ N :=
    sup_le (Subobject.push_le_iff_le_pull.mpr hc.ge) (Subobject.push_le_iff_le_pull.mpr hd.ge)
  have : IsIso (A.η.map c) := isIso_of_mono_of_len_le _ rank.ge
  have gen : liftCut (M.push c ⊔ M.push d) = liftCut N := by
    refine (liftCut_mono incl).antisymm ?_
    rw [liftCut_sup, ← hc, liftCut_push, liftCut_pull, pushCut_pullCut_of_epi]
    exact le_sup_left
  have gap := subdeg_le incl gen
  exact ⟨by linarith only [h,gap,e], eq_of_subdeg_le incl gen (by linarith only [e,h])⟩

section
variable (P : T.Pitched q)

private def ledge (w : ℝ) (s : Cut X) : Cut (P.rhythm.obj w ⊗ X) :=
  pushCut (P.π w ▷ X) (T.sweep w q s)

omit [H.Good A] [Neutral X] in
private lemma bottom (w : ℝ) :
    pullCut (P.π w ▷ X) ⊥ = T.wall w q X := by
  rw [← bot_tensorCut _ (⊤ : Cut X), pullCut_whiskerRight]
  have e : pullCut (P.π w) ⊥ = T.kernel w q := by
    change pullCut (sat (T.kernel w q)).proj ⊥ = _
    rw [pullCut_proj_bot, (P.rational w).liftCut_sat]
  rw [e]; rfl

omit [H.Good A] [Neutral X] in
private lemma ledge_spec (w : ℝ) (s : Cut X) :
    pullCut (P.π w ▷ X) (ledge P w s) = T.sweep w q s := by
  rw [ledge, pullCut_pushCut, bottom P, sup_eq_right.mpr (T.wall_le_sweep ..)]

private lemma ledge_rad (hs : T.Core F s) (rs : Rational s) (h : Safe F w q)
    (l : w ≤ v) (rv : Rational (T.sweep v q s)) (r : Nat.Primes) :
    (sat (ledge P v s)).pull (P.rhythm.radix r w v ▷ X) = sat (ledge P w s) := by
  have rl : Rational (ledge P v s) := rv.push _
  rw [← rl.sat_pull]
  congr 1
  apply pullCut_injective (P.π w ▷ X)
  rw [ledge_spec P, ← pullCut_comp, ← comp_whiskerRight, P.faceπ_radix r l,
    comp_whiskerRight, pullCut_comp, ledge_spec P]
  exact hs.pull_sweep rs h (Pole.radix_drop r l)

private lemma charge (h : Safe F w q) (rw' : Rational (T.sweep w q s)) :
    subdeg (sat (ledge P w s)) =
      cutDeg (T.sweep w q s) - T.forecast w q s +
        (((w - q.mu)*q.nu + q.energy) * size s + q.nu * cutDeg s) := by
  have rl : Rational (ledge P w s) := rw'.push _
  have one := rl.cutDeg_pull_epi (P.π w ▷ X)
  have two := (rational_bot _).cutDeg_pull_epi (P.π w ▷ X)
  rw [ledge_spec P] at one
  rw [bottom P, cutDeg_bot, T.cost_wall X h] at two
  rw [subdeg_sat, forecast, ← P.affine h.lt]
  linarith only [one,two]

end

private lemma descend (hs : T.Core F s) (rs : Rational s) (h : Safe F w q)
    (D : Beat)
    (high : ∀ v, w+D.a ≤ v → Rational (T.sweep v q s) ∧
      cutDeg (T.sweep v q s) = T.forecast v q s) :
    Rational (T.sweep w q s) ∧ cutDeg (T.sweep w q s) = T.forecast w q s := by
  have P := pitched_compact T h.reg.nonneg h.reg.compact h.reg.bv
  have := P.isIso_unit D h.lt
  let R := P.rhythm
  have pb : IsPullback (R.radix D.r w (w+D.a)) (R.radix D.t w (w+D.a))
      (R.radix D.t _ (w+D.a+D.a)) (R.radix D.r _ _) := by
    apply (R.isPullback w D).of_iso (asIso (P.rhythm.unit w D)).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) <;> simp
    · exact R.unit_fst w D
    · exact R.unit_snd w D
  have hu := h.mono (D.le w)
  have hv := hu.mono (D.le _)
  obtain ⟨ru,du⟩ := high _ le_rfl
  obtain ⟨rv,dv⟩ := high _ (D.le _)
  have r : Rational (T.sweep w q s) :=
    hs.pull_sweep rs h (Pole.radix_drop D.r (D.le w)) ▸ ru.pull _
  have pb' := pb.map (tensorRight X)
  change IsPullback (R.radix D.r w (w+D.a) ▷ X) (R.radix D.t w (w+D.a) ▷ X)
    (R.radix D.t _ (w+D.a+D.a) ▷ X) (R.radix D.r _ _ ▷ X) at pb'
  have := R.mono_radix D.r (D.le (w + D.a))
  have := R.mono_radix D.t (D.le (w + D.a))
  have rank : mass (P.rhythm.obj (w + D.a) ⊗ X) = mass (P.rhythm.obj (w + D.a + D.a) ⊗ X) := by
    rw [mass_tensor, mass_tensor, P.mass hu.lt.le, P.mass hv.lt.le]
  have k := account pb' rank (sat (ledge P w s)) (sat (ledge P (w+D.a) s))
    (sat (ledge P (w+D.a+D.a) s)) (ledge_rad P hs rs h (D.le _) ru D.r)
    (ledge_rad P hs rs h (D.le _) ru D.t) (ledge_rad P hs rs hu (D.le _) rv D.t)
    (ledge_rad P hs rs hu (D.le _) rv D.r)
  rw [charge P h r, charge P hu ru, charge P hv rv, du, dv] at k
  have e := (k (by linarith only [hs.sweep_upper rs h r])).1
  exact ⟨r,by linarith only [e]⟩

private lemma of_slopes (hs : T.Core F s) (rs : Rational s)
    (slopes : SlopesGE (sat s : A.C) l) (h : Safe F w q) :
    Rational (T.sweep w q s) ∧ cutDeg (T.sweep w q s) = T.forecast w q s := by
  obtain ⟨u,hu⟩ := exists_gt (max 0 (q.mu-w-l))
  rw [max_lt_iff] at hu
  let D : Beat := ⟨⟨2,Nat.prime_two⟩,⟨3,Nat.prime_three⟩,by decide,u,hu.1.le⟩
  apply descend hs rs h D
  intro v hv
  have k := h.mono ((D.le w).trans hv)
  change w+u ≤ v at hv
  rw [slopesGE_iff_ae] at slopes
  obtain ⟨r,e,-⟩ := hs.wideStart rs k.inc
    (slopes.mono fun _ hx => by linarith only [hv,hu.2,hx])
  rw [induced_zero] at r
  rw [T.degreeExcess_zero_left k, sub_eq_zero] at e
  exact ⟨r,e⟩

/-! ### Arbitrary rational coefficients by truncating the slopes -/

lemma sweep_cost (hs : T.Core F s) (rs : Rational s) (h : Safe F w q) :
    Rational (T.sweep w q s) ∧ cutDeg (T.sweep w q s) = T.forecast w q s := by
  let u := betweenGE ⊥ s
  have k := hasRational_bot s
  have cw (t) : Wins ⊥ s (-t) (u t) := k.winsGE t
  have best (t) {x} (r : Rational x) (l : x ≤ s) : cutChi x (-t) ≤ cutChi (u t) (-t) := by
    rw [(cw t).value]; exact r.le_Hcut l _
  have cu (t) : T.Core F (u t) := hs.betweenGE t
  have lin (t) : SlopesGE (sat (u t) : A.C) t := by
    rw [SlopesGE, H1, sub_eq_zero, (cw t).rational.H0_sat, chi, (cw t).rational.mass_sat]
    exact le_antisymm (Hcut_le fun x r l => best t r (l.trans (cw t).upper))
      ((cw t).rational.le_Hcut le_rfl _)
  have ts : Tendsto (fun t => size (u t)) atBot (𝓝 (size s)) :=
    (continuous_size.tendsto _).comp (k.tendsto_atBot rs cw)
  have tu : Tendsto (fun t => T.sweep w q (u t)) atBot (𝓝 (T.sweep w q s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    convert (tendsto_const_nhds (x := size s) |>.sub ts).const_mul q.mu using 1
    · ext t
      rw [dist_comm, dist_eq_size_sub ((cu t).sweep_mono hs (cw t).upper w q),
        hs.size_sweep rs h, (cu t).size_sweep (cw t).rational h]
      ring
    · simp
  suffices a : Rational (T.sweep w q s) ∧ T.forecast w q s ≤ cutDeg (T.sweep w q s) from
    ⟨a.1, (hs.sweep_upper rs h a.1).antisymm a.2⟩
  refine le_cutDeg_of_tendsto tu (((ts.const_sub _).const_mul _).add_const _) ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  obtain ⟨r,d⟩ := of_slopes (cu t) (cw t).rational (lin t) h
  rw [d]
  refine ⟨r, add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Profile.nu_nonneg h.reg.nonneg))⟩
  have a := best t rs le_rfl
  unfold cutChi at a
  linarith only [a, mul_le_mul_of_nonneg_left (size_mono (cw t).upper) (neg_nonneg.mpr ht)]

variable {p : Profile}

lemma rat_induced (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    Rational (T.induced w p q s) :=
  (sweep_cost hs rs g.hi).1.inf (T.rational_wall g.lo X)

/-- Now all cuts are rational and we have degree equality over the slot;
subadditivity with the upper bound forces equality on every interval. -/
lemma degreeExcess_eq (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    T.degreeExcess w p q s = 0 := by
  apply le_antisymm (hs.degreeExcess_nonpos rs g (rat_induced hs rs g))
  have k := T.degreeExcess_le g.lo.inc g (rat_induced hs rs g.hi.inc)
  rwa [T.degreeExcess_zero_left g.hi, (sweep_cost hs rs g.hi).2,
    T.degreeExcess_zero_left g.lo, (sweep_cost hs rs g.lo).2,
    sub_self, sub_self, zero_add] at k

lemma induced_cost (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    cutDeg (T.induced w p q s) = cutDeg (T.wall w q X) +
      (cutDeg (T.kernel w p) - cutDeg (T.kernel w q)) * size s +
        (q.nu-p.nu) * cutDeg s := by
  have k := degreeExcess_eq hs rs g
  unfold degreeExcess at k
  linarith only [k]

public lemma inducedOK_impl (hs : T.Core F s) (rs : Rational s)
    (hp : p.Regular F) (hq : q.Regular F) (pq : p ≤ q) (hw : q.mu < w) :
    T.InducedOK F w p q s := by
  have g : Inc F w p q := ⟨hp,⟨hq, hw⟩,pq⟩
  have ri := rat_induced hs rs g
  refine {
    lo := T.wall_le_induced g _
    hi := inf_le_right
    sections := inf_le_inf (T.Γ_le_sweep ..) le_rfl
    rational := ri
    rank := hs.size_induced rs g
    degree := induced_cost hs rs g
    pull_radix := fun r _ h => hs.pull_induced rs g (Pole.radix_drop r h)
    join := ?_ }
  intro r hr pr rq
  have b : Inc F w r q := ⟨hr,g.hi,rq⟩
  have a : Inc F w p r := ⟨hp,b.lo,pr⟩
  refine T.sat_induced_join a b ri ?_
  rw [degreeExcess_eq hs rs g, degreeExcess_eq hs rs a,
    degreeExcess_eq hs rs b, add_zero]

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
