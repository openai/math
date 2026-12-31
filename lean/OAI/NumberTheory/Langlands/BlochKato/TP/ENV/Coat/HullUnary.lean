module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Cushioned.HullForge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PreTaut

/-!
# Unary modification criterion

We prescribe a meromorphic operator before modification, and an integral
one after completion. If they are compatible by the pull relation, we
can realize the meromorphic operator by an actual operator after
modification; and any such realization induces precisely the prescribed
operator on windows. We use this criterion for raising cutoffs, and also
for column injections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV.Coat

open Studio Local Fabric DC

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {g : Gleam p X (tack K)}
  {x : ℕ} {A C : ℝ} {m : ℕ} {L : Set (Paint K)} {H : Fabric R (Paint K)}
  {J : List (ℝ →+o Paint K)}
  {a : ℝ} {d v : Paint K}

local notation "e" => timer p (tack K x)
local notation "F" => Warp.F X m
local notation "sp" => Fabric.powSpokes F I
local notation "base" => Fabric.pow F I
local notation "patchF" => Warp.F (Staff.patch T x A C) m
local notation "fee" => due O x A C m
local notation "cold" => Lit.capOne (Gleam.lit g m x)

variable (S ρ g x A C m) in
/-- Compatible unary operations on two sides. -/
structure Likely (raw : H.Op base ∅ (e a)) (b : H.Taut base e) : Prop where
  pay : 0 ≤ a
  test {d v : Paint K} (j : d + e a ≤ v) (i : d ≤ v) (z : H.cap [e] ∅ d) :
    S.Tech ρ A C m (cold ∅ v)
      (across ((F).capUp [e] ∅ i) ((sp).capCol [e] ∅ d ((b.cap ∅ d).f z)))
      ((sp).capCol [e] ∅ v ((raw.capMap [e] j).f z))

theorem peekAt_empty (O : Coat S T) (x A C m) :
    O.peekAt x A C m ∅ = O.peek x A C m :=
  Op.restrict_refl _ _

theorem Cushioned.cost_nn (c : O.Cushioned ρ g) (A C m) :
    0 ≤ O.cost A C m :=
  (((c.license 0 A C).level m).nonneg)

namespace Likely

variable {raw : H.Op ((X.F m).pow I) ∅ (timer p (tack K x) a)}
  {b : H.Taut ((X.F m).pow I) (timer p (tack K x))}
  (k : Likely S ρ g x A C m raw b)
  (c : O.Cushioned ρ g) (ctr : Counter S ρ g)

include k c ctr

theorem realize : ∃ f : H.Op patchF ∅ 0, ((O.peek x A C m).putR f).Matches raw := by
  let t := max a (O.cost A C m)
  have nt : 0 ≤ t := k.pay.trans (le_max_left ..)
  have extra : e a ≤ e t := (e).monotone' (le_max_left ..)
  have cost : 0 + fee ≤ e t := by rw [zero_add]; exact (e).monotone' (le_max_right ..)
  suffices ∃ f : H.Op patchF ∅ 0, ((O.peekAt x A C m ∅).comp f).Matches raw by
    obtain ⟨f,hf⟩ := this
    rw [peekAt_empty] at hf
    exact ⟨f,hf.pay_left (zero_add _).le⟩
  refine c.forge ctr (radReg_empty _ _) (radReg_empty _ _)
    raw cost extra
    (by rw [sub_zero]; exact (radReg_empty _ _).nearPin nt)
    (by rw [sub_zero]; exact monic_empty _ (map_nonneg _ nt))
    (fun d z => ?_)
  have nn : d ≤ d + e t := le_add_of_nonneg_right (map_nonneg _ nt)
  -- The criterion asks for a column at d+0.
  have i : d + 0 ≤ d + e t := (add_zero _).le.trans nn
  change ∃ y, S.Tech ρ A C m (cold ∅ (d+e t))
    (across ((F).capUp [e] ∅ i) y)
    ((sp).capCol [e] ∅ _ ((raw.capMap [e] (add_le_add_right extra d)).f z))
  revert i
  rw [add_zero]
  exact fun _ => ⟨_,k.test (add_le_add_right extra d) nn z⟩

theorem identify {f : H.Op patchF ∅ 0} (h : ((O.peek x A C m).putR f).Matches raw) :
    (O.probe x A C m).dec.preOp f = b := by
  apply Taut.ext_empty
  intro d
  rw [Taut.pre_empty]
  apply Hom.ext_apply
  intro z
  apply ((sp).capCol_bij [e] ∅ d).1
  let t := max a (O.cost A C m)
  have nt : 0 ≤ t := k.pay.trans (le_max_left ..)
  have extra : d + e a ≤ d + e t := add_le_add le_rfl ((e).monotone' (le_max_left ..))
  have cost : d + fee ≤ d + e t := add_le_add le_rfl ((e).monotone' (le_max_right ..))
  have i : d ≤ d + e t := le_add_of_nonneg_right (map_nonneg _ nt)
  have reg := radReg_empty F e
  have hc : ((O.peekAt x A C m ∅).comp f).Matches raw := by
    rw [peekAt_empty]
    exact h.pay_left (zero_add _).ge
  exact c.identify ctr reg hc (add_zero d).le cost extra i
    (reg.capUp_injective d nt) z _ (k.test extra i z)

theorem cabin {f : H.Op patchF ∅ 0} (h : ((O.peek x A C m).putR f).Matches raw)
    (q : (F).CapGuard e J L) (d z) :
    O.cabin x A C m q d (((f.cut (Set.empty_subset L)).capDiag J d).f z) =
      (sp).capCol J L d ((b.extend ((sp).capGuard q) d).f z) := by
  rw [← k.identify c ctr h,Taut.pre_extend]
  rfl

end Likely

omit [DecidableEq I] in
theorem glide_up (g : Gleam p X (tack K)) (x m) (i : d ≤ v)
    (M : Matrix I I (Light p)) (w : I → (X.F m).cap [timer p (tack K x)] ∅ d) :
    across ((X.F m).capUp _ _ i) (glide ((g.lit m x).capOne ∅ d) M w) =
      glide ((g.lit m x).capOne ∅ v) M (across ((X.F m).capUp _ _ i) w) :=
  (glide_across _ _ _ (fun l =>
    (Hom.ext_apply ((g.lit m x).cap_up _ _ i l)).symm) _ _).symm

theorem Likely.step {raw : H.Op base ∅ (e a)} {b : H.Taut base e}
    (k : Likely S ρ g x A C m raw b) (ctr : Counter S ρ g)
    {A' C'} (s : S.Step A C A' C') :
    Likely S ρ g x A' C' m raw (((g.lit m x).lantern sp sp (S.rise A C A' C')).comp b) := by
  refine ⟨k.pay,fun j i z => ?_⟩
  rw [Taut.comp_cap,Hom.comp_f,LinearMap.comp_apply,Lit.lantern_cap,glide_up]
  exact (k.test j i z).step ctr.good (ctr.Q_inj (radReg_empty _ _) C _) s

namespace Cushioned

variable (c : O.Cushioned ρ g) (ctr : Counter S ρ g) {A' C' : ℝ}

include c

theorem peek (x A C m) :
    Likely S ρ g x A C m (O.peek x A C m) (O.probe x A C m).dec := by
  refine ⟨c.cost_nn ..,fun j i z => ?_⟩
  have h := c.tech_cab (L := ∅) j i z
  rw [glance_col,peekAt_empty] at h
  exact h

include ctr

theorem exists_raise (x) (s : S.Step A C A' C') (m) :
    ∃ f : ((T.patch x A C).F m).Op ((T.patch x A' C').F m) ∅ 0,
      ((O.peek x A' C' m).putR f).Matches (O.peek x A C m) :=
  ((c.peek x A C m).step ctr s).realize c ctr

theorem cabin_raise (s : S.Step A C A' C')
    {f : (patchF).Op ((T.patch x A' C').F m) ∅ 0}
    (h : ((O.peek x A' C' m).putR f).Matches (O.peek x A C m))
    (q : (F).CapGuard e J L) (d z) :
    O.cabin x A' C' m q d (((f.cut (Set.empty_subset L)).capDiag J d).f z) =
      glide ((g.lit m x).capAct (q.capSeen d)) (S.rise A C A' C') (O.cabin x A C m q d z) := by
  rw [((c.peek x A C m).step ctr s).cabin c ctr h,
    Taut.comp_extend _ _ ((sp).capGuard q),Hom.comp_f,LinearMap.comp_apply,Lit.lantern_extend _ _ _ _ q]
  rfl


omit ctr in
theorem cabin_light
    {f : (base).Op (((T.patch x 0 0).F m)) ∅ 0}
    (h : ((O.peek x 0 0 m).putR f).Matches (Op.id _ _))
    (q : (F).CapGuard e J L) (d z) :
    O.cabin x 0 0 m q d (((f.cut (Set.empty_subset L)).capDiag J d).f z) =
      glide ((g.lit m x).capAct (q.capSeen d)) (S.steep ρ 0 m)
        ((sp).capCol J L d z) := by
  have i : d + O.due x 0 0 m ≤ d := by rw [due_zero,add_zero]
  have k := (c.tech q i le_rfl (((f.cut (Set.empty_subset L)).capDiag J d).f z)).symm
  have u : (F).capUp J L (le_refl d) = DC.id _ :=
    Hom.ext_apply ((F).capUp_self _ _ _)
  have b := (h.cut (Set.empty_subset L)).capMap_eq J i (add_zero d).le
  rw [Op.cut_putR,Op.putR,Op.capMap_pay,Op.capMap_comp _ _ _ (add_zero d).le i,
    Op.cut,Op.cut,Op.cut,Op.restrict_id,Op.capMap_id] at b
  have bz :
      ((O.peekAt x 0 0 m L).capMap J i).f
        (((f.cut (Set.empty_subset L)).capDiag J d).f z) = z :=
    (congrArg (fun h => h.f z) b).trans (capUp_self ..)
  rw [glance_col,bz,S.Q_zero,map_one,u] at k
  exact k

end Cushioned
end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
