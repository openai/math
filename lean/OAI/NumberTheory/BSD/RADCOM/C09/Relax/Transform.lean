module
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.ValCone
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Set

variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M} {R : (∀ i, L i) → M → Prop}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}

namespace ValCone

theorem tendsto_len_one {l : Filter ι} (h : ValCone l us u R) (hx : R xs x) :
    Tendsto (fun i => len (xs i)) l (𝓝 (len x)) := by
  simpa only [one_mul] using h.tendsto_len hx

/-- A real-valued function converging on the representation relation
is a.e. uniformly bounded on source hosts. -/
theorem bounded_obs [FreeUl U] {r : ι → ℝ} (h : ValCone U us u R r)
    {f : ∀ i, L i → ℝ} {F : M → ℝ}
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x))) :
    ∃ c : ℝ, ∀ᶠ i in U, ∀ x, x ≤ us i → |f i x| ≤ c := by
  by_contra! hc
  obtain ⟨n, hn, large⟩ := FreeUl.diagonal (U := U)
    (P := fun n i => ∃ x, x ≤ us i ∧ (n:ℝ) < |f i x|)
    (by
      intro n
      have he : ¬∀ᶠ i in U, ∀ x, x ≤ us i → |f i x| ≤ n := by simpa using hc n
      simpa using Ultrafilter.eventually_not.mpr he)
  let xs i := Classical.epsilon fun x => x ≤ us i ∧ (n i:ℝ) < |f i x|
  have large' : ∀ᶠ i in U, xs i ≤ us i ∧ (n i:ℝ) < |f i (xs i)| :=
    large.mono fun _ hi => Classical.epsilon_spec hi
  obtain ⟨x, hx⟩ := h.exists_rep (large'.mono fun _ hi => hi.1)
  obtain ⟨k,hk⟩ := exists_nat_gt |F x|
  obtain ⟨i, hi, hk', hn'⟩ := (large'.and (((cont hx).abs.eventually_lt_const hk).and
    (hn.eventually (eventually_ge_atTop k)))).exists
  exact (hi.2.trans hk').not_ge (Nat.cast_le.mpr hn')

end ValCone

namespace Deg

/-- A relaxed degree on a ValCone, hosted, with nonempty domain. -/
structure Relaxed (U : Ultrafilter ι) (us : ∀ i, L i) (u : M)
    (R : (∀ i, L i) → M → Prop)
    (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : Prop where
  relax : Relax U R d D
  cone : ValCone U us u R
  host : ∀ᶠ i in U, ∀ ⦃x⦄, (d i).Reg x → x ≤ us i
  nonempty : ∃ x, D.Reg x

namespace Relaxed
variable (h : Relaxed U us u R d D)
include h

theorem exists_rep (ev : ∀ᶠ i in U, (d i).Reg (xs i)) : ∃ x, R xs x :=
  h.cone.exists_rep ((h.host.and ev).mono fun _ hi => hi.1 hi.2)

theorem le (hx : D.Reg x) : x ≤ u := by
  obtain ⟨xs, hxs⟩ := h.relax.upper hx
  exact h.cone.tgt hxs.rep

theorem feasible : D.Feasible :=
  ⟨h.nonempty, h.relax.bounded, u, fun _ => h.le⟩

theorem feasible_src : ∀ᶠ i in U, (d i).Feasible := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨xs, hxs⟩ := h.relax.upper hx
  obtain ⟨C, hC⟩ := h.relax.bdd
  filter_upwards [h.host, hxs.ev, hC] with i hi hx hc
  exact ⟨⟨xs i, hx⟩, ⟨C, hc⟩, us i, hi⟩

theorem congr {d' : ∀ i, Deg (L i) ℝ} {D' : Deg M ℝ}
    (e : ∀ᶠ i in U, (d i).Same (d' i)) (E : D.Same D') :
    Relaxed U us u R d' D' where
  relax := h.relax.congr e E
  cone := h.cone
  host := (h.host.and e).mono fun _ hi _ hx => hi.1 ((hi.2.iff _).mpr hx)
  nonempty := h.nonempty.imp fun _ => (E.iff _).mp

section Plus
variable {f : ∀ i, L i → ℝ} {F : M → ℝ}

theorem plus
    (bdd : ∃ c : ℝ, ∀ᶠ i in U, ∀ ⦃x⦄, (d i).Reg x → f i x ≤ c)
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x))) :
    Relaxed U us u R (fun i => (d i).plus (f i)) (D.plus F) :=
  ⟨h.relax.plus bdd cont, h.cone, h.host, h.nonempty⟩

theorem plus' [FreeUl U]
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x))) :
    Relaxed U us u R (fun i => (d i).plus (f i)) (D.plus F) := by
  obtain ⟨c, hc⟩ := h.cone.bounded_obs cont
  exact h.plus ⟨c, (h.host.and hc).mono fun _ hi _ hx =>
    le_of_abs_le (hi.2 _ (hi.1 hx))⟩ cont

end Plus

theorem restrict {p : ∀ i, L i → Prop} {P : M → Prop}
    (relax : Relax U R (fun i => (d i).restrict (p i)) (D.restrict P))
    (ne : ∃ x, D.Reg x ∧ P x) :
    Relaxed U us u R (fun i => (d i).restrict (p i)) (D.restrict P) :=
  ⟨relax, h.cone, h.host.mono fun _ hi _ hx => hi hx.1, ne⟩

theorem restrict_Icc [Strict M] (hlaw : ∀ᶠ i in U, (d i).Law)
    {ls rs : ∀ i, L i} {l r : M}
    (hl : Recover U R d D ls l) (hr : Recover U R d D rs r)
    (le : ∀ᶠ i in U, ls i ≤ rs i) :
    Relaxed U us u R (fun i => (d i).restrict (· ∈ Icc (ls i) (rs i)))
      (D.restrict (· ∈ Icc l r)) :=
  h.restrict (h.relax.restrict_Icc h.cone.repLat hlaw h.cone.le hl hr le)
    ⟨l, hl.reg, le_rfl, h.cone.le hl.rep hr.rep le⟩

theorem tendsto_score (hx : Recover U R d D xs x) (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).score (ts i) (xs i)) U (𝓝 (D.score t x)) :=
  hx.lim.sub (ht.mul (h.cone.tendsto_len_one hx.rep))

/-- Any converging lower bound for scores gives a lower bound in the
limit, with equality implying recovery. -/
theorem lower_score (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (ht : Tendsto ts U (𝓝 t)) {bs : ι → ℝ} {b : ℝ} (hb : Tendsto bs U (𝓝 b))
    (le : ∀ᶠ i in U, bs i ≤ (d i).score (ts i) (xs i)) :
    D.Reg x ∧ b ≤ D.score t x ∧ (D.score t x ≤ b → Recover U R d D xs x) := by
  have hle := le.mono fun _ hi => le_sub_iff_add_le.mp hi
  have lim := hb.add (ht.mul (h.cone.tendsto_len_one hx))
  obtain ⟨hx', hb'⟩ := h.relax.lower_bound hx ev lim hle
  refine ⟨hx', le_sub_iff_add_le.mpr hb', fun he => ?_⟩
  rw [hb'.antisymm (sub_le_iff_le_add.mp he)] at lim
  exact h.relax.recover_of_ge hx ev lim hle

variable [∀ i, LenZero (L i)] [LenZero M]

/-- Transforms converge at any converging strikes. -/
theorem tendsto_H (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).H (ts i)) U (𝓝 (D.H t)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨x,hx,hw⟩ := h.feasible.lt_H_iff.mp hb
    obtain ⟨xs,hxs⟩ := h.relax.upper hx
    filter_upwards [(h.tendsto_score hxs ht).eventually_const_lt hw, hxs.ev, h.feasible_src]
      with i hw hx hi using hw.trans_le (hi.score_le_H _ hx)
  · intro c hc
    obtain ⟨b,hb,hbc⟩ := exists_between hc
    by_contra hnot
    let xs i := Classical.epsilon fun x => (d i).Reg x ∧ b < (d i).score (ts i) x
    have hxs : ∀ᶠ i in U, (d i).Reg (xs i) ∧ b < (d i).score (ts i) (xs i) := by
      filter_upwards [h.feasible_src, Ultrafilter.eventually_not.mpr hnot] with i hi hn
      exact Classical.epsilon_spec (hi.lt_H_iff.mp (hbc.trans_le (not_lt.mp hn)))
    have ev := hxs.mono fun _ hi => hi.1
    obtain ⟨x,hx⟩ := h.exists_rep ev
    obtain ⟨hx',hb',-⟩ := h.lower_score hx ev ht tendsto_const_nhds (hxs.mono fun _ hi => hi.2.le)
    exact hb.not_ge (hb'.trans (h.feasible.score_le_H t hx'))

/-- Recovering representatives of optimizers are precisely near-optimizers. -/
theorem near_iff (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).H (ts i) - (d i).score (ts i) (xs i)) U (𝓝 0) ↔
    Recover U R d D xs x ∧ D.Opt t x := by
  constructor
  · intro hnear
    have lim := (h.tendsto_H ht).sub hnear
    simp only [sub_zero, sub_sub_cancel] at lim
    obtain ⟨hx',hle,hrec⟩ := h.lower_score hx ev ht lim (.of_forall fun _ => le_rfl)
    have hge := h.feasible.score_le_H t hx'
    exact ⟨hrec hge, hx', hge.antisymm hle⟩
  · rintro ⟨hrec,-,he⟩
    have lim := (h.tendsto_H ht).sub (h.tendsto_score hrec ht)
    rwa [he, sub_self] at lim

theorem opt (hx : R xs x) (ht : Tendsto ts U (𝓝 t))
    (hopt : ∀ᶠ i in U, (d i).Opt (ts i) (xs i)) :
    Recover U R d D xs x ∧ D.Opt t x :=
  (h.near_iff hx (hopt.mono fun _ hi => hi.1) ht).mp
    (tendsto_const_nhds.congr' (hopt.mono fun _ hi => (sub_eq_zero.mpr hi.2.symm).symm))

end Relaxed
end Deg
end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Filter Topology
variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable {l : Filter ι} {R : (∀ i, L i) → M → Prop} {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M}

/-- Recovery is invariant under continuous perturbations. -/
theorem recover_plus {f : ∀ i, L i → ℝ} {F : M → ℝ}
    (lim : R xs x → Tendsto (fun i => f i (xs i)) l (𝓝 (F x))) :
    Recover l R (fun i => (d i).plus (f i)) (D.plus F) xs x ↔ Recover l R d D xs x := by
  constructor
  · intro h
    refine ⟨h.rep, h.reg, h.ev, ?_⟩
    simpa only [plus, add_sub_cancel_right] using h.lim.sub (lim h.rep)
  · exact fun h => ⟨h.rep, h.reg, h.ev, h.lim.add (lim h.rep)⟩

/-- Recovery for a restriction implies recovery. -/
theorem Recover.of_restrict {p : ∀ i, L i → Prop} {P : M → Prop}
    (h : Recover l R (fun i => (d i).restrict (p i)) (D.restrict P) xs x) :
    Recover l R d D xs x :=
  ⟨h.rep, h.reg.1, h.ev.mono fun _ hi => hi.1, h.lim⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
