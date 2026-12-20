module
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Slope
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Pressures under relaxation

Pressures at passing finite families of penalties converge, and
optimizers pass to recovering representatives of optimizers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {ι κ κ' : Type*} {L : ι → Type*} {M : Type*}
variable {l : Filter ι} {R : (∀ i, L i) → M → Prop}
variable {ps : ∀ i, Pens κ (L i)} {p : Pens κ M}
variable {qs : ∀ i, Pens κ' (L i)} {q : Pens κ' M}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}

namespace Pens

/-- A passing family of penalties. -/
structure Pass (l : Filter ι) (R : (∀ i, L i) → M → Prop)
    (ps : ∀ i, Pens κ (L i)) (p : Pens κ M) : Prop where
  w (k) : Tendsto (fun i => (ps i).w k) l (𝓝 (p.w k))
  tgt (k) : R (fun i => (ps i).tgt k) (p.tgt k)

namespace Pass

theorem empty : Pass l R (fun _ => .empty) .empty :=
  ⟨fun k => k.elim, fun k => k.elim⟩

theorem single (ht : Tendsto ts l (𝓝 t)) (hx : R xs x) :
    Pass l R (fun i => .single (ts i) (xs i)) (.single t x) :=
  ⟨fun _ => ht, fun _ => hx⟩

variable (hp : Pass l R ps p)
include hp

theorem nonneg [l.NeBot] (hw : ∀ᶠ i in l, (ps i).Nonneg) : p.Nonneg :=
  fun k => ge_of_tendsto (hp.w k) (hw.mono fun _ hi => hi k)

theorem mass [Fintype κ] : Tendsto (fun i => (ps i).mass) l (𝓝 p.mass) :=
  tendsto_finsetSum _ fun k _ => hp.w k

theorem append (hq : Pass l R qs q) :
    Pass l R (fun i => (ps i).append (qs i)) (p.append q) where
  w
    | .inl k => hp.w k
    | .inr k => hq.w k
  tgt
    | .inl k => hp.tgt k
    | .inr k => hq.tgt k

theorem push (ht : Tendsto ts l (𝓝 t)) (hx : R xs x) :
    Pass l R (fun i => (ps i).push (ts i) (xs i)) (p.push t x) :=
  hp.append (.single ht hx)

theorem scale (ht : Tendsto ts l (𝓝 t)) :
    Pass l R (fun i => (ps i).scale (ts i)) (p.scale t) :=
  ⟨fun k => ht.mul (hp.w k), hp.tgt⟩

theorem reindex (g : κ' → κ) :
    Pass l R (fun i => (ps i).reindex g) (p.reindex g) :=
  ⟨fun k => hp.w (g k), fun k => hp.tgt (g k)⟩

theorem map {L' : ι → Type*} {M' : Type*} {R' : (∀ i, L' i) → M' → Prop}
    {f : ∀ i, L i → L' i} {F : M → M'}
    (h : ∀ ⦃xs x⦄, R xs x → R' (fun i => f i (xs i)) (F x)) :
    Pass l R' (fun i => (ps i).map (f i)) (p.map F) :=
  ⟨hp.w, fun k => h (hp.tgt k)⟩

end Pass
end Pens

variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable [Fintype κ]

namespace Pens.Pass

variable (hp : Pens.Pass l R ps p)
include hp

theorem loss (h : ValCone l us u R) (hx : R xs x) :
    Tendsto (fun i => (ps i).loss (xs i)) l (𝓝 (p.loss x)) :=
  tendsto_finsetSum _ fun k _ =>
    (hp.w k).mul ((h.tendsto_len_one hx).sub (h.tendsto_len_one (h.inf hx (hp.tgt k))))

theorem loss_bdd (h : ValCone l us u R) :
    ∃ c : ℝ, ∀ᶠ i in l, ∀ x, x ≤ us i → |(ps i).loss x| ≤ c := by
  let b i := (∑ k, |(ps i).w k|) * (len (us i) - len (⊥ : L i))
  have hb : Tendsto b l (𝓝 ((∑ k, |p.w k|) * (len u - len (⊥ : M)))) :=
    (tendsto_finsetSum _ fun k _ => (hp.w k).abs).mul
      ((h.tendsto_len_one h.top).sub (h.tendsto_len_one h.bot))
  obtain ⟨c, hc⟩ := hb.isBoundedUnder_le
  change ∀ᶠ i in l, b i ≤ c at hc
  refine ⟨c, hc.mono fun i hi x hx => le_trans ?_ hi⟩
  exact (ps i).abs_loss_le x fun _ => sub_le_sub (len_mono hx) (len_mono bot_le)

end Pens.Pass

namespace Deg

theorem recover_penalize_iff (h : ValCone l us u R) (hp : Pens.Pass l R ps p) :
    Recover l R (fun i => (d i).penalize (ps i)) (D.penalize p) xs x ↔
    Recover l R d D xs x :=
  recover_plus (f := fun i y => -(ps i).loss y) (F := fun y => -p.loss y)
    (fun hx => (hp.loss h hx).neg)

namespace Relaxed

variable (h : Relaxed U us u R d D)
include h

theorem penalize (hp : Pens.Pass U R ps p) :
    Relaxed U us u R (fun i => (d i).penalize (ps i)) (D.penalize p) := by
  refine h.plus (f := fun i y => -(ps i).loss y) (F := fun y => -p.loss y)
    ?_ (fun hx => (hp.loss h.cone hx).neg)
  obtain ⟨c, hc⟩ := hp.loss_bdd h.cone
  refine ⟨c, ?_⟩
  filter_upwards [hc, h.host] with i hc hi
  exact fun x hx => (neg_le_abs _).trans (hc x (hi hx))

theorem tendsto_pObj (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t))
    (hx : Recover U R d D xs x) :
    Tendsto (fun i => (d i).pObj (ps i) (ts i) (xs i)) U (𝓝 (D.pObj p t x)) :=
  (hx.lim.add (ht.mul (h.cone.tendsto_len_one hx.rep))).sub (hp.loss h.cone hx.rep)

variable [∀ i, LenZero (L i)] [LenZero M]

/-- Pressures converge. -/
theorem tendsto_P (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).P (ps i) (ts i)) U (𝓝 (D.P p t)) :=
  (h.penalize hp).tendsto_H ht.neg

theorem tendsto_pinCost {ss : ι → ℝ} {s : ℝ}
    (hx : R xs x) (ht : Tendsto ts U (𝓝 t)) (hs : Tendsto ss U (𝓝 s)) :
    Tendsto (fun i => (d i).pinCost (xs i) (ts i) (ss i)) U (𝓝 (D.pinCost x t s)) :=
  (ht.mul (h.cone.tendsto_len_one hx)).sub
    (h.tendsto_P (.single (ht.add hs) hx) ht)

theorem popt (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t))
    (hx : R xs x) (hopt : ∀ᶠ i in U, (d i).POpt (ps i) (ts i) (xs i)) :
    Recover U R d D xs x ∧ D.POpt p t x := by
  obtain ⟨r,o⟩ := (h.penalize hp).opt hx ht.neg
    (hopt.mono fun _ hi => (popt_iff_opt _ _).mp hi)
  exact ⟨(recover_penalize_iff h.cone hp).mp r, (popt_iff_opt _ _).mpr o⟩

theorem pnear_iff (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t))
    (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i)) :
    Tendsto (fun i => (d i).P (ps i) (ts i) - (d i).pObj (ps i) (ts i) (xs i)) U (𝓝 0) ↔
    Recover U R d D xs x ∧ D.POpt p t x := by
  simp_rw [pObj_eq_score]
  rw [← recover_penalize_iff h.cone hp, popt_iff_opt]
  exact (h.penalize hp).near_iff hx ev ht.neg

end Relaxed

theorem FullRelax.penalize_full
    [∀ i, TopologicalSpace (L i)] [∀ i, ContinuousInf (L i)] [∀ i, ContinuousLen (L i)]
    [TopologicalSpace M] [ContinuousInf M] [ContinuousLen M]
    (h : FullRelax U us u R d D) (hp : Pens.Pass U R ps p)
    (nonneg : ∀ᶠ i in U, (ps i).Nonneg) :
    FullRelax U us u R (fun i => (d i).penalize (ps i)) (D.penalize p) :=
  ⟨h.penalize hp, (h.src.and nonneg).mono fun _ hi => hi.1.penalize hi.2,
    h.tgt.penalize (hp.nonneg nonneg),
    (recover_penalize_iff h.cone hp).mpr h.recover_top⟩

end Deg
end OAI.NumberTheory.BSD.RADCOM
