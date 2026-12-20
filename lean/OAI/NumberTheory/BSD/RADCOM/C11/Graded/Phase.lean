module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.UltraPD
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Relaxation, jointly in phases

Suppose degree values are matrices depending on a phase, with trace
independent of phase. Assume componentwise uniform upper bounds. Then
relaxation is equivalent to relaxation for each phase separately; the
latter is enough to construct a relaxed degree.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Filter Energy
open scoped Topology

variable {P ι : Type*} {L : ι → Type*} {M : Type*}

@[expose]
def phase {V : Type*} (d : Deg M (P → V)) (p : P) : Deg M V :=
  d.map fun g => g p

variable {u : Ultrafilter ι} {B : Blocks} {v : Dims B}
variable {rep : (∀ i, L i) → M → Prop} {xs : ∀ i, L i} {x : M}
  {d : ∀ i, Deg (L i) (P → Form v)} {D : Deg M (P → Form v)}

local notation "tr" => Form.dot 1

structure PhaseBound (u : Ultrafilter ι)
    (d : ∀ i, Deg (L i) (P → Form v)) : Prop where
  bdd (p : P) : VRelaxBdd u (fun i => (d i).phase p)
  trace (p q : P) : ∀ᶠ i in u, ∀ ⦃x⦄, (d i).Reg x →
    tr ((d i).deg x p) = tr ((d i).deg x q)


lemma PhaseBound.trace_ev (h : PhaseBound u d) (p q : P)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) :
    ∀ᶠ i in u, tr ((d i).deg (xs i) p) = tr ((d i).deg (xs i) q) :=
  (ev.and (h.trace p q)).mono fun _ hi => hi.2 hi.1

lemma PhaseBound.trace_lim (h : PhaseBound u d) (p q : P)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i))
    {t} (lim : Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t)) :
    tr (t p) = tr (t q) :=
  tendsto_nhds_unique
    ((Form.tendsto_dot tendsto_const_nhds (tendsto_pi_nhds.mp lim p)).congr'
      (h.trace_ev p q ev))
    (Form.tendsto_dot tendsto_const_nhds (tendsto_pi_nhds.mp lim q))

lemma PhaseBound.finite_limit (h : PhaseBound u d) (p : P)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i))
    (hl : ∃ c, ∀ᶠ i in u, c ≤ tr ((d i).deg (xs i) p)) :
    ∃ t, Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t) := by
  obtain ⟨c,hc⟩ := hl
  choose t ht using fun q => (h.bdd q).finite_limit ev tendsto_const_nhds Form.pd_one
    ⟨_,(hc.and (h.trace_ev p q ev)).mono fun _ hi => hi.1.trans_eq hi.2⟩
  exact ⟨_,tendsto_pi_nhds.mpr ht⟩


lemma PhaseBound.finite_limit_of_phase (h : PhaseBound u d) (p : P)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i))
    {s} (hp : Tendsto (fun i => (d i).deg (xs i) p) u (𝓝 s)) :
    ∃ t, Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t) ∧ t p = s := by
  obtain ⟨t,ht⟩ := h.finite_limit p ev
    ⟨_, (Form.tendsto_dot tendsto_const_nhds hp).eventually
        (le_mem_nhds (sub_one_lt _))⟩
  exact ⟨_,ht,tendsto_nhds_unique (tendsto_pi_nhds.mp ht p) hp⟩

lemma VRecover.phase (h : VRecover u rep d D xs x) (p : P) :
    VRecover u rep (fun i => (d i).phase p) (D.phase p) xs x :=
  ⟨h.rep,h.reg,h.ev,tendsto_pi_nhds.mp h.lim p⟩

lemma VRelax.phase (h : VRelax u rep d D) (hb : PhaseBound u d) (p : P) :
    VRelax u rep (fun i => (d i).phase p) (D.phase p) where
  upper hx := (h.upper hx).imp fun _ hr => hr.phase p
  lower hr ev lim := by
    obtain ⟨t,ht,rfl⟩ := hb.finite_limit_of_phase p ev lim
    obtain ⟨hx,le⟩ := h.lower hr ev ht
    exact ⟨hx,le p⟩

lemma VRelax.trace (h : VRelax u rep d D) (hb : PhaseBound u d)
    (p q : P) (hx : D.Reg x) :
    tr (D.deg x p) = tr (D.deg x q) := by
  obtain ⟨_,hr⟩ := h.upper hx
  exact hb.trace_lim p q hr.ev hr.lim

lemma VRelax.vrecover_phase_iff (h : VRelax u rep d D) (hb : PhaseBound u d) (p : P) :
    VRecover u rep (fun i => (d i).phase p) (D.phase p) xs x ↔
      VRecover u rep d D xs x := by
  refine ⟨fun hr => ?_, fun hr => hr.phase p⟩
  obtain ⟨t,ht,e⟩ := hb.finite_limit_of_phase p hr.ev hr.lim
  change t p = D.deg x p at e
  have le := (h.lower hr.rep hr.ev ht).2
  have eq : t = D.deg x := funext fun q => Form.pd_one.eq_of_le_of_dot (le q) (by
    rw [hb.trace_lim q p hr.ev ht, e, ← h.trace hb q p hr.reg])
  exact ⟨hr.rep,hr.reg,hr.ev,eq ▸ ht⟩

lemma PhaseBound.exists_vRelax [Nonempty P] (hb : PhaseBound u d)
    (h : ∀ p, ∃ D, VRelax u rep (fun i => (d i).phase p) D) :
    ∃ D, VRelax u rep d D := by
  choose D h using h
  let p : P := Classical.ofNonempty
  refine ⟨⟨(D p).Reg, fun x q => (D q).deg x⟩, ?_, ?_⟩
  · intro xs x t hr ev lim
    have g q := (h q).lower hr ev (tendsto_pi_nhds.mp lim q)
    exact ⟨(g p).1, fun q => (g q).2⟩
  · intro x hx
    obtain ⟨xs,hr⟩ := (h p).upper hx
    obtain ⟨t,ht,et⟩ := hb.finite_limit_of_phase p hr.ev hr.lim
    refine ⟨xs,hr.rep,hx,hr.ev,?_⟩
    suffices t = fun q => (D q).deg x by subst t; exact ht
    funext q
    obtain ⟨hxq,le⟩ := (h q).lower hr.rep hr.ev (tendsto_pi_nhds.mp ht q)
    obtain ⟨ys,hq⟩ := (h q).upper hxq
    obtain ⟨s,hs,es⟩ := hb.finite_limit_of_phase q hq.ev hq.lim
    refine Form.pd_one.eq_of_le_of_dot le ?_
    rw [hb.trace_lim q p hr.ev ht, et, ← es, hb.trace_lim q p hq.ev hs]
    exact Form.monotone_dot zero_le_one
      ((h p).lower hq.rep hq.ev (tendsto_pi_nhds.mp hs p)).2

end OAI.NumberTheory.BSD.RADCOM.Deg
