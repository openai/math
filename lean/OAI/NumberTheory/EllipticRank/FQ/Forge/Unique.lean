module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Picture

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

variable {ω : Oracle.Eye} {v : Mode z} {m : Scene v a}

/-- Scene reads length: extra price to tap output. Freeness. -/
theorem Depicts.reads {E : Plan a} (h : Depicts ω m E) :
    Reads z ω m.invoice (Lab.length ω v E) := by
  classical
  obtain ⟨x,p,d,t⟩ := h
  let g := E.g ⊔ {see (seeAll a) 0 E.x}
  have hg : (stock z).Ok g := E.ok_lockup
  have e : m.invoice = (p.panel v g).reader - (p.panel v E.g).reader := by
    unfold Plan.shoot at t
    std_named [F := z.f, b := E.g, y := E.x] with t
    funext w; rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
    let j := (F.reader.blanket w).toInvariant
    exact congrArg₂ (· - ·) (((p.mold_lock v b y).trans t.lock).cost j).symm (t.block.cost j).symm
  rw [e,Lab.length_eq_cost,show E.lockup = g from rfl,
    d.charge_eq hg (by simp [g,Plan.foot]), d.charge_eq E.ok le_sup_left]
  exact ((p.good_panel _ d.ok.1 hg).reads _).sub ((p.good_panel _ d.ok.1 E.ok).reads _)

abbrev Slice (ω : Oracle.Eye) (v : Mode z) := Lab.single ω v

/-- The scene represents the zone. -/
def Shows (m : Scene v a) (U : (Slice ω v).model.Zone a) :=
  ∃ E, Depicts ω m E ∧ (Slice ω v).zone E = U

theorem Depicts.shows {E} (h : Depicts ω m E) :
    Shows m ((Slice ω v).zone E) :=
  ⟨_,h,rfl⟩

namespace Shows
variable {U W : (Slice ω v).model.Zone a}

theorem reads (h : Shows m U) : Reads z ω m.invoice U.dim := by
  obtain ⟨_,d,rfl⟩ := h; exact d.reads

theorem dim_eq (h : Shows m U) (k : Shows m W) : U.dim = W.dim :=
  h.reads.score_eq.symm.trans k.reads.score_eq

theorem same (h : Shows m U) {n} (s : m.Same n) : Shows n U :=
  let ⟨_,d,e⟩ := h; ⟨_,d.same s,e⟩

theorem image (h : Shows m U) (f : z.sig.Arr a b) :
    Shows (m.map f) (U.image f) := by
  obtain ⟨_,d,rfl⟩ := h; exact ⟨_,d.map f, Lab.zone_map ..⟩

theorem ker (h : Shows m U) (f : z.sig.Arr a b) :
    Shows (m.ker f) (U.ker f) := by
  obtain ⟨_,d,rfl⟩ := h; exact ⟨_,d.ker f, Lab.zone_ker ..⟩

theorem prod {n : Scene v b} {V : (Slice ω v).model.Zone b} (h : Shows m U) (k : Shows n V) :
    Shows (m.pair n) (U.prod V) := by
  obtain ⟨_,d,rfl⟩ := h; obtain ⟨_,e,rfl⟩ := k
  exact ⟨_,d.pair e,Lab.zone_pair ..⟩

theorem sup {n} (h : Shows m U) (k : Shows n W) :
    Shows ((m.pair n).map (add a)) (U ⊔ W) :=
  (h.prod k).image _

private theorem asymm (h : Shows m U) (k : Shows m W) : U ≤ W := by
  rw [← HX.Zone.leak_eq_zero,HX.Zone.leak_eq,(h.sup k).dim_eq (k.sup k),sup_idem,sub_self]

/-- Scene determines zone: can also read length of sum. -/
theorem eq (h : Shows m U) (k : Shows m W) : U = W :=
  le_antisymm (asymm h k) (asymm k h)
