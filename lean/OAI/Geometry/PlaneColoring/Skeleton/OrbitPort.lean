module
import Mathlib.Data.Set.Finite.Lattice

public import OAI.Geometry.PlaneColoring.Skeleton.OrbitFan

/-!
# Ports and the comparison matrix

Use one port space for all gates, with `Ok` specifying valid ports at a gate.
At each center, use one port per neighbor, so valid ports correspond to the
spokes with the target color; opposition on spokes takes valid ports to valid
ports. Rotations are permutations of ports, even when the centers are
incoherent: at a center we go one step either forwards or backwards in its
cycle of spokes, chosen by `motion`. A rotation need not preserve validity
at incoherent centers.

Matrix `B` is independent of the gate, blocking by color and, at each center,
also by the target color. Thus validity is respected by nonzero entries.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

@[ext]
structure Port where
  base : S.V
  slot : S.V
  adj : S.Center base → S.Adj base slot
  self : ¬ S.Center base → slot = base

structure Ok (g : Gate) (p : S.Port) : Prop where
  base : S.color p.base = g.base
  slot : S.Center p.base → S.color p.slot = g.link 0

def Mark (p : S.Port) (T : Finset (Fin 6)) : Prop :=
  ∃ f, S.Inc f p.base ∧ S.colors f = T

variable {g : Gate} {p q : S.Port}

lemma mark_base (hp : S.Ok g p) {T} (hm : S.Mark p T) : g.base ∈ T := by
  rcases hm with ⟨f, hi, rfl⟩
  exact S.mem_colors.mpr ⟨_, hi, hp.base⟩

lemma finite_ports (c : S.V) : Set.Finite {p : S.Port | p.base = c} := by
  have hinj : Set.InjOn Port.slot {p : S.Port | p.base = c} :=
    fun _ hp _ hq => Port.ext ((show _ = c from hp).trans (show _ = c from hq).symm)
  refine Set.Finite.of_finite_image ?_ hinj
  apply ((S.finite_adj c).insert c).subset
  rintro _ ⟨p, h, rfl⟩
  change p.base = c at h
  subst c
  by_cases hc : S.Center p.base
  · exact Set.mem_insert_of_mem _ (p.adj hc)
  · exact Set.mem_insert_iff.mpr (.inl (p.self hc))

lemma finite_port_preimage {s : Set S.V} (h : s.Finite) :
    (Port.base ⁻¹' s : Set S.Port).Finite := by
  apply (h.biUnion (fun c _ => S.finite_ports c)).subset
  exact fun p hp => Set.mem_iUnion₂.mpr ⟨_,hp,rfl⟩

def motionG (g : Gate) (c : S.V) := S.motion c (g.link 0) (g.link 1)

def rot (g : Gate) : Equiv.Perm S.Port where
  toFun p := {
    base := p.base
    slot := S.motionG g p.base p.slot
    adj := fun h => S.motion_adj.mpr (p.adj h)
    self := fun h => by rw [p.self h, motionG, S.motion_self] }
  invFun p := {
    base := p.base
    slot := (S.motionG g p.base).symm p.slot
    adj := fun h => (S.motion_adj (i:=g.link 0) (j:=g.link 1)).mp (by
      rw [motionG, Equiv.apply_symm_apply]; exact p.adj h)
    self := fun h => (S.motionG g p.base).symm_apply_eq.mpr (by
      rw [motionG, S.motion_self]; exact p.self h) }
  left_inv p := Port.ext rfl ((S.motionG g p.base).symm_apply_apply p.slot)
  right_inv p := Port.ext rfl ((S.motionG g p.base).apply_symm_apply p.slot)

@[simp] lemma rot_base (g p) : (S.rot g p).base = p.base := rfl
@[simp] lemma rot_symm_base (g p) : ((S.rot g).symm p).base = p.base := rfl

lemma rot_slot (g p) :
    (S.rot g p).slot = S.motion p.base (g.link 0) (g.link 1) p.slot := rfl

lemma rot_normal (hc : ¬ S.Center p.base) : S.rot g p = p :=
  Port.ext rfl (((S.rot g p).self hc).trans (p.self hc).symm)

/-- Matrix of comparison bits, including the opposite-spoke exception. -/
def B (p q : S.Port) : ℚ :=
  if S.Near q.base p.base ∧ (S.Center q.base →
      S.color q.slot = S.color p.slot ∧ S.opp q.base q.slot ≠ p.slot)
    then 1 else 0

lemma B_ne :
    S.B p q ≠ 0 ↔ S.Near q.base p.base ∧ (S.Center q.base →
      S.color q.slot = S.color p.slot ∧ S.opp q.base q.slot ≠ p.slot) := by
  simp [B]

lemma B_ok (hb : S.B p q ≠ 0) (hq : S.Ok g q) : S.Ok g p := by
  obtain ⟨hn, hc⟩ := S.B_ne.mp hb
  refine ⟨(S.near_color hn).symm.trans hq.base, fun hp => ?_⟩
  have hcq : S.Center q.base := (S.center_near hp (S.near_symm hn)) ▸ hp
  exact (hc hcq).1.symm.trans (hq.slot hcq)

lemma B_finite (q) : (support (S.B · q)).Finite :=
  (S.finite_port_preimage (S.finite_near q.base)).subset fun _ h => (S.B_ne.mp h).1

lemma B_rot (g p q) : S.B (S.rot g p) (S.rot g q) = S.B p q := by
  unfold B
  refine if_congr ?_ rfl rfl
  simp only [rot_slot, rot_base]
  refine and_congr_right fun hn => forall_congr' fun hc => ?_
  have he := S.center_near hc hn
  have hp := p.adj (he ▸ hc)
  rw [← he] at hp
  rw [← he, S.motion_color hc (q.adj hc) hp, S.opp_motion]
  exact and_congr Iff.rfl (not_congr (Equiv.injective _).eq_iff)

/-- At a center the port specifies the spoke towards the other endpoint. -/
def Points (p : S.Port) (w : S.V) : Prop :=
  S.Center p.base → p.slot = w

lemma exists_pointing {v w : S.V} (hv : S.Center v → S.Adj v w) :
    ∃ p : S.Port, p.base = v ∧ S.Points p w := by
  by_cases hc : S.Center v
  · exact ⟨⟨v, w, hv, fun h => (h hc).elim⟩, rfl, fun _ => rfl⟩
  · exact ⟨⟨v, v, fun h => (hc h).elim, fun _ => rfl⟩, rfl, fun h => (hc h).elim⟩

lemma ok_of_points {w : S.V} (hp : S.Points p w) (he : S.color p.base = g.base)
    (hw : S.color w = g.link 0) : S.Ok g p :=
  ⟨he, fun h => (hp h).symm ▸ hw⟩

lemma pointing_unique {w : S.V} (hp : S.Points p w) (hq : S.Points q w)
    (he : p.base = q.base) : p = q := by
  apply Port.ext he
  by_cases hc : S.Center p.base
  · rw [hp hc, hq (he ▸ hc)]
  · rw [p.self hc, q.self (he ▸ hc), he]

structure On (g : Gate) (f : S.F) (p : S.Port) : Prop where
  ok : S.Ok g p
  base : S.Inc f p.base
  slot : S.Center p.base → S.Inc f p.slot

def Test (g : Gate) (p q : S.Port) : Prop :=
  ∃ f, S.On g f p ∧ S.On g.A f q

variable {f : S.F} {v w : S.V}

lemma on_of_points (hp : S.Ok g p) (hi : S.Inc f p.base)
    (hw : S.Inc f w) (hpw : S.Points p w) :
    S.On g f p :=
  ⟨hp, hi, fun hc => (hpw hc).symm ▸ hw⟩

lemma points_of_on (hp : S.On g f p) (hw : S.Inc f w) (he : S.color w = g.link 0) :
    S.Points p w := by
  intro hc
  apply S.fan_tip_unique hc hp.base (hp.slot hc) hw ((hp.ok.slot hc).trans he.symm)
  rw [hp.ok.base, he]
  exact g.ne _

lemma exists_on_vertex (hi : S.Inc f v) (he : S.color v = g.base)
    (hm : g.link 0 ∈ S.colors f) :
    ∃ p, S.On g f p ∧ p.base = v := by
  obtain ⟨w, hw, he'⟩ := S.mem_colors.mp hm
  have hne : S.color v ≠ S.color w := by rw [he, he']; exact g.ne _
  obtain ⟨p,rfl,hpw⟩ := S.exists_pointing (fun hc => S.center_face_adj hc hi hw hne)
  exact ⟨p, S.on_of_points (S.ok_of_points hpw he he') hi hw hpw, rfl⟩

lemma exists_on (hi : g.base ∈ S.colors f) (hm : g.link 0 ∈ S.colors f) :
    ∃ p, S.On g f p := by
  obtain ⟨v, hv, he⟩ := S.mem_colors.mp hi
  obtain ⟨p, hp,_⟩ := S.exists_on_vertex hv he hm
  exact ⟨_, hp⟩

lemma mark_test {T} (hp : S.Ok g p) (hT : S.Mark p T) (hm : g.link 0 ∈ T) :
    ∃ q, S.Test g p q ∧ S.Mark q T := by
  have hb := S.mark_base hp hT
  have hall : ∃ f, S.On g f p ∧ S.colors f = T := by
    obtain ⟨f, hi, rfl⟩ := hT
    by_cases hc : S.Center p.base
    · rw [← hp.slot hc] at hm
      obtain ⟨f', h₁,h₂,h₃⟩ := S.replicate_tip hc hi (p.adj hc) hm
      exact ⟨f', ⟨hp, h₁, fun _ => h₂⟩, h₃⟩
    · exact ⟨f, ⟨hp, hi, fun h => (hc h).elim⟩, rfl⟩
  obtain ⟨f, hp, rfl⟩ := hall
  obtain ⟨q,hq⟩ := S.exists_on (g:=g.A) hm hb
  exact ⟨q, ⟨f,hp,hq⟩, ⟨f,hq.base,rfl⟩⟩

lemma rot_on_eq (hp : S.On g f p) (hq : S.On g.R f q) (he : p.base = q.base) :
    S.rot g p = q := by
  refine Port.ext ?_ ?_
  · exact he
  by_cases hc : S.Center p.base
  swap
  · rw [S.rot_normal hc, p.self hc, q.self (he ▸ hc), he]
  have hc' : S.Center q.base := he ▸ hc
  have hq' : S.color q.slot = g.link 1 := hq.ok.slot hc'
  rw [S.rot_slot, ← hp.ok.slot hc, ← hq']
  apply S.motion_face hc hp.base (hp.slot hc) (hq.slot hc') <;>
    simp [hp.ok.base, hp.ok.slot hc, hq', g.ne, g.inj.eq_iff]

lemma rot_on (h₀ : g.link 0 ∈ S.colors f) (h₁ : g.link 1 ∈ S.colors f) :
    S.On g.R f (S.rot g p) ↔ S.On g f p := by
  constructor
  · intro hp
    obtain ⟨q, hq, he⟩ := S.exists_on_vertex (g:=g) hp.base hp.ok.base h₀
    exact ((S.rot g).injective (S.rot_on_eq hq hp he)) ▸ hq
  · intro hp
    obtain ⟨q, hq, he⟩ := S.exists_on_vertex (g:=g.R) hp.base hp.ok.base h₁
    rwa [S.rot_on_eq hp hq he.symm]

lemma corner (hp : S.On g f p) (hq : S.On g.A f q)
    (hf : g.link 1 ∈ S.colors f) :
    ∃ r, S.Test g.R (S.rot g p) r ∧
      S.Test g.A.L ((S.rot g.A.L).symm q) (S.rot g.R.A r) := by
  have h₁ := S.mem_colors.mpr ⟨_,hp.base,hp.ok.base⟩
  have h₂ := S.mem_colors.mpr ⟨_,hq.base,hq.ok.base⟩
  obtain ⟨r,hr⟩ := S.exists_on (g:=g.R.A) hf h₁
  refine ⟨r, ⟨f, (S.rot_on (g:=g) h₂ hf).mpr hp, hr⟩, f, ?_, ?_⟩
  · rw [← S.rot_on (g:=g.A.L) hf h₁, Equiv.apply_symm_apply, Gate.R_L]
    exact hq
  · rw [← g.hex]
    exact (S.rot_on (g:=g.R.A) h₁ h₂).mpr hr

/-- A skeleton edge with endpoint ports. -/
structure Link (g : Gate) (p q : S.Port) : Prop where
  adj : S.Adj p.base q.base
  left : S.Ok g p
  right : S.Ok g.A q
  dir : S.Points p q.base
  rev : S.Points q p.base

lemma exists_link (hp : S.Ok g p) (ha : S.Adj p.base w)
    (hw : S.color w = g.link 0) (hd : S.Points p w) :
    ∃ q, S.Link g p q ∧ q.base = w := by
  obtain ⟨q,rfl,hq⟩ := S.exists_pointing (fun _ => S.adj_symm ha)
  exact ⟨q, ⟨ha,hp,S.ok_of_points (g:=g.A) hq hw hp.base,hd,hq⟩, rfl⟩

lemma link_test (hl : S.Link g p q) : S.Test g p q := by
  obtain ⟨f,h₁,h₂⟩ := S.adj_inc hl.adj
  exact ⟨f,S.on_of_points hl.left h₁ h₂ hl.dir,S.on_of_points hl.right h₂ h₁ hl.rev⟩

private lemma B_points (hp : S.Ok g p) (hq : S.Ok g q)
    (hpv : S.Points p v) (hqw : S.Points q w) :
    S.B p q =
      if S.Near q.base p.base ∧ ¬ (S.Center q.base ∧ S.opp q.base w = v)
        then 1 else 0 := by
  unfold B
  refine if_congr (and_congr_right fun hn => ?_) rfl rfl
  rw [not_and]
  refine forall_congr' fun hc => ?_
  have hc' := (S.center_near hc hn) ▸ hc
  rw [hp.slot hc', hq.slot hc, and_iff_right rfl, hpv hc', hqw hc, ne_eq]

lemma link_compare {r u} (ht : S.Test g p q) (hl : S.Link g r u) :
    S.B p r = S.B q u := by
  obtain ⟨f,hp,hq⟩ := ht
  have hpq := S.points_of_on hp hq.base hq.ok.base
  have hqp := S.points_of_on hq hp.base hp.ok.base
  rw [S.B_points hp.ok hl.left hpq hl.dir, S.B_points hq.ok hl.right hqp hl.rev]
  exact if_congr (S.compare hl.adj hp.base hq.base (hl.left.base.trans hp.ok.base.symm)
    (hl.right.base.trans hq.ok.base.symm)) rfl rfl

lemma coherent_iff : S.Coherent g p.base ↔ ∀ T, g.Bad T → ¬ S.Mark p T := by
  constructor
  · rintro h T hb ⟨f, hi, rfl⟩
    exact h f hi hb
  · exact fun h f hi hb => h _ hb ⟨f,hi,rfl⟩

lemma link_shield {r} (hl : S.Link g p q) (hc : S.Center p.base)
    (hh : S.Coherent g p.base) (hb : S.B r q ≠ 0) : S.Coherent g r.base := by
  have he := hl.left.base
  have hay := (S.coherent_center hc he).mp hh
  have hn := (S.B_ne.mp hb).1
  intro f hi hbad
  obtain ⟨i, h⟩ := hbad
  have hs := S.shield hc g.inj (by rw [he]; exact g.ne) hay hl.adj hn hi i
  rw [he] at hs
  exact h.elim hs.1 hs.2

end OAI.Geometry.PlaneColoring.Skeleton
