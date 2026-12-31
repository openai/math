module

public import OAI.Geometry.PlaneColoring.Angular.QuietPadding

/-!
# Witness challenges

A uniform demand combines externally required marks, blocker letters,
and valid zones. It asks for a suitable symbol. Some demands are guaranteed
multiple occurrences and can force this witness to be at nonzero gap from
an arbitrary angle; blocker and open-zone demands can even get an open gap
and ask for a soft symbol.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Filter _root_.Topology

structure Demand (M : Type) where
  /-- 0 external, 1 blocker, 2 zone. Irrelevant fields unconstrained. -/
  tag : BitVec 2
  mark : M
  i : EndId
  m : Mask
  n : Mask
  z : Zone
deriving DecidableEq, Repr, Inhabited, Codec

variable {K A M : Type}

namespace Params
variable (p : Params K A M)

def req (k : K) (r : Demand M) : Bool :=
  if r.tag == 0 then p.mark k r.mark
  else if r.tag == 1 then p.used k r.i && blocker (p.ty k r.i) r.m r.n
  else r.tag == 2 && p.validZone k r.z

def lefts (k : K) (x : A) : Four Mask :=
  .of fun i => (p.pipe k i x).l

def wants (k : K) (r : Demand M) (x : A) : Bool :=
  if r.tag == 0 then p.hit k r.mark x
  else if r.tag == 1 then
    let m := (p.lefts k x).get r.i
    p.soft k x && (m == r.m || m == r.n)
  else p.zone k x == r.z && (!p.isOpenZone k r.z || p.soft k x)

/-- Gap demand strength: 0 none, 1 nonzero, 2 open. -/
def strength (k : K) (r : Demand M) : BitVec 2 :=
  if r.tag == 0 then (if p.twice k r.mark then 1 else 0)
  else if r.tag == 1 || p.isOpenZone k r.z then 2 else 0

end Params

def goodGap (strength : BitVec 2) (d : GapI) : Bool :=
  if strength == 0 then true else if strength == 1 then d != 0 else isOpenGap d

theorem goodGap_flip (strength : BitVec 2) {d : GapI} (hd : d.valid) :
    goodGap strength d.flip = goodGap strength d := by
  revert strength d; decide

def Params.wantsGap (p : Params K A M) (k : K) (r : Demand M) (d : GapI) : Bool :=
  goodGap (p.strength k r) d

variable {H : Cover} {s : Score H}

namespace Setup
variable (w : Setup s K A M)

private theorem external (c : w.Config) (m : M) (hm : w.mark (w.key c) m) (a : Ang) :
    ∃ b, w.hit (w.key c) m (w.read c b) ∧
      goodGap (if w.twice (w.key c) m then 1 else 0) (diff (w.ambient c) a b) := by
  obtain ⟨b, hb, hb'⟩ := w.mark_ok _ _ hm
  split
  · next ht =>
      simp only [goodGap, show ((1:BitVec 2) == 0) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, bne_iff_ne, Ne, diff_zero]
      by_cases he : b = a
      · obtain ⟨b', h, h'⟩ := hb' ht
        exact ⟨_, h', he ▸ h⟩
      · exact ⟨_, hb, he⟩
  · exact ⟨_, hb, rfl⟩

variable [SweepHypotheses s]

theorem exists_blocker (c : w.Config) {i : EndId} (hi : w.used (w.key c) i) {m n : Mask}
    (h : blocker (w.ty (w.key c) i) m n) (a : Ang) :
    ∃ b, w.soft (w.key c) (w.read c b) ∧
      ((w.pipe (w.key c) i (w.read c b)).l = m ∨ (w.pipe (w.key c) i (w.read c b)).l = n) ∧
      isOpenGap (diff (w.ambient c) a b) := by
  rw [w.ty_ok c i hi] at h
  obtain ⟨z, hz, t, ht⟩ := SweepHypotheses.challenge _ _ _ h
  have hf := w.soften c a t (!(w.ambient c).rev)
  have : ((!(w.ambient c).rev) ^^ (w.ambient c).rev) = true := by
    cases (w.ambient c).rev <;> rfl
  simp only [this, nudge, ↓reduceIte, ← AddCircle.coe_add] at hf
  have tend : Tendsto (fun e => t + e) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have h : Tendsto (fun e => e) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using h.const_add t
  obtain ⟨e, he, he', _⟩ := (hf.and_eventually (tend.eventually ht)).exists
  refine ⟨_, he.soft, ?_, he.odd⟩
  rw [w.pipe_ok c i _ hi, he']
  exact hz

theorem exists_openZone (c : w.Config) {z : Zone} (hz : w.validZone (w.key c) z)
    (ho : w.isOpenZone (w.key c) z) (a : Ang) :
    ∃ b, w.zone (w.key c) (w.read c b) = z ∧ w.soft (w.key c) (w.read c b) ∧
      isOpenGap (diff (w.ambient c) a b) := by
  obtain ⟨b, rfl⟩ := w.exists_zone _ _ hz
  obtain ⟨_, h⟩ := (w.soften c a b true).exists
  exact ⟨_, h.zone.trans (w.open_cells_read _ _ _ ho), h.soft, h.odd⟩

theorem demand (c : w.Config) (r : Demand M) (hr : w.req (w.key c) r) (a : Ang) :
    ∃ b, w.wants (w.key c) r (w.read c b) ∧
      w.wantsGap (w.key c) r (diff (w.ambient c) a b) := by
  unfold Params.wants Params.wantsGap Params.strength
  rw [Params.req] at hr
  by_cases he : r.tag = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte] at hr ⊢
    exact w.external _ _ hr _
  simp only [beq_iff_eq, he, ↓reduceIte] at hr ⊢
  by_cases hb : r.tag = 1
  · simp only [hb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, true_or, Params.lefts, Four.get_of] at hr ⊢
    obtain ⟨_, h1, h2, h3⟩ := w.exists_blocker _ hr.1 hr.2 a
    exact ⟨_, ⟨h1, h2⟩, h3⟩
  simp only [hb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, false_or] at hr ⊢
  by_cases ho : w.isOpenZone (w.key c) r.z
  · rw [ite_eq_left ho]
    obtain ⟨_, h1, h2, h3⟩ := w.exists_openZone _ hr.2 ho a
    exact ⟨_, ⟨h1, .inr h2⟩, h3⟩
  · rw [ite_eq_right ho]
    obtain ⟨_, h⟩ := w.exists_zone _ _ hr.2
    exact ⟨_, ⟨h, .inl (by simpa using ho)⟩, rfl⟩

end Setup
end OAI.Geometry.PlaneColoring.Angular
