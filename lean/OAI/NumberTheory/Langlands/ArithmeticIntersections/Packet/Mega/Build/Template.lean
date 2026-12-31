module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Spot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Zone

/-!
# Templates for the stabilized UL

By diagonal density one may represent every predicate using *one
placement per primary index*, here a family of "chips". If the
predicate has support inside a zone, the placements can be taken there
(the index is small). Chips can be read at larger placements in the
secondary index.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Filter

open Topology

variable {R : Arith} {W : Wires R} {a : Mat}

structure Chip (W : Wires R) (a : Mat) where
  spot : Spot
  x : (W.obj spot.w).arrayPP.pred a

def Chip.put (c : Chip W a) (O : Outcome W) :=
  O.put c.spot.e c.x

def Chip.rename (g : Sym) (c : Chip W a) : Chip W a := ⟨c.spot.rename g, c.x⟩

instance : Nonempty (Chip W a) := ⟨⟨Classical.ofNonempty, ⊥⟩⟩

variable {I : Type} {U : UFrame I}

def Chip.send (c : Chip W a) {s : Spot} (h : c.spot ≤ s) :
    (W.obj s.w).arrayPP.pred a :=
  (Spot.line W h).arrayPP c.x

def Bears (U : UFrame I) (c : I → Chip W a) (p : (k : Idx I) → (obj W k).arrayPP.pred a) :
    Prop :=
  ∀ᶠ k in (frame U).f,
    ∃ h : (c k.1).spot ≤ k.2, p k = (c k.1).send h

theorem exists_bears (U : UFrame I) (c : I → Chip W a) : ∃ p, Bears U c p := by
  classical
  let p (k : Idx I) : (obj W k).arrayPP.pred a :=
    if h : (c k.1).spot ≤ k.2 then (c k.1).send h else ⊥
  refine ⟨p, ?_⟩
  filter_upwards [eventual U (fun i => (c i).spot)] with k hk
  exact ⟨hk, dite_eq_left hk⟩

variable [U.CI] {T : Space}
  (O : Outcome W) (Q : Space.UL U (fun _ => O.space) T)

open scoped ENNReal

private theorem approx_chip (p : O.space.pred a) (ε : ℝ) (hε : 0 < ε) (t : ℝ≥0∞) :
    ∃ c : Chip W a, dist p (c.put O) < ε ∧ (O.gauge p < t → O.gauge (c.put O) < t) := by
  by_cases h : O.gauge p < t
  · obtain ⟨X,e,q,h₁,h₂⟩ := O.recover p ε hε t h
    exact ⟨⟨⟨X,e⟩, q⟩, h₁, fun _ => h₂⟩
  · obtain ⟨X,e,q,h₁⟩ := O.dense p ε hε
    exact ⟨⟨⟨X,e⟩, q⟩, h₁, fun ht => (h ht).elim⟩

theorem exists_cheap (p : T.pred a) (t : ℝ≥0∞) :
    ∃ c : I → Chip W a, Q.cls (fun i => (c i).put O) = p ∧
      (Q.gauge (fun _ => O.gauge) p < t → ∀ᶠ i in U.f, O.gauge ((c i).put O) < t) := by
  obtain ⟨q,hq,ht⟩ := (Q.gauge_ul (fun _ => O.gauge)).recover p
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨ε,-,hp,hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose c hc using fun i => approx_chip O (q i) _ (hp (n i)) t
  refine ⟨c, Eq.trans ?_ hq, fun h => (ht.eventually (gt_mem_nhds h)).mono fun i hi => (hc i).2 hi⟩
  symm
  apply Q.eq_iff.mpr
  simp only [← O.space.dist_eq]
  exact squeeze_zero (fun i => dist_nonneg) (fun i => (hc i).1.le) (hε.comp hn)

theorem exists_chip (p : T.pred a) :
    ∃ c : I → Chip W a, Q.cls (fun i => (c i).put O) = p :=
  (exists_cheap O Q p 0).imp (fun _ => And.left)

theorem exists_chip_in (p : T.pred a) {s z : Set Wire} (hz : Zone z) (hs : Local s)
    (hsz : s ⊆ z) (hp : Supports s p) :
    ∃ c : I → Chip W a, Q.cls (fun i => (c i).put O) = p ∧ ∀ i, (c i).spot.e.range ⊆ z := by
  obtain ⟨c,hc⟩ := exists_chip O Q p
  obtain ⟨g,hg,hgz⟩ := hz.can_move hs (Local.iUnion Q.small (fun i => (c i).spot.e.local_range)) hsz
  refine ⟨fun i => (c i).rename g, ?_, fun i => ?_⟩
  · have he (i) : ((c i).rename g).put O = g • (c i).put O :=
      (O.smul_put g (c i).spot.e (c i).x).symm
    simp only [he, Q.cls_smul, hc, hp g hg]
  · rintro _ ⟨j,rfl⟩
    exact hgz ⟨_, Set.mem_iUnion.mpr ⟨i, (c i).spot.e.wire_mem j⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
