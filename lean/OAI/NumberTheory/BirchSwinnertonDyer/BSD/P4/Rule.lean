module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps

/-!
# Station kills

A cut dies on a slot at every probe and every word.
In particular, pair frame rules and leaf pins.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
noncomputable section

open P2 SharedCat Log

namespace Station

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}
variable (S : Station R B D)

/-- The slot kills this cut at every sensor. -/
def Kills (_ : Station R B D) (qs : List (Cut T)) (p : Cut T) : Prop :=
  ∀ s : Sonde R b B, s.sense.Killed (s.cuts D qs) ((s.tw D).cut p)

variable {ps qs : List (Cut T)} {p q : Cut T}

lemma kills (h : p ∈ ps) : S.Kills ps p :=
  fun s => s.sense.killed (List.mem_map_of_mem h)

lemma restr_iff_kills : S.Restr ps qs ↔ ∀ z ∈ ps, S.Kills qs z := by
  refine ⟨fun h _ hz s => (h s).killed (List.mem_map_of_mem hz), fun k s => ?_⟩
  refine (s.sense.restr_iff).mpr (fun _ hx => ?_)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact k z hz s

variable {S}

lemma Restr.kills (h : S.Restr ps qs) (hp : p ∈ ps) : S.Kills qs p :=
  S.restr_iff_kills.mp h p hp

lemma restr_cons :
    S.Restr (p :: ps) qs ↔ S.Kills qs p ∧ S.Restr ps qs := by
  simp [S.restr_iff_kills]

lemma restr_singleton : S.Restr [p] qs ↔ S.Kills qs p := by simp [restr_cons]

lemma Kills.mono (h : S.Kills ps p) (e : p ≤ q) : S.Kills ps q :=
  fun s => (h s).mono ((s.tw D).cut.monotone' e)

lemma Kills.res (h : S.Kills ps p) (e : S.Restr ps qs) : S.Kills qs p :=
  fun s => (h s).res (e s)

lemma Slot.killed {x} (h : S.Slot qs x) (k : S.Kills qs p) :
    QSlot.Killed (S.slot x qs) p :=
  h.scan.killed fun s => k s _

open P3 LegTwist

variable (S)

lemma kills_rule {p q g : Cut (OTb b I)} (h : FrameRule p q g) :
    S.Kills [D.cut p,D.cut q] (D.cut g) := by
  intro s
  let φ := P2.GeoMap.eval Pole Seam b.u s.i
  let ψ := P2.GeoMap.changePole Seam (ordinary (RefinedPole s.p))
    (fun _ => RefinesPole.mass_ordinary ..)
  have r := (h.map φ (PreservesSite.eval ..)).map ψ (PreservesSite.ordinary _)
  have e (p : Cut (OTb b I)) :
      (s.tw D).cut (D.cut p) = plainCut (ψ.cut (φ.cut p)) := by
    apply Subtype.ext
    change s.tw D (D.plain p.val) = _
    rw [Sonde.tw_apply,D.eval_plain,STw.ofTT_plain]
    rfl
  rw [e,Sonde.cuts,List.map_cons,List.map_cons,e,e]
  intro x
  let j := (s.sense.sliceFrame x).sliced
  let a := (s.sense.isPMat x).toIsSheaf
  exact a.killed_qslot (a.regular (j.clean_guard r)) (j.guarded r).2

end Station

namespace WX

variable {C : Context} (W : WX C)

lemma station_rule {p q g : Cut (OTb W.b W.I)} (h : FrameRule p q g) :
    W.station.Kills [LegTwist.plainCut p,LegTwist.plainCut q] (LegTwist.plainCut g) :=
  W.station.kills_rule h

lemma single_poleCut (x : W.I) (v : W.Plc) (t : W.Depth) :
    W.poleCut x (v.single t) = W.pin x v t := by
  apply Subtype.ext
  rw [coe_poleCut,coe_pin]
  congr 1
  ext i u
  by_cases h : u = v i
  · subst u; simp
  · simp [h]

variable {W}

namespace Pose.Lays

variable {q : W.Pose} {Y : W.α → Ribbon}
    (hy : q.Lays Y) {v : W.Plc} {t u : W.Depth} {x : W.I}

/-- Cut at a leaf kills the root-marked slot if the leaf width pays.
Even signed widths, both pins clamped at 0. -/
lemma kills_leaf (m : x ∈ q.leaves)
    (pay : ∀ i, ((Y i).star.spoke (W.k i x)).Buys (v i) (-t i) (-u i)) :
    W.station.Kills (W.pin q.root v u :: hy.box.ps) (W.pin x v t) := by
  have h (i) (w) :
      ((Y i).edge (W.k i x)).Buys w ((-v.single t) i w) ((-v.single u) i w) := by
    rw [Ribbon.edge_of_mem _ ((hy.mem_leaves i x).mpr m)]
    by_cases e : w = v i
    · subst w; simpa using pay i
    · simp [e]

  have rule := W.station_rule (rule_neg (hy.geo.edge _) (q.ne_root m) h)
  rw [neg_neg,neg_neg,leg_batchCut,leg_batchCut,single_poleCut,single_poleCut] at rule
  apply rule.res
  apply W.station.restr
  change [hy.cut x,W.pin q.root v u] ⊆ _
  simp only [List.cons_subset,List.mem_cons,hy.cut_mem m]; simp

lemma kills_old_pin [Nonempty W.α] {p : W.Pose} {X : W.α → Ribbon}
    (hx : p.Lays X) (le : ∀ i, (X i).star ≤ (Y i).star)
    (pay : ∀ i, (X i).star.Buys (Y i).star (v i) (-t i) (-u i)) :
    W.station.Kills (W.pin q.root v u :: hy.box.ps) (W.pin p.root v t) := by
  by_cases e : p.root = q.root
  · rw [e]
    apply (W.station.kills List.mem_cons_self).mono
    apply W.pin_mono
    intro i
    exact neg_le_neg_iff.mp ((pay i).same (by rw [← hx.root,← hy.root,e]))
  · apply hy.kills_leaf
    · obtain ⟨i⟩ : Nonempty W.α := inferInstance
      refine ((hy.mem_face i p.root).mp ?_).resolve_left e
      rw [hx.root]
      exact (le i).1 (X i).star.root_mem
    · intro i
      rw [hx.root]
      exact (pay i).move ((hx.root_eq_root i hy.toFits).not.mpr e)

end Pose.Lays
end WX

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
