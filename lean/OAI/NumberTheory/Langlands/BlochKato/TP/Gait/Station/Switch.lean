module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Shapes

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Spans
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Radius
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree.RectFloat

/-!
# Switch fees and schedules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] [DecidableEq J]
  {F : Fabric R (HD I K)}
  {p : Panel K} {d : Desk K} {M : Roll F J} {spin : F.Spin}
  {x y : ℕ} (s : Station p d M spin)

include s

lemma strong {e : HS I K} {r} (er : Envoy d.S x y e r) :
    Strong pureFees F {seam x y e} := by
  have tr : LoomTree (hRoad I K) {x,y} {(seam x y e : HD I K)} :=
    LoomTree.edge er.ne er.nonneg er.short er.short.turn
  exact fun _ h => (tr.floating_unary s.rig.use.loom h).monic

theorem bends : d.Bends M where
  shrink ne _ _ _ _ dk dm le rt lf _ _ h := by
    have ek := dk.envoy I d.S ne
    have em := dm.envoy I d.S ne
    have hle := ((dm.draw_path I).le (dk.draw_path I)).mpr (le.mono fun _ t _ => t)
    rw [Desk.lower_eq (d.bill_anti I _ dk.swift dm.swift rt),
      Desk.lower_eq (d.bill_anti I _ dk.following_swift dm.following_swift lf)]
    exact h.shrink (s.paid ne dk) (Roll.cover_smaller F _ _ hle em.nonneg)
      (s.strong em) (same_smaller s.rig.league.glides ek em hle _) _ _
  turn ne _ _ _ _ dk dm eq lf rt _ _ h := by
    have ek := dk.envoy I d.S ne
    have em := dm.envoy I d.S ne.symm
    have heq := ((dk.draw_path I).turn.eq (dm.draw_path I)).mpr (eq.mono fun _ t _ => t)
    rw [Desk.lower_eq (d.bill_anti I _ dk.following_swift dm.swift lf),
      Desk.lower_eq (d.bill_anti I _ dk.swift dm.following_swift rt)]
    exact h.turn (s.paid ne dk) (by rw [← heq, seam_turn]; exact .refl _ _)
      (s.strong em) (same_turn s.rig.league.glides ek em heq _) _ _
  empty dk eq u v := by
    intro _ i _ _
    funext j
    exact (van_empty (by
      simp [((dk.draw_path I).eq (HS.draw_const 0)).mpr (eq.mono fun _ t _ => t)]) _).allEq ..

lemma downgrade (ne : x ≠ y) {l k m} (km : m ≤ᶠ[uf.f] k)
    (dk : Drive l k) (dm : Drive l m) {u v} (h : d.Match M x y l k u v) :
    d.Match M x y l m (d.lower _ _ _ u) (d.lower _ _ _ v) :=
  s.bends.shrink ne dk dm (Eventually.of_forall fun _ => le_rfl) km (following_mono l km) h

variable [PaletteAPI K] {l : Label K} {a : d.Rollup F J x} {b : d.Rollup F J y}

lemma match_of_on (ne : x ≠ y) {k} (dr : Drive (fun _ => l) k) (h : d.On M x y l a b) :
    d.Match M x y (fun _ => l) k (d.peek x _ a) (d.peek y _ b) := by
  have card := dr.valid.exists.choose_spec.card
  have old := (ride_iff _ _ (s.rig.sits ne card)).mp h
  have en := dr.envoy I d.S ne
  rw [Desk.Match,dr.path_const]
  rw [dr.path_const] at en
  exact span_of_step (s.valid.roof_bill I x dr.swift) (s.valid.roof_bill I y dr.following_swift)
    (s.strong en) (same_move s.rig.league.glides (s.rig.env ne card) en) old

lemma on_of_matches (ne : x ≠ y) (v : l.Valid)
    (ok : ∀ k₀, swift k₀ → ∃ k, k₀ ≤ᶠ[uf.f] k ∧ Drive (fun _ => l) k ∧
      d.Match M x y (fun _ => l) k (d.peek x _ a) (d.peek y _ b)) :
    d.On M x y l a b := by
  apply (ride_iff _ _ (s.rig.sits ne v.card)).mpr
  intro n
  obtain ⟨k₀,d₀,q⟩ := s.valid.bill_cofinal I x n
  obtain ⟨k,hk,dr,m⟩ := ok k₀ d₀
  have e := s.paid ne dr
  have en := dr.envoy I d.S ne
  unfold Desk.Match at m
  unfold Desk.Paid at e
  rw [dr.path_const] at m e en
  exact m.jump (s.valid.roof_bill I x dr.swift) (s.valid.roof_bill I y dr.following_swift)
    e (same_move s.rig.league.glides (s.rig.env ne v.card) en)
    ((d.bill_anti I x dr.swift d₀ hk).trans q)

lemma read (ne : x ≠ y) {η η' : ℝ} (h : 0 < η) (h' : 0 < η') :
    Related η M a b ↔ ∀ l : Label K, l.Allowed η' → d.On M x y l a b := by
  have eq : Related η M a b ↔ Related η' M a b :=
    (s.rig.related_iff ne h).trans (s.rig.related_iff ne h').symm
  rw [eq]
  refine ⟨fun rel _ ok => rel _ ok.short, ?_⟩
  intro ok e short
  obtain ⟨l,hl,rfl⟩ := label_of_short short
  exact ok _ hl

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
