module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Drift

/-!
# Light: off-place restriction kernels

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


structure Pins (K : Type) where
  v : Place ℚ
  x : ℝ
  y : ℝ
  nx : 0 ≤ x
  ny : 0 ≤ y

namespace Pins

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] (q : Pins K)

def a := coin K q.v q.x
def b := coin K q.v q.y

lemma na : 0 ≤ q.a := coin_nonneg q.nx
lemma nb : 0 ≤ q.b := coin_nonneg q.ny
lemma wa : Pole.width q.a = q.x := coin_width
lemma wb : Pole.width q.b = q.y := coin_width

lemma off_a {c} (s : Off q.v c) : q.a ⊓ c = 0 := s.coin_inf q.nx
lemma off_b {c} (s : Off q.v c) : q.b ⊓ c = 0 := s.coin_inf q.ny

end Pins

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


abbrev pool (p : Film K E A D) (q : Pins K) := p.wAway q.v
abbrev base (p : Film K E A D) (q : Pins K) := p.duo q.v q.a q.b

def channel (p : Film K E A D) (q : Pins K) (F : Profile K) (d) :=
  p.zAway q.v F d ⊔ p.base q d

def Room (p : Film K E A D) (q : Pins K) (d : D) : Prop :=
  Pole.width q.a ≤ p.u d ∧ Pole.width q.b ≤ p.v d

variable {c : Bool → Pole K} {q : Pins K}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma drift_base : p.drift q.v (p.pair q.a q.b) d = p.base q d := drift_pair

lemma drift_channel : p.drift q.v (p.joint q.a q.b F) d = p.channel q F d := by
  rw [show p.joint q.a q.b F = fun d => _ from funext (fun _ => joint_pair),
    drift_sup,drift_base]
  rfl

lemma base_le_channel : p.base q d ≤ p.channel q F d := le_sup_right

lemma le_base : p.pair q.a q.b d ≤ p.base q d := by
  rw [← drift_base]; exact le_drift

lemma le_channel : p.joint q.a q.b F d ≤ p.channel q F d := by
  rw [← drift_channel]; exact le_drift

end

namespace Lit
variable (l : p.Lit R)
include l

lemma base_le (q d) : p.base q d ≤ p.pool q d := by
  rw [← drift_base]
  exact drift_le (l.pair_le q.na q.nb)

lemma channel_le (f : Gentle F) (q d) : p.channel q F d ≤ p.pool q d :=
  sup_le (l.zAway_le f q.v d) (l.base_le q d)

lemma channel_anti (f : Gentle F) (g : Gentle G) (h : F ≤ G) (q d) :
    p.channel q G d ≤ p.channel q F d :=
  sup_le_sup (l.zAway_anti f g h q.v d) le_rfl

lemma move_base (s : Away q.v c) (d) : p.base q (d + p.cut c) = p.base q d := by
  simp_rw [← drift_base]
  exact (l.grows_pair _ _).move s d

lemma move_channel (f : Gentle F) (s : Away q.v c) (d) :
    p.channel q F (d + p.cut c) = p.channel q F d := by
  rw [channel,channel,l.move_base s,l.move_z f s]

lemma roomy (q : Pins K) (d) : ∃ c, Away q.v c ∧ p.Room q (d + p.cut c) := by
  obtain ⟨_,k,u,v⟩ := l.widen_away q.v d (max (Pole.width q.a) (Pole.width q.b))
  exact ⟨_,k,(le_max_left ..).trans u.le,(le_max_right ..).trans v.le⟩

lemma high_room (q : Pins K) (d r) :
    ∃ c, Away q.v c ∧ p.Wide r (d + p.cut c - p.x q.a - p.y q.b) := by
  obtain ⟨c,k,t⟩ := l.widen_away q.v (d - p.x q.a - p.y q.b) r
  exact ⟨c,k, by rwa [add_sub_right_comm d,add_sub_right_comm]⟩

variable [R.Valid]

lemma channel_zero (q d) : p.channel q 0 d = p.pool q d := by
  rw [channel,l.zAway_zero,sup_eq_left.mpr (l.base_le q d)]

lemma read_base (q d) : p.w d ⊓ p.base q d = p.pair q.a q.b d := by
  refine le_antisymm ?_ (le_inf (l.pair_le q.na q.nb d) le_base)
  rw [← drift_base]
  rintro x ⟨hw,hx⟩
  obtain ⟨c,s,t⟩ := (l.grows_pair _ _).drift_mem hx
  rw [cut,← add_assoc] at t
  exact (l.pair_reflect ((inf_comm ..).trans (q.off_a (s.off false)))
    ((inf_comm ..).trans (q.off_b (s.off true))) d).le ⟨hw,t⟩

lemma fill_base (w : p.Room q d) : p.w d ⊔ p.base q d = p.pool q d := by
  refine le_antisymm (sup_le le_wAway (l.base_le q d)) (iSup₂_le fun c s => ?_)
  rw [← drift_base]
  refine le_trans ?_ (sup_le_sup le_rfl (le_drift_cut s))
  rw [cut,← add_assoc]
  exact (l.pair_fill ((inf_comm ..).trans (q.off_a (s.off false)))
    ((inf_comm ..).trans (q.off_b (s.off true))) w.1 w.2).ge

lemma read_channel (f : R.Rated F r) (w : p.Wide r (d - p.x q.a - p.y q.b)) :
    p.w d ⊓ p.channel q F d = p.joint q.a q.b F d := by
  refine le_antisymm ?_ (le_inf (l.joint_le f.gentle q.na q.nb d) le_channel)
  rw [← drift_channel]
  rintro x ⟨hw,hx⟩
  obtain ⟨c,s,t⟩ := (l.grows_joint f.gentle _ _).drift_mem hx
  rw [cut,← add_assoc] at t
  exact (l.joint_reflect f (q.off_a (s.off false)) (q.off_b (s.off true)) w).le ⟨hw,t⟩

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
