module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season

/-!
# Physical word meter through actual chambers

A width marker in an era stationed on deck d calibrates a horizontal
coupon measured on an enacting agenda. At the lagged poses of an
appointment, the launched sigil word has unit asymptotically this
marker cost corrected by the ribbon spectator (and rate change).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Filter Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {q : Fuel} {f g : Face}

theorem aligned [SprintKit] {t : I → Terrain l y} {d : Deck U} (u : d.Under f)
    (cl : Terrain.Season.In f t d.epoch) (pos : 0 < q.d) :
    ∀ᶠ i in U.f, q.Aligned (t i).sched (d.tray i) := by
  refine d.epoch.eventually_iff.mpr ?_
  filter_upwards [cl,u.race_on,u.valid.race] with i a b c
  obtain ⟨t₀,-,h⟩ := a.limit
  exact (SprintKit.sprint c pos (h.valid b.2).s.hues).2

abbrev ribbonWord (T : Tray) (A : Tokens) :=
  A.pay.withZoom T.badgeZoom

def peg (q : Fuel) (T : Tray) (s : Scale) (A : Tokens) (m : Marker) :=
  s.unit m / q.ribbon (ribbonWord T A)

lemma peg_pos (q : Fuel) (T : Tray) (s : Scale) (A : Tokens) (m : Marker) :
    0 < peg q T s A m :=
  div_pos (s.unit_pos _) (q.ribbon_pos _)


variable {Z : Theme I} {A : Z.Patch} {x : Z.Records} {d : Deck U}

lemma tendsto_peg [SprintKit] {s : I → Schedule S.clock} {r : V.Reindex U}
    {t : J → Terrain l y} {ρ} {e : Deck V}
    (u : e.Under f) (cl : Terrain.Season.In f t e.epoch)
    (dim : q.d = S.clock.totalDim) (pos : 0 < q.d)
    (h : Schedule.Quotients s r (fun j => (t j).sched) g ρ)
    (a : A.Fueled U q s) (k : A.OK d x)
    (trays : ∀ᶠ j in V.f, x.tray (r j) = e.tray j)
    (M : I → Tokens) (m : I → Marker)
    (w : ∀ᶠ i in U.f, (m i).For g ∧ (M i).Plain ∧
      ∃ b, TestWord g (x.tray i).kit b (M i) (m i)) :
    Tendsto (fun j => peg q (x.tray (r j)) (x.scale (r j)) (M (r j)) (m (r j)) /
      ((M (r j)).pay.unit q.gears (t j).sched Badge.chip (x.tray (r j)).micro))
      V.f (𝓝 (∏ i ∈ g.slots, ρ i)) := by
  refine (quotients_record h a k m ?_).congr' ?_
  · filter_upwards [w] with i v
    obtain ⟨hw, -, b, z⟩ := v
    exact ⟨hw,z.marked.subset.trans z.valid⟩
  · have act := aligned u cl pos
    filter_upwards [r.tendsto.eventually w, trays, act] with j v year act
    have n := u.valid.tray_names j
    rw [← year] at act n
    obtain ⟨-, hv, b, z⟩ := v
    rw [peg,ribbonWord, act.peg dim n z hv, div_div]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
