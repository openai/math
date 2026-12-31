module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.StripStage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Beam

/-!
# Stripping a read by fresh conversion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {I J : ℕ → Type}

theorem World.push {P S : Type} [AddCommGroup P] [AddCommGroup S] (X : World P S)
    {p : ℕ → Prop} (h : ∀ᶠ ω in X.T.env, p (X.T.idx ω)) : ∀ᶠ n in Scale.uf.f, p n :=
  (show map _ _ = Scale.uf.f from X.T.projection) ▸ eventually_map.mpr h

abbrev queries {P : Type} (C : Deck I J P) : Mesh J P :=
  fun n j ↦ (C n j).marks

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X}
variable {d : Plan P S I} {e : Plan P S J} {C : Deck I J P}
variable {x y i j k : ℕ}
variable {z : A.ambient I} {w : A.ambient J}

def Space.errors (s : Space P S) (i : ℕ) (d : Plan P S I) (e : Plan P S J)
    (C : Deck I J P) : Plan P S (Expand (queries C)) :=
  fun n l ↦ s.defect i l.m (e n l.i) ((C n l.i).pick l.m (e n l.i) (d n))

namespace System

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem pick_queries (C : Deck I J P) (z : A.ambient I) :
    ∃ a : A.ambient (Expand (queries C)),
      ∀ᶠ ω in X.T.env, ∀ l, X.T.rep a ω l = (C _ l.i).pick l.m 0 (X.T.rep z ω) :=
  transfer_witness X.T (fun n z (a : Expand (queries C) n → (A.stage n).V) ↦
    ∀ l, a l = (C n l.i).pick l.m 0 z)
    (fun _ _ _ h r l ↦ by rw [Pi.smul_apply, h, Card.pick_smul]) z
    (Eventually.of_forall fun _ ↦ ⟨_, fun _ ↦ rfl⟩)

namespace OK

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (ok : A.OK)
include ok

theorem errors (hd : X.s.Tall d) (he : X.s.Tall e) (hc : X.s.Paths i j d e C)
    (hz : z ∈ A.w d) (hw : w ∈ A.w e) (hr : A.Echo i e C z w) :
    X.s.Tall (X.s.errors i d e C) ∧ ∃ t ∈ A.w (X.s.errors i d e C),
      ∀ᶠ ω in X.T.env, ∀ l, X.T.rep t ω l =
        X.T.rep w ω l.i - (C _ l.i).pick l.m 0 (X.T.rep z ω) := by
  constructor
  · filter_upwards [hd,he,hc] with n hd he hc l
    exact ok.space.path_defect hd (he _) (hc _) _ l.mem
  obtain ⟨a,ha⟩ := pick_queries C z
  obtain ⟨b,hb⟩ := repeat_spots (queries C) w
  refine ⟨b-a, mem_w.mpr ?_, ?_⟩
  · filter_upwards [X.pull hd, X.pull he, X.pull hc, mem_w.mp hz, mem_w.mp hw, hr,
      X.T.rep_sub b a, ha, hb] with ω hd he hc hz hw hr hs ha hb l
    rw [hs, Pi.sub_apply, hb, ha]
    exact (ok.stage _).path_defect hd (he _) (hc _) hz (hw _) (hr _) _ l.mem
  · filter_upwards [X.T.rep_sub b a, ha, hb] with ω hs ha hb l
    rw [hs, Pi.sub_apply, hb, ha]

theorem glints (ne : x ≠ y) (hI : ∀ n, Finite (I n)) (hd : X.s.Tall d)
    (hz : z ∈ A.w d) (v : RowsOf I ℝ) :
    ∀ᶠ r in fresh P S, ∃ a ∈ A.w (X.s.spin x y d r (X.s.mesh v r)), A.Beam x z a ∧
      ∀ᶠ ω in X.T.env, ∀ l,
        (A.stage (X.T.idx ω)).Glint x y (r (X.T.idx ω)) l.m (d _ l.i) (X.T.rep z ω l.i) (X.T.rep a ω l) := by
  filter_upwards [ok.spin ne hI hd v, X.s.fresh_tested hI x y d] with r h t
  obtain ⟨a,ha,b⟩ := ok.beam h hz
  refine ⟨a,ha,b,?_⟩
  filter_upwards [X.pull hd, X.pull h.view.thin, X.pull h.view.slices, mem_w.mp ha, b]
    with ω hd thin sl ha b l
  exact ⟨⟨hd _, thin l, fun _ hi ↦ (sl l).rest _ hi,
    fun _ _ hi ↦ ok.space.rotate_agree (hd _).1 (t ..) (ok.space.mesh_ready l) hi⟩, ha l, b l⟩

theorem strip (ne : x ≠ y) (h : Hop x y i j k)
    (hd : X.s.Good d) (he : X.s.Good e) (hc : X.s.Paths i j d e C)
    (hz : z ∈ A.w d) (hw : w ∈ A.w e) (hr : A.Echo i e C z w) :
    ∀ᶠ r in fresh P S,
      ∃ a ∈ A.w (X.s.cv x y d r), ∃ b ∈ A.w (X.s.cv x y e r),
        A.Beam x z a ∧ A.Beam x w b ∧
        ∃ C', X.s.Paths i k (X.s.cv x y d r) (X.s.cv x y e r) C' ∧
          A.Echo i (X.s.cv x y e r) C' a b := by
  obtain ⟨high,t,ht,eq⟩ := ok.errors hd.high he.high hc hz hw hr
  have fine : ∀ n, Finite (Expand (queries C) n) := by
    have := he.finite
    exact fun n ↦ inferInstance
  let v := onSpots (queries C) (X.s.widths x e)
  filter_upwards [
    ok.glints ne hd.finite hd.high hz (X.s.widths x d),
    ok.glints ne he.finite he.high hw (X.s.widths x e),
    ok.glints ne fine high ht v,
    fresh_avoid S fine (fun _ l ↦ l.m)] with r ga gb gc av
  obtain ⟨a,ha,ba,ga⟩ := ga
  obtain ⟨b,hb,bb,gb⟩ := gb
  obtain ⟨c,-,-,gc⟩ := gc
  let d' := X.s.cv x y d r
  let e' := X.s.cv x y e r
  let C' : Deck (Expand (X.s.net x d r)) (Expand (X.s.net x e r)) P :=
    fun n l ↦ (C n l.i).strip _ l.m
  have H : ∀ᶠ ω in X.T.env, ∀ l : Expand _ (X.T.idx ω),
      X.s.Path i k (d' _) (e' _ l) (C' _ l) ∧
      (A.stage _).Echo i (e' _ l) (C' _ l) (X.T.rep a ω) (X.T.rep b ω l) := by
    filter_upwards [X.pull hc, ga, gb, gc, eq] with ω hc ga gb gc eq l
    refine (ok.stage _).strip_stage h (hc l.i) (fun p hp ↦ av _ ⟨_,_,hp⟩)
      l.mem ga (gb l) ?_
    intro p hp
    specialize gc ⟨⟨l.i,p,hp⟩,l.m,l.mem⟩
    rw [eq] at gc
    exact ⟨_,gc⟩
  exact ⟨a,ha,b,hb,ba,bb,C', X.push (H.mono fun _ h l ↦ (h l).1),
    H.mono fun _ h l ↦ (h l).2⟩

end OK
end System

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
