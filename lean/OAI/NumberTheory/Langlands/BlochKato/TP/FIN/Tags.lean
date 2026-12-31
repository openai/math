module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Quay

/-!
# Tag motion

A section at a vertex tags at any place into the principal part at
that vertex; its image section on an edge then tags into the
corresponding image principal part. Uses the local move under cap
axis change.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Beam
variable {R : Type} [Ring R] {N M O : Node K R} {d e f}

lemma toΓ (p : ℕ) {a : Beam N d M e} {b : Beam M e O f} {c : Beam N d O f}
    (h : c = b.comp a) (z) :
    c.Γ.L p z = b.Γ.L p (a.Γ.L p z) := by
  rw [h]
  change (b.Γ.comp a.Γ).L p z = _
  rw [Tower.Hom.comp_L]; rfl

lemma loadLA (a : Beam N d M e) (p : ℕ) {u} (t : N.Turn u N.x M.x) (z) :
    (M.load e u M.x).L p (a.Γ.L p z) =
      (a.across t).L p ((N.load d u N.x).L p z) := by
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L, a.load_across t, Tower.Hom.comp_L]; rfl

end Beam

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
    {P : Q.Principal} {k : ℝ}

namespace Principal
variable (P)

abbrev vm (x : ↥Q.J) (d) := P.harbor (.vertex x) x Q.b.a ∅ d
abbrev vx (x : ↥Q.J) (d) := P.harbor (.vertex x) x Q.b.C ∅ d
abbrev xx (e : Edge Q.J) (d) := P.harbor (e.long Q.b) e.x Q.b.C (Q.b.rim K e) d
abbrev y (e : Edge Q.J) (d) := P.harbor (e.long Q.b) e.x Q.b.B (Q.b.rim K e) d


namespace Complete
variable {P} (c : P.Complete g k) {d d' : Holes}
include c

lemma tagRestore (x : ↥Q.J) (hd : Here Q.S d) (v : Q.Places) (z) :
    (P.vx x d).tag v ((Q.restore x d).Γ.L p z) = (P.vm x d).tag v z :=
  (congrArg (P.ins _ _ _ _ _ v) (Beam.loadL _ p v.u x z)).trans (c.restore x hd v _)

lemma tagEnter (e) (hd : Here Q.S d) (v : Q.Places) (z) :
    (P.y e d).tag v ((Q.enter e d).Γ.L p z) = (P.xx e d).tag v z :=
  (congrArg (P.ins _ _ _ _ _ v) (Beam.loadL _ p v.u e.x z)).trans (c.enter e hd v _)

lemma tagLeftX (e) (hd : Here Q.S d) (v : Q.Places) (z) :
    (P.xx e d).tag v ((Q.leftX e d).Γ.L p z) =
      P.see (e.long Q.b) (.vertex e.x) ((P.vx e.x d).tag v z) := by
  have f := Node.crop_subset (N := Q.vx e.x) (Set.empty_subset (Q.b.rim K e))
  exact (congrArg (P.ins _ _ _ _ _ v) (Beam.loadL _ p v.u e.x z)).trans
    (c.crop (Site.vertex e.x) (Site.long e) (e.fan_x _) .c hd f v _)


lemma tagTravel (e) (hd : Here Q.S d) (hd' : Here Q.S d') (t : ok d d')
    (v : Q.Places) (z) :
    (P.y e d').tag v ((Q.travel e d d').Γ.L p ((Q.rightX e d).Γ.L p z)) =
      P.see (e.long Q.b) (.vertex e.y) ((P.vx e.y d).tag v z) := by
  have eq := (Beam.loadLA (Q.travel e d d') p (g.toRig.turn e .c v.u)
    ((Q.rightX e d).Γ.L p z)).trans
    (congrArg _ (Beam.loadL (Q.rightX e d) p v.u e.y z))
  exact (congrArg (P.ins _ _ _ _ _ v) eq).trans (c.leaf e hd hd' t v _)

lemma tagEast (e) (hd : Here Q.S d) (v : Q.Places) (z) :
    (P.y e d).tag v (((Q.east e d).comp (Q.left e d)).Γ.L p z) =
      P.see (e.long Q.b) (.vertex e.x) ((P.vm e.x d).tag v z) := by
  rw [east, Beam.comp_assoc, growX_left, Beam.toΓ p rfl, c.tagEnter e hd,
    Beam.toΓ p rfl, c.tagLeftX e hd, c.tagRestore _ hd]


lemma tagWest (e) (hd : Here Q.S d) (hd' : Here Q.S d') (t : ok d d')
    (v : Q.Places) (z) :
    (P.y e d').tag v (((Q.west e d d').comp (Q.right e d)).Γ.L p z) =
      P.see (e.long Q.b) (.vertex e.y) ((P.vm e.y d).tag v z) := by
  rw [west, Beam.comp_assoc, growY_right, Beam.toΓ p rfl, Beam.toΓ p rfl,
    c.tagTravel e hd hd' t, c.tagRestore _ hd]

lemma tagUpEast (e) (hd : Here Q.S d) (hd' : Here Q.S d')
    (i : d' ≤ d) (v : Q.Places) (z) :
    (P.y e d').tag v (((Q.east e d').comp
      ((Q.left e d').comp ((Q.vm e.x).up i))).Γ.L p z) =
      P.see (e.long Q.b) (.vertex e.x) ((P.vm e.x d).tag v z) := by
  rw [←Beam.comp_assoc, Beam.toΓ p rfl,c.tagEast e hd']
  exact congrArg _ ((c.widen (Site.vertex e.x) .a hd hd' i v).tag z)

end Complete
end Principal

namespace Principal

variable {T : Ob A.E.R}

abbrev log (P : Q.Principal) (r : Report g T) (x) (v) :=
  (P.sky r.antenna).read v x
abbrev logY (P : Q.Principal) (r : Report g T) (e) (v) :=
  (P.sky r.antenna).obs v e

lemma log_le (P : Q.Principal) (r : Report g T) (x v) :
    P.log r x v ≤ (P.vx x Q.cold).room v := by
  rintro _ ⟨y,_,rfl⟩; exact ⟨y,rfl⟩

lemma logY_le (P : Q.Principal) (r : Report g T) (e v) :
    P.logY r e v ≤ (P.y e Q.cold).room v := by
  rintro _ ⟨y,_,rfl⟩; exact ⟨y,rfl⟩

/-- A reflected column need only have image in the daytime rooms. -/
abbrev reflection (P : Q.Principal) (x) := pile (P.vx x Q.day).room

namespace Complete
variable (c : P.Complete g k) {r : Report g T}
include c

lemma to_day (r : Report g T) (x) :
    pile (P.log r x) ≤ P.reflection x :=
  pile_mono fun v => (P.log_le r x v).trans
    (c.widen (Site.vertex x) .c Q.cold_here
      (Q.day_here g.infinity) Q.day_le_cold v).le_room


lemma vm_le (b : r.Works) (x) :
    pile (P.vm x Q.cold).room ≤ pile (P.log r x) := by
  apply pile_mono
  rintro v _ ⟨y,rfl⟩
  exact ⟨Q.restored v x y,b.read v x ⟨y,rfl⟩, c.restore x Q.cold_here v y⟩

lemma eq_vm (b : r.Works) (s : r.Strict) (air : ClearAway g) (x) :
    pile (P.log r x) = pile (P.vm x Q.cold).room := by
  refine le_antisymm (pile_mono ?_) (c.vm_le b x)
  rintro v _ ⟨y,h,rfl⟩
  obtain ⟨z,rfl⟩ := s.restored air v x h
  exact ⟨z,(c.restore x Q.cold_here v z).symm⟩

variable {w h}

lemma cover (b : r.Works) (d : Q.Dummy w) (a : Q.Hot w h)
    (x : ↥Q.J) (y : P.ob (.vertex x)) :
    ∃ z, (P.vm x (Q.wide w h)).tag g.night z - y ∈ pile (P.log r x) := by
  have v := Site.vertex (Q := Q) x
  obtain ⟨z,hz⟩ := (c.box v .a d h).reach
    (c.rich v .a (Q.hot_here g.infinity) (a.hot.vm x))
    (c.rich v .a (Q.stake_here d.mem) (a.stake.vm x)) y
  exact ⟨z,c.vm_le b x hz⟩


lemma splits_day (d : Q.Dummy w) (x : ↥Q.J) (z)
    (hz : (P.vm x (Q.wide w h)).tag g.night z ∈ P.reflection x) :
    ∃ y z', ((Q.vx x).up Q.wide_le_hot).Γ.L p y +
      ((Q.vx x).up Q.wide_le_sunStake).Γ.L p z' =
        (Q.restore x (Q.wide w h)).Γ.L p z := by
  rw [← c.tagRestore x (Q.wide_here g.infinity d.mem)] at hz
  exact ((c.day_box (Site.vertex x) .c d h).splits _).mp hz

lemma splits_vm (b : r.Works) (s : r.Strict) (air : ClearAway g)
    (d : Q.Dummy w) (x : ↥Q.J) (z) :
    (P.vm x (Q.wide w h)).tag g.night z ∈ pile (P.log r x) ↔
    ∃ y z', ((Q.vm x).up Q.wide_le_hot).Γ.L p y +
      ((Q.vm x).up Q.wide_le_stake).Γ.L p z' = z := by
  rw [c.eq_vm b s air]
  exact (c.box (Site.vertex x) .a d h).splits _

end Complete
end Principal
end Bench


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
