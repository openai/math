module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Transpose
public import OAI.NumberTheory.Langlands.Profile.ShadowCover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
public import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Series of thin braids for a contact test: carriers

`Carrier` is the predicate on our approximating sequences. We set
up their properties leading to an ideal with tracking bounds at *one* test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Profile ArithmeticIntersections Arith Tape.Label _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G}
  {L : ℝ} {t : Tape P L} {l : t.Label G}
  {b d : Profile G}

namespace ArithmeticIntersections.Tape.Label

/-- Here `b` is in the same orientation as the braid. -/
structure Stamp (l : t.Label G) (w : ℝ) (b A B : Profile G) : Prop where
  ok : l.BraidOK w 0 A B
  positive : 0 < A.mass
  cover : B.Covers (grow A.shadow b.shadow)
  smoothA : IsGroupTest A.toFun
  smoothB : IsGroupTest B.toFun
  separated : Disjoint (tsupport A) (tsupport B)

abbrev seriesRep (l : t.Label G) (w : ℝ) (A B : ℕ → Profile G) (n : ℕ) :=
  l.braidReplica w 0 (A n) (B n)
structure Carrier (l : t.Label G) (m : PrimeMotion P G) (b : Profile G)
    (w : ℝ) (A B : ℕ → Profile G) : Prop where
  stamp (n) : Stamp l w b (A n) (B n)
  shrinks : ShrinksTo (fun n => upper (A n) (B n)) atTop b.shadow
  mass : Tendsto (fun n => (l.seriesRep w A B n).mass) atTop
    (𝓝 (∫ z, b z ∂m.intensity))
  focus : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (l.seriesRep w A B n).target.Focused w ε

def Twins (l : t.Label G) (m : PrimeMotion P G) :=
  ∀ ⦃b d : Profile G⦄, b.ContactTest → d.ContactTest →
    ∃ w A B D, l.Carrier m b w A B ∧ l.Carrier m d w A D ∧
      ∀ n, l.BraidOK w 0 (A n) (B n + D n) ∧
        (B n + D n).Covers (grow (A n).shadow (b+d).shadow)

lemma Twins.single (tws : l.Twins m) (hb : b.ContactTest) :
    ∃ w A B, l.Carrier m b w A B := by
  obtain ⟨w,A,B,_,h,_⟩ := tws hb hb
  exact ⟨w,A,B,h⟩

lemma Carrier.marker {w A B} (q : l.Carrier m b w A B)
    (hd : d.ContactTest) (dc : d.Covers b.shadow) :
    ∀ᶠ n in atTop, d.Covers (upper (A n) (B n)) :=
  q.shrinks.covers hd.continuous.lowerSemicontinuous dc
lemma Mechanic.good_rep [LengthComplete R.G] (g : l.Mechanic)
    {w H A B} (ok : l.BraidOK w H A B) (pos : 0 < A.mass) :
    (l.braidReplica w H A B).Good :=
  ⟨(g.rank ok).symm ▸ mul_pos g.slots.valid.mult_pos pos, g.torsion ok⟩

lemma Mechanic.braid_below (g : l.Mechanic)
    {w A B} (ok : l.BraidOK w 0 A B) (f : Replica R) :
    (l.braidReplica w 0 A B).Below f ↔ (l.markReplica w A B).Below f := by
  have hm := g.markMatch ok
  exact (Replica.change_target (f := l.braidReplica w 0 A B)
    (g := l.markReplica w A B) hm.1.iso hm.2 f).1

end ArithmeticIntersections.Tape.Label

namespace Profile
open Set

private theorem reverse (A B : Profile G) :
    reflect '' upper A B = upper B A := by
  rw [upper, upper, reflect_grow, ← shadow_adjoint, ← shadow_adjoint, adjoint_adjoint]

private theorem under {A B : Profile G} (h : b.Covers (upper A B)) :
    upper B A ⊆ b.adjoint.shadow := by
  rw [shadow_adjoint, ← reverse]
  apply image_mono
  exact fun p hp => subset_closure (s := b.subgraph)
    ⟨lt_of_le_of_lt ((isRoof_upper ..).nonneg hp) (h p hp),
      (isRoof_upper ..).nonneg hp, (h p hp).le⟩

end Profile

namespace ArithmeticIntersections.PrimeMotion

structure Foundry (m : PrimeMotion P G) : Prop where
  speaks : ∃ L, ∃ t : Tape P L, ∃ l : t.Label G, l.Speaks m
  mechanics {L : ℝ} {t : Tape P L} {l : t.Label G} : l.Speaks m → l.Mechanic
  twins {L : ℝ} {t : Tape P L} {l : t.Label G} : l.Speaks m → l.Twins m
  transposes {L M : ℝ} {t : Tape P L} {l : t.Label G} {v : Tape P M} {k : v.Label G} :
    l.Speaks m → k.Speaks m → l.Transposes k
  finite : FiniteOffOne m.intensity
  reflect (b : Profile G) : b.ContactTest →
    ∫ z, b.adjoint z ∂m.intensity = ∫ z, b z ∂m.intensity
structure Forged (m : PrimeMotion P G) (l : t.Label G)
    (b : Profile G) (I : R.Ideal) : Prop where
  mass : I.mass = ∫ z, b z ∂m.intensity
  filling :
    ∃ w A B, l.Carrier m b.adjoint w A B ∧
      (∀ f : Replica R, (∀ᶠ n in atTop, f.Below (l.seriesRep w A B n)) → f.Below I.replica) ∧
      (∀ f : Replica R, (∀ᶠ n in atTop, (l.seriesRep w A B n).Below f) → I.replica.Below f)

variable (g : m.Foundry) (hl : l.Speaks m)
  {M : ℝ} {v : Tape P M} {k : v.Label G} {I : R.Ideal}
include g hl

private theorem erode_rep {w A B} (q : l.Carrier m b.adjoint w A B)
    (hk : k.Speaks m) {u X Y} (hx : k.StageOK u X) (hy : k.RegularLsc Y)
    (hc : Y.Covers (grow X.shadow b.shadow)) :
    ∀ᶠ n in atTop, (k.markReplica u X Y).Below (l.seriesRep w A B n) := by
  have sh := q.shrinks.image continuous_reflect
  simp only [reverse, ← shadow_adjoint, adjoint_adjoint] at sh
  filter_upwards [((ShrinksTo.const _ _).grow sh X.isRoof_shadow.compact
    b.isRoof_shadow.compact).covers hy.lsc hc] with n hn
  exact g.transposes hl hk (q.stamp n).ok hx hy hn
theorem Foundry.forge [LengthComplete R.G] (fills : R.FillsReplicas)
    (hb : b.ContactTest) : ∃ I, m.Forged l b I := by
  obtain ⟨w,A,B,q⟩ := (g.twins hl).single hb.adjoint
  have mech := g.mechanics hl
  have good (n) : (l.seriesRep w A B n).Good :=
    mech.good_rep (q.stamp n).ok (q.stamp n).positive
  have mass := q.mass
  rw [g.reflect b hb] at mass
  obtain ⟨I,hI,lo,hi⟩ := fills _ _ _ (Eventually.of_forall good) mass q.focus (by
    intro ε hε
    obtain ⟨u,X,Y,q'⟩ := (g.twins hl).single hb
    obtain ⟨n,hn⟩ := (q'.mass.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε))).exists
    have s := q'.stamp n
    refine ⟨l.seriesRep u X Y n, mech.good_rep s.ok s.positive, hn, ?_⟩
    filter_upwards [erode_rep g hl q hl s.ok.single s.ok.right s.cover] with i hi
    exact (mech.braid_below s.ok _).mpr hi)
  exact ⟨I,hI,_,_,_,q,lo,hi⟩
theorem Forged.erode (fg : m.Forged l b I)
    (hk : k.Speaks m) {u X Y} (hx : k.StageOK u X) (hy : k.RegularLsc Y)
    (hc : Y.Covers (grow X.shadow b.shadow)) :
    (k.markReplica u X Y).Below I.replica := by
  obtain ⟨_,_,_,q,lo,-⟩ := fg.filling
  exact lo _ (erode_rep g hl q hk hx hy hc)

theorem Forged.cap (fg : m.Forged l b I)
    (hk : k.Speaks m) {u H X Y} (ok : k.BraidOK u H X Y)
    (hc : b.Covers (upper X Y)) :
    I.replica.Below (k.braidReplica u H X Y) := by
  obtain ⟨_,_,_,q,-,hi⟩ := fg.filling
  refine hi _ (Eventually.of_forall fun n => ?_)
  have s := q.stamp n
  exact ((g.mechanics hl).braid_below s.ok _).mpr <|
    g.transposes hk hl ok s.ok.single s.ok.right (fun p hp =>
      s.cover p (grow_mono Set.Subset.rfl (under hc) hp))

end ArithmeticIntersections.PrimeMotion
end OAI.NumberTheory.Langlands
