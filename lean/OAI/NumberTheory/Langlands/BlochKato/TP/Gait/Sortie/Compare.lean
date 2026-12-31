module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Deflected
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Discrepancy
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Box.Double
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Spans

/-!
# Comparing transported butterflies; the diagram argument
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo

open REC Fabric.Op

variable {R J : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {L : Set D}
    {x a b z x' a' b' z' : D}
    {S : Box x a b z} (T : Box x' a' b' z')
    {c : (F.slot L x).H 1} {w : F.slot L z}

private lemma raise (k : S.Flies c w)
    (hx : x ≤ x') (ha : a ≤ a') (hb : b ≤ b') (hz : z ≤ z') :
    T.Flies ((F.up L hx).H 1 c) ((F.up L hz).f w) := by
  exact Cross.Butterfly.map k _ (F.up L hx) (F.up L ha) (F.up L hb) (F.up L hz)
    (by simp [Box.cross, F.up_up]) (by simp [Box.cross, F.up_up])
    (by simp [Box.cross, F.up_up]) (by simp [Box.cross, F.up_up])

/-- Like `Wing.Box.Flies.double`, with the freedom to change price on each corner. -/
private lemma change_price {px pa pb pz : D}
    {fx : Mat F J L px} {fa : Mat F J L pa} {fb : Mat F J L pb} {fz : Mat F J L pz}
    {C : AddSubmonoid D} (strong : Strong C F L)
    (sx : Same C fz fx) (sa : Same C fz fa) (sb : Same C fz fb)
    (i j : J) (k : S.Flies c w)
    (hx : x + px ≤ x') (ha : a + pa ≤ a') (hb : b + pb ≤ b') (hz : z + pz ≤ z') :
    T.Flies (((fx i j).map hx).H 1 c) (((fz i j).map hz).f w) := by
  apply Cross.Butterfly.map k _ _ ((fa i j).map ha) ((fb i j).map hb)
  all_goals
    intro v
    simp only [Box.cross, Fabric.Op.pre_apply, Fabric.Op.post_apply]
  · exact Box.same_apply strong (sa.symm.trans sx) i j _ _ _
  · exact Box.same_apply strong (sb.symm.trans sx) i j _ _ _
  · exact Box.same_apply strong sa i j _ _ _
  · exact Box.same_apply strong sb i j _ _ _

private lemma finish (pos : F.Pos) (van : (F.slot L a).Van 0)
    (k : S.Flies 0 w) :
    Deflected S.bz S.bz w := by
  obtain ⟨u, hu, v, hv, e⟩ := Cross.zero_iff_floats.mp k
  have h : u = 0 := congrArg Subtype.val ((pos.slot L a).cycle_zero van ⟨u, hu⟩)
  refine ⟨0, Submodule.zero_mem _, v, hv, ?_⟩
  rw [e, h, map_zero, map_zero]
  rfl

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {I : Batch} [Fintype J]
    {F : Fabric R (HD I K)} {L : Set (HD I K)}

/--
Two pairings in a common square: one raises, one travels
(with four potentially different prices). For the bottom it
suffices to have the `Span` after raising the x-class.
The discrepancy at the top then only comes from corner `b`.
-/
theorem deflect {v a b z vx ax zx vy ay zy p : HD I K}
    (pos : F.Pos) (van : (F.slot L a).Van 0) (strong : Strong pureFees F L)
    (square : Box v a b z) {f : Mat F J L p}
    (xv : vx ≤ v) (xa : ax ≤ a) (xb : zx - (ax - vx) ≤ b) (xz : zx ≤ z)
    (yv : Ready F L p v vy) (ya : Ready F L p a ay) (yb : Ready F L p b (zy - (ay - vy)))
    (yz : zy + p ≤ z)
    {x : Voice F J vx} {y : Voice F J vy} {s : J → F.W zx} {t : J → F.W zy}
    (hx : ∀ i, Pairs F vx ax zx (x i) (s i))
    (hy : ∀ i, Pairs F vy ay zy (y i) (t i))
    (span : Span f (voiceUp xv x) y) (i : J) :
    Deflected square.bz square.bz (discrepancy (f i) xz yz (s i) t) := by
  obtain ⟨_, fv, sv, payv⟩ := yv.cost f
  obtain ⟨_, _, sa, paya⟩ := ya.cost f
  obtain ⟨_, _, sb, payb⟩ := yb.cost f
  have eq : see L (voiceUp xv x) i - (mh fv 1 payv (see L y)) i = 0 :=
    sub_eq_zero.mpr (congrFun (span _ sv _).symm i)
  apply finish pos van
  rw [← eq, mh_apply, discrepancy]
  apply Cross.Butterfly.sub
  · rw [see_up]
    obtain ⟨_, k⟩ := hx i
    exact raise square (Box.Flies.restrict k (Set.empty_subset L)) xv xa xb xz
  · apply Cross.sum
    intro j _
    obtain ⟨_, k⟩ := hy j
    exact change_price square strong sv sa sb i j (Box.Flies.restrict k (Set.empty_subset L))
      payv paya payb yz

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie
