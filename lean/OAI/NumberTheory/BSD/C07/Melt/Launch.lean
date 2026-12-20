module
public import OAI.NumberTheory.BSD.C07.Melt.Motion
public import OAI.NumberTheory.BSD.C07.Melt.Combustion
public import OAI.NumberTheory.BSD.C04.Packet.TensorSpec

import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C14.Register.BlockEmbed

/-!
Transport for trial hits (restriction, thaw, passive stability), through
the endpoint calculation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open AC ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen
open RankCircuits.EC (Geo)

variable {ι κ : Type}

theorem Plug.hot (p : Plug ι κ) (d : Dial) (x : ℚ) (i : ι) (a : ι → ℚ) :
    d.hot (p.emb i) (p.pad x a) = p.pad x (d.hot i a) := by
  funext j
  rcases p.cover j with ⟨j,rfl⟩ | rfl
  · rcases eq_or_ne j i with rfl | h
    · simp
    · simp [p.emb.injective.ne h, h]
  · simp [(p.ne i).symm]

variable [RFClosed] {S : ArithSys} {E : Geo} [Finite ι] [Finite κ]
  {T : Thermos S E ι} {U : Thermos S E κ} {m : PktMode} {c K : ℝ}
  {a : ι → ℚ}

namespace Thermos.Valid
variable (d : Dial)

theorem motion_res (h : T.Valid m c K) (ha : ∀ i, 0 < a i)
    (i : ι) {B C : Box} (r : C ≤ B) (w : ℝ) :
    (T.lens d i a B w).Motion (T.lens d i a C w) ((T.X a).res r w) where
  sub := r
  box _ hb := ((T.pre a).toRLaw.res_slotCut r hb w).le
  pkt := ((h.axes ha).res r w i).le
  mark := ⟨_, fun s => (T.mark i s a _).natural_res r w⟩

theorem motion_srad (h : T.Valid m c K) (ha : ∀ i, 0 < a i)
    (i : ι) (B p) {u w : ℝ} (r : u ≤ w) :
    (T.lens d i a B u).Motion (T.lens d i a B w) ((T.X a).srad B p r) where
  sub := le_rfl
  box _ hb := ((T.pre a).srad_slotCut hb p r).le
  pkt := ((h.axes ha).rad B p r i).le
  mark := ⟨_, fun s => (T.mark i s a _).natural_srad B p r⟩

end Thermos.Valid

variable {d : Dial} {l : Lens T d} {l' : Lens U d} {N : S.A.Bundle}

theorem Ice.Valid.slip {p : Plug ι κ} {x : ℚ} {ice : Ice T U p x N}
    (h : ice.Valid) (d : Dial) (ha : ∀ i, 0 < a i) (i B w) :
    (T.lens d i a B w).Slip (U.lens d (p.emb i) (p.pad x a) B w)
      ((ice.iso a).slot B w) where
  eq := rfl
  box _ hb := Point.hoist_slotCut (ice.iso a) hb w
  pkt := h.pkt ha B w i
  mark := by
    dsimp only [Lens.hot, Lens.mark, Thermos.lens]
    rw [p.hot]
    refine ⟨(ice.iso _).slot B w, fun s => ?_⟩
    exact congrArg (fun f => BDiag.Hom.slot f B w) (h.mark ha (d.hot_pos i ha) i s)

namespace Lens

variable (R : Recipe S E d)

theorem spark_eq (k) :
    l.spark R k = ⨆ α, (l.burst R k α).fiber.drange := rfl

theorem Slip.spark {j : l.Y ≅ᵦ l'.Y ⊗ᵦ N} (h : l.Slip l' j) (k) :
    S.A.genPoint.hoist (thread j R.fuel) (l'.spark R k) = l.spark R k := by
  obtain ⟨u,hu⟩ := h.mark
  rw [spark_eq, spark_eq, (Point.hoist_embed ..).map_iSup]
  refine iSup_congr fun α => ?_
  have z := S.A.genPoint.hoist_drange _ _ (burst_thread R hu k α)
  exact z

theorem Motion.spark {f : l.Y ⟶ᵦ l'.Y} (h : l.Motion l' f) (k) :
    (f ⊗ₕᵦ R.fuel.id).fiber.dmap (l'.spark R k) ≤ l.spark R k := by
  obtain ⟨u,hu⟩ := h.mark
  rw [spark_eq, spark_eq, (f ⊗ₕᵦ R.fuel.id).fiber.dgc.l_iSup]
  refine iSup_mono fun α => ?_
  rw [← Hom.dmap_top, ← Hom.comp_dmap, ← Bundle.Hom.comp_fiber,
    burst_nat R hu, Bundle.Hom.comp_fiber, Hom.comp_dmap]
  exact Hom.dmap_le_drange ..

end Lens

namespace Thermos.Valid

variable (h : T.Valid m c K)

abbrev panel (ha : ∀ i, 0 < a i) (B w i) :=
  (h.axes ha).panel B w i

variable [LocalPanel.TensorAPI]

abbrev vault (ha : ∀ i, 0 < a i) (B w i) (Z : S.A.Bundle) :=
  (((h.axes ha).law B w i).left Z).panel

theorem stable_vault (ha : ∀ i, 0 < a i) {B w i} {x : (T.Y a B w).DCut}
    (hx : (h.panel ha B w i).Stable x) (Z : S.A.Bundle) (z : Z.DCut) :
    (h.vault ha B w i Z).Stable (S.A.genPoint.dbox _ _ x z) :=
  ((h.axes ha).law ..).left_stable Z hx z

end Thermos.Valid

omit [RFClosed] in
private theorem dmap_add_le {A : AC} {X Y : A.Bundle} {x : X.DCut} {y : Y.DCut}
    {f g : X ⟶ᵦ Y} (hf : f.fiber.dmap y ≤ x) (hg : g.fiber.dmap y ≤ x) :
    (f + g).fiber.dmap y ≤ x := by
  rw [Bundle.Hom.add_fiber]
  rw [Hom.dmap_le_iff_le_dcomap] at *
  exact Hom.add_map_le hf hg

variable [LocalPanel.TensorAPI]

namespace Lens

variable (h : T.Valid m c K) (R : Recipe S E d) (ha : ∀ i, 0 < l.a i)

abbrev vault (j : ι) :=
  h.vault ha l.B l.w j R.fuel

abbrev hotVault (j : ι) (k) :=
  h.vault (d.hot_pos l.i ha) l.B l.w j (R.flask k)

variable {j : ι}

private theorem intertwine_burst (hj : j ≠ l.i) (k α) :
    (l.vault h R ha j).Intertwine (l.hotVault h R ha j k) (l.burst R k α).fiber where
  width := congrArg (fun q : ℚ => (q : ℝ)) (d.hot_of_ne hj l.a).symm
  le g r := by
    refine burst_induction l R k
      (fun f => f.fiber.dmap ((l.hotVault h R ha j k).pkt g r) ≤ (l.vault h R ha j).pkt g r)
      ?_ (fun _ _ => dmap_add_le) ?_ α
    · simp [Hom.dmap]
    · intro s f
      have H : (l.mark s).fiber.dmap
            (T.pktCut (d.hot l.i l.a) l.B l.w j g r) ≤
          T.pktCut l.a l.B l.w j g r :=
        Hom.dmap_le_iff_le_dcomap.mpr
          ((h.marks.mark l.i).respects _ _ _ _ _ (.axis j) g r)
      exact Point.dmap_dbox_le H le_top

theorem stable_spark (hj : j ≠ l.i) (k) :
    (l.vault h R ha j).Stable (l.spark R k) := by
  rw [spark_eq]
  exact .iSup fun α => (intertwine_burst h R ha hj k α).stable_drange

end Lens

theorem Ice.Valid.passive {p : Plug ι κ} {x : ℚ} {ice : Ice T U p x N}
    {m' : PktMode} {c' K' : ℝ}
    (h : ice.Valid) (ht : T.Valid m c K) (hu : U.Valid m' c' K')
    (ha : ∀ i, 0 < a i) (hx : 0 < x)
    {B : Box} {w : ℝ} {i : ι} {z : (U.Y (p.pad x a) B w ⊗ᵦ N).DCut}
    (hz : (hu.vault (p.pos hx ha) B w (p.emb i) N).Stable z) :
    (ht.panel ha B w i).Stable (S.A.genPoint.tug ((ice.iso a).slot B w) z) := by
  have H : (ht.panel ha B w i).Intertwine (hu.vault (p.pos hx ha) B w (p.emb i) N)
      ((ice.iso a).slot B w).hom.fiber :=
    ⟨congrArg (fun q : ℚ => (q : ℝ)) (p.pad_emb x a i).symm, fun g r => (h.pkt ha B w i g r).le⟩
  exact H.stable_dmap hz

end OAI.NumberTheory.BSD.C07.Trial
