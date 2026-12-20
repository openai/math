module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Gate
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Compact
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Here]

/-- Missed arrival length. -/
def miss (D : Drum W) (V : Thread W) (w s : ℝ) (B : Box) (d : ℝ)
    (X : W.G.Back.Cut) : ℝ :=
  W.bmass.gap (D.arrival d B (V B) w s) (D.v.bar d (D.T w) X)

def listen (D : Drum W) (V : Thread W) (w s : ℝ) : Filter W.G.Back.Cut :=
  𝓟 {X | W.Regular (D.T w) X}
    ⊓ comap (W.cost (D.T w)) (𝓝 0)
    ⊓ (⨅ B, ⨅ d, ⨅ (_ : 0 ≤ d), comap (D.miss V w s B d) (𝓝 0))

variable {D : Drum W} {V : Thread W} {w s : ℝ}
  {X Y : W.G.Back.Cut}

lemma tendsto_listen {ι : Type*} {F : Filter ι} {f : ι → W.G.Back.Cut} :
    Tendsto f F (D.listen V w s) ↔
      (∀ᶠ i in F, W.Regular (D.T w) (f i)) ∧
      Tendsto (fun i => W.cost (D.T w) (f i)) F (𝓝 0) ∧
      ∀ B d, 0 ≤ d → Tendsto (fun i => D.miss V w s B d (f i)) F (𝓝 0) := by
  simp [listen, tendsto_inf, tendsto_iInf, tendsto_comap_iff, tendsto_principal, and_assoc,
    Function.comp_def]

lemma Receiver.to_listen (x : D.Receiver V w s X) :
    pure X ≤ D.listen V w s := by
  rw [←tendsto_id', tendsto_listen]
  refine ⟨eventually_pure.mpr x.free.toRegular, ?_, fun B d hd => ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_pure.mpr x.free.cost.symm)
  · exact tendsto_const_nhds.congr' (eventually_pure.mpr
      (W.bmass.gap_of_le (x.receives B d hd)).symm)

variable [BackAPI] [BackLocal]

lemma Receiver.inf (x : D.Receiver V w s X) (y : D.Receiver V w s Y) :
    D.Receiver V w s (X ⊓ Y) :=
  ⟨x.free.inf y.free, fun B d hd => by
    rw [x.free.bar_inf y.free D.v hd]
    exact le_inf (x.receives B d hd) (y.receives B d hd)⟩

namespace Good

variable (h : D.Good)
include h

omit [BackLocal] in
lemma receiver_full (V w s) :
    D.Receiver V w s (W.H (D.T w)).full :=
  ⟨(h.neutral _).free_full, fun B d hd => by
    rw [D.v.bar_full hd (h.bundle_T _)]
    exact h.arrival_le ..⟩

lemma miss_nonneg {B d} (hd : 0 ≤ d) : 0 ≤ D.miss V w s B d X :=
  (D.v.strict_bred hd _).gap_nonneg (h.arrival_le ..) _

private lemma limit_receiver (G : Filter W.G.Back.Cut) [G.NeBot]
    (l : G ≤ D.listen V w s) (t : G ≤ 𝓝 X) : D.Receiver V w s X := by
  have tx := tendsto_id'.mpr t
  obtain ⟨reg,c,m⟩ := tendsto_listen.mp (tendsto_id'.mpr l)
  obtain ⟨rx,cx⟩ := (h.bundle_T _).closed_cost.mem_of_tendsto
    (tx.prodMk_nhds c) (reg.mono fun _ y => ⟨y, le_rfl⟩)
  refine ⟨rx.free (h.neutral _) cx, fun B d hd => ?_⟩
  have td := ((tx.dist (tendsto_const_nhds (x := X))).const_mul d)
  have hil : D.miss V w s B d X ≤ 0 := by
    rw [show (0:ℝ) = 0 + d * dist X X by simp]
    refine ge_of_tendsto ((m B d hd).add td) (reg.mono fun Y ry => ?_)
    apply ((D.v.strict_bred hd _).gap_triangle (h.arrival_le ..)
      (V := D.v.bar d (D.T w) Y) (by wt) _).trans
    exact add_le_add le_rfl (((normal _).gap_bar_le hd ry.toBHost rx.toBHost).trans
      (mul_le_mul_of_nonneg_left (gap_le_d1 ..) hd))
  exact ((D.v.strict_bred hd _).gap_eq_zero (h.arrival_le ..)).mp
    (hil.antisymm (h.miss_nonneg hd))

private lemma miss_inf (V s B) {d} (hd : 0 ≤ d)
    (x : W.Regular (D.T w) X) (y : W.Regular (D.T w) Y) :
    D.miss V w s B d (X ⊓ Y) ≤
      (D.miss V w s B d X + D.miss V w s B d Y) + (W.cost (D.T w) X + W.cost (D.T w) Y) := by
  have st := D.v.strict_bred hd (D.T w)
  have a := h.arrival_le d B (V B) w s
  apply (st.gap_triangle a (V := D.v.bar d (D.T w) X ⊓ D.v.bar d (D.T w) Y)
    (by wt) _).trans
  refine add_le_add ?_ ((x.charge_inf y D.v hd).trans ?_)
  · simpa only [inf_idem, miss] using (st.gap_inf_le a a
      (D.v.bar d (D.T w) X) (D.v.bar d (D.T w) Y))
  · linarith [(x.inf y).cost_nonneg (h.neutral _), (x.sup y).cost_nonneg (h.neutral _)]

private lemma listen_inf (V w s) :
    Tendsto (fun p => p.1 ⊓ p.2) (D.listen V w s ×ˢ D.listen V w s) (D.listen V w s) := by
  let F := D.listen V w s
  obtain ⟨x,c,m⟩ := tendsto_listen.mp (show Tendsto Prod.fst (F ×ˢ F) F from tendsto_fst)
  obtain ⟨y,e,n⟩ := tendsto_listen.mp (show Tendsto Prod.snd (F ×ˢ F) F from tendsto_snd)
  rw [tendsto_listen]
  refine ⟨(x.and y).mono (fun _ p => p.1.inf p.2), ?_, fun B d hd => ?_⟩
  · exact squeeze_zero' ((x.and y).mono (fun _ p => (p.1.inf p.2).cost_nonneg (h.neutral _)))
      ((x.and y).mono (fun _ p => le_trans
        (le_add_of_nonneg_right ((p.1.sup p.2).cost_nonneg (h.neutral _))) (p.1.submod p.2)))
      (by simpa using c.add e)
  · exact squeeze_zero' (Eventually.of_forall fun _ => h.miss_nonneg hd)
      ((x.and y).mono (fun _ p => h.miss_inf V s B hd p.1 p.2))
      (by simpa using ((m B d hd).add (n B d hd)).add (c.add e))

lemma receiver_compact (V w s) :
    ∃ X, IsLeast {X | D.Receiver V w s X} X ∧
      ∀ r < len X, ∀ᶠ Y in D.listen V w s, r < len Y := by
  have : (D.listen V w s).NeBot :=
    NeBot.mono inferInstance (h.receiver_full V w s).to_listen
  obtain ⟨X,L,G,l,nb,t⟩ := compact_meet _ (h.listen_inf V w s)
    ((tendsto_listen.mp tendsto_id).1.mono (fun _ x => x.le))
  have x := h.limit_receiver G l t
  refine ⟨X, ⟨x, fun Y (y : D.Receiver V w s Y) => ?_⟩, L⟩
  have lo : len X ≤ len (X ⊓ Y) := le_of_not_gt fun e =>
    (eventually_pure.mp ((L _ e).filter_mono (x.inf y).to_listen)).false
  exact inf_eq_left.mp (inf_le_left.eq_or_lt.resolve_right (fun lt => lo.not_gt (strictMono_len lt)))

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
