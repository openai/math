module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Turn
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointPull
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.UL

/-!
# Producing single rotations

Start with a joint extension into our test. Exposed grid: where we
compare and run naturality (sufficient for extending to all widths).
On this grid, the width must decompose with a positive entry at the
active axis; or, for our argument, the swing condition suffices.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

open OAI.NumberTheory.HeckeWeil.AR

namespace Gear
variable {T : Tower} {C : Sheet} {r : Recipe} [C.Length] [C.Tensor] [C.Linear KB]

structure Seed (g : Gear T C r) (D : Set (HMat ℕ)) (F H : Pen T C) : Prop
    extends g.Valid where
  grid : Grid F.supp D
  nonempty : D.Nonempty
  subset : D ⊆ F.dom
  old : F.Fine
  ext : H.Fine
  joint : H.Joint F g.test
  swing {d} : d ∈ D → r.Swing d
  axis : r.x ∈ F.supp

namespace Seed
variable {g : Gear T C r} {D : Set (HMat ℕ)} {F H : Pen T C}
  (h : g.Seed D F H) {d : HMat ℕ}
include h

theorem sends : Set.MapsTo r.send (F.supp : Set ℕ) (H.supp : Set ℕ) :=
  r.sends (h.joint.supp ▸ Finset.subset_union_left)
    (by simp [h.joint.supp,h.supp])

variable [T.Laws] [Laws] [C.Rectangle] [C.ProductLength] [C.Ranked] [C.Biexact]

private theorem eventually_exists (hd : d ∈ D) :
    ∀ᶠ n in atTop, ∃ a, Comparison (r.slot (r.stake d) n) d (F.obj d) H
      (g.part (r.stake d) n) (g.P n) g.U (g.embed (r.stake d) n) a := by
  have hs : ∀ᶠ n in atTop, (r.slot (r.stake d) n).Good :=
    Slot.good _ (h.swing hd).pos
  have hm := h.subset hd
  filter_upwards [hs, r.geo.old_mem h.old.domain h.axis hm (r.stake d)]
    with n hn ho
  exact Comparison.exists_of_pair (h.pair h.old h.ext h.joint h.axis _ _) hn ho
    (h.joint.mem hm (h.mem hn)) (h.joint.obj hm (h.mem hn)) (h.emb hn)

theorem eventually_mem (hd : d ∈ D) :
    ∀ᶠ n in atTop, d ∈ (g.swing F.supp H n).dom := by
  filter_upwards [h.eventually_exists hd] with n hn
  obtain ⟨a,ha⟩ := hn
  rw [mem_swing, ← (h.swing hd).hi]
  exact ⟨h.grid.width hd, ha.hi⟩

theorem eventually_fine [C.Compatible KB] :
    ∀ᶠ n in atTop, (g.swing F.supp H n).Fine := by
  obtain ⟨d,hd⟩ := h.nonempty
  filter_upwards [h.eventually_mem hd] with n hn
  exact g.fine_swing h.ext h.sends n ⟨d,hn⟩

theorem tendsto_rk (hd : d ∈ D) : Tendsto
    (fun n => ((g.swing F.supp H n).obj d).rk) atTop (𝓝 (F.obj d * g.U).rk) := by
  have hm := h.subset hd
  have ht : Tendsto (fun n => (F.obj (r.geo.old d (r.stake d) n)).rk)
      atTop (𝓝 (F.obj d).rk) :=
    (h.old.ex.tendsto_len_ray (ℓ := Length.loc C) (fun _ _ => trivial)
      (LinkRay.axis_width h.axis).on (.axis _) hm).comp (by
        simpa using (Geo.debit_tendsto (r.stake d)).neg)
  rw [Ob.rk_mul, h.unit]
  apply (ht.mul (Geo.ratio_tendsto (r.stake d))).congr'
  filter_upwards [h.eventually_exists hd,
    r.geo.old_mem h.old.domain h.axis hm (r.stake d)] with n hn ho
  obtain ⟨_,ha⟩ := hn
  rw [swing_obj, ← (h.swing hd).hi, ha.good.hi_ray, Ob.rk_mul, h.normalize,
    ← mul_assoc, mul_comm _ (Geo.fee _ _ : ℝ)]
  exact congrArg (· * Geo.normalize n)
    ((h.pair h.old h.ext h.joint h.axis (r.stake d) n).len ho
      (Geo.fee_pos ha.good.pos _)).symm

variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
include hu

theorem fit : ULFits u (g.swing F.supp H) D :=
  ⟨fun hd => (h.eventually_mem hd).filter_mono hu,
   fun hd => .of_tendsto ((h.tendsto_rk hd).mono_left hu)⟩

variable [UPTheory]

private theorem iso (hd : d ∈ D) {a : ℕ → C.Arr} (ha : ∀ᶠ n in u,
    Comparison (r.slot (r.stake d) n) d (F.obj d) H (g.part (r.stake d) n)
      (g.P n) g.U (g.embed (r.stake d) n) (a n)) :
    (UP.arr u a :ₒ UP.ob u (fun n => (g.swing F.supp H n).obj d) ⟶
      UP.ob u (fun _ => F.obj d * g.U)) ∧ (UP.arr u a).Iso := by
  have hon : ∀ᶠ n in u, a n :ₒ (g.swing F.supp H n).obj d ⟶ F.obj d * g.U := by
    filter_upwards [ha] with n hn
    rw [swing_obj, ← (h.swing hd).hi]
    exact hn.on
  have fs := (h.fit hu).obj hd
  have ft := UP.Fits.const u (F.obj d * g.U)
  have fa := UP.FitsArr.of_on fs ft hon
  have hk : Tendsto (fun n => len (a n).ker) u (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => Cut.len_nonneg _)
      ?_ (((h.tendsto_rk hd).div_atTop
        (tendsto_natCast_atTop_atTop.comp (Slot.count_tendsto r.geo (h.swing hd).pos))).mono_left hu)
    filter_upwards [ha, hon] with n hn he
    exact le_trans (hn.ker_le h.ext.lex) (by rw [he.src]; exact le_rfl)
  have ho := UP.arr_on hon
  refine ⟨ho, Arr.Mono.iso_of_le ?_ ?_⟩
  · rw [Arr.Mono, ← UP.cut_ker fa, ← Cut.len_eq_zero]
    exact tendsto_nhds_unique (UP.cut_len fa.ker) hk
  · rw [ho.tgt, ho.src,
      tendsto_nhds_unique (UP.ob_rk fs) ((h.tendsto_rk hd).mono_left hu),
      tendsto_nhds_unique (UP.ob_rk ft) tendsto_const_nhds]

variable [C.Compatible KB] [C.Ab]

/-- Produce a new full pencil and comparison.
If D is already a domain, we control objects even outside D
(convenient for the all-inputs endpoint type). -/
theorem exists_turn :
    ∃ G : Pen T (UP u (fun _ => C)), G.Fine ∧ G.supp = F.supp ∧
      G.dom = hull F.supp D ∧
      (hull F.supp D = D → ∀ d,
        G.obj d = (UP.diag u C).ob (F.obj d * g.U)) ∧
      ∃ a, g.Turn D F H G a := by
  classical
  -- UL of swings on the hull.
  let J := ul u (g.swing F.supp H) F.supp (hull F.supp D)
  have hsub : D ⊆ J.dom := h.grid.subset_hull
  have hj : J.Fine := by
    have he := h.eventually_fine.filter_mono hu
    have hf := (h.fit hu).hull (h.grid.cofinal h.nonempty)
      (he.mono fun _ hn => hn.ex) (.of_forall fun _ => rfl)
    exact ⟨hf.ex h.grid.hull (he.mono fun _ hn => hn.ex),
      hf.linear (he.mono fun _ hn => hn.linear), h.nonempty.mono hsub⟩
  -- Comparisons.
  let a d n := Classical.epsilon
    (Comparison (r.slot (r.stake d) n) d (F.obj d) H (g.part (r.stake d) n)
      (g.P n) g.U (g.embed (r.stake d) n))
  have ha {d} (hd : d ∈ D) : ∀ᶠ n in u,
      Comparison (r.slot (r.stake d) n) d (F.obj d) H (g.part (r.stake d) n)
        (g.P n) g.U (g.embed (r.stake d) n) (a d n) :=
    ((h.eventually_exists hd).filter_mono hu).mono fun _ hn => Classical.epsilon_spec hn
  -- Relabel.
  let X d := if d ∈ J.dom \ D then J.obj d else (UP.diag u C).ob (F.obj d * g.U)
  let b d := if d ∈ D then UP.arr u (a d) else (J.obj d).id
  let G := J.relabelTo X b
  have hb d (hd : d ∈ J.dom) : (b d :ₒ J.obj d ⟶ X d) ∧ (b d).Iso := by
    by_cases hm : d ∈ D
    · simp only [b,X,hm,Set.mem_sdiff,not_true_eq_false,and_false,↓reduceIte]
      exact h.iso hu hm (ha hm)
    · simp [b,X,hm,hd]
  have hi : J.IsoOn G b J.dom := isoOn_relabelTo _
    (fun d hd => (hb d hd).1) (fun d hd => (hb d hd).2)
  have hj' : G.IsoOn J (fun d => (b d).inv) G.dom := hi.inv
  refine ⟨G, ⟨hj'.ex_congr hj.ex rfl rfl, hj'.linear hj.linear (fun _ => id), hj.nonempty⟩,
    rfl, rfl, ?_, a, h.swing, h.joint.vary_over h.subset, ha, h.fit hu, ?_⟩
  · intro he d
    change X d = _
    simp [X, show J.dom = D from he]
  · have hi' : J.IsoOn G (fun d => UP.arr u (a d)) D :=
      (hi.mono hsub).congr (fun d hd => ite_eq_left hd)
    exact { on := hi'.on, natural := hi'.natural, isIso := hi'.isIso }

end Seed
end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
