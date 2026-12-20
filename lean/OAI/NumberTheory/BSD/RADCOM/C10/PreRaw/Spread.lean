module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Live
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box

/-!
# Combining live presentations

Under a split into disjoint slot sets, horizontal objects multiply,
vertical regularity combines on rectangular cuts. Under a rename,
both are unchanged.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]
namespace Engine
variable [Pack.Theory.{1}] [Coh.ChartTheory]
variable {C C' J A : Type} [Fintype C] [Fintype C'] [Fintype J] [Fintype A]
variable {E : Engine}
open Cfg

variable {B A' : Type} [Fintype B] [Fintype A']

/-- Restricting a supported probe gives a supported probe. -/
@[expose] def SubsetAt (E : Engine) (a : A ↪ C) (b : B ↪ J) (l : C → J) : Prop :=
  ∀ ⦃c y⦄, E.At b c y → ∃ x, E.At a (c ∘ l) x

private theorem unique {U V W : E.D.C.Ob} {s : E.D.G.Slice}
    (h : E.D.chart.Sliced U s V) (k : E.D.chart.Sliced U s W) : V = W := by
  apply Coh.chart_isom_eq E.D
  have i := h.unique (Coh.chart_law _) k
  rw [h.obj] at i
  exact i

private theorem packs_unique {P Q R S : Pack E.F E.L} {s t : E.D.G.Slice}
    (h : P.Sliced s R) (k : Q.Sliced t S) {f} (i : P.Isom Q f)
    (δ : Pr.Shuttle s t f t.obj.id) : R.Same S := by
  have g := h.over k δ.hom i.graph
  have j := k.over h δ.inv i.inv.graph
  rw [Pr.inv_id] at j
  have u : t.obj = R.base := g.on.src
  rw [u] at g j
  exact Pack.Same.of_graph g j

private theorem tensor_slice {U V W Z : E.D.C.Ob} {s t : E.D.G.Slice}
    (h : E.D.chart.Sliced U s V) (k : E.D.chart.Sliced W t Z) :
    E.D.chart.Sliced (U * W) (s * t) (V * Z) :=
  let l := Coh.chart_law E.D
  (Coh.chart_monoidal E.D).sliced l l l h k

namespace Live
variable [Nonempty C] [Nonempty A] [Nonempty J] [Nonempty B]
    {p : E.P C} {a : A ↪ C} {b : B ↪ J} (h : E.Live p a)
include h

section Rename
variable (e : C ≃ J)

private theorem vis_rename_aux {u : E.D.G.Cut} (hu : u ≤ p.s.host.full) :
    E.S.Vis J p.y ((E.S.M.rename e p.y.tgt).inv.map u) ↔ E.S.Vis C p.y u := by
  have i := Ob.iso_rename E.S.M e p.y.tgt
  have l : u ≤ (E.S.M.rename e p.y.tgt).inv.src.full := by
    rw [Arr.src_inv, Ob.tgt_rename, ← h.host]
    exact hu
  constructor
  · intro hv
    have g := E.law.vis_rename e.symm hv
    rw [← Ob.inv_rename, i.inv.mono.comap_map l] at g
    exact g
  · intro hv
    rw [i.map_inv]
    exact E.law.vis_rename e hv

theorem vis_rename {u} : E.Vis (p.rename e) u ↔ E.Vis p u := by
  unfold Vis Pr.rename
  dsimp only
  rw [Slice.pull_postHost, Slice.obj_postHost, h.vis_rename_aux e]
  exact (p.s.pull_le_hi u).trans h.slice.hi_le

variable (sub : E.SubsetAt a b e)
include sub

private theorem sliced_rename {c y} (hy : E.At b c y) (t) :
    E.D.chart.Sliced (E.whole p.y c t) (p.rename e).s (E.obj p (c ∘ e) t) :=
  let ⟨_, hx⟩ := sub hy
  let i := (E.rename e p.y c t).inv (Coh.chart_law _)
  (h.obj hx t).postHost (Coh.chart_law _) i.toTight i.iso.mono

theorem rename : E.Live (p.rename e) b := by
  refine E.live_of (h.toGood.rename e) ?_ ?_ fun x =>
    (h.sliced_rename e sub (E.atH b x) 0).ok (Coh.chart_law _)
  · unfold Pr.rename; dsimp only
    rw [Slice.lo_postHost]
    exact (h.vis_rename_aux e (p.s.lo_le_hi.trans h.slice.hi_le)).mpr h.lo.visible
  · unfold Pr.rename; dsimp only
    rw [Slice.hi_postHost]
    exact (h.vis_rename_aux e h.slice.hi_le).mpr h.hi.visible

theorem obj_rename {c y} (hy : E.At b c y) (t) :
    E.obj (p.rename e) c t = E.obj p (c ∘ e) t :=
  unique ((h.rename e sub).obj hy t) (h.sliced_rename e sub hy t)

theorem pack_rename {c y} (hy : E.At b c y) (hc : ∀ i, (c i).IsH) (t) :
    (E.pack (p.rename e) c t).Same (E.pack p (c ∘ e) t) :=
  let ⟨_, hx⟩ := sub hy
  packs_unique ((h.rename e sub).pack hy hc t) (h.pack hx (fun _ => hc _) t)
    (E.packs_rename e p.y c t) (h.toGood.rename_shuttle e)

theorem reg_rename (rev : E.SubsetAt b a e.symm) {u} :
    E.Regular (p.rename e) b u ↔ E.Regular p a u := by
  have k := h.rename e sub
  constructor
  · intro hu
    refine h.regular ((h.vis_rename e).mp hu.vis) fun x => ?_
    let c : C → E.Mode := allH (pad a x)
    obtain ⟨y,hy⟩ := rev (E.atH a x)
    have hh := k.reg hy hu 0
    rw [h.obj_rename e sub hy,
        show ((c ∘ e.symm) ∘ e) = c by funext i; simp] at hh
    exact hh
  · intro hu
    refine k.regular ((h.vis_rename e).mpr hu.vis) fun y => ?_
    obtain ⟨x,hx⟩ := sub (E.atH b y)
    rw [h.obj_rename e sub (E.atH b y)]
    exact h.reg hx hu _

end Rename

theorem amp (z : E.Φ.Link) : E.Live (p.amp z) a := by
  refine E.live_of (h.toGood.amp z) ?_ ?_ ?_
  · change E.S.Vis C (p.y * z) (p.s * z.tgt.whole).lo
    rw [h.slice.lo_mul z.tgt.valid_whole]
    simpa using E.law.vis_amp z h.lo.visible
  · change E.S.Vis C (p.y * z) (p.s * z.tgt.whole).hi
    simpa [Slice.hi_mul] using E.law.vis_amp z h.hi.visible
  · intro x
    have hz := (Coh.chart_law E.D).sliced_whole (E.ext z).bundle
    rw [Coh.shell_eta, show E.D.η.ob _ = z.tgt from E.external.base z] at hz
    change E.D.chart.SliceOK (E.whole (p.y * z) _ _) _
    rw [E.whole_amp]
    exact (tensor_slice (h.obj (E.atH a x) 0) hz).ok (Coh.chart_law _)

section Mix
variable [Nonempty C'] [Nonempty A']
    {q : E.P C'} {a' : A' ↪ C'} (k : E.Live q a') (e : C ⊕ C' ≃ J)
include k

private theorem mix_lo : E.S.Vis J (p.mix q e).y (p.mix q e).s.lo := by
  unfold Pr.mix; dsimp only
  rw [Slice.lo_postHost, h.slice.lo_mul k.slice, Arr.map_sup,
    (Ob.iso_peel ..).map_inv, (Ob.iso_peel ..).map_inv]
  exact (E.law.read (Function.Embedding.refl J) _).visible_sup
    (E.law.vis_peel e h.lo.visible k.hi.visible)
    (E.law.vis_peel e h.hi.visible k.lo.visible)

theorem vis_mix {u v} (hu : E.Vis p u) (hv : E.Vis q v) :
    E.Vis (p.mix q e) (u * v) := by
  refine ⟨?_, ?_⟩
  · change u * v ≤ (p.s.obj * q.s.obj).full
    have := hu.1; have := hv.1; wt
  · have hl := h.mix_lo k e
    unfold Pr.mix at *; dsimp only at *
    rw [Slice.lo_postHost] at hl
    rw [Slice.pull_postHost, h.slice.pull_mul k.slice hu.1 hv.1, Arr.map_sup]
    refine (E.law.read (Function.Embedding.refl J) _).visible_sup ?_ hl
    rw [(Ob.iso_peel ..).map_inv]
    exact E.law.vis_peel e hu.2 hv.2

variable (l : E.SubsetAt a b (e ∘ Sum.inl)) (r : E.SubsetAt a' b (e ∘ Sum.inr))
include l r

private theorem sliced_mix {c y} (hy : E.At b c y) (t u) :
    E.D.chart.Sliced (E.whole (p.y * q.y) c (t + u)) (p.mix q e).s
      (E.obj p (c ∘ e ∘ Sum.inl) t * E.obj q (c ∘ e ∘ Sum.inr) u) :=
  let ⟨_,x⟩ := l hy
  let ⟨_,x'⟩ := r hy
  let i := (E.peel e p.y q.y c t u).inv (Coh.chart_law _)
  (tensor_slice (h.obj x t) (k.obj x' u)).postHost (Coh.chart_law _) i.toTight i.iso.mono

theorem mix : E.Live (p.mix q e) b := by
  refine E.live_of (h.toGood.mix k.toGood e) (h.mix_lo k e) ?_ ?_
  · unfold Pr.mix; dsimp only
    rw [Slice.hi_postHost, Slice.hi_mul, (Ob.iso_peel ..).map_inv]
    exact E.law.vis_peel e h.hi.visible k.hi.visible
  · intro y
    rw [← add_zero (0 : ℝ)]
    exact (h.sliced_mix k e l r (E.atH b y) 0 0).ok (Coh.chart_law _)

theorem obj_mix {c y} (hy : E.At b c y) (t u) :
    E.obj (p.mix q e) c (t + u) =
      E.obj p (c ∘ e ∘ Sum.inl) t * E.obj q (c ∘ e ∘ Sum.inr) u :=
  unique ((h.mix k e l r).obj hy _) (h.sliced_mix k e l r hy t u)

theorem pack_mix {c y} (hy : E.At b c y) (hc : ∀ i, (c i).IsH) (t u) :
    (E.pack (p.mix q e) c (t + u)).Same
      (E.pack p (c ∘ e ∘ Sum.inl) t * E.pack q (c ∘ e ∘ Sum.inr) u) :=
  let ⟨_,x⟩ := l hy
  let ⟨_,x'⟩ := r hy
  packs_unique ((h.mix k e l r).pack hy hc _)
    ((h.pack x (fun _ => hc _) t).mul (k.pack x' (fun _ => hc _) u))
    (E.packs_peel e p.y q.y c t u)
    (h.toGood.mix_shuttle k.toGood e)

theorem reg_mix {u v} (hu : E.Regular p a u) (hv : E.Regular q a' v) :
    E.Regular (p.mix q e) b (u * v) := by
  refine (h.mix k e l r).regular (h.vis_mix k e hu.vis hv.vis) fun y => ?_
  have hy := E.atH b y
  obtain ⟨_,x⟩ := l hy
  obtain ⟨_,x'⟩ := r hy
  rw [← add_zero (0 : ℝ), h.obj_mix k e l r hy]
  exact (Coh.chart_monoidal E.D).reg_mul (h.reg x hu 0) (k.reg x' hv 0)

end Mix
end Live
end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
