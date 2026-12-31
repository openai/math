module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Activation
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glass
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Focusing active stages via window displays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac
open Set

variable {R : Ac.{0}} [Tensor R] {S : WireSys R} {p : WinRead S} {d : ℝ}

namespace Glass

variable {U : R} (G : Glass p d U) (g : p.Good d)

def showMap : BoundedLatticeHom (Tint (p.pred U)) G.seg.W := G.see

include g

lemma density (x) : G.seg.density (G.showMap x) = rk x := by
  let a : p.pred U := x
  have h : gap (G.showMap x) (G.showMap ⊥) = gap ⊤ a / S.mass U := G.gaps a ⊤
  rw [map_bot, gap, inf_bot_eq, G.seg.rk_zero, sub_zero] at h
  rw [Segment.density,h, gap,top_inf_eq]
  change _ = rk (rev a)
  rw [rk_rev,tint_read_size g G.seg.pos]
  ring

lemma pure (layer : p.Layered d) (x : S.pred U) :
    G.seg.Pure (G.showMap (rev (p.sp x))) := by
  intro a ha
  have b : gap (G.showMap (rev (p.sp x))) (G.seg.bar a) =
      gap (p.mark a U) (p.sp x) / S.mass U := by
    rw [← G.mark]
    exact G.gaps ..
  rw [b, density _ g, tint_sp g G.seg.pos, rk_rev,S.rk_top,gap_eq,sup_comm,
    layer _ ha.1 ha.2,g.rk_sp,max_eq_left G.seg.pos.le]
  ring

end Glass

namespace Reel

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {z : Reel S K}
    {I C : Type} [Finite I] [Finite C] (i : I)

abbrev wing (z : Reel S K) (i : I) (r : Line z.σ (ExceptOne i) C) (p : WinRead S)
    (j : ExceptOne i) (x : S.pred (z.W (r.size j))) : (z.play i r p).L :=
  rev (put z.W p.ten (r.lane j) (p.sp x))

lemma Valid.submass (h : z.Valid) (l : Line z.σ I C)
    {X} (e : Ctx.Emb X l.ctx) : 0 < S.mass (X.eval z.W) := by
  refine eval_mass _ (fun a => ?_)
  have pos : 0 < (X.lab a).width := (e.lab a) ▸ l.pos h.pos (e a)
  exact h.mass pos

open Ctx

lemma Valid.show_split (h : z.Valid)
    (r : Line z.σ (ExceptOne i) C) (G : Glass p d (z.room r)) (g : p.Good d)
    (s : Set I) (t : Set C) :
    ∃ (L R' : Segment d) (T : L.Sewn R' G.seg), T.Stitch ∧
      (∀ k, Seed.In (insert i s) t k → G.showMap ((z.play i r p).lit k) ∈ range T.left) ∧
      (∀ k, Seed.In (insert i sᶜ) tᶜ k → G.showMap ((z.play i r p).lit k) ∈ range T.right) ∧
      (∀ j : ExceptOne i, j.val ∉ s → ∀ x, G.showMap (z.wing i r p j x) ∈ range T.right) := by
  obtain ⟨X,Y,a,b,c⟩ := r.split (Subtype.val ⁻¹' s) t
  obtain ⟨L,Q,T,st,l,u⟩ := G.splits
    (h.submass _ ((Emb.inl ..).trans a.emb))
    (h.submass _ ((Emb.inr ..).trans a.emb)) (a.coh z.W)
  refine ⟨_,_,T,st,?_,?_,?_⟩
  · intro k hk
    obtain ⟨x,e⟩ := z.play_held i r g b hk
    rw [e,put_trans,put_iso,put_left]
    exact l x
  · intro k hk
    obtain ⟨x,e⟩ := z.play_held i r g (s := sᶜ) c hk
    rw [e,put_trans,put_iso,put_right]
    exact u x
  · intro j hj x
    obtain ⟨y,e⟩ := put_sub z.W p.ten (c.lanes j hj) (p.sp x)
    rw [wing,← e,put_trans,put_iso,put_right]
    exact u y

def Valid.screen (h : z.Valid) (l : Line z.σ I C)
    (G : Glass p d (z.room (l.erase i))) (g : p.Good d)
    (a : p.Lights z.clear) (layer : p.Layered d) :
    (z.play i (l.erase i) p).Screen i d where
  S := G.seg
  map := G.showMap
  rank := G.density g
  bar t := by rw [play_mark]; exact G.mark t
  pure hx := by
    obtain ⟨_,inS,rfl⟩ := hx.script
    obtain ⟨x,_,e,_⟩ := h.passive_read l i g a inS
    rw [e]; exact G.pure g layer x
  separate s t := by
    obtain ⟨_,_,_,st,b,c,_⟩ := h.show_split i _ G g s t
    exact ⟨_,_,_,st,b,c⟩


variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Positive reading with display, and packet conditions for this reel. -/
structure Showing (z : Reel S K) (p : WinRead S) (d : ℝ) : Prop where
  good : p.Good d
  lights : p.Lights z.clear
  layer : p.Layered d
  glass : HasGlass p d
  film {c : Cartridge} (hc : 0 < c.width) (A : Light K) (ha : A.mass ≤ c.width) :
    rk (rev (z.film c A)) = A.mass / c.width
  compl {c : Cartridge} (hc : 0 < c.width) (A : Light K) (ha : A.mass ≤ c.width) (b) :
    IsCompl (p.sp (z.film c A)) (p.sp (z.rail c b A.mass))
  mono {c : Cartridge} (hc : 0 < c.width) {A F : Light K} (le : A ≤ F) (hf : F.mass ≤ c.width) :
    p.sp (z.film c F) ≤ p.sp (z.film c A)

variable (l : Line z.σ I C) (h : z.Valid) (q : z.Showing p (l.w i))
include h q

lemma Showing.focus : Nonempty ((z.play i (l.erase i) p).Focus l.w l.v i) := by
  obtain ⟨G⟩ := q.glass _ (h.room (l.erase i))
  refine ⟨⟨h.screen i l G q.good q.lights q.layer, ?_,?_,?_,?_⟩⟩
  · intro c A le
    rw [play_base]
    change rk (rev (p.sp _)) = _
    rw [tint_sp q.good (l.w.pos _),base,tint_wire _ _ (h.room _)]
    exact q.film (l.v.pos c) _ le
  · intro c A _
    rw [play_base]
    exact G.pure q.good q.layer _
  · intro c A le b
    rw [play_car _ _ _ q.good,play_rail _ _ _ q.good]
    exact rev_compl ((q.compl ((l.erase i).v.pos c) _ le b).map (put z.W p.ten ((l.erase i).car c)))
  · intro c A F le hf
    rw [play_car _ _ _ q.good,play_car _ _ _ q.good]
    exact OrderHomClass.mono (put z.W p.ten ((l.erase i).car c)) (q.mono ((l.erase i).v.pos c) le hf)

lemma Showing.free_wing (j : ExceptOne i) (x) {s t} (hj : j.val ∉ s) {y}
    (hy : (z.play i (l.erase i) p).Built s t y) :
    rk (z.wing i (l.erase i) p j x ⊓ y) = rk (z.wing i (l.erase i) p j x) * rk y := by
  obtain ⟨G⟩ := q.glass _ (h.room (l.erase i))
  let m := h.screen i l G q.good q.lights q.layer
  obtain ⟨_,_,T,st,a,_,b⟩ := h.show_split i _ G q.good s t
  have w : m.Houses T (insert i s) t := a
  rw [inf_comm,mul_comm]
  refine m.sharp (T := T) st.sharp.1 (w.built (hy.mono (subset_insert ..) subset_rfl))
    (b j hj x) ?_
  rw [wing, ← put_sp _ q.good]
  exact G.pure q.good q.layer _

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
