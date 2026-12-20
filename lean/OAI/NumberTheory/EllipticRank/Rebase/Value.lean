module
public import OAI.NumberTheory.EllipticRank.Rebase.Shade
public import OAI.NumberTheory.EllipticRank.Rebase.Replace
public import OAI.NumberTheory.EllipticRank.Rebase.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

section
open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Sends.porthole (h : Sends r s f f') (hs : Frames s K V) :
    f'.ker = r.down (f.preimage K) := by
  ext x'
  rw [Hom.mem_ker,mem_down]
  constructor
  · intro k
    obtain ⟨x,m⟩ := h.source.lift x'
    exact ⟨_,Hom.mem_preimage.mpr ((hs.lower_iff (h.sends m)).mpr k),m⟩
  · rintro ⟨_,a,m⟩
    exact (hs.lower_iff (h.sends m)).mp (Hom.mem_preimage.mp a)

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem value {c : Quote} (hs : b.paper.Live c.s) (hx : b.paper.Wide c.x) (hy : b.paper.Wide c.y)
    {A} (a : b.paper.CheapB A) :
    z.height (b.paper.MM c.s c.x c.y A) ≤ z.height (b.helm c A).zone := by
  rw [← b.paper.row_ker,(b.sends_row hs hx hy a).porthole (b.fx (b.slim hs.mu)),
    ((b.ax (b.slim hx.width)).prod (b.ax (b.slim hy.width))).down_zone,inf_comm]
  change z.height ((b.helm c A).zone ⊔ b.L.prod b.L) ≤ _
  have i := z.Q.ht_whereIn_plain (b.helm c A).zone (Knobs.id _) (b.L.prod b.L)
  have d : z.Q.ht b.L = 0 := b.syncL.ht
  rw [Zone.image_knob_id,z.Q.ht_prod,d,add_zero,add_zero] at i
  exact le_trans (le_add_of_nonneg_left (z.Q.ht_nonneg _)) i

theorem sale [z.G.Small Quota] {q} (m : b.Mint q) : MeshSale b.paper q := by
  intro j c hx hy A a
  have d : b.paper.Client c := m.quoted j
  exact b.helm_paid (m.quoted j) m.pos m.big (m.paid j) a (b.value d.1 hx hy (a.cheap d hy))

end Span

end OAI.NumberTheory.RankCircuits.Square
