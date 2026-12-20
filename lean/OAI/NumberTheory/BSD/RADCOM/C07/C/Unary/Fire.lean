module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Remote
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Charge
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.MapTensor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Passive
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.TurnPush
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform

/-!
# Single rotation operation

Collect naturality, spectator coupon, and neutral push properties.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000


namespace Gear
variable {T : Tower} {C : Sheet} {r : Recipe} [UPTheory]
  [C.Ab] [C.Tensor] [C.Linear KB] [C.Length]
  {u : Ultrafilter ℕ}

structure Fire (g : Gear T C r) (F : Pen T C)
    (G : Pen T (UP u (fun _ => C))) : Prop where
  old : F.Fine
  support : F.supp = {r.x}
  widths : F.dom = Rot.widths r.x
  new : G.Fine
  supp : G.supp = F.supp
  dom : G.dom = F.dom
  turn : ∃ H a, H.Fine ∧ g.Turn F.dom F H G a

variable {g : Gear T C r} {F : Pen T C} {G : Pen T (UP u (fun _ => C))}

theorem Fire.push {C' : Sheet}
    [C'.Tensor] [C'.Linear KB] [C'.Length] [C'.Ab]
    (η : C.Map C') [η.Total] [η.PP] [η.Linear KB] [η.Sym] [η.StrictMul] [η.LengthPreserving]
    (h : g.Fire F G) :
    (g.push η).Fire (F.push η) (G.push (UP.map u (fun _ => η))) := by
  obtain ⟨H,a,hh,ht⟩ := h.turn
  exact ⟨h.old.pushT _, h.support, h.widths, h.new.pushT _, h.supp, h.dom,
    _, _, hh.pushT _, ht.push η⟩

variable [T.Laws] [Laws]

theorem Fire.natural {F' G'} (h : g.Fire F G) (h' : g.Fire F' G') (hg : g.Valid)
    {f} (hf : F.Hom F' f) :
    G.Hom G' (fun d => (UP.diag u C).arr (f d * g.U.id)) := by
  obtain ⟨H,a,hh,ht⟩ := h.turn
  obtain ⟨H',a',hh',ht'⟩ := h'.turn
  have e := h.widths.trans h'.widths.symm
  rw [e] at ht
  rw [Hom,e,Set.inter_self] at hf
  rw [Hom,h.dom,h'.dom,e,Set.inter_self]
  exact ht.natural ht' hg hh.act hh'.lex (h.support.trans h'.support.symm)
    h'.old.domain.grid h'.old.nonempty hf

variable [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB] [C.Ranked]

theorem Valid.exists_fire (hg : g.Valid) (hu : (u : Filter ℕ) ≤ atTop) (hf : F.Fine)
    (hs : F.supp = {r.x}) (hd : F.dom = widths r.x) :
    ∃ G : Pen T (UP u (fun _ => C)), g.Fire F G ∧
      ∀ d, G.obj d = (UP.diag u C).ob (F.obj d * g.U) := by
  have dj : Disjoint F.supp g.test.supp := by simp [hs,hg.supp,r.xa,r.xb]
  have s : g.Seed F.dom F (F.prod g.test) :=
    ⟨hg, hf.domain.grid, hf.nonempty, Set.Subset.rfl, hf, hf.prod hg.fine dj,
     (hf.product hg.fine dj).toJoint, fun hm => r.of_widths (hd ▸ hm), by simp [hs]⟩
  obtain ⟨G,hG,hGs,hGd,hGo,a,ht⟩ := s.exists_turn hu
  exact ⟨G, ⟨hf,hs,hd,hG,hGs,hGd.trans hf.domain.hull_eq,_,a,s.ext,ht⟩, hGo hf.domain.hull_eq⟩

/-- Spectator coupon, with mixed Gram law. -/
theorem Fire.accepts [Eul.GramTheory] (h : g.Fire F G) (hg : g.Valid)
    (hu : (u : Filter ℕ) ≤ atTop)
    {c : Coupon T C} (hc : c.Stage F) (flat : c.Flat F)
    (ha : r.a ∉ c.Z.supp) (hnb : r.b ∉ c.Z.supp) :
    ((c.spect g.U).push (UP.diag u C)).Accepts (g.Y.push (UP.diag u C)) r.x G
      (fun d z t => t = g.e.q * c.gram g.Y F d r.x z) := by
  let c' := (c.spect g.U).push (UP.diag u C)
  have hc' : c'.Stage G :=
    ⟨hc.left.pushT _, h.new, h.supp.symm ▸ hc.disjoint,
     h.supp.symm ▸ hc.grid, hc.nonempty, h.dom.symm ▸ hc.subset⟩
  have hx : r.x ∈ F.supp := by simp [h.support]
  have hz : r.x ∉ c.Z.supp := fun hm => Finset.disjoint_left.mp hc.disjoint hm hx
  have dzt : Disjoint c.Z.supp g.test.supp := by simp [hg.supp,ha,hnb]
  obtain ⟨H,a,hh,ht⟩ := h.turn
  -- With passive factor.
  have dzh : Disjoint c.Z.supp H.supp :=
    ht.joint.supp ▸ Finset.disjoint_union_right.mpr ⟨hc.disjoint,dzt⟩
  have hzh := hc.left.prod hh dzh
  obtain ⟨b,hb⟩ := ht.passive hg hc.left h.old (by rw [h.dom]) hz
    hc.product.toJoint (hc.left.product hh dzh).toJoint hc'.product.toJoint
    hc.prod.act hzh hc'.prod.act
  have hb' := hb.mono hc.subset
  -- Rotate quotient.
  let Q := c.image F
  have hq : c.Exhibits F Q := hc.exhibits_image flat
  have dqt : Disjoint Q.supp g.test.supp := hb'.joint.disjoint
  have s : g.Seed c.D Q (Q.prod g.test) :=
    ⟨hg, hc.grid, hc.nonempty, hq.subset, hq.fine, hq.fine.prod hg.fine dqt,
      (hq.fine.product hg.fine dqt).toJoint, hb'.swing, Finset.mem_union_right _ hx⟩
  obtain ⟨Q',hf',hs',hd',-,a',ht'⟩ := s.exists_turn hu
  have sub : c.D ⊆ Q'.dom := hd'.symm ▸ hc.grid.subset_hull
  -- Quotient after rotation.
  have e : c'.Exhibits G Q' := by
    obtain ⟨f,hf⟩ := hq.presents
    have hm : (c.Z.prod F).HomOn Q f c.D :=
      ⟨hf.on,hf.natural⟩
    have hm' := hb'.natural ht' hg hzh.act s.ext.lex rfl hc.grid hc.nonempty hm
    refine ⟨hf',hs'.trans (by rw [h.supp]; rfl), sub, fun d => (UP.diag u C).arr (f d * g.U.id),
      ⟨hm'.on, hm'.natural⟩, ?_, ?_⟩
    · intro d hd
      exact (UP.diag u C).epi_arrT ((hf.epi hd).mul (Ob.epi_id _))
    · intro d hd
      rw [← Map.cut_kerT, Arr.ker_mul_id, hf.ker hd]
      rfl
  refine e.accepts hc' (hg.good.toValid.pushT _) ?_
  intro d hd z hzm
  exact s.gram rfl hu hf' hs' sub ht' hd
    (Finset.mem_union_left _ hzm) (by rintro rfl; contradiction)

end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
