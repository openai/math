module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Reflected
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.ConeFold
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
# Fusion and vertical naturality laws

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI]
  [Coh.HJetAPI] [LoomTheory]
open Arr

namespace Active

variable {a : Ask}

private theorem fire_union {S} (hs : k.Active L S) (hd : Compatible D)
    (h : k.Active L (S ∪ D)) (sep : Separate S D) (ha : a.t ∈ S) (i s) :
    k.fire L (S ∪ D) a i s = k.fire L S a i s * (k.engine.gext D).full := by
  by_cases hl : a.t.w.Legal L.B a.e a.l
  · rw [k.fire_live _ _ ⟨Finset.mem_union_left _ ha,hl⟩, k.fire_live _ _ ⟨ha,hl⟩,
      hs.cone_union hd h sep ha,
      hs.plus_union hd h sep (Draw.yProbe_mem ha i s),
      hs.plus_union hd h sep (Draw.zProbe_mem ha i),
      Cut.sup_mul_cut, Cut.sup_mul_cut]
  · rw [k.fire_dead _ _ (fun l => hl l.legal), k.fire_dead _ _ (fun l => hl l.legal)]
    change (W.η.ob (L.slot * k.ext _)).full = _
    rw [k.ext_union hs.compat hd sep, ← mul_assoc, W.η.ob_mulT, Ob.full_mul]
    rfl

private theorem hit (h : k.Active L D) (ha : a.t ∈ D) (i s) :
    k.engine.hit L D a i s = k.fire L D a i s := by
  have eq : {a.t} ∪ D.erase a.t = D := by simp [ha]
  have u := fire_union (h.one ha) (h.compat.erase a.t) (eq.symm ▸ h)
    (h.compat.sep_erase ha) (a := a) (Finset.mem_singleton_self _) i s
  rw [eq] at u
  exact u.symm

end Active

theorem fusionLaw : FusionLaw where
  get _ := ⟨fun h => Active.hit h⟩

namespace Active

variable {L' : Arena T W P} {t : Draw} {e e' l g : ℝ}

private theorem gen_carry
    (h : k.Active L D) (h' : k.Active L' D) (ht : t ∈ D)
    (hs : t.Shift L.B L'.B e e' l g)
    {U U' : W.G.Ob} (b : Backdrop U D) (b' : Backdrop U' D)
    {f f' : W.G.Arr}
    (on : f :ₒ L.gslot * U ⟶ L'.gslot * U')
    (packet : ∀ z d, f.map (L.packet t z d * U.full) ≤ L'.packet t z d * U'.full)
    (clk : ∀ a ≤ L'.B,
      f.map (L.clk (a.box (a.h + g)) * U.full) ≤ L'.clk a * U'.full)
    (on' : f' :ₒ W.η.ob (L.raised t) * U ⟶ W.η.ob (L'.raised t) * U')
    (square : ∀ a ∈ T.H t.rise,
      f' ⊚ W.η.arr (L.marker t a) * U.id = W.η.arr (L'.marker t a) * U'.id ⊚ f)
    (i s) :
    (f * (W.η.ob (k.ext D)).id).map (k.fire L D ⟨t,e,l⟩ i s * U.full) ≤
      k.fire L' D ⟨t,e',l⟩ i s * U'.full := by
  rw [k.fire_live _ _ ⟨ht,hs.left⟩, k.fire_live _ _ ⟨ht,hs.right⟩]
  simp only [Cut.sup_mul_cut, map_sup]

  refine sup_le_sup (sup_le_sup ?_
    (h.plus_carry h' (Draw.yProbe_mem ht i s) b b' on on' square))
    (h.plus_carry h' (Draw.zProbe_mem ht i) b b' on on' square)
  have p := (h.cone_fold (a := ⟨t,e,l⟩) ht).behind (b (k.ext_tint h.compat))
  have q := (h'.cone_fold (a := ⟨t,e',l⟩) ht).behind (b' (k.ext_tint h'.compat))
  exact p.carry q hs on packet clk

variable {p : Nat.Primes} {d : ℝ}

private theorem spec_carry [DisplayLaw] (hp : p ∈ P) (hd : 0 ≤ d)
    (h : k.Active L D) (h' : k.Active L' D) (ht : t ∈ D)
    (hs : t.Shift L.B L'.B e e' l g)
    {f f' : W.C.Arr}
    (on : f :ₒ (W.place p).red d L.slot ⟶ (W.place p).red d L'.slot)
    (packet : ∀ z b,
      f.map ((W.place p).spec d L.slot (L.packet t z b)) ≤
        (W.place p).spec d L'.slot (L'.packet t z b))
    (clk : ∀ b ≤ L'.B,
      f.map ((W.place p).redArr d (L.res (b.box (b.h + g)))).ker ≤
        ((W.place p).redArr d (L'.res b)).ker)
    (on' : f' :ₒ (W.place p).red d (L.raised t) ⟶ (W.place p).red d (L'.raised t))
    (square : ∀ a ∈ T.H t.rise,
      f' ⊚ (W.place p).redArr d (L.marker t a) =
      (W.place p).redArr d (L'.marker t a) ⊚ f)
    (i s) :
    (f * (k.ext D).id).map
        ((W.place p).spec d (k.host L D) (k.fire L D ⟨t,e,l⟩ i s)) ≤
      (W.place p).spec d (k.host L' D) (k.fire L' D ⟨t,e',l⟩ i s) := by
  rw [(DisplayLaw.get k).spec h ⟨ht,hs.left⟩ hp hd,
    (DisplayLaw.get k).spec h' ⟨ht,hs.right⟩ hp hd, map_sup, map_sup]
  refine sup_le_sup (sup_le_sup ?_
    (h.plusAt_carry h' (Draw.yProbe_mem ht i s) on on' square))
    (h.plusAt_carry h' (Draw.zProbe_mem ht i) on on' square)
  have F := h.net_fold_local (a := ⟨t,e,l⟩) ht hp hd
  have F' := h'.net_fold_local (a := ⟨t,e',l⟩) ht hp hd
  have tape := ((W.place p).killed_red hd L.slot).mul_redArr_eq
    ((W.place p).killed_red hd L'.slot) on (litSeat T W D).id
  rw [(W.place p).redArr_id] at tape
  rw [ext, Ob.id_mul, ← mul_assoc, ← tape, coneAt, coneAt, map_mul_id _ le_rfl]
  · exact mul_le_mul' (F.carry F' hs on packet clk) le_rfl
  · rw [src_mul, on.src, Ob.src_id]; exact F.le

private theorem one_full (k : Kit T W P) (L : Arena T W P) (t) :
    L.gslot * k.engine.gx t = k.ghost L {t} := (W.η.ob_mulT ..).symm

end Active

private theorem natural [DisplayLaw] (k : Kit T W P) : k.Natural where
  le h e l i s := by
    rw [Active.one_full]
    exact Active.fire_le (Engine.active_one h) _ i s
  illegal h he i s := by
    rw [Active.one_full]
    exact k.fire_dead _ _ (fun hl => he hl.legal) i s
  carries_more h h' hs b b' hf packet clk hg sq i s :=
    Active.gen_carry (Engine.active_one h) (Engine.active_one h')
      (Finset.mem_singleton_self _) hs (backdrop_singleton b) (backdrop_singleton b')
      hf packet clk hg sq i s
  carries {L L' t e e' l g f f'} h h' hs hf packet clk hg sq i s := by
    have v := Active.gen_carry (Engine.active_one h) (Engine.active_one h')
      (Finset.mem_singleton_self _) hs .one .one (f := f) (f' := f')
    simp only [mul_one, Ob.id_one, Ob.full_one] at v
    exact v hf packet clk hg sq i s
  spec_carries {p d} hp hd {L L' t e e' l g f f'} h h' hs hf packet clk hg sq i s :=
    Active.spec_carry hp hd (Engine.active_one h) (Engine.active_one h')
      (Finset.mem_singleton_self _) hs hf packet clk hg sq i s

theorem naturalLaw [DisplayLaw] : NaturalLaw where
  get := natural

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
