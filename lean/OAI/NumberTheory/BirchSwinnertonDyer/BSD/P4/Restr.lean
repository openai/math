module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Restriction of lifts

If the target regular slot is hit by a restriction on sensors,
it is hit by integral restriction too. Then operations descend.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Scan

variable {X X' : Room R B D} {Y Y' : ∀ s : Sonde R b B, s.Room}
variable (S : Scan D X Y) (S' : Scan D X' Y')
variable {P : Sonde R b B → Prop} {d : T} {f g : Sat X X' d}

/-- Enough to match on one prime at each index. -/
lemma ext_rel_hits (hp : Sonde.Hits P)
    (h : ∀ s, P s → ∃ e, ∃ i : Sat (Y s) (Y' s) e,
      (S.test s).Rel (S'.test s) f i ∧ (S.test s).Rel (S'.test s) g i) :
    f = g := by
  apply S.sat_ext S'
  intro x
  refine S'.ext_pt_hits hp (Eq.refl (x.deg + d)) ?_
  intro s hs
  obtain ⟨_,_,hf,hg⟩ := h s hs
  exact Pt.eq_of_common (hf.pt x) (hg.pt x) (Eq.refl (s.tw D (x.deg + d)))


include S

lemma killed_of_hits (hp : Sonde.Hits P) {p : Cut T}
    (h : ∀ s, P s → QSlot.Killed (Y s) ((s.tw D).cut p)) :
    QSlot.Killed X p := by
  suffices (Sat.id X).relax p.property = 0 from
    fun a => Sat.ext_iff.mp this (a - p) a (by simp)
  apply S.ext_rel_hits S hp
  intro s hs
  let v := (s.tw D).cut p
  have eq : (Sat.id (Y s)).relax v.property = 0 :=
    Sat.ext' fun _ => (h s hs).eq_zero _ le_rfl
  refine ⟨v, (Sat.id (Y s)).relax v.property,
    (Txn.Rel.id _).relax _ _ (.eq ..), ?_⟩
  rw [eq]
  exact Txn.Rel.zero _ _ (.eq ..)

lemma killed {p : Cut T} (h : ∀ s, QSlot.Killed (Y s) ((s.tw D).cut p)) :
    QSlot.Killed X p :=
  S.killed_of_hits .all (fun s _ => h s)

end Scan

namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)} {d d' e : T}
variable {x y z u v : α → Wrd I}
variable {f f' : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)} {j : ∀ i, WOp (u i) (v i)}


variable (S)

/-- Universal sensor restriction: `ps` is killed on `qs`. -/
def Restr (_ : Station R B D) (ps qs : List (Cut T)) : Prop :=
  ∀ s : Sonde R b B, s.sense.Restr (s.cuts D ps) (s.cuts D qs)

lemma restr (h : ps ⊆ qs) : S.Restr ps qs :=
  fun s => s.sense.restr (List.map_subset _ h)

@[simp] lemma restr_nil : S.Restr [] qs :=
  S.restr (by simp)

@[simp] lemma restr_self : S.Restr ps ps :=
  S.restr fun _ h => h


lemma restr_of_le (h : ∀ p ∈ ps, ∃ q ∈ qs, q ≤ p) : S.Restr ps qs := by
  intro s
  apply s.sense.restr_of_le
  intro p hp'
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hp'
  obtain ⟨q,hq,h⟩ := h p hp
  exact ⟨_, List.mem_map_of_mem hq, (s.tw D).cut.monotone' h⟩

variable {S}

lemma Restr.trans {rs} (h : S.Restr ps qs) (h' : S.Restr qs rs) :
    S.Restr ps rs := fun s => (h s).trans (h' s)

@[simp] lemma restr_append {rs} :
    S.Restr (ps ++ qs) rs ↔ S.Restr ps rs ∧ S.Restr qs rs := by
  simp [Restr, Sonde.cuts, forall_and]

namespace Slot

lemma restr (hx : S.Slot qs x) (h : S.Restr ps qs) : QSlot.Restr (S.X x) ps qs :=
  fun _ hp => hx.scan.killed fun s => h s _ _ (List.mem_map_of_mem hp)

abbrev res (hx : S.Slot qs x) (h : S.Restr ps qs) : S.slot x ps ⟶ S.slot x qs :=
  QSlot.res _ _ _ (hx.restr h)

lemma natRel_π (hx : S.Slot ps x) (s : Sonde R b B) :
    ((S.scan hx.valid).test s).NatRel (hx.test s) (QSlot.π (S.X x) ps)
      (s.sense.π (x s.i) (s.cuts D ps)) :=
  (S.scan hx.valid).natRel_π hx.reg hx.regSense s


lemma test_π (hx : S.Slot ps x) (s : Sonde R b B) (a : Pt (S.X x)) :
    (hx.test s).pt (a.ap (QSlot.π _ ps)) =
      (((S.scan hx.valid).test s).pt a).ap (s.sense.π (x s.i) (s.cuts D ps)) :=
  ((hx.natRel_π s).pt a).symm

lemma natRel_res (hx : S.Slot ps x) (hx' : S.Slot qs x)
    (h : S.Restr ps qs) (s : Sonde R b B) :
    (hx.test s).NatRel (hx'.test s) (hx'.res h) (s.sense.res (x s.i) (h s)) := by
  apply hx.scan.natRel_of_pt hx'.scan s
  refine Pt.eq_slot (S.scan hx.valid).pm hx.reg (hx'.scan.pmSense s).toIsWeak
    (Pt.Flow.trans ((hx.test s).flow (s.rays_tw D)) (Pt.flow_ap _ _))
    (Pt.Flow.trans (Pt.flow_ap _ _) ((hx'.test s).flow (s.rays_tw D))) ?_
  intro a
  rw [test_π, ← Pt.ap_comp, ← Pt.ap_comp, Sense.π_res]
  simp only [res, QSlot.π_res, test_π]


lemma test_res (hx : S.Slot ps x) (hx' : S.Slot qs x)
    (h : S.Restr ps qs) (s : Sonde R b B) (a : Pt (S.slot x ps)) :
    (hx'.test s).pt (a.ap (hx'.res h)) =
      ((hx.test s).pt a).ap (s.sense.res (x s.i) (h s)) :=
  ((hx.natRel_res hx' h s).pt a).symm

/-- Restriction-compatible squares descend. -/
lemma rel_of_res
    (hx : S.Slot ps x) (hx' : S.Slot qs x) (hy' : S.Slot qs y)
    (h : S.Restr ps qs) (s : Sonde R b B)
    {f : Sat (S.slot x qs) (S.slot y qs) d} {c : STw s.p I}
    {g : Sat (s.sense.slot (x s.i) (s.cuts D qs))
      (s.sense.slot (y s.i) (s.cuts D qs)) c}
    (hr : (hx.test s).Rel (hy'.test s) (f.prepend (hx'.res h))
      (g.prepend (s.sense.res _ (h s)))) :
    (hx'.test s).Rel (hy'.test s) f g := by
  apply hx'.scan.rel_of_pt hy'.scan s
  refine Pt.le_slot (S.scan hx'.valid).pm hx'.reg (hy'.scan.pmSense s).toIsWeak
    (Pt.Flow.trans ((hx'.test s).flow (s.rays_tw D)) (g.flow _))
    (Pt.Flow.trans (f.flow _) ((hy'.test s).flow (s.rays_tw D))) ?_
  intro a
  have ha := hr.pt (a.ap (QSlot.π _ ps))
  rw [Sat.pt_prepend, ← hx.test_res hx' h s, Sat.pt_prepend, ← Pt.ap_comp] at ha
  simp only [res, QSlot.π_res] at ha
  exact ha


lemma rel_descend
    (hx : S.Slot ps x) (hy : S.Slot ps y) (hx' : S.Slot qs x) (hy' : S.Slot qs y)
    (h : S.Restr ps qs) (s : Sonde R b B)
    {f : Sat (S.slot x ps) (S.slot y ps) d} {c : STw s.p I}
    {g : Sat (s.sense.slot (x s.i) (s.cuts D ps))
      (s.sense.slot (y s.i) (s.cuts D ps)) c}
    (hr : (hx.test s).Rel (hy.test s) f g) :
    (hx'.test s).Rel (hy'.test s)
      (f.descend (hx'.restr h) (hy'.restr h)) (g.descend (h s _) (h s _)) := by
  apply hx.rel_of_res hx' hy' h
  rw [show (f.descend ..).prepend (hx'.res h) = f.append (hy'.res h)
      from Sat.ext fun _ _ _ => Sat.res_descend ..,
    show (g.descend ..).prepend (s.sense.res _ (h s)) = g.append (s.sense.res _ (h s))
      from Sat.ext fun _ _ _ => Sat.res_descend ..]
  exact hr.append (hy.natRel_res hy' h s)

end Slot


namespace Has

variable (hf : S.Has ps d f) (hx : S.Slot qs x) (hy : S.Slot qs y)
variable (h : S.Restr ps qs)

include hf

lemma rel_descend (s : Sonde R b B) :
    (hx.test s).Rel (hy.test s)
      ((S.eval ps d f).descend (hx.restr h) (hy.restr h))
      ((f s.i).eval s.sense (s.cuts D qs)) := by
  rw [← (hf.admits s).descend (h s)]
  exact hf.src.rel_descend hf.tgt hx hy h s (hf.rel s)

include hx hy h

lemma res : S.Has qs d f :=
  ⟨hx, hy, hf.cost, fun s => (hf.admits s).res (h s), _, hf.rel_descend hx hy h⟩

lemma eval_descend :
    (S.eval ps d f).descend (hx.restr h) (hy.restr h) = S.eval qs d f :=
  ((hf.res hx hy h).eval_unique _ (hf.rel_descend hx hy h)).symm

lemma res_eval :
    (S.eval qs d f).prepend (hx.res h) = (S.eval ps d f).append (hy.res h) := by
  rw [← hf.eval_descend hx hy h]
  exact Sat.ext fun _ _ _ => Sat.res_descend ..

lemma pt_res (a : Pt (S.slot x ps)) :
    (S.eval qs d f).pt (a.ap (hx.res h)) = ((S.eval ps d f).pt a).ap (hy.res h) := by
  rw [← Sat.pt_prepend, hf.res_eval hx hy h, Sat.pt_append]


end Has

namespace Has

variable (hf : S.Has [] d f) (hx : S.Slot qs x) (hy : S.Slot qs y)
include hf hx hy

lemma qslot : S.Has qs d f := hf.res hx hy S.restr_nil

lemma evalX_qslot :
    (S.evalX d f).qslot qs = S.eval qs d f := by
  rw [← hf.eval_descend hx hy S.restr_nil, Sat.descend_nil]

lemma π_eval :
    (S.eval qs d f).prepend (QSlot.π (S.X x) qs) =
      (S.evalX d f).append (QSlot.π (S.X y) qs) := by
  rw [← hf.evalX_qslot hx hy]
  exact Sat.ext fun _ _ _ => Sat.π_qslot ..

lemma pt_π (a : Pt (S.X x)) :
    (S.eval qs d f).pt (a.ap (QSlot.π _ qs)) = ((S.evalX d f).pt a).ap (QSlot.π _ qs) := by
  rw [← Sat.pt_prepend, hf.π_eval hx hy, Sat.pt_append]

end Has


variable [S.Standard]

lemma Works.of_glob (hf : S.Works .glob d f) (hk : k.WF) : S.Works k d f where
  wf := hk
  single i l hl := Or.inl (by simpa using hf.single i l hl)
  avail := hf.avail
  has := hf.has.qslot (S.gate hk hf.src) (S.gate hk hf.tgt)
  has_right hw :=
    (hf.has_right hw).qslot (S.gate hk (S.valid_mul hf.src hw)) (S.gate hk (S.valid_mul hf.tgt hw))

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
