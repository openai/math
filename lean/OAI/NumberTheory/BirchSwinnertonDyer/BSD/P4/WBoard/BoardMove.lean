module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardSolid

/-!
# Changing a board in the color induction

Mutations preserve well-formedness, fits, and don't add labels:
reorder; shrink a pin/spoke; increase a pin on its support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WBoard
open P2 SharedCat WZone LegTwist
open scoped Cut

variable {p : Nat.Primes} {F : Level} {I : Type}
variable {B C : WBoard I} {i r : I} {v : Place ℚ} {q q' : Cut Pole} {e e' : Cut Seam}

def pin (B : WBoard I) (r : I) (v : Place ℚ) (q : Cut Pole) : WBoard I :=
  ⟨(r,v,q)::B.pins,B.edges⟩

def spoke (B : WBoard I) (i r : I) (e : Cut Seam) : WBoard I :=
  ⟨B.pins,(i,r,e)::B.edges⟩

def energy (B : WBoard I) (F : Level) : ℕ :=
  (B.pins.map fun a => (pinColors F a.2.1 a.2.2).ncard).sum +
  (B.edges.map fun a => (edgeColors F a.2.2).ncard).sum

lemma energy_pin :
    (B.pin r v q).energy F = (pinColors F v q).ncard + B.energy F := by
  simp [energy, pin, add_assoc]

lemma energy_spoke :
    (B.spoke i r e).energy F = (edgeColors F e).ncard + B.energy F := by
  simp only [energy, spoke,List.map_cons,List.sum_cons]; exact add_left_comm ..

lemma scuts_pin :
    (B.pin r v q).scuts p = STw.ordPin p r q :: B.scuts p := rfl

lemma scuts_spoke {c} :
    c ∈ (B.spoke i r e).scuts p ↔ c = edgeCut i r e ∨ c ∈ B.scuts p := by
  simp only [spoke, scuts, List.map_cons, List.mem_append, List.mem_cons]
  exact or_left_comm

structure Change (p : Nat.Primes) (B C : WBoard I) : Prop where
  wfAt : C.WFAt p
  fits {k} : B.Fits k → C.Fits k
  labels {g} : C.Labels g → B.Labels g

lemma change (hw : C.WFAt p)
    (hp : ∀ r v q, (r,v,q) ∈ B.pins →
      ∃ s, (r,v,s) ∈ C.pins ∧ ∀ x, 0 < s.val x → 0 < q.val x)
    (he : ∀ i r e, (i,r,e) ∈ B.edges →
      ∃ f, (i,r,f) ∈ C.edges ∧ f ≤ e) : Change p B C where
  wfAt := hw
  fits hk := by
    induction hk with
    | glob => exact .glob
    | pin hq =>
      obtain ⟨_,hq',_⟩ := hp _ _ _ hq
      exact .pin hq'
    | along _ _ h k => exact .along h k
    | spoke h le =>
      obtain ⟨_,h',hle⟩ := he _ _ _ h
      exact .spoke h' (hle.trans le)
    | third _ _ n c t h k => exact .third h k n c t
    | rev _ ih => exact ih.rev
  labels hg := by
    constructor
    · intro r v q hq
      obtain ⟨_,h,le⟩ := hp _ _ _ hq
      exact le _ (hg.1 h)
    · intro i r e h
      obtain ⟨_,h',le⟩ := he _ _ _ h
      exact (hg.2 h').mono (Under.edge le)

structure Perm (B C : WBoard I) : Prop where
  pins : B.pins.Perm C.pins
  edges : B.edges.Perm C.edges

lemma Perm.scuts (h : B.Perm C) : (B.scuts p).Perm (C.scuts p) :=
  (h.pins.map _).append (h.edges.map _)

lemma Perm.energy (h : B.Perm C) : B.energy F = C.energy F :=
  congrArg₂ (·+·) (h.pins.map _).sum_eq (h.edges.map _).sum_eq

lemma Perm.change (h : B.Perm C) (hb : B.WFAt p) : Change p B C :=
  WBoard.change {
    pin hq := hb.pin (h.pins.mem_iff.mpr hq)
    edge he := hb.edge (h.edges.mem_iff.mpr he)
    nodup := ((h.pins.map _).append (h.edges.map _)).nodup_iff.mp hb.nodup
    levels := by
      obtain ⟨d,hd⟩ := hb.levels
      exact ⟨d,fun _ _ _ he => hd (h.edges.mem_iff.mpr he)⟩
  } (fun _ _ _ hm => ⟨_,h.pins.mem_iff.mp hm,fun _ => id⟩)
    (fun _ _ _ hm => ⟨_,h.edges.mem_iff.mp hm,le_rfl⟩)

lemma exists_pin (hq : (r,v,q) ∈ B.pins) :
    ∃ C : WBoard I, B.Perm (C.pin r v q) ∧ C.edges = B.edges := by
  classical
  exact ⟨⟨B.pins.erase (r,v,q),B.edges⟩,⟨List.perm_cons_erase hq,.refl _⟩,rfl⟩

lemma exists_spoke (he : (i,r,e) ∈ B.edges) :
    ∃ C : WBoard I, B.Perm (C.spoke i r e) := by
  classical
  exact ⟨⟨B.pins,B.edges.erase (i,r,e)⟩,.refl _,List.perm_cons_erase he⟩

lemma mem_pin : (r,v,q) ∈ (B.pin r v q).pins := List.mem_cons_self
lemma mem_spoke : (i,r,e) ∈ (B.spoke i r e).edges := List.mem_cons_self

lemma change_pin (h : (B.pin r v q).WFAt p) (ho : Over v q')
    (hle : ∀ x, 0 < q'.val x → 0 < q.val x) :
    Change p (B.pin r v q) (B.pin r v q') := by
  refine change ⟨?_,h.edge,h.nodup,h.levels⟩ ?_ (fun _ _ _ he => ⟨_,he,le_rfl⟩)
  · intro a w b hb
    rcases List.mem_cons.mp hb with he|hb'
    · cases he
      exact ⟨(h.pin mem_pin).1,ho⟩
    · exact h.pin (List.mem_cons_of_mem _ hb')
  · intro a w b hb
    rcases List.mem_cons.mp hb with he|hb'
    · cases he; exact ⟨_,mem_pin,hle⟩
    · exact ⟨_,List.mem_cons_of_mem _ hb',fun _ => id⟩

lemma shrink_pin (h : (B.pin r v q).WFAt p) (hle : q' ≤ q) :
    Change p (B.pin r v q) (B.pin r v q') :=
  change_pin h ((h.pin mem_pin).over.of_le hle) fun x hx => hx.trans_le (hle x)

lemma shrink_spoke (h : (B.spoke i r e).WFAt p) (hle : e' ≤ e) :
    Change p (B.spoke i r e) (B.spoke i r e') := by
  refine change ⟨h.pin,?_,h.nodup,?_⟩ (fun _ _ _ hq => ⟨_,hq,fun _ => id⟩) ?_
  · intro j a b hb
    rcases List.mem_cons.mp hb with he|hb'
    · cases he; exact compact_of_le (h.edge mem_spoke) hle
    · exact h.edge (List.mem_cons_of_mem _ hb')
  · obtain ⟨d,hd⟩ := h.levels
    refine ⟨d,?_⟩
    intro j a b hb
    rcases List.mem_cons.mp hb with he|hb'
    · cases he; exact hd mem_spoke
    · exact hd (List.mem_cons_of_mem _ hb')
  · intro j a b hb
    rcases List.mem_cons.mp hb with he|hb'
    · cases he; exact ⟨_,mem_spoke,hle⟩
    · exact ⟨_,List.mem_cons_of_mem _ hb',le_rfl⟩

lemma absorb_pin (F : Level) (h : (B.pin r v q).WFAt p) (g : Cut Pole) :
    ∃ a b : Cut Pole, a+b=g ∧ apart (q+a).val b.val ∧
      Change p (B.pin r v q) (B.pin r v (q+a)) ∧
      (B.pin r v (q+a)).energy F = (B.pin r v q).energy F := by
  have ho := (h.pin mem_pin).over
  have hl := Pole.locallyConstant_lab q.val v
  let U : TopologicalSpace.Clopens (PlaceOver v) :=
    ⟨{w | 0 < q.val w.lab}, isOpen_compl_iff.mp (hl (Set.Ioi 0)ᶜ), hl (Set.Ioi 0)⟩
  let a := clip U g
  have hoa : Over v (q+a) :=
    ho.add (over_of_off fun _ => clip_off U g)
  have pos (x) (hx : 0 < (q+a).val x) : 0 < q.val x := by
    induction x using PlaceOver.lab_cases v with
    | onLab w =>
      change 0 < q.val w.lab + (clip U g).val w.lab at hx
      by_cases hw : w ∈ U
      · exact hw
      · rwa [clip_lab,ite_eq_right hw,add_zero] at hx
    | off x hx' => rw [hoa.off hx'] at hx; exact (lt_irrefl _ hx).elim
  refine ⟨a,_,Cut.add_diff (clip_le _ _),?_,change_pin h hoa pos,?_⟩
  · intro x
    induction x using PlaceOver.lab_cases v with
    | onLab w =>
      by_cases hw : w ∈ U
      · right
        rw [Cut.coe_diff,Pole.sub_apply,clip_lab,ite_eq_left hw,sub_self]
      · left
        exact le_antisymm (le_of_not_gt fun hx => hw (pos _ hx)) ((q+a).2 _)
    | off x hx => exact .inl (hoa.off hx)
  · have he : pinColors F v (q+a) = pinColors F v q :=
      le_antisymm (fun _ ⟨_,hw,hc⟩ => ⟨_,pos _ hw,hc⟩)
        (pinColors_mono _ _ le_self_add)
    rw [energy_pin,energy_pin,he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WBoard
