module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fresh

/-!
# Interchange
-/

public section
noncomputable section

/-!
## Filling a table with one relation passenger
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem Supported.fresh_bare_frame {α : Type*} [SMul Sym α] {x : α}
    (h : Supported x) (a : Mat) :
    ∃ e : Frame a, Apart x e ∧ e.range ⊆ {k | k.2 = 0} := by
  classical
  obtain ⟨s,hs,hx⟩ := h
  obtain ⟨w,-,hw⟩ := hs.exists_notMem default
  obtain ⟨g,hg⟩ := exists_injective_nat (Idx a)
  let f (i : Idx a) : Key := (Finsupp.single w (g i),0)
  let e : Frame a := ⟨⟨f,by
    intro i j hij
    have := congrArg (fun k => k.1 w) hij
    apply hg
    simpa [f] using this⟩⟩
  refine ⟨e,⟨s,{w},hs,.of_finite (Set.finite_singleton _),hx,
    Frame.supports ?_,by simpa⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ _
    exact fun h => Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  · rintro _ ⟨i,rfl⟩; rfl

namespace Table
open Cut
section
variable {S : PP Mat} {X : Cut S} {D : Table S} {a : Mat} {p : S.pred a} {e : Frame a}

/-- Replace column addresses on each row. -/
private def rc (e f : Frame a) (D : Table S) : Table S :=
  fun p => f.pack (e.read (D.row p.1)) p.2

private theorem row_rc (e f : Frame a) (D : Table S) (k) :
    (rc e f D).row k = f.pack (e.read (D.row k)) := rfl

private theorem Each.rc (h : D.Each X (place e p)) (f : Frame a) :
    (rc e f D).Each X (place f p) := by
  constructor
  · intro l
    by_cases hl : l ∈ f.range
    · obtain ⟨i,rfl⟩ := hl
      have t : (Table.rc e f D).col (f i) = D.col (e i) := Pt.ext fun k =>
        show f.pack _ _ = D.row k (e i) by rw [f.pack_coord,e.matVec_read]
      rw [t]
      exact h.1 _
    · have t : (Table.rc e f D).col l = 0 := Pt.ext fun _ => f.pack_in _ _ hl
      rw [t]
      exact zero_mem _
  · intro k
    obtain ⟨x,hx,hk⟩ := h.2 k
    rw [row_rc, ← hk, e.read_pack]
    exact ⟨x,hx,rfl⟩

private theorem rc_rc (h : D.Each X (place e p)) (f : Frame a) :
    rc f e (rc e f D) = D := by
  funext ⟨k,l⟩
  change (rc f e _).row k l = D.row k l
  rw [row_rc, row_rc, f.read_pack, Frame.pack_read ((place_in ..) (h.2 k))]

end

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {R Y : Cut S} {D : Table S}

private theorem fill_bare (h : D.Each R.dom Y) (d : Apart R Y) (b : Y.Bare) :
    ∃ E, (D.pair E).Each R Y := by
  have hd := h.mem
  rw [dom_tensor b d.symm] at hd
  obtain ⟨_,hy⟩ := hd
  obtain ⟨F,E,g,t,_⟩ := (pair_mem_tensor b).mp hy
  cases g.fst.eq_of_contract_eq h b d.symm.domK d.symm.domK t
  exact ⟨E,g⟩

/-- Lift every column along the relation, keeping the rows in Y.
Even for non-bare Y: re-address it to a bare frame first. -/
theorem Each.fill (h : D.Each R.dom Y) (d : Apart R Y) :
    ∃ E, (D.pair E).Each R Y := by
  obtain ⟨a,e,p,rfl⟩ := Y.exists_place
  obtain ⟨f,hf,hb⟩ := R.supported.fresh_bare_frame a
  obtain ⟨E,k⟩ := fill_bare (h.rc f) (hf.place d.of_place) ((place_in ..).mono hb)
  let F := Table.rc f e ((Table.rc e f D).pair E)
  have t : F.fst = D := rc_rc h f
  refine ⟨F.snd, ?_⟩
  rw [← t, pair_eta]
  exact k.rc e

end Table
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-!
## Interchange of whiskered arrows
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {I I' J J' K L : Ivl S} {R T X Y : Cut S}

namespace Cut
open Ivl

/-- Lift tables making up a rectangle of T in order to transport it through R. -/
theorem transport_tensor (d : Apart R T) (bi : R.dom.Bare) (bj : R.ran.Bare)
    (bk : T.dom.Bare) (bl : T.ran.Bare) :
    T ⊗ᵤ R.dom ≤ (R ⊗ᵤ T.dom) ≫ₖ (T ⊗ᵤ R.ran) ≫ₖ (R ⊗ᵤ T.ran).rev := by
  apply le_pair.mpr
  intro x y h
  obtain ⟨D,E,p,rfl,rfl⟩ := (pair_mem_tensor bi).mp h
  obtain ⟨A,g⟩ := (Table.each_flip.mpr p).fill d
  let F := A.flip.fst
  let H := A.flip.snd
  have q : (F.pair H).Each T R.ran := by
    dsimp only [F,H]
    rw [Table.pair_eta, Table.each_flip]
    exact g.snd
  have s := (Table.pair_each.mp g).1
  have t : (D.flip.pair F.flip).Each R T.dom :=
    Table.pair_each.mpr ⟨fun k => s (Key.pushBit 0 k), p.fst.1, q.fst.1⟩
  have u : (E.flip.pair H.flip).Each R T.ran :=
    Table.pair_each.mpr ⟨fun k => s (Key.pushBit 1 k), p.snd.1, q.snd.1⟩
  exact ⟨F.contract, by simpa using t.mem_pair bk, H.contract, q.mem_pair bj, pair_mem_rev.mpr (by
    simpa using u.mem_pair bl)⟩

theorem Rel.transport_wk (h : R.Rel I J) (g : T.Rel K L) (r : R.dom = I.hi)
    (bi : I.Bare) (bj : J.Bare) (bk : K.Bare) (bl : L.Bare) (d : Apart R T) :
    K.wk L T I ≤ I.wk J R K ≫ₖ K.wk L T J ≫ₖ (I.wk J R L).rev := by
  refine sup_le ?_ ((h.wk' bk).seq ((g.wk bj).seq (h.wk' bl).rev)).1
  rw [← r]
  refine (transport_tensor d (bi.has h.has_dom) (bj.has h.has_ran) (bk.has g.has_dom)
    (bl.has g.has_ran)).trans (seq_mono ?_ (seq_mono ?_ (rev_mono ?_)))
  · exact (tensor_mono le_rfl g.dom_le).trans le_sup_left
  · exact (tensor_mono le_rfl h.ran_le).trans le_sup_left
  · exact (tensor_mono le_rfl g.ran_le).trans le_sup_left

private theorem peel (h : R.Hom I J) : R.rev ≫ₖ R ≤ J.ident := by
  apply le_pair.mpr
  intro x y
  rw [pair_mem_seq]
  rintro ⟨z,hz,hy⟩
  have hx := pair_mem_rev.mp hz
  exact ⟨h.rel.ran_le ⟨_,hx⟩, h.sub_mem hx hy⟩

/-- Lax interchange of a morphism with any relation. -/
theorem Hom.interchange_le (h : R.Hom I J) (g : T.Rel K L)
    (bi : I.Bare) (bj : J.Bare) (bk : K.Bare) (bl : L.Bare)
    (d : Apart (I,J,R) (K,L,T)) :
    K.wk L T I ≫ₖ I.wk J R L ≤ I.wk J R K ≫ₖ K.wk L T J := by
  refine (seq_mono (h.rel.transport_wk g h.dom bi bj bk bl
    d.snd.snd.symm.snd.snd.symm) le_rfl).trans ?_
  have e := d.snd.fst.symm
  rw [seq_assoc, seq_assoc]
  refine seq_mono le_rfl ((seq_mono le_rfl
    (peel (h.wk bl e.fst e.snd.fst e.snd.snd))).trans_eq ?_)
  exact (g.wk' bj).seq_ident

theorem Hom.interchange (h : R.Hom I J) (g : T.Hom K L)
    (bi : I.Bare) (bj : J.Bare) (bk : K.Bare) (bl : L.Bare)
    (d : Apart (I,J,R) (K,L,T)) :
    I.wk J R K ≫ₖ K.wk L T J = K.wk L T I ≫ₖ I.wk J R L :=
  le_antisymm (g.interchange_le h.rel bk bl bi bj d.symm)
    (h.interchange_le g.rel bi bj bk bl d)

theorem Iso.interchange (h : R.Iso I J) (g : T.Rel K L)
    (bi : I.Bare) (bj : J.Bare) (bk : K.Bare) (bl : L.Bare)
    (d : Apart (I,J,R) (K,L,T)) :
    I.wk J R K ≫ₖ K.wk L T J = K.wk L T I ≫ₖ I.wk J R L := by
  refine le_antisymm ?_ (h.hom.interchange_le g bi bj bk bl d)
  have u := (d.snd.fst.prod (d.fst.prod d.snd.snd.revK)).symm
  have v := u.snd.fst.prod (u.fst.prod u.snd.snd.revK)
  have e := h.rev_hom.interchange_le g.rev bj bi bl bk v.symm
  rw [wk_rev _ _ bj, wk_rev _ _ bi, wk_rev _ _ bk, wk_rev _ _ bl,
    ← rev_seq, ← rev_seq] at e
  simpa only [rev_rev] using rev_mono e

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
