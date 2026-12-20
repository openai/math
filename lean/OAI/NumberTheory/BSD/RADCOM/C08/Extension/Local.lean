module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LocalGap
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LocalMap
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.LocalMatch
open Sheet Coh Filter

private theorem charge_graph {C : Sheet} (q : C.Charge) {X Y : C.Ob} {R : C.Cut}
    (xs : q.Strict X.full) (ys : q.Strict Y.full)
    (le : R ≤ (X ⊞ Y).full)
    (cx : q R = q X.full) (cy : q R = q Y.full)
    (px : q ((X.fst Y).map R) = q R) (py : q ((X.snd Y).map R) = q R) :
    X.IsGraph Y R ∧ ∀ f, (f :ₒ X ⟶ Y) → f.graph = R → f.Iso := by
  constructor
  · refine ⟨le, ?_, ?_⟩
    · by_contra ne
      exact (xs.mono_lt le_rfl (lt_of_le_of_ne ((X.fst Y).map_le_full R) ne)).ne (px.trans cx)
    · apply q.loc.eq_bot (ys.of_le ((X.inr Y).comap_le_full _))
      change q ((X.inr Y).comap R) ≤ 0
      rw [q.comap_mono_arr (Ob.mono_inr X Y), Ob.im_inr, ← Ob.ker_fst, inf_comm]
      rw [q.map_eq_gap le, Charge.gap] at px
      exact (sub_eq_self.mp px).le
  · rintro f ⟨rfl,rfl⟩ rfl
    rw [← f.im_via_graph] at py
    exact ⟨(q.loc.mono_iff_arr xs).mpr (py.trans cx), (q.loc.epi_iff_arr ys).mpr (py.trans cy)⟩

private theorem spec_diagonal {D : Coh} [D.Strict] (w : D.Place) {d} (hd : 0 ≤ d)
    {A} (ha : D.Bundle A) :
    w.spec d (A ⊞ A) (D.η.ob A).id.graph = (w.red d A).id.graph := by
  have o : A.id :ₒ A ⟶ A := ⟨rfl,rfl⟩
  rwₒ [← D.η.arr_id, (D.reg_graph o ha ha).spec_eq_reduce w hd, D.sat_graph o ha]
  change (w.reduce d (A.id.src ⊞ A.id.tgt)).map _ = _
  rw [w.map_reduce_graph d (f := A.id) (ha.live w) (ha.live w), Place.redArr_id]

variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ}
variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {D : Coh} {L : Ultra U (fun _ => W) D}
variable {a b a' b' : L.BLink}
  {x y x' y' : ι → W.C.Slice} {e e' : ι → W.C.Arr} {l l' : L.g.UPLink}
variable {w : D.Place}
variable [D.Strict]

variable [L.FractionLaws] [L.CutLaws] [L.ArrowLaws]

omit [W.Strict] [L.FractionLaws] [L.CutLaws] [L.ArrowLaws] in
private theorem graph_le (h : LocalMatch v d a b x y e l) :
    (D.η.ob a.tgt).id.graph ≤ (D.η.ob (a.plus b).tgt).full := by
  rwₒ [Ultra.BLink.tgt_plus,D.η.ob_plus,h.eta]
  exact Arr.graph_le_full _

private theorem charge_map {h : LocalMatch v d a b x y e l}
    {k : LocalMatch v d a' b' x' y' e' l'}
    {p : L.Specializes (fun _ => v) w} {hd : 0 ≤ d} {F G}
    (arr : (h.plus h.right).Arrows p hd k F G) :
    D.charge (F.map (w.spec d (a.tgt ⊞ b.tgt) (D.η.ob a.tgt).id.graph)) =
    D.charge (G.map (w.red d b.tgt).id.graph) := by
  have e : w.spec d (b.plus b).tgt (D.η.ob a.tgt).id.graph = (w.red d b.tgt).id.graph := by
    rw [h.eta,Ultra.BLink.tgt_plus,spec_diagonal w hd b.bundle_tgt]
  have g := arr.gap (graph_le h) bot_le
  rw [e, w.spec_bot hd a'.bundle_tgt, w.spec_bot hd b'.bundle_tgt] at g
  rwa [← D.charge.loc_gap,← D.charge.loc_gap,LocLen.gap_bot,LocLen.gap_bot] at g

/-- The generic match specializes locally to an isomorphism. -/
theorem spec (h : LocalMatch v d a b x y e l)
    (p : L.Specializes (fun _ => v) w) (hd : 0 ≤ d) :
    w.Specializable d a.tgt b.tgt (D.η.ob a.tgt).id ∧
    (w.shadow d a.tgt b.tgt (D.η.ob a.tgt).id).Iso := by
  let X := w.red d a.tgt
  let Y := w.red d b.tgt
  let R := w.spec d (a.tgt ⊞ b.tgt) (D.η.ob a.tgt).id.graph
  have dom : w.Dom (a.tgt ⊞ b.tgt) (D.η.ob a.tgt).id.graph :=
    p.right.dom ⟨(a.plus b).bundle_tgt,graph_le h⟩
  have cx : D.charge R = D.charge X.full := by
    unfold R X
    rw [dom.charge_spec hd, ← w.spec_full hd a.bundle_tgt,
      (a.bundle_tgt.dom_full w).charge_spec hd,Arr.len_graph]
    rfl
  have cy : D.charge R = D.charge Y.full := by
    unfold R Y
    rw [dom.charge_spec hd, ← w.spec_full hd b.bundle_tgt,
      (b.bundle_tgt.dom_full w).charge_spec hd, Arr.len_graph,h.eta]
    rfl
  have le := dom.spec_le hd
  rw [w.red_plus _ (a.bundle_tgt.live _) (b.bundle_tgt.live _)] at le
  have fst : D.charge ((X.fst Y).map R) = D.charge R :=
    (charge_map (h := h) (h.fst p hd h.right)).trans (by erw [Y.id.isGraph.total,cy]; rfl)
  have snd : D.charge ((X.snd Y).map R) = D.charge R :=
    (charge_map (h := h) (h.snd p hd h.right)).trans (by erw [← Y.id.im_via_graph, Ob.im_id,cy])
  obtain ⟨g,i⟩ := charge_graph D.charge
    (w.tor_red hd _).strict (w.tor_red hd _).strict le cx cy fst snd
  have s : w.Specializable d a.tgt b.tgt (D.η.ob a.tgt).id := by
    obtain ⟨f,o,eq⟩ := g.exists_arr
    exact ⟨f,hd,a.bundle_tgt,b.bundle_tgt,⟨rfl,h.eta⟩,o,eq.symm⟩
  exact ⟨s,i _ s.specializes.on' s.specializes.graph.symm⟩

omit [W.Strict] [L.FractionLaws] [L.CutLaws] [L.ArrowLaws] in
private theorem right_graph (h : LocalMatch v d a b x y e l) (w : D.Place) (hd : 0 ≤ d) :
    w.spec d (b.tgt ⊞ b.tgt) (D.η.ob a.tgt).id.graph = (w.red d b.tgt).id.graph :=
  h.eta.symm ▸ spec_diagonal w hd b.bundle_tgt

/-- Compatibility of induced local arrows with the specialization iso. -/
theorem cross
    (h : LocalMatch v d a b x y e l) (h' : LocalMatch v d a' b' x' y' e' l')
    (p : L.Specializes (fun _ => v) w) (hd : 0 ≤ d)
    {f g} {F G} (hf : (p.red hd a).Arr (p.red hd a') f F)
    (hg : (p.red hd b).Arr (p.red hd b') g G)
    (sq : ∀ᶠ i in U, Square v d (x i) (y i) (e i) (x' i) (y' i) (e' i) (f i) (g i)) :
    G ⊚ w.shadow d a.tgt b.tgt (D.η.ob a.tgt).id =
      w.shadow d a'.tgt b'.tgt (D.η.ob a'.tgt).id ⊚ F := by
  have k : h.Arrows p hd h' F G := ⟨_,_,hf,hg,sq⟩
  have gg := k.block.gap (graph_le h) (graph_le h')
  have s := (h.spec p hd).1.specializes
  have s' := (h'.spec p hd).1.specializes
  simp only [Ultra.BLink.tgt_plus, s.graph, s'.graph, right_graph h w hd,
    right_graph h' w hd] at gg
  have os := s.on'
  have os' := s'.on'
  have o : F :ₒ w.red d a.tgt ⟶ w.red d a'.tgt := hf.on
  have r : G :ₒ w.red d b.tgt ⟶ w.red d b'.tgt := hg.on
  have localS : D.charge.Strict (w.shadow d a.tgt b.tgt (D.η.ob a.tgt).id).graph := by
    apply D.charge.loc.local_graph_iff.mpr
    rw [os.src]; exact (w.tor_red hd _).strict
  rwₒ [← Arr.map_graph_le_iff]
  apply (D.charge.loc.gap_eq_zero (localS.map _)).mp
  rw [Charge.loc_gap,gg]
  apply D.charge.loc.gap_of_le
  rwₒ [Arr.map_graph_le_iff, Arr.comp_id, Arr.id_comp]

end OAI.NumberTheory.BSD.RADCOM.Renew.LocalMatch
