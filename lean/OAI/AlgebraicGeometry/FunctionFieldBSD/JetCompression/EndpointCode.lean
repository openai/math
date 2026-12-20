module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.PanelCode
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Pi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Catalog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet

/-!
 # The catalog and jet iteration
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Coding Endpoint Carrier

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
  {R : P.Path} {q : Setup d} {c : ℤ} {j a r : ℕ} {hj : 0 < j}
  {M : ((R.jetF j).D q.m).Mod}

namespace Panel.Path

structure Strong (R : P.Path) (q : Setup d) {j : ℕ} (hj : 0 < j) (r : ℕ)
    (M : ((R.jetF j).D q.m).Mod) : Prop where
  suitable : (R.node q hj).Suitable (M.twist ((R.jetF j).HD q.m ^ q.s))
  good : (R.code q hj M).Good q r

lemma iter_code [Extraction] {L : (P.D q.m).Mod} (hl : P.Good q.mpos c r L)
    (hp : P.Supports q c) (h : ModSh.IterExt (L.fwd (R.closedD hj q.m)) a M) :
    R.Strong q hj (a * r) M ∧ (P.code q L).Iter q a (R.code q hj M) := by
  obtain ⟨hs,hg⟩ := hl.code hp
  have := (R.hyp_closedD hj q.m).closed
  obtain ⟨hm,hi⟩ := (R.change_node q hj).iter_twist
    (R.closedD hj q.m).isClosedEmbedding ((R.jetF j).carrierX_pow q.m)
    (L := (R.jetF j).HD q.m ^ q.s) (by rw [map_pow, BFlag.carrier_HD]) hs h
  exact ⟨⟨hm,Extraction.iter hg hi⟩,hi⟩

end Panel.Path

namespace Endpoint

variable [Fact (ringChar k).Prime] [IsAlgClosed k] [PushGood] [Extraction]

lemma Tame.strong (ht : Tame R hj q.mpos c r M) (hp : P.Supports q c) :
    R.Strong q hj (j * r) M :=
  (Panel.Path.iter_code ht.good hp ((PushGood.laws P).layers R hj ht.vb.vb)).1

namespace Templates

variable {n : ℕ} (T : Templates R hj q.mpos c n) (x : Extractor k q)

/-- The small catalog, independent of carrier label. -/
def catalog : Catalog k q.Λ where
  Idx := Fin T.size
  item i := x.out (R.code q hj (T.model i))

lemma catalog_size (hp : P.Supports q c) :
    (T.catalog x).size ≤ n * (j * n * q.P^2) := by
  have e (i : Fin T.size) := x.dim ((T.tame i).strong hp).good
  change (∑ i, Module.finrank k (x.out (R.code q hj (T.model i))).V) ≤ _
  simp [e]
  exact Nat.mul_le_mul T.size_le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ T.rank_le))

lemma catalog_app (hp : P.Supports q c)
    (gm : (R.code q hj M).Good q (j*r)) (h : T.Covers r M) :
    App (T.catalog x) (5/q.N) (x.out (R.code q hj M)) := by
  obtain ⟨L,B,i,hL,⟨f,hf⟩,hit,g,hg⟩ := h
  have hl := hL.strong hp
  have hi : (R.code q hj L).Iter q T.b (R.code q hj B) :=
    (Node.iter_code ((R.jetF j).carrierX_pow q.m) hl.suitable
      (Node.iterExt_twist hit _)).2
  have gb := Extraction.iter hl.good hi
  rw [mul_left_comm] at gb
  have hb : App (T.catalog x) (1/q.N) (x.out (R.code q hj B)) :=
    (App.item (C := T.catalog x) i).near
      (x.hom gb ((T.tame i).strong hp).good ((R.node q hj).map q (g.twist _)) (fun a =>
        ((R.node q hj).map_corner_bijective _ _ a (hg _)).1)).symm (by rw [zero_add])
  have al := x.app_copies hl.good (x.iter hl.good hi hb) (Fin r)
  obtain ⟨w,hw⟩ := (R.node q hj).copies_hom q f (fun _ => hf _) ((R.jetF j).HD q.m ^ q.s)
  have gl := hl.good.copies (Fin r)
  rw [show Fintype.card (Fin r) * (j*T.a) = Fintype.card (Fin T.a)*(j*r) by
    simp only [Fintype.card_fin]; ring] at gl
  have am := al.near (x.hom gl (gm.copies _) w hw) le_rfl
  have : NeZero T.a := ⟨T.pos_a.ne'⟩
  exact (x.app_of_copies gm am).mono (le_of_eq (by ring))

end Templates
end Endpoint

lemma Carrier.covers_equiv {m n : ℕ} {hm : 0 < m} {T : Templates R hj hm c n}
    {E E' : ((R.jetF j).D m).Mod} (h : T.Covers r E) (e : E.Equiv E') : T.Covers r E' := by
  obtain ⟨L,B,i,hL,⟨f,hf⟩,rest⟩ := h
  let g := ModSh.Equiv.piCongrRight fun _ : Fin T.a => e
  exact ⟨L,B,i,hL,⟨g.toHom.comp f, fun b => (g _).bijective.comp (hf b)⟩,rest⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD
