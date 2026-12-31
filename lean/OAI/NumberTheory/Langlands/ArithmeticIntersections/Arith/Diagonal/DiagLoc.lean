module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Compare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps

/-! # Loc is actual extension along a diagonal -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

variable {I : Type} {U : UFrame I} {R S : Arith}
    {p : Passage U (fun _ => R) S} {m : Map R S} (d : Diagonal p m)

private lemma gm (A B) {f} (hf : Bundle.Integral A B f) :
    (d.bridge A).GenMor (d.bridge B) (fun _ => f) (m.g.map f) := by
  obtain ⟨a,rfl⟩ := hf
  have h := (d.bridge A).GenMor_mor (d.bridge B) (fun _ => a)
  rw [d.mor,m.bundle_map] at h
  exact h

private lemma pairing (A : R.Bundle) (x z : Form A.gen) (hx : x ≤ z) (ha : A.form ≤ z) :
    (d.bridge A).FormPair (fun _ => x) (m.form x) := by
  have a := gm d x.rep z.rep (f := aid _)
    ((Bundle.integral_form ..).mp <| (Form.le_iff ..).mp (show x.rep.form ≤ z.rep.form by rwa [x.form_rep,z.form_rep]))
  have b := gm d A z.rep (f := aid _)
    ((Bundle.integral_form ..).mp <| (Form.le_iff ..).mp (show A.form ≤ z.rep.form by rwa [z.form_rep]))
  rw [AF.map_aid] at a b
  have b' := b.inverse (f' := fun _ => aid _) (g' := aid _)
    (.of_forall fun _ => ⟨Mor.aid_seq _, Mor.aid_seq _⟩) (Mor.aid_seq _) (Mor.aid_seq _)
  have c := a.seq b'
  change (d.bridge x.rep).GenMor (d.bridge A)
    (fun _ => (aid A.gen).seq (aid _))
    ((aid (m.bundle A).gen).seq (aid _)) at c
  rw [Mor.aid_seq,Mor.aid_seq] at c
  have h := Bridge.GenMor.form_pair (b := d.bridge x.rep) (c := d.bridge A)
    (f := fun _ => IsoA.refl _) (g := IsoA.refl _) c
  rw [Form.reframe_refl, Form.reframe_refl, ← m.form_bundle] at h
  simpa only [Form.form_rep] using h

variable {v : R.Place} {w : S.Place}
    (br : PlaceBridge p (fun _ => v) w) (h : m.place v = w)

private lemma latPair {A} (x : v.Lat A) :
    br.LatPair (d.bridge A) (fun _ => x) (m.lat h x) :=
  pairing d A x.form (x ⊔ 0).form
    (show x ≤ x ⊔ 0 from le_sup_left)
    (show 0 ≤ x ⊔ 0 from le_sup_right)

variable [HaveSys] [GoodModelAPI]

private lemma locRow {A} (x : v.system A) :
    br.Loc (d.row A) (fun _ => x) (m.loc h x) := by
  intro ε he
  obtain ⟨y,hy⟩ := (v.denseRange_pt A).exists_dist_lt x he
  obtain ⟨a,b,⟨lo,_⟩,hi,_⟩ := y.exists_bounds y
  have hl : v.scalarLat _ (min (min a b) b) ≤ y := (Place.Lat.scalar_mono (le_trans (min_le_left ..)
      (min_le_left ..))).trans lo
  obtain ⟨X,hX⟩ := (v.growEquiv (min a b) b A.bdl).surjective ⟨y,hl,hi⟩
  have e : v.grow _ _ _ X = y := congrArg Subtype.val hX
  subst y
  refine ⟨_,_,(fun _ => X),min_le_right _ _,Filter.Eventually.of_forall (fun _ => hy),?_⟩
  rw [(br.grow _ _ _ _).unique (d.latPair br h _), ← m.loc_pt]
  exact ((m.loc h).dist_map ..).trans_lt hy

theorem compare_loc {A B} (q : RowBridge p (fun _ => A) B) (x : v.system A) :
    br.Loc q (fun _ => x) (w.system.act (d.compare q) (m.loc h x)) := by
  simpa using (d.locRow br h x).act (d.compare_akin q)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

