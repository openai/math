module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Intervals of forms

For fixed A and form L ≤ A.form, `A.shadow L` is the corresponding full-generic
subobject of A.obj. `A.shades` is the resulting order isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Bundle

variable (A : R.Bundle) {L : Form A.gen}

theorem integral_of_le (h : L ≤ A.form) : L.rep.Integral A (aid _) :=
  h _ _ ((L.accepts_iff ..).mpr (integral_aid ..))

/-- Inclusion of representative of a lesser form. -/
def fromForm (h : L ≤ A.form) : Mor L.rep.obj A.obj :=
  (A.integral_of_le h).lift

@[simp] theorem map_fromForm (h : L ≤ A.form) :
    L.rep.map A (A.fromForm h) = aid _ :=
  (A.integral_of_le h).map_lift

theorem fromForm_monic (h : L ≤ A.form) : (A.fromForm h).Monic :=
  (monic_map_iff ..).mp (by rw [map_fromForm]; exact (Mor.IsIso.aid _).monic)

open Classical in
/-- Image if L ≤ A.form, else bottom. -/
def shadow (L : Form A.gen) : Sb A.obj :=
  if h : L ≤ A.form then (A.fromForm h).range else ⊥

theorem range_fromForm (h : L ≤ A.form) : (A.fromForm h).range = A.shadow L :=
  by rw [shadow, dite_eq_left h]

theorem deg_shadow (h : L ≤ A.form) : R.deg (A.shadow L).obj = L.deg := by
  rw [← A.range_fromForm h, R.deg_range_of_monic (A.fromForm_monic h)]
  rfl

theorem fiber_shadow (h : L ≤ A.form) : A.fiber (A.shadow L) = ⊤ := by
  rw [← A.range_fromForm h, fiber_range L.rep, map_fromForm, Mor.range_aid]

theorem range_le_shadow_iff (h : L ≤ A.form) (B : R.Bundle) (f : Mor B.obj A.obj) :
    f.range ≤ A.shadow L ↔ B.Integral L.rep (B.map A f) := by
  rw [← A.range_fromForm h]
  constructor
  · intro k
    obtain ⟨g, rfl⟩ := (A.fromForm_monic h).exists_lift _ k
    exact ⟨g, by rw [map_seq B L.rep, map_fromForm, Mor.seq_aid]⟩
  · rintro ⟨g, k⟩
    have : g ≫ₐ A.fromForm h = f := (map_injective B A)
      (by rw [map_seq B L.rep, map_fromForm, Mor.seq_aid, k])
    rw [← this]
    exact Mor.range_seq_le ..

theorem push_shadow_le_iff (h : L ≤ A.form) (B : R.Bundle)
    {M : Form B.gen} (k : M ≤ B.form) (f : Mor A.obj B.obj) :
    f.push (A.shadow L) ≤ B.shadow M ↔ L.Integral M (A.map B f) := by
  rw [← A.range_fromForm h, ← Mor.range_seq, B.range_le_shadow_iff k L.rep,
    map_seq L.rep A, map_fromForm, Mor.aid_seq]
  rfl

theorem shadow_le_shadow {M : Form A.gen} (h : L ≤ A.form) (k : M ≤ A.form) :
    A.shadow L ≤ A.shadow M ↔ L ≤ M := by
  simpa [← Form.le_iff] using A.push_shadow_le_iff h A k (aid _)

@[simp] theorem shadow_self : A.shadow A.form = ⊤ := by
  apply top_unique
  rw [← Mor.range_aid, A.range_le_shadow_iff le_rfl A, map_aid]
  exact A.integral_toRep

theorem shadow_reframe (B : R.Bundle) (e : IsoA B.gen A.gen) (f : Mor B.obj A.obj)
    (hf : B.map A f = e.hom) :
    B.form.reframe e ≤ A.form ∧ A.shadow (B.form.reframe e) = f.range := by
  have h : B.form.reframe e ≤ A.form := by
    rw [Form.reframe_le_iff, integral_form]
    exact ⟨_, hf⟩
  refine ⟨h, le_antisymm ?_ ?_⟩
  · obtain ⟨g, hg⟩ := Bundle.Integral.seq (B.form.integral_reframe_inv e) B.integral_ofRep
    have k : g ≫ₐ f = A.fromForm h := by
      apply (B.form.reframe e).rep.map_injective A
      rw [map_seq _ B, hg, hf, Mor.seq_aid, map_fromForm, e.inv_hom]
      rfl
    rw [← range_fromForm A h, ← k]
    exact Mor.range_seq_le ..
  · rw [A.range_le_shadow_iff h B, hf]
    simpa using B.integral_toRep.seq (B.form.integral_reframe_hom e)

theorem push_shadow (h : L ≤ A.form) (B : R.Bundle) (e : IsoA A.gen B.gen)
    (f : Mor A.obj B.obj) (hf : A.map B f = e.hom) :
    f.push (A.shadow L) = B.shadow (L.reframe e) := by
  rw [← A.range_fromForm h, ← Mor.range_seq]
  have k : L.rep.map B (A.fromForm h ≫ₐ f) = e.hom := by
    rw [map_seq _ A, map_fromForm, Mor.aid_seq, hf]
  simpa only [Form.form_rep] using (B.shadow_reframe L.rep e _ k).2.symm

theorem exists_shadow (U : Sb A.obj) (h : A.fiber U = ⊤) :
    ∃ L ≤ A.form, A.shadow L = U := by
  let B := A.sub U (aid _) (Mor.IsIso.aid _).monic (by rw [h, Mor.range_aid])
  obtain ⟨h1, h2⟩ := A.shadow_reframe B (.refl _) U.incl (sub_map ..)
  exact ⟨_, h1, h2.trans U.range_incl⟩

def shades : Set.Iic A.form ≃o {U : Sb A.obj // A.fiber U = ⊤} :=
  let emb : Set.Iic A.form ↪o {U : Sb A.obj // A.fiber U = ⊤} :=
    OrderEmbedding.ofMapLEIff (fun l => ⟨_, A.fiber_shadow l.2⟩)
      (fun l m => A.shadow_le_shadow l.2 m.2)
  OrderIso.ofSurjective emb fun ⟨u, h⟩ => by
    obtain ⟨l, hl, k⟩ := A.exists_shadow u h
    exact ⟨⟨l, hl⟩, Subtype.ext k⟩

@[simp] theorem deg_form : A.form.deg = A.deg := by
  rw [← A.deg_shadow (L := A.form) le_rfl, shadow_self, R.deg_top]; rfl

end Bundle

namespace Form

variable {P Q : R.G} (L : Form P) (M : Form Q)

@[simp] theorem deg_reframe (e : IsoA P Q) : (L.reframe e).deg = L.deg := by
  rw [reframe, Bundle.deg_form]; rfl

@[simp] theorem deg_tensor :
    (L.tensor M).deg = R.rank P * M.deg + L.deg * R.rank Q := by
  rw [tensor, Bundle.deg_form]
  change R.deg (L.rep.obj ⊗ₒ M.rep.obj) = L.rep.rank * M.deg + L.deg * M.rep.rank
  rw [R.deg_tensor, Bundle.rank_eq_rk, Bundle.rank_eq_rk]; rfl

@[simp] theorem deg_bip : (L.bip M).deg = L.deg + M.deg := by
  rw [bip, Bundle.deg_form]
  exact R.deg_bip L.rep.obj M.rep.obj

end Form

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
