module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Strict

/-!
# A strict row mesh gives a row limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Mesh

open Filter
open scoped Ac Topology

section
variable {D : Ac.{0}} {A B X Y Z T : D}

/-- Equality of typed arrows, allowing endpoint equalities. -/
inductive Fits : {A B : D} → Mor A B → {X Y : D} → Mor X Y → Prop
  | refl {A B : D} (f : Mor A B) : Fits f f

namespace Fits

private structure Wire (D : Ac.{0}) where
  a : D
  b : D
  f : Mor a b

private lemma eq {f : Mor A B} {g : Mor X Y} (h : Fits f g) :
    (⟨_, _, f⟩ : Wire D) = ⟨_, _, g⟩ := by cases h; rfl

lemma out {f : Mor A B} {g k : Mor X Y} (h : Fits f g) (h' : Fits f k) : g = k := by
  cases h.eq.symm.trans h'.eq; rfl

lemma seq {f : Mor A B} {g : Mor B T} {f' : Mor X Y} {g' : Mor Y Z}
    (h : Fits f f') (h' : Fits g g') : Fits (f ≫ₐ g) (f' ≫ₐ g') := by
  cases h; cases h'; constructor

lemma tensor [Tensor D] {U V : D} {f : Mor A B} {g : Mor U T} {f' : Mor X Y} {g' : Mor V Z}
    (h : Fits f f') (h' : Fits g g') : Fits (f ⊗ₐ g) (f' ⊗ₐ g') := by
  cases h; cases h'; constructor

lemma map {U V : D} {f : Mor A B} {g : Mor U T} {f' : Mor X Y} {g' : Mor V Z}
    (h : Fits f f') (h' : Fits g g') : Fits (bip.map f g) (bip.map f' g') := by
  cases h; cases h'; constructor

end Fits

private def ar (f : Mor A B) : Fits.Wire D := ⟨_, _, f⟩

private lemma con1 (g : D → Fits.Wire D) (a : A = X) :
    Fits (g A).f (g X).f := by subst a; constructor
private lemma con2 (g : D → D → Fits.Wire D) (a : A = X) (b : B = Y) :
    Fits (g A B).f (g X Y).f := by subst a b; constructor
private lemma con3 (g : D → D → D → Fits.Wire D) (a : A = X) (b : B = Y) (c : T = Z) :
    Fits (g A B T).f (g X Y Z).f := by subst a b c; constructor

end

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C] {G : SG.{0,0}}
variable (u : Ultrafilter I) (L : LabelCat C G) [L.Law]
variable (D : I → Ac.{0}) [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
variable {L D}

def Site (M : Mesh L D) (A : Row L.cat) (i) (X : Row (D i)) : Prop :=
  M.atom.eval A.obj i = X.obj ∧ M.grade A i = X.grade

def Rep (M : Mesh L D) (a : ∀ i, Row (D i)) (A : Row L.cat) : Prop :=
  ∀ᶠ i in u, M.Site A i (a i)

def Mark (M : Mesh L D) {A B : Row L.cat} (e : Row.Iso A B) (i : I) {X Y : Row (D i)} (f : X.Iso Y) : Prop :=
  Fits (M.map A B i e.hom) f.hom

variable {u} {M : Mesh L D} {A B E H : Row L.cat}

lemma Mark.unique {e : A.Iso B} {i} {X Y : Row (D i)} {f f' : X.Iso Y}
    (h : M.Mark e i f) (k : M.Mark e i f') : f = f' :=
  Row.Iso.ext (Fits.out h k)

namespace Strict
variable (S : M.Strict u) {a b : ∀ i, Row (D i)}
include S

lemma ae_dim (h : M.Rep u a A) : ∀ᶠ i in u, A.dim = (a i).dim := by
  filter_upwards [h, S.active_dim A] with i hi k
  rw [← k.2, hi.2, hi.1]
  rfl

lemma ae_same (ha : M.Rep u a A) (hb : M.Rep u b B) (h : A.Same B) :
    ∀ᶠ i in u, (a i).Same (b i) := by
  filter_upwards [ha, hb, S.same h] with i hi ki eq
  exact hi.2.symm.trans (eq.trans ki.2)

lemma ex_mark (ha : M.Rep u a A) (hb : M.Rep u b B) (e : A.Iso B) :
    ∀ᶠ i in u, ∃ f : (a i).Iso (b i), M.Mark e i f ∧ M.Mark e.symm i f.symm := by
  filter_upwards [ha, hb, S.ae_same ha hb e.same,
    S.seq A B A e.hom e.inv, S.seq B A B e.inv e.hom, S.id A, S.id B]
    with i h k t s s' d d'
  rw [e.hom_inv, d] at s
  rw [e.inv_hom, d'] at s'
  obtain ⟨h, -⟩ := h
  obtain ⟨k, -⟩ := k
  generalize a i = x, b i = y at *
  cases x; cases y
  cases h; cases k
  exact ⟨⟨⟨_, _, s.symm, s'.symm⟩, t⟩, Fits.refl _, Fits.refl _⟩

omit S in
lemma rep_iff (ha : M.Rep u a A) : M.Rep u b A ↔ ∀ᶠ i in u, a i = b i := by
  constructor
  · intro hb
    filter_upwards [ha, hb] with i h k
    exact Row.ext (h.1.symm.trans k.1) (h.2.symm.trans k.2)
  · intro hb
    filter_upwards [ha, hb] with i h k
    rwa [← k]

lemma surj (A) : ∃ a, M.Rep u a A := by
  classical
  refine ⟨fun i => if h : Rows.Active (M.grade A i) (M.atom.eval A.obj i)
    then ⟨_, _, h⟩ else 1, ?_⟩
  filter_upwards [S.active_dim A] with i hi
  rw [dite_eq_left hi.1]
  exact ⟨rfl, rfl⟩

lemma ratio (ha : M.Rep u a A) (hb : M.Rep u b B) :
    Tendsto (fun i => (a i).dim / (b i).dim) u (𝓝 (A.dim / B.dim)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.ae_dim ha, S.ae_dim hb] with i h k using congrArg₂ (· / ·) h k

lemma rep_one : M.Rep u (fun _ => 1) 1 :=
  S.one.mono fun _ h => ⟨rfl, h⟩

lemma rep_mul (ha : M.Rep u a A) (hb : M.Rep u b B) :
    M.Rep u (fun i => a i * b i) (A * B) := by
  filter_upwards [ha, hb, S.mul A B] with i h k hi
  exact ⟨congrArg₂ tObj h.1 k.1, hi.trans (congrArg₂ (· * ·) h.2 k.2)⟩

lemma rep_sum (ha : M.Rep u a A) (hb : M.Rep u b B) (t : A.Same B)
    (g : ∀ i, (a i).Same (b i)) :
    M.Rep u (fun i => (g i).sum) t.sum := by
  filter_upwards [ha, hb, S.sum t] with i h k hi
  exact ⟨congrArg₂ bip h.1 k.1, hi.trans h.2⟩

omit S in
lemma mark_of {i} {X Y : Row (D i)} {e : A.Iso B} {f : X.Iso Y} {z}
    (hz : M.map A B i e.hom = z) (h : Fits z f.hom) :
    M.Mark e i f := by subst hz; exact h

lemma mark_refl (ha : M.Rep u a A) :
    ∀ᶠ i in u, M.Mark (.refl A) i (.refl (a i)) := by
  filter_upwards [ha, S.id A] with i h hi using mark_of hi (con1 (fun x => ar (aid x)) h.1)

lemma mark_trans (e : A.Iso B) (e' : B.Iso E) (x : ∀ i, Row (D i)) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (b i), M.Mark e i f → ∀ f' : (b i).Iso (x i), M.Mark e' i f' →
      M.Mark (e.trans e') i (f.trans f') := by
  filter_upwards [S.seq A B E e.hom e'.hom] with i hi
  exact fun _ h _ k => mark_of hi (Fits.seq h k)

variable {x y : ∀ i, Row (D i)}

lemma mark_mul (e : A.Iso E) (e' : B.Iso H) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (x i), M.Mark e i f → ∀ f' : (b i).Iso (y i), M.Mark e' i f' →
      M.Mark (e.mul e') i (f.mul f') := by
  filter_upwards [S.tensor A E B H e.hom e'.hom] with i hi
  exact fun _ h _ k => mark_of hi (Fits.tensor h k)

lemma mark_sum (e : A.Iso E) (e' : B.Iso H) (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in u, ∀ f : (a i).Iso (x i), M.Mark e i f → ∀ f' : (b i).Iso (y i), M.Mark e' i f' →
      M.Mark (e.sum e' h) i (f.sum f' (g i)) := by
  filter_upwards [Paint.map h (h.via e e') (S.map_paint e.hom) (S.map_paint e'.hom)] with i hi
  exact fun _ t _ k => mark_of hi (Fits.map t k)

lemma mark_sumAssoc (ha : M.Rep u a A) (hb : M.Rep u b B) (hx : M.Rep u x E) (h : A.Same B)
    (h' : B.Same E) (g : ∀ i, (a i).Same (b i)) (g' : ∀ i, (b i).Same (x i)) :
    ∀ᶠ i in u, M.Mark (.sumAssoc h h') i (.sumAssoc (g i) (g' i)) := by
  filter_upwards [ha, hb, hx, S.sumAssoc h h'] with i p q r hi
  exact mark_of hi (con3 (fun a b c => ar (bip.assoc a b c).hom) p.1 q.1 r.1)

lemma mark_sumComm (ha : M.Rep u a A) (hb : M.Rep u b B)
    (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in u, M.Mark (.sumComm h) i (.sumComm (g i)) := by
  filter_upwards [ha, hb, S.swap h] with i p q hi
  exact mark_of hi (con2 (fun a b => ar (bip.swap a b).hom) p.1 q.1)

lemma mark_mulAssoc (ha : M.Rep u a A) (hb : M.Rep u b B) (hx : M.Rep u x E) :
    ∀ᶠ i in u, M.Mark (.mulAssoc A B E) i (.mulAssoc (a i) (b i) (x i)) := by
  filter_upwards [ha, hb, hx, S.assoc A B E] with i p q r hi
  exact mark_of hi (con3 (fun a b c => ar (tAssoc a b c).hom) p.1 q.1 r.1)

lemma mark_mulComm (ha : M.Rep u a A) (hb : M.Rep u b B) :
    ∀ᶠ i in u, M.Mark (.mulComm A B) i (.mulComm (a i) (b i)) := by
  filter_upwards [ha, hb, S.braid A B] with i p q hi
  exact mark_of hi (con2 (fun a b => ar (tBraid a b).hom) p.1 q.1)

lemma mark_oneMul (ha : M.Rep u a A) :
    ∀ᶠ i in u, M.Mark (.oneMul A) i (.oneMul (a i)) := by
  filter_upwards [ha, S.lunit A] with i p hi
  exact mark_of hi (con1 (fun a => ar (tLUnit a).hom) p.1)

lemma mark_mulOne (ha : M.Rep u a A) :
    ∀ᶠ i in u, M.Mark (.mulOne A) i (.mulOne (a i)) := by
  filter_upwards [ha, S.runit A] with i p hi
  exact mark_of hi (con1 (fun a => ar (tRUnit a).hom) p.1)

lemma mark_sumMul (ha : M.Rep u a A) (hb : M.Rep u b B) (hx : M.Rep u x E)
    (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in u, M.Mark (.sumMul h E) i (.sumMul (g i) (x i)) := by
  filter_upwards [ha, hb, hx, S.sumMul h E] with i p q r hi
  exact mark_of hi (con3 (fun a b c => ar ((tRight c).bipIso a b).hom) p.1 q.1 r.1)

lemma mark_mulSum (ha : M.Rep u a A) (hb : M.Rep u b B) (hx : M.Rep u x E)
    (h : B.Same E) (g : ∀ i, (b i).Same (x i)) :
    ∀ᶠ i in u, M.Mark (.mulSum A h) i (.mulSum (a i) (g i)) := by
  filter_upwards [ha, hb, hx, S.mulSum A h] with i p q r hi
  exact mark_of hi (con3 (fun a b c => ar ((tLeft a).bipIso b c).hom) p.1 q.1 r.1)

lemma mark_shear (ha : M.Rep u a A) :
    ∀ᶠ i in u, M.Mark (.shear (.refl A) (aid _)) i (.shear (.refl (a i)) (aid _)) := by
  filter_upwards [ha, S.shear A] with i p hi
  exact mark_of hi (con1 (fun a => ar (bip.shear (aid a)).hom) p.1)

/-- The strict mesh presents limiting rows. -/
def limit : Row.Limit u D L.cat where
  Rep := M.Rep u
  Mark := M.Mark
  surj := S.surj
  rep_iff := rep_iff
  ae_same := S.ae_same
  tendsto_ratio h k _ := S.ratio h k
  rep_one := S.rep_one
  rep_mul := S.rep_mul
  rep_sum := S.rep_sum
  ae_mark ha hb e := (S.ex_mark ha hb e).mono fun _ ⟨f, hf, _⟩ =>
    ⟨f, hf, fun _ h => h.unique hf⟩
  mark_symm ha hb e := (S.ex_mark ha hb e).mono fun _ ⟨_, hf, k⟩ _ h =>
    h.unique hf ▸ k
  mark_refl := S.mark_refl
  mark_trans _ _ _ e g := S.mark_trans e g _
  mark_mul _ _ _ _ := S.mark_mul
  mark_sum _ _ _ _ := S.mark_sum
  mark_sumAssoc := S.mark_sumAssoc
  mark_sumComm := S.mark_sumComm
  mark_mulAssoc := S.mark_mulAssoc
  mark_mulComm := S.mark_mulComm
  mark_oneMul := S.mark_oneMul
  mark_mulOne := S.mark_mulOne
  mark_sumMul := S.mark_sumMul
  mark_mulSum := S.mark_mulSum
  mark_shear := S.mark_shear

end Strict
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Mesh
