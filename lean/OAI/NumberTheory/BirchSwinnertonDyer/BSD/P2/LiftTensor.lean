module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Envelope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift.Stage.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OpsAssembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Fragments
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow

/-!
Decode the tensor envelope. Transfer the entropy inequality from purification
to sensors on tensor rectangles; copy square tables through the cap for
comparison with a translated full sharp system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat

namespace Lift.Stage


attribute [local instance 2000] Preorder.smallCategory

open Ops Purify
open BirchSwinnertonDyer.CategoryTheory.Subobject (push)

variable {K : Type} [Fintype K] {S : Stage K}
variable {C : Type*} [Category* C] [Abelian C] [Length C]

lemma by_mono {A B : Type*} {X Y : C} (f : X ⟶ Y) [Mono f]
    (v : A → Subobject X) (w : B → Subobject Y) (g : A → LatTerm B)
    (h : ∀ i, push f (v i) = (g i).eval w) (e : LatTerm A) :
    size (e.eval v) = size ((e.subst g).eval w) := by
  rw [← size_push_of_mono f, e.map_eval _ (Subobject.push_inf f) (Subobject.push_sup f),
    e.eval_subst, funext h]


def clip (p : S.Small) (d : Pole) : S.Small :=
  ⟨(p.val - d) ⊓ p.val, show _ ≤ S.t • Pole.H from inf_le_right.trans p.property⟩

def prism (p q : S.Small) (d : Pole × Pole) : S.Duo :=
  .inf (.atom (false, clip p d.1)) (.atom (true, clip q d.2))

def scan (p q : S.Small) (e : LatTerm (Pole × Pole)) :=
  S.table S.t (e.subst (prism p q))

lemma scan_eq (W : PairSheet C) (t : S.table = W.pairTable)
    (p q : S.Small) : W.table (p.val,q.val) = scan p q := by
  funext e
  rw [scan, t]
  have top : (p.val,q.val) ≤ pairTop S.t := ⟨p.property,q.property⟩
  refine by_mono (W.incl top) _ _ _ ?_ _
  intro d
  have le : ((clip p d.1).val,(clip q d.2).val) ≤ (p.val,q.val) :=
    by simp [Prod.le_def, clip]
  exact (W.push_cut le top).trans (W.cut_eq_cell_inf _)


variable [MonoidalCategory C] [SymmetricCategory C]
variable {X : C}

lemma fit_of_envelope [Length.Complete C] (E : Envelope S.blueprint S.t X) :
    S.Fit E.unary :=
  S.fit_of_laws (E.via_fills (tensorPi.singleton () _)).toLaws (.refl _)

def pairSide (v : S.Uno → Subobject X) (l : PairLeaf S.t) :=
  side l.1 (v (.wire l.2))

variable [TensorExact C]

lemma pair_size [Length.Complete C] [Length.Multiplicative C]
    (E : Envelope S.blueprint S.t X) (d : S.Duo) :
    size (d.eval (pairSide E.unary)) = S.table S.t d := by
  unfold pairSide
  simp_rw [← E.pair]
  refine (S.binary_size (E.via_fills (boolIso X)).toLaws (.refl _) d).trans ?_
  rw [len_tensor, E.length, ← sq, mul_div_cancel₀ _ (pow_ne_zero _ S.pos.ne')]

namespace Decoder

variable (D : Decoder S X) {p q : Pole}

section
omit [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
lemma small_clip (hp : p ≤ D.cap) (d) :
    D.small ((p-d) ⊓ p) = clip (D.small p) d := by
  apply Subtype.ext
  simp only [D.small_val hp, clip, D.small_val (inf_le_right.trans hp), inf_sub]
  rw [sub_right_comm]


lemma piece_clip (hp : p ≤ D.cap) (d) :
    D.piece ((p-d) ⊓ p) = D.v (.wire (clip (D.small p) d)) := by
  rw [piece, D.small_clip hp]
  rfl

end

omit [SymmetricCategory C] in
lemma prism_pair (hp : p ≤ D.cap) (hq : q ≤ D.cap) (d : Pole × Pole) :
    (prism (D.small p) (D.small q) d).eval (pairSide D.v) =
      (D.piece ((p-d.1) ⊓ p)).tensor (D.piece ((q-d.2) ⊓ q)) := by
  simp [prism, pairSide, side, D.piece_clip hp, D.piece_clip hq, ← Subobject.tensor_inf_inf]



omit [Length C] [SymmetricCategory C] in
private lemma push_square (W : Wire C) {r s : Pole}
    (f : W.obj p ⟶ X) (g : W.obj q ⟶ X) (l : r ≤ p) (m : s ≤ q) :
    push (f ⊗ₘ g) (W.square.cut (show (r,s) ≤ (p,q) from ⟨l,m⟩)) =
      (push f (W.cut l)).tensor (push g (W.cut m)) :=
  (congrArg (push (f ⊗ₘ g)) (W.square_cut (show (r,s) ≤ (p,q) from ⟨l,m⟩))).trans
    (Subobject.push_tensor ..)

omit [SymmetricCategory C] in
lemma push_lower (d : Pole × Pole) :
    push (D.emb p ⊗ₘ D.emb q) (D.W.square.lower (p,q) d) =
      (D.piece ((p-d.1) ⊓ p)).tensor (D.piece ((q-d.2) ⊓ q)) := by
  have a : (p-d.1) ⊓ p ≤ p := inf_le_right
  have b : (q-d.2) ⊓ q ≤ q := inf_le_right
  exact (push_square D.W (D.emb p) (D.emb q) a b).trans
    (congrArg₂ _ (D.emb_cut a) (D.emb_cut b))

variable [Length.Complete C] [Length.Multiplicative C] {E : Envelope S.blueprint S.t X}

lemma table_eq (h : E.unary = D.v) (hp : p ≤ D.cap) (hq : q ≤ D.cap) :
    D.W.square.table (p,q) = scan (D.small p) (D.small q) := by
  funext e
  rw [scan, ← pair_size E, h]
  exact by_mono (D.emb p ⊗ₘ D.emb q) (D.W.square.lower (p,q)) _ _
    (fun d => (D.push_lower d).trans (D.prism_pair hp hq d).symm) e

lemma compare (h : E.unary = D.v)
    (w : Joint.Witness) (t : S.table = w.V.pairTable)
    (hp : p ≤ D.cap) (hq : q ≤ D.cap) :
    D.W.square.table (p,q) = (w.translate D.offset D.offset_width).V.table (p,q) := by
  rw [D.table_eq h hp hq, ← scan_eq _ t, D.small_val hp, D.small_val hq]
  exact (w.V.table_translate (D.offset,D.offset) (p,q)).symm

variable (I : Type) [Finite I]

def full :=
  Sensor.rect (fun _ : I => D.W.obj D.cap) (fun _ => D.basic)

lemma entropy_full (h : E.unary = D.v) : EntropyLaw (D.full I) := by
  refine E.entropy (tensorPi.map (fun _ : I => D.emb D.cap)) _ ?_
  intro i b x
  rw [full, Sensor.level_rect, Subobject.push_cylinder, D.push_basic, h]


lemma entropy_cap (h : E.unary = D.v) :
    EntropyLaw (D.W.onRect D.jet (fun _ : I => D.cap)) := by
  apply (D.entropy_full I h).inherit
  rintro ⟨i,c|j⟩
  · exact ⟨.atom (i, Sum.inl ⟨c.pole,c.pole_pos⟩),rfl⟩
  · exact ⟨.atom (i, Sum.inr j),rfl⟩

lemma entropy (h : E.unary = D.v)
    (R : I → Pole) (le : R ≤ fun _ => D.cap) :
    EntropyLaw (D.W.onRect D.jet R) :=
  (D.entropy_cap I h).via (push ((D.W.rect I).incl le))
    (fun _ hs => hs.push_onRectBelow (fun _ => D.lengths) (fun _ => D.restricts.below _) le)
    (Subobject.push_inf _) (size_push_of_mono _)

end Decoder
end Lift.Stage
end BSD.P2

namespace BSD.P2.Joint

open _root_.CategoryTheory CategoryTheory SharedCat Lift Purify

namespace Menu

variable (L : Menu)

lemma pos (i) : 0 < L.a i := (L.slot i).pos
lemma arith (i) : (L.pens i).IsArith := (L.geom i).radical.isArith

lemma Answered.sub {L r : Menu}
    {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Wire C} {p : Pole} {j : JetIndex → Score (Subobject (W.obj p))} {u}
    (h : L.Answered W p j u)
    (hit : ∀ i, r.slot i ∈ Set.range L.slot) :
    r.Answered W p j u := by
  choose f hf using hit
  have inj : Function.Injective f :=
    fun _ _ e => r.slot.injective (by rw [← hf, ← hf, e])
  have pens (i) : r.pens i = L.pens (f i) := congrArg PencilSlot.P (hf i).symm
  have a (i) : r.a i = L.a (f i) := congrArg PencilSlot.a (hf i).symm
  have single {a b : PencilSlot} (e : a=b) (x : a.P.Point) :
      j ⟨b, (congrArg PencilSlot.P e) ▸ x⟩ = j ⟨a,x⟩ := by cases e; rfl
  have eq : (fun m => L.flags W p j (Marker.map f pens m)) = r.flags W p j := by
    simp_rw [flags,W.mark_map]
    exact congrArg (W.mark r.pens p) (funext fun i => funext fun x => single (hf i).symm x)
  intro e t
  rw [← reference_rename f inj pens a L.arith L.pos, ← h, Term.eval_rename, eq]

end Menu


section

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} {J : Type}
variable (f : J ↪ JetIndex) (j : (p : Pole) → J → Score (Subobject (W.obj p)))

def extend (p) := Function.extend f (j p) (fun _ => 0)

lemma ext_yes (p z) : extend f j p (f z) = j p z := f.injective.extend_apply ..

lemma ext_no (p) {i} (h : i ∉ Set.range f) : extend f j p i = 0 :=
  Function.extend_apply' _ _ _ h

lemma ext_restricts (h : W.Restricts j) : W.Restricts (extend f j) where
  bounded p i := by
    by_cases e : i ∈ Set.range f
    · obtain ⟨z,rfl⟩ := e; rw [ext_yes]; exact h.bounded ..
    · rw [ext_no _ _ _ e]; exact .zero
  pull le i t := by
    by_cases e : i ∈ Set.range f
    · obtain ⟨z,rfl⟩ := e; rw [ext_yes,ext_yes,h.pull]
    · simp only [ext_no _ _ _ e,Score.level_zero]
      split
      · simp
      · rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]; infer_instance

lemma ext_bounds (h : ∀ p z, 0 ≤ j p z ∧ j p z ≤ Score.const (f z).1.a)
    (p i) :
    0 ≤ extend f j p i ∧ extend f j p i ≤ Score.const i.1.a := by
  by_cases e : i ∈ Set.range f
  · obtain ⟨z,rfl⟩ := e; rw [ext_yes]; exact h ..
  · rw [ext_no _ _ _ e]
    exact ⟨le_rfl, Score.const_mono (by exact_mod_cast i.1.pos.le)⟩


lemma ext_dummy (g : ∀ z, (f z).1.P.IsGeom) (p i) (n : ¬ i.1.P.IsGeom) :
    extend f j p i = 0 := ext_no _ _ _ (by rintro ⟨z,rfl⟩; exact n (g z))

variable [MonoidalCategory C] [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]

lemma ext_entropy {ι : Type} [Finite ι] (R : ι → Pole) (b : EntropyLaw (W.onRect j R)) :
    EntropyLaw (W.onRect (extend f j) R) := by
  apply b.inherit
  rintro ⟨k,c | i⟩
  · exact ⟨.atom (k, .inl c),rfl⟩
  rw [Wire.onRect_inr]
  by_cases e : i ∈ Set.range f
  · obtain ⟨z,rfl⟩ := e; rw [ext_yes]; exact ⟨.atom (k, .inr z),rfl⟩
  · rw [ext_no _ _ _ e, Score.cylinder_zero]; exact ⟨.const 0,rfl⟩
end


namespace Menu
variable (L : Menu) (u : Factorial) (t : ℝ)
variable (pos : 0 < t) (w : Ops.PairTable) (grid : Grid.FullGrid L.pens w)

def stage : Stage L.K := ⟨L.pens,L.a,L.pos,u,t,pos,w,grid⟩


lemma fragments_at (comp : Witness) (tbl : w = comp.V.pairTable)
    (env : HasEnvelope (L.stage u t pos w grid).blueprint t)
    (q : Pole) (width : q.width = t) :
    ∃ f : Fragment, f.cap = q ∧ f.Answers u L := by
  let S := L.stage u t pos w grid
  let emb : S.Jet ↪ JetIndex :=
    ⟨fun z => ⟨L.slot z.1,z.2⟩, by
      rintro ⟨k,x⟩ ⟨l,y⟩ eq
      obtain rfl := L.slot.injective (congrArg Sigma.fst eq)
      obtain rfl : x=y := eq_of_heq (Sigma.mk.inj eq).2; rfl⟩

  obtain ⟨C,_,_,_,_,_,_,_,_,X,⟨E⟩,lin⟩ := env
  obtain ⟨_⟩ := lin trivial
  let D : S.Decoder X :=
    ⟨q,width,E.unary,Stage.fit_of_envelope (S:=S) E,E.length⟩
  have h : E.unary = D.v := rfl
  have bounds := ext_bounds emb D.jet (fun p z => ⟨D.jet_nonneg p z,D.jet_le p z⟩)
  let f : Fragment :=
    { C := C
      cap := D.cap
      W := D.W
      lengths := D.lengths
      compare := comp.translate D.offset D.offset_width
      table := D.compare h comp tbl
      j := extend emb D.jet
      restricts := ext_restricts _ _ D.restricts
      nonneg := fun p i => (bounds p i).1
      upper := fun p i => (bounds p i).2
      dummy := ext_dummy _ _ (fun z => L.geom z.1)
      entropy := fun R le => ext_entropy _ _ R (D.entropy _ h R le) }
  refine ⟨f,rfl, ?_⟩

  intro p hp
  exact D.display hp (fun i x => extend emb D.jet p ⟨L.slot i,x⟩)
    (fun z => ext_yes emb D.jet p z)

end Menu

end BSD.P2.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
