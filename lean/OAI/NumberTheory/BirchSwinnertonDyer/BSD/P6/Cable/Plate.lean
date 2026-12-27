module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Proper

/-!
# Estimated tables and finite transfer

Tame labels + tame literal matrices automatically give archimedean
estimates after compression, and support is analogous. Package
also finite shape plates for transferring equations and splitting
properties from finite portions in literal coordinates. Finally, a realization
on the full depth list with sufficient conditions for static arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Log P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}


section
variable {X Y Z : DSeq (Raw R)}

lemma sparse (f : X ⟶ Y) (g : Y ⟶ Z) : Sparse f.mat g.mat := by
  intro z x
  obtain ⟨k,a⟩ := f.literal.fwd (X.d x)
  obtain ⟨l,b⟩ := g.literal.bwd (Z.d z + 1)
  obtain ⟨s,hs⟩ := Mat.Nondec.exists_span Y.toShape k l
  refine s.finite_toSet.subset ?_
  rintro y ⟨hy,hy'⟩
  exact hs y (a hy le_rfl) (le_of_not_ge fun h => (lt_add_one _).not_ge (b hy' h))

variable (s : Signal V R W) [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]
variable {α β γ : Type} (x : Label X α) (y : Label Y β) (z : Label Z γ)

namespace Signal

/-- Realized table. -/
def post (x : Label X α) (y : Label Y β) : (X ⟶ Y) →+ Matrix β α (End W) where
  toFun f := table s.ρ.f x y f.mat
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

lemma post_zero_of {f : X ⟶ Y} {r c} (h : f (y.index r) (x.index c) = 0) :
    s.post x y f r c = 0 := table_entry_zero _ x y h

lemma post_single {A B : Raw R} (f : A ⟶ B) :
    s.post (.single A) (.single B) (DSeq.coreMap f) = f.matrix.map s.ρ.f :=
  table_single _ (DSeq.coreMap f).mat

lemma post_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (r c) :
    s.post x z (f ≫ g) r c = ∑' k, s.post y z g r k * s.post x y f k c :=
  table_comp_apply _ x y z (sparse f g) r c

lemma post_comp [Fintype β] (f : X ⟶ Y) (g : Y ⟶ Z) :
    s.post x z (f ≫ g) = s.post y z g * s.post x y f :=
  table_comp _ x y z (sparse f g)

end Signal
end

namespace Label

/-- Tameness of badges at log-depth, expressed via tests. -/
def Tame (T : TameSys (Raw R)) (u : I → ℝ) {X : I → DSeq (Raw R)} {α : I → Type}
    (x : ∀ i, Label (X i) (α i)) : Prop :=
  ∀ {J : Type} {v : J → ℝ} (r : J → I), Poly v (fun j => u (r j)) →
    ∀ k : ∀ j, (X (r j)).ι, (Moderate v fun j => (X (r j)).d (k j)) →
      Badge.Tame T v (fun j => (x (r j)).badge (k j))

end Label

variable [Linear ℝ C]
variable {X Y Z : I → DSeq (Raw R)} {α β : I → Type}

namespace Signal

variable (s : Signal V R W) (b : PBase W I)

/-- Good labels. -/
structure Printed (x : ∀ i, Label (X i) (α i)) : Prop where
  tame : Label.Tame (Raw.tameSys s.L) b.u x
  support (i : I) :
    Label.Tame (Raw.supportSys (s.supp b i)) (fun _ : Unit => 0) (fun _ => x i)

/-- Good arrows. -/
structure Clear (f : ∀ i, X i ⟶ Y i) : Prop where
  tame : DSeq.Tame (Raw.tameSys s.L) b.u f
  support (i : I) :
    DSeq.Tame (Raw.supportSys (s.supp b i)) (fun _ : Unit => 0) (fun _ => f i)

variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)] {s b}
variable {x : ∀ i, Label (X i) (α i)} {y : ∀ i, Label (Y i) (β i)}
variable {f : ∀ i, X i ⟶ Y i}

namespace Clear

lemma mem (hf : s.Clear b f) (hx : s.Printed b x) (hy : s.Printed b y)
    (i : I) (r c) :
    s.post (x i) (y i) (f i) r c ∈ b.S i := by
  have a := hx.support i id (Poly.refl _) (fun _ => (x i).index c) (.const ..)
  have d := hy.support i id (Poly.refl _) (fun _ => (y i).index r) (.const ..)
  have h := (hf.support i).get (fun _ => (y i).index r) (fun _ => (x i).index c)
    (.const ..) (.const ..)
  exact a.decode.comp (h.comp d.encode) () ((y i).slot r) ((x i).slot c)

lemma weight (hf : s.Clear b f) (hx : s.Printed b x) (hy : s.Printed b y)
    {J : Type} {v : J → ℝ} (i : J → I) (hi : Poly v (fun j => b.u (i j)))
    (r : ∀ j, β (i j)) (c : ∀ j, α (i j))
    (hr : Moderate v fun j => (Y (i j)).d ((y (i j)).index (r j)))
    (hc : Moderate v fun j => (X (i j)).d ((x (i j)).index (c j))) :
    Weight v (fun _ => 0)
      (fun j => (s.post (x (i j)) (y (i j)) (f (i j)) (r j) (c j)).asHom) := by
  have a := hx.tame i hi _ hc
  have d := hy.tame i hi _ hr
  have h := (hf.tame.test i hi).get _ _ hr hc
  have t := (s.ρ.map_good ((Raw.goodMap_iff a.target d.target).mp
    (a.decode.comp (h.comp d.encode)))).tame
  obtain ⟨P,hP⟩ := t
  exact ⟨P, fun j => hP ⟨j, (y _).slot (r j), (x _).slot (c j)⟩⟩

end Clear

/-- Finite plate between a family of literal sequences and an Archimedean object. -/
structure Plate (s : Signal V R W) (A : b.arch.Cat) (X : I → DSeq (Raw R)) where
  mark : ∀ i, Label (X i) (A.n i)
  printed : s.Printed b mark
  depth : ∃ w : I → ℝ, Moderate b.u w ∧ ∀ i k, |((X i).d k : ℝ)| ≤ w i
  one i : A.e i = s.post (mark i) (mark i) (𝟙 _)

namespace Plate
variable {A B D : b.arch.Cat}

def ink (x : s.Plate A X) (y : s.Plate B Y) (f : ∀ i, X i ⟶ Y i) :
    MF (fun _ => End W) B.n A.n :=
  fun i => s.post (x.mark i) (y.mark i) (f i)

variable (x : s.Plate A X) (y : s.Plate B Y) (z : s.Plate D Z) {g : ∀ i, Y i ⟶ Z i}

lemma carries (hf : s.Clear b f) : Carries A B (x.ink y f) := by
  refine ⟨⟨B.size,A.size,hf.mem x.printed y.printed,?_⟩, ?_, ?_⟩
  · obtain ⟨_,mx,hx⟩ := x.depth
    obtain ⟨_,my,hy⟩ := y.depth
    exact hf.weight x.printed y.printed (fun k : Σ i, B.n i × A.n i => k.1)
       (.refl _) (fun k => k.2.1) (fun k => k.2.2)
      ((my.comp _).of_le' (fun _ => hy ..)) ((mx.comp _).of_le' (fun _ => hx ..))
  · refine MF.ext fun i => ?_
    change s.post (x.mark i) (y.mark i) (f i) * A.e i = s.post (x.mark i) (y.mark i) (f i)
    rw [x.one, ← s.post_comp, Category.id_comp]
  · refine MF.ext fun i => ?_
    change B.e i * s.post (x.mark i) (y.mark i) (f i) = s.post (x.mark i) (y.mark i) (f i)
    rw [y.one, ← s.post_comp, Category.comp_id]

def draw (hf : s.Clear b f) : A ⟶ B := (x.carries y hf).send

/-- A map matches the realization of a literal family. -/
def Shows (x : s.Plate A X) (y : s.Plate B Y) (p : A ⟶ B)
    (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ i, p.mat i = s.post (x.mark i) (y.mark i) (f i)

lemma shows_draw (hf : s.Clear b f) : x.Shows y (x.draw y hf) f := fun _ => rfl

lemma id : x.Shows x (𝟙 A) (fun i => 𝟙 (X i)) := x.one

lemma zero : x.Shows y 0 (fun _ => 0) := fun i => (map_zero (s.post (x.mark i) (y.mark i))).symm

variable {x y z} {p p' : A ⟶ B} {q : B ⟶ D} {f' : ∀ i, X i ⟶ Y i}

lemma Shows.comp (h : x.Shows y p f) (k : y.Shows z q g) :
    x.Shows z (p ≫ q) (fun i => f i ≫ g i) := by
  intro i
  change q.mat i * p.mat i = _
  rw [h i, k i, ← s.post_comp]

lemma Shows.add (h : x.Shows y p f) (k : x.Shows y p' f') :
    x.Shows y (p+p') (fun i => f i + f' i) := by
  intro i
  change p.mat i + p'.mat i = _
  rw [h i, k i, map_add]

lemma Shows.eq (h : x.Shows y p f) (k : x.Shows y p' f')
    (e : ∀ i, f i = f' i) : p = p' :=
  Proj.Hom.ext (MF.ext fun i => by rw [h i, k i, e i])

lemma Shows.iso (h : x.Shows y p f) {g : ∀ i, Y i ⟶ X i}
    (hg : s.Clear b g) (e : ∀ i, f i ≫ g i = 𝟙 _) (e' : ∀ i, g i ≫ f i = 𝟙 _) :
    IsIso p :=
  let k := y.shows_draw x hg
  ⟨_,(h.comp k).eq x.id e,(k.comp h).eq y.id e'⟩

open P4.Wide

lemma Shows.splits (h : x.Shows y p f) (k : y.Shows z q g)
    (e : ∀ i, Splitting (f i) (g i))
    (hr : s.Clear b (fun i => (e i).r)) (hs : s.Clear b (fun i => (e i).s)) :
    Splits p q := by
  have r := y.shows_draw x hr
  have t := z.shows_draw y hs
  exact ⟨⟨_, _, (h.comp k).eq (x.zero z) (fun i => (e i).zero),
    (h.comp r).eq x.id (fun i => (e i).i_r), (t.comp k).eq z.id (fun i => (e i).s_p),
    ((r.comp h).add (k.comp t)).eq y.id (fun i => (e i).total)⟩⟩

end Plate

variable {A B : I → Raw R}

/-- Basic plate (single component). -/
@[instance_reducible]
def Put.plate (hx : s.Put b A) : s.Plate hx.obj (fun i => DSeq.core (A i)) where
  mark i := .single (A i)
  printed := {
    tame := fun r hr _ _ => .refl ((hx.tame.reindex r).mono hr)
    support i := fun _ _ _ _ => .refl (fun _ => hx.over i)
  }
  depth := ⟨_,.const _ 0,fun _ _ => by change |((0:ℤ):ℝ)| ≤ 0; simp⟩
  one i := by
    rw [← DSeq.coreMap_id]
    exact (s.post_single (𝟙 (A i))).symm

lemma Put.shows (hx : s.Put b A) (hy : s.Put b B)
    {f : ∀ i, A i ⟶ B i} {p : hx.obj ⟶ hy.obj}
    (h : ∀ i, p.mat i = (s.realize.map (f i)).matrix) :
    hx.plate.Shows hy.plate p (fun i => DSeq.coreMap (f i)) :=
  fun i => (h i).trans (s.post_single (f i)).symm


/-! ## Full depth -/

open Mechanism

variable (s b)

structure Sturdy (x : ∀ i, Rope (X i)) : Prop where
  printed : s.Printed b (fun i => (x i).label)
  width : Moderate b.u (fun i => (x i).width)
  id : s.Clear b (fun i => 𝟙 (X i))

@[instance_reducible]
def reel {A : DSeq (Raw R)} (x : Rope A) : Piece W where
  l := x.list
  e := s.post x.label x.label (𝟙 A)

abbrev lists (x : ∀ i, Rope (X i)) : I → RList := fun i => (x i).list

/-- Realized full matrix. -/
def send (x : ∀ i, Rope (X i)) (y : ∀ i, Rope (Y i)) :
    (∀ i, X i ⟶ Y i) →+ PMatrix (End W) (lists y) (lists x) where
  toFun f i := s.post (x i).label (y i).label (f i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable (x : ∀ i, Rope (X i)) (y : ∀ i, Rope (Y i)) (z : ∀ i, Rope (Z i))

omit [Linear ℝ C] in
lemma send_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    s.send x z (fun i => f i ≫ g i) = s.send y z g * s.send x y f :=
  PMatrix.ext (fun i => s.post_comp_apply (x i).label (y i).label (z i).label (f i) (g i))

variable {s b x y}

lemma abs_le_layer (d : ℤ) : |(d:ℝ)| ≤ layer d := by
  simpa using (Nat.cast_le (α:=ℝ)).mpr (layer_bounds d).1

namespace Sturdy
variable (hx : s.Sturdy b x) (hy : s.Sturdy b y)

include hx hy in
lemma weight (hf : s.Clear b f) :
    Weight (PCoord.param b.u) (fun _ => 0) (s.send x y f).entry :=
  hf.weight hx.printed hy.printed (PCoord.i (x := lists x) (y := lists y))
    (PCoord.poly_i b.u) PCoord.row PCoord.col
    ((PCoord.moderate_dy b.u).of_le' fun _ => abs_le_layer _)
    ((PCoord.moderate_dx b.u).of_le' fun _ => abs_le_layer _)

include hx in
lemma cert : Certified b (fun i => s.reel (x i)) where
  format := Rope.format hx.width
  depth i r c h := s.post_zero_of (x i).label (x i).label
    (Mat.id_ne fun e => h (congrArg (fun j => layer ((X i).d j)) e))
  supported := hx.id.mem hx.printed hx.printed
  weight := hx.weight hx hx.id
  idem := by
    have h := s.send_comp x x x (fun _ => 𝟙 _) (fun _ => 𝟙 _)
    simp only [Category.id_comp] at h
    exact h.symm
  thin i := (x i).thin

abbrev port (hx : s.Sturdy b x) : PCat b := hx.cert.obj

lemma right (y : ∀ i, Rope (Y i)) (f : ∀ i, X i ⟶ Y i) :
    s.send x y f * hx.port.e = s.send x y f := by
  have h := s.send_comp x x y (fun _ => 𝟙 _) f
  simp only [Category.id_comp] at h
  exact h.symm

lemma left (x : ∀ i, Rope (X i)) (f : ∀ i, X i ⟶ Y i) :
    hy.port.e * s.send x y f = s.send x y f := by
  have h := s.send_comp x y y f (fun _ => 𝟙 _)
  simp only [Category.comp_id] at h
  exact h.symm

variable [CostLinear ℝ C]

lemma canSend (hf : s.Clear b f) {a : ℝ} {w : I → ℝ}
    (hw : b.Bill w) (h0 : ∀ i, 0 ≤ w i)
    (h : ∀ i r c, Real.exp (-a) * layer ((Y i).d r) + w i < layer ((X i).d c) →
      f i r c = 0) :
    CanSend hx.port hy.port a (s.send x y f) where
  right := hx.right ..
  left := hy.left ..
  supported := hf.mem hx.printed hy.printed
  decay := by
    refine PMatrix.decay_const_of_band (hx.weight hy hf) hw ?_
    intro e he
    refine max_le ?_ (h0 _)
    rw [sub_le_iff_le_add']
    exact le_of_not_gt fun lt => he (s.post_zero_of (x _).label (y _).label
      (h _ e.row.1 e.col.1 lt))

end Sturdy

/-! ## Cut tables -/

section

variable (s) {A B : DSeq (Raw R)} (x : Rope A) (y : Rope B)
variable {n m : ℕ} {p : A.ι → Prop} {q : B.ι → Prop}
variable (hp : ∀ i, layer (A.d i) ≤ n ↔ p i) (hq : ∀ i, layer (B.d i) ≤ m ↔ q i)

omit [Linear ℝ C] in
lemma post_cut (f : A ⟶ B) (r c) :
    s.post (x.cutLabel n p hp) (y.cutLabel m q hq)
      (A.incl p ≫ f ≫ B.proj q) r c =
        s.post x.label y.label f r.1 c.1 := by
  unfold post
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, table_apply, DSeq.incl_comp_apply,
    DSeq.comp_proj_apply]
  rfl

omit [Linear ℝ C] in
lemma post_cut_id (r c) :
    s.post (x.cutLabel n p hp) (x.cutLabel n p hp) (𝟙 _) r c =
      s.post x.label x.label (𝟙 _) r.1 c.1 := by
  simpa using s.post_cut x x hp hp (𝟙 A) r c

end

namespace Sturdy

variable [CostLinear ℝ C]
variable (hx : s.Sturdy b x) (hy : s.Sturdy b y)
variable (d e : PLevel b.u) (p : ∀ i, (X i).ι → Prop) (q : ∀ i, (Y i).ι → Prop)

/-- Arch plate on a prefix of a sturdy realization. -/
@[instance_reducible]
def plate (hp : ∀ i k, layer ((X i).d k) ≤ d i ↔ p i k) :
    s.Plate (hx.port.cut d) (fun i => (X i).restr (p i)) where
  mark i := (x i).cutLabel _ _ (hp i)
  printed := {
    tame := fun r hr k hk => hx.printed.tame r hr (fun j => (k j).1) hk
    support i := fun r hr k hk => hx.printed.support i r hr (fun j => (k j).1) hk
  }
  depth := ⟨_,d.moderate,fun i k =>
    (abs_le_layer ((X i).d k.1)).trans (Nat.cast_le.mpr ((hp i _).mpr k.2))⟩
  one i := Matrix.ext (fun r c => (s.post_cut_id (x i) (hp i) r c).symm)

variable (hp : ∀ i k, layer ((X i).d k) ≤ d i ↔ p i k)

lemma plate_cut (hq : ∀ i k, layer ((Y i).d k) ≤ e i ↔ q i k)
    (g : hx.port ⟶ hy.port) (hf : g.floor = s.send x y f) :
    (hx.plate d p hp).Shows (hy.plate e q hq) (g.cut d e)
      (fun i => (X i).incl (p i) ≫ f i ≫ (Y i).proj (q i)) := by
  intro i
  rw [PCat.mat_cut, hf]
  exact Matrix.ext fun r c => (s.post_cut (x i) (y i) (hp i) (hq i) (f i) r c).symm

lemma plate_cutπ (q : ∀ i, (X i).ι → Prop) (hq : ∀ i k, layer ((X i).d k) ≤ e i ↔ q i k) :
    (hx.plate d p hp).Shows (hx.plate e q hq) (hx.port.cutπ d e)
      (fun i => (X i).incl (p i) ≫ (X i).proj (q i)) := by
  simpa only [PCat.cutπ, Category.id_comp] using
    hx.plate_cut hx d e p q hp hq (𝟙 _) (f := fun _ => 𝟙 _)
    (by rw [PCat.floor_id]; rfl)

end Sturdy
end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
