module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.IntervalBase


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}

namespace Interval

variable (A B C : Interval s)

/-- Splitting argument, first axis. -/
lemma split_left (u : Subobject (A.g ⊞ B.g)) :
    (A.add B).dg u ≤ A.dg (u.pull biprod.inl) + B.dg (u.push biprod.snd) := by
  have h := (A.add B).dg.supermodular (pair ⊤ ⊥) u
  rw [inf_axis_left, sup_axis_left, dg_pair, dg_pair, dg_pair, Degree.bot,
    add_zero, add_zero, add_left_comm] at h
  exact (WithBot.add_le_add_iff_left A.dg.top).mp h

/-- Splitting argument, second axis. -/
lemma split_right (u : Subobject (A.g ⊞ B.g)) :
    (A.add B).dg u ≤ A.dg (u.push biprod.fst) + B.dg (u.pull biprod.inr) := by
  have h := (A.add B).dg.supermodular (pair ⊥ ⊤) u
  rw [inf_axis_right, sup_axis_right, dg_pair, dg_pair, dg_pair, Degree.bot,
    zero_add, zero_add, add_comm _ (_ + _), add_comm _ (B.dg ⊤), add_assoc] at h
  exact (WithBot.add_le_add_iff_left B.dg.top).mp h

/-- Integral generic morphism. -/
def Integral (f : A.g ⟶ B.g) : Prop :=
  A.dg ⊤ ≤ (A.add B).dg (graphSub f)

lemma graph_le (f : A.g ⟶ B.g) :
    (A.add B).dg (graphSub f) ≤ A.dg ⊤ := by
  simpa [graph_pull_right, graph_push_left] using A.split_right B (graphSub f)

lemma zero_integral : Integral A B 0 := by
  rw [Integral, graph_zero, dg_pair, Degree.bot, add_zero]

lemma id_integral : Integral A A (𝟙 _) := by
  rw [Integral, ← shear_image, A.strong_shear.push, dg_pair, Degree.bot, add_zero]

lemma neg_id_integral : Integral A A (-𝟙 _) := by
  rw [Integral, ← shear_inv_image, A.strong_shear.push_inv, dg_pair, Degree.bot, add_zero]

variable {A B C} {f : A.g ⟶ B.g}

lemma Integral.dg_graph (hf : Integral A B f) :
    (A.add B).dg (graphSub f) = A.dg ⊤ :=
  le_antisymm (graph_le ..) hf

lemma Integral.split (hf : Integral A B f) :
    A.dg ⊤ ≤ A.dg (kernelSubobject f) + B.dg (imageSubobject f) := by
  simpa [hf.dg_graph, graph_pull_left, graph_push_right] using A.split_left B (graphSub f)

lemma Integral.rat_kernel (hf : Integral A B f) :
    A.dg.Rat (kernelSubobject f) :=
  (WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot A.dg.top hf.split)).1

lemma Integral.rat_image (hf : Integral A B f) :
    B.dg.Rat (imageSubobject f) :=
  (WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot A.dg.top hf.split)).2

lemma Integral.split' (hf : Integral A B f) :
    A.d ≤ A.dg.val (kernelSubobject f) + B.dg.val (imageSubobject f) := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, hf.rat_kernel.coe, hf.rat_image.coe, A.coe_d]
  exact hf.split

lemma Integral.inv {e : A.g ≅ B.g} (he : Integral A B e.hom) (h : B.dg ⊤ ≤ A.dg ⊤) :
    Integral B A e.inv := by
  rw [Integral, ← graph_reverse, (strong_swap ..).push, he.dg_graph]
  exact h

lemma Integral.post {e : B.g ≅ C.g} (hf : Integral A B f) (he : Strong B C e) :
    Integral A C (f ≫ e.hom) := by
  rw [Integral, ← graph_after]
  rw [← hf.dg_graph]
  exact ((he.add_left A).push _).ge

lemma Strong.integral {e : A.g ≅ B.g} (he : Strong A B e) :
    Integral A B e.hom := by
  simpa only [Category.id_comp] using (A.id_integral.post he)

lemma Strong.integral_inv {e : A.g ≅ B.g} (he : Strong A B e) :
    Integral B A e.inv := he.integral.inv he.top.ge

lemma Integral.joint {g : A.g ⊞ B.g ⟶ C.g} (hf : Integral A B f)
    (hg : Integral (A.add B) C g) :
    Integral A (B.add C) (biprod.lift f (graphIncl f ≫ g)) := by
  rw [Integral, ← Envelope.joint, (strong_assoc ..).push]
  have h := ((A.add B).add C).dg.supermodular (pair (graphSub f) ⊤) (graphSub g)
  rw [sup_graph, dg_pair, hf.dg_graph, hg.dg_graph, add_assoc, add_comm (C.dg ⊤),
    ← dg_add_top] at h
  exact (WithBot.add_le_add_iff_right (Degree.top _)).mp h

lemma Integral.fst {g : A.g ⟶ B.g ⊞ C.g} (hg : Integral A (B.add C) g) :
    Integral A B (g ≫ biprod.fst) := by
  rw [Integral, ← hg.dg_graph, ← (strong_assoc ..).push_inv]
  apply le_trans (split_right ..)
  rw [project_push, project_pull, Degree.bot, add_zero]

lemma Integral.snd {g : A.g ⟶ B.g ⊞ C.g} (hg : Integral A (B.add C) g) :
    Integral A C (g ≫ biprod.snd) := by
  simpa using (hg.post (B.strong_swap C)).fst

lemma Integral.comp (hf : Integral A B f) {g : B.g ⟶ C.g} (hg : Integral B C g) :
    Integral A C (f ≫ g) := by
  have h : Integral (A.add B) C (biprod.snd ≫ g) := by
    rw [Integral, ← (strong_assoc ..).push, graph_snd, dg_pair, hg.dg_graph, dg_add_top]
  simpa using (hf.joint h).snd

lemma fst_integral (A B : Interval s) : Integral (A.add B) A biprod.fst := by
  simpa using (A.add B).id_integral.fst

lemma snd_integral (A B : Interval s) : Integral (A.add B) B biprod.snd := by
  simpa using (A.add B).id_integral.snd

lemma Integral.pair (hf : Integral A B f) {g : A.g ⟶ C.g} (hg : Integral A C g) :
    Integral A (B.add C) (biprod.lift f g) := by
  simpa using hf.joint ((A.fst_integral B).comp hg)

lemma Integral.neg (hf : Integral A B f) : Integral A B (-f) := by
  simpa using hf.comp B.neg_id_integral

lemma Integral.add {g : A.g ⟶ B.g} (hf : Integral A B f) (hg : Integral A B g) :
    Integral A B (f + g) := by
  simpa using ((hf.pair hg).post B.strong_shear).snd

/-! ## The category of intervals -/

def maps (A B : Interval s) : AddSubgroup (A.g ⟶ B.g) where
  carrier := {f | Integral A B f}
  add_mem' := Integral.add
  neg_mem' := Integral.neg
  zero_mem' := zero_integral ..

instance : SmallCategory (Interval s) where
  Hom A B := maps A B
  id A := ⟨𝟙 _, A.id_integral⟩
  comp f g := ⟨f.1 ≫ g.1, Integral.comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

instance : Preadditive (Interval s) where
  homGroup A B := inferInstanceAs (AddCommGroup (maps A B))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)

@[instance_reducible]
def generic (s : Scheme D F) : Interval s ⥤ G where
  obj A := A.g
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (generic s).Additive where
  map_add := by intros; rfl

instance : (generic s).Faithful where
  map_injective := Subtype.ext

lemma integral_map (f : A ⟶ B) : Integral A B ((generic s).map f) := f.2

def Strong.iso {e : A.g ≅ B.g} (he : Strong A B e) : A ≅ B where
  hom := ⟨_, he.integral⟩
  inv := ⟨_, he.integral_inv⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable (A B)

lemma inl_integral : Integral A (A.add B) biprod.inl := by
  rw [show (biprod.inl : A.g ⟶ A.g ⊞ B.g) = biprod.lift (𝟙 _) 0 by ext <;> simp]
  exact A.id_integral.pair (zero_integral ..)

lemma inr_integral : Integral B (A.add B) biprod.inr := by
  rw [show (biprod.inr : B.g ⟶ A.g ⊞ B.g) = biprod.lift 0 (𝟙 _) by ext <;> simp]
  exact (zero_integral ..).pair B.id_integral

@[instance_reducible]
def bi : BinaryBicone A B where
  pt := A.add B
  fst := ⟨_, fst_integral ..⟩
  snd := ⟨_, snd_integral ..⟩
  inl := ⟨_, inl_integral ..⟩
  inr := ⟨_, inr_integral ..⟩
  inl_fst := Subtype.ext biprod.inl_fst
  inl_snd := Subtype.ext biprod.inl_snd
  inr_fst := Subtype.ext biprod.inr_fst
  inr_snd := Subtype.ext biprod.inr_snd

lemma bi_total : (A.bi B).fst ≫ (A.bi B).inl + (A.bi B).snd ≫ (A.bi B).inr = 𝟙 _ :=
  Subtype.ext biprod.total

def biBilimit : (A.bi B).IsBilimit :=
  isBinaryBilimitOfTotal _ (bi_total ..)

instance : HasBinaryBiproducts (Interval s) where
  has_binary_biproduct A B := HasBinaryBiproduct.mk ⟨_, biBilimit A B⟩

lemma zero_isZero : IsZero (zero s) := by
  rw [IsZero.iff_id_eq_zero]
  apply (generic s).map_injective
  exact (isZero_zero G).eq_of_src ..

instance : HasZeroObject (Interval s) := ⟨_, zero_isZero⟩

instance : HasFiniteBiproducts (Interval s) :=
  have : HasFiniteProducts (Interval s) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

variable {A B}

lemma d_iso (e : A ≅ B) : A.d = B.d := by
  let i : A.g ≅ B.g := (generic s).mapIso e
  have a : Integral A B i.hom := integral_map e.hom
  have b : Integral B A i.inv := integral_map e.inv
  rw [← WithBot.coe_eq_coe, A.coe_d, B.coe_d, ← a.dg_graph, ← b.dg_graph,
    ← graph_reverse i, (strong_swap ..).push]

lemma d_biprod (A B : Interval s) : (A ⊞ B).d = A.d + B.d :=
  (d_iso (biprod.uniqueUpToIso _ _ (A.biBilimit B)).symm).trans (A.d_add B)

lemma generic_bi_inl (A B : Interval s) :
    (generic s).map (A.bi B).inl = biprod.inl := rfl

lemma generic_bi_inr (A B : Interval s) :
    (generic s).map (A.bi B).inr = biprod.inr := rfl

lemma generic_bi_fst (A B : Interval s) :
    (generic s).map (A.bi B).fst = biprod.fst := rfl

lemma generic_bi_snd (A B : Interval s) :
    (generic s).map (A.bi B).snd = biprod.snd := rfl

lemma Strong.generic_iso {e : A.g ≅ B.g} (he : Strong A B e) :
    (generic s).map he.iso.hom = e.hom := rfl

end Interval
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
