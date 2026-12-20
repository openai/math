module

public import OAI.NumberTheory.BSD.C05.Action.Average
public import OAI.NumberTheory.BSD.C05.Env.Ext
import OAI.NumberTheory.BSD.Cat.TensPi
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C05.Action.FBoxes
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action.Pool
open ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor] {G : Type} (S : C.Obj) (F : Finset G)
variable (X : G → C.Obj)

abbrev obj := C.pi fun i : F => S ⊗ₒ X i

def proj (g : G) (h : g ∈ F) : obj S F X ⟶ₒ S ⊗ₒ X g :=
  eval (fun i : F => S ⊗ₒ X i) ⟨g, h⟩

lemma proj_ext {Y} {f g : Y ⟶ₒ obj S F X}
    (h : ∀ i hi, proj S F X i hi ∘ₒ f = proj S F X i hi ∘ₒ g) :
    f = g :=
  Hom.ext fun y => funext fun i => DFunLike.congr_fun (h i i.property) y

lemma vol [C.TensorVol] :
    (obj S F X).vol = ∑ g ∈ F, S.vol * (X g).vol := by
  rw [vol_pi]
  simp only [TensorVol.vol_tens]
  exact F.sum_attach (fun g => S.vol * (X g).vol)

variable {X} {Y Z : G → C.Obj}

def map (f : ∀ g, X g ⟶ₒ Y g) : obj S F X ⟶ₒ obj S F Y :=
  Hom.piMap fun g => S.id ⊗ₕ f g

lemma proj_map (f : ∀ g, X g ⟶ₒ Y g) (g : G) (h : g ∈ F) :
    proj S F Y g h ∘ₒ map S F f = S.id ⊗ₕ f g ∘ₒ proj S F X g h := rfl

lemma map_id (X) : map S F (fun g => (X g).id) = (obj S F X).id := by
  apply proj_ext; intro g h
  rw [proj_map, id_tens_id, Hom.id_comp, Hom.comp_id]

lemma map_add (f e : ∀ g, X g ⟶ₒ Y g) :
    map S F (f + e) = map S F f + map S F e := by
  apply proj_ext; intro g h
  rw [proj_map, Hom.comp_add, proj_map, proj_map, Pi.add_apply, Hom.tens_add,
    Hom.add_comp]

lemma map_comp (k : ∀ g, Y g ⟶ₒ Z g) (f : ∀ g, X g ⟶ₒ Y g) :
    map S F (fun g => k g ∘ₒ f g) = map S F k ∘ₒ map S F f := by
  apply proj_ext; intro g h
  rw [proj_map, ← Hom.assoc, proj_map, Hom.assoc, proj_map,
    Hom.tens_comp_tens_assoc, Hom.id_comp]

lemma map_scalar {K : Type} [Semiring K] (k : C.KLin K) (X : G → C.Obj) (r : K) :
    map (X := X) (Y := X) S F (fun g => k.map (X g) r) = k.map (obj S F X) r := by
  apply proj_ext; intro g h
  rw [proj_map, ← k.map_tens', k.comm]

lemma map_exact [C.TensorFlat] (f : ∀ g, X g ⟶ₒ Y g) (k : ∀ g, Y g ⟶ₒ Z g)
    (h : ∀ g, (f g).Exact (k g)) :
    (map S F f).Exact (map S F k) := by
  rw [Hom.Exact, map, map, Cut.piMap_range, Cut.piMap_ker]
  exact congrArg Cut.pi (funext fun g => S.tensLeft.map_exact (h g))

variable (X)

open Classical in
/-- Reindexing from `F` to `H`, by a function on ambient indices.
Use zero if requested index not available. -/
def slide (H : Finset G) (σ : G → G) :
    obj S F X ⟶ₒ obj S H (fun g => X (σ g)) :=
  Hom.pi fun g => if h : σ g ∈ F then proj S F X (σ g) h else 0

section

variable (H : Finset G) (σ : G → G)

open Classical in
private lemma proj_slide_eq (g : G) (h : g ∈ H) :
    proj S H _ g h ∘ₒ slide S F X H σ =
      if h : σ g ∈ F then proj S F X (σ g) h else 0 := rfl

lemma proj_slide (g : G) (h : g ∈ H) (h' : σ g ∈ F) :
    proj S H _ g h ∘ₒ slide S F X H σ = proj S F X (σ g) h' := by
  rw [proj_slide_eq, dite_eq_left h']

lemma proj_slide_zero (g : G) (h : g ∈ H) (h' : σ g ∉ F) :
    proj S H _ g h ∘ₒ slide S F X H σ = 0 := by
  rw [proj_slide_eq, dite_eq_right h']

lemma slide_id : slide S F X F (fun g => g) = (obj S F X).id := by
  apply proj_ext S F X; intro g h
  rw [Hom.comp_id]
  exact proj_slide S F X F (fun g => g) g h h

lemma slide_after_slide (K : Finset G) (τ : G → G) (h : ∀ g ∈ K, τ g ∈ H) :
    slide S H (fun g => X (σ g)) K τ ∘ₒ slide S F X H σ =
    slide S F X K (fun g => σ (τ g)) := by
  apply proj_ext; intro g hg
  rw [← Hom.assoc, proj_slide S H (fun g => X (σ g)) K τ g hg (h g hg),
    proj_slide_eq S F _ H σ, proj_slide_eq S F _ K (fun g => σ (τ g))]

lemma slide_map (f : ∀ g, X g ⟶ₒ Y g) :
    slide S F Y H σ ∘ₒ map S F f =
      map S H (fun g => f (σ g)) ∘ₒ slide S F X H σ := by
  apply proj_ext; intro g hg
  rw [← Hom.assoc, proj_slide_eq _ _ _ _ σ,
    ← Hom.assoc _ (map S H _), proj_map, Hom.assoc, proj_slide_eq _ _ _ _ σ]
  split
  · exact proj_map ..
  · rw [Hom.zero_comp, Hom.comp_zero]

lemma slide_surjective (h : H ⊆ F) :
    Function.Surjective (slide S F X H (fun g => g)) := by
  have e : slide S F X H (fun g => g) ∘ₒ slide S H X F (fun g => g) =
      (obj S H X).id :=
    (slide_after_slide S H X F (fun g => g) H (fun g => g) (fun _ hg => h hg)).trans
      (slide_id ..)
  exact fun x => ⟨_, DFunLike.congr_fun e x⟩

end

def right (V : C.Obj) : obj S F X ⊗ₒ V ≅ₒ obj S F (fun g => X g ⊗ₒ V) :=
  (piTens (fun g : F => S ⊗ₒ X g) V).trans (Iso.pi fun g => S.assoc (X g) V)

lemma proj_right (V : C.Obj) (g : G) (hg : g ∈ F) :
    proj S F _ g hg ∘ₒ (right S F X V).hom =
      (S.assoc (X g) V).hom ∘ₒ proj S F X g hg ⊗ₕ V.id := rfl

lemma slide_right (H : Finset G) (σ : G → G) (V : C.Obj) :
    slide S F (fun g => X g ⊗ₒ V) H σ ∘ₒ (right S F X V).hom =
      (right S H (fun g => X (σ g)) V).hom ∘ₒ slide S F X H σ ⊗ₕ V.id := by
  apply proj_ext; intro g hg
  rw [← Hom.assoc, proj_slide_eq S F (fun g => X g ⊗ₒ V) H σ,
    ← Hom.assoc _ (right ..).hom (_ ⊗ₕ _), proj_right, Hom.assoc,
    Hom.tens_comp_tens, proj_slide_eq _ _ X _ σ, Hom.id_comp]
  split
  · exact proj_right ..
  · simp

lemma right_nat {V W : C.Obj} (f : ∀ g, X g ⟶ₒ Y g) (k : V ⟶ₒ W) :
    map S F (fun g => f g ⊗ₕ k) ∘ₒ (right S F X V).hom =
      (right S F Y W).hom ∘ₒ map S F f ⊗ₕ k := by
  apply proj_ext; intro g hg
  rw [← Hom.assoc, proj_map, Hom.assoc, proj_right,
    ← Hom.assoc _ (right ..).hom (_ ⊗ₕ _), proj_right, Hom.assoc,
    Hom.tens_comp_tens, proj_map,
    ← Hom.assoc, ← assoc_nat, Hom.assoc, Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp]

lemma right_assoc (V W : C.Obj) :
    map S F (fun g => ((X g).assoc V W).hom) ∘ₒ
      (right S F (fun g => X g ⊗ₒ V) W).hom ∘ₒ (right S F X V).hom ⊗ₕ W.id =
    (right S F X (V ⊗ₒ W)).hom ∘ₒ ((obj S F X).assoc V W).hom := by
  apply proj_ext; intro g hg
  rw [← Hom.assoc, proj_map, Hom.assoc, ← Hom.assoc (proj ..),
    proj_right, Hom.assoc, Hom.tens_comp_tens, proj_right]
  rw [Hom.tens_comp, ← Hom.assoc (S.assoc ..).hom, ← Hom.assoc,
    pentagon, Hom.assoc, assoc_nat, id_tens_id, ← Hom.assoc (proj ..), proj_right, Hom.assoc]

end OAI.NumberTheory.BSD.C05.Action.Pool

namespace OAI.NumberTheory.BSD.C05.Action
open ShaFiniteness Stage Filter Topology

structure Setup (G : Type) [AddCommGroup G] (A B : Env) where
  F : FBoxes G
  S : ℕ → A.C.Obj
  vol_S (n) : (S n).vol = ((F.right n).card : ℝ)⁻¹
  u : Ultrafilter ℕ
  u_le : (u : Filter ℕ) ≤ atTop
  e : A.Ext B u

namespace Setup

section
variable {G : Type} {C : Stage}

def Bdd (X : G → C.Obj) : Prop := ∃ c, ∀ g, (X g).vol ≤ c

variable {X Y : G → C.Obj}

lemma Bdd.prod (hX : Bdd X) (hY : Bdd Y) :
    Bdd (fun g => X g ×ₒ Y g) := by
  obtain ⟨c, h⟩ := hX
  obtain ⟨d, h'⟩ := hY
  exact ⟨c + d, fun g => by simpa using add_le_add (h g) (h' g)⟩

lemma bdd_zero (h : ∀ g, Subsingleton (X g)) : Bdd X :=
  ⟨0, fun g => (Obj.vol_eq_zero_of_subsingleton (h g)).le⟩

lemma Bdd.iso (hX : Bdd X) (e : ∀ g, X g ≅ₒ Y g) : Bdd Y := by
  obtain ⟨c, h⟩ := hX
  exact ⟨c, fun g => (e g).vol_eq.ge.trans (h g)⟩

lemma Bdd.sub (hX : Bdd X) (U : ∀ g, (X g).Cut) : Bdd (fun g => (U g).sub) := by
  obtain ⟨c, h⟩ := hX
  exact ⟨c, fun g => (U g).vol_sub.le.trans ((U g).len_le_vol.trans (h g))⟩

lemma Bdd.quot (hX : Bdd X) (U : ∀ g, (X g).Cut) : Bdd (fun g => (U g).quot) := by
  obtain ⟨c, h⟩ := hX
  exact ⟨c, fun g => (U g).vol_quot.le.trans ((sub_le_self _ (U g).len_nonneg).trans (h g))⟩

lemma Bdd.pre (hX : Bdd X) (σ : G → G) : Bdd (fun g => X (σ g)) :=
  hX.imp fun _ h g => h (σ g)

lemma Bdd.right [C.Tensor] [C.TensorVol] (hX : Bdd X) (V : C.Obj) :
    Bdd (fun g => X g ⊗ₒ V) := by
  obtain ⟨c, h⟩ := hX
  exact ⟨c * V.vol, fun g =>
    by simpa using mul_le_mul_of_nonneg_right (h g) V.vol_nonneg⟩

end

variable {G : Type} [AddCommGroup G] {A B : Env} (s : Setup G A B)
variable {X Y : G → A.C.Obj}

abbrev outer (X : G → A.C.Obj) (n : ℕ) :=
  Pool.obj (s.S n) (s.F.right n) X

abbrev inner (X : G → A.C.Obj) (n : ℕ) :=
  Pool.obj (s.S n) (s.F.left n) X

lemma card_pos (n) : (0 : ℝ) < (s.F.right n).card :=
  by exact_mod_cast (s.F.right_nonempty n).card_pos

lemma sum_S_right (n) (c : ℝ) :
    ∑ _ ∈ s.F.right n, (s.S n).vol * c = c := by
  rw [Finset.sum_const, nsmul_eq_mul, vol_S, ← mul_assoc,
    mul_inv_cancel₀ (s.card_pos n).ne', one_mul]

lemma vol_outer_le {c : ℝ} (h : ∀ g, (X g).vol ≤ c) (n) :
    (s.outer X n).vol ≤ c := by
  rw [Pool.vol, ← s.sum_S_right n c]
  exact Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (h g) (s.S n).vol_nonneg

lemma vol_outer {c : ℝ} (h : ∀ g, (X g).vol = c) (n) :
    (s.outer X n).vol = c := by
  simp only [Pool.vol, h, sum_S_right]

lemma vol_inner_le (X : G → A.C.Obj) (n) :
    (s.inner X n).vol ≤ (s.outer X n).vol := by
  rw [Pool.vol, Pool.vol]
  exact Finset.sum_le_sum_of_subset_of_nonneg (s.F.subset n) fun _ _ _ =>
    mul_nonneg (Obj.vol_nonneg _) (Obj.vol_nonneg _)

lemma adm_outer (hX : Bdd X) : s.e.P.adm (s.outer X) := by
  obtain ⟨c, h⟩ := hX
  exact s.e.ultra.adm ⟨c, .of_forall fun n => by simpa using s.vol_outer_le h n⟩

lemma adm_inner (hX : Bdd X) : s.e.P.adm (s.inner X) := by
  obtain ⟨c, h⟩ := hX
  exact s.e.ultra.adm ⟨c, .of_forall fun n =>
    by simpa using (s.vol_inner_le X n).trans (s.vol_outer_le h n)⟩

lemma inner_full (hX : Bdd X) :
    Tendsto (fun n => (s.outer X n).vol - (s.inner X n).vol) atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc⟩ := hX
  have h₁ : Tendsto (fun n =>
      c - (s.F.left n).card / ((s.F.right n).card : ℝ) * c) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).sub (s.F.tendsto.mul_const c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
    (fun n => sub_nonneg.mpr (s.vol_inner_le X n))
  intro n
  dsimp only
  have h₂ :
      ∑ _ ∈ s.F.left n, (s.S n).vol * c =
      (s.F.left n).card / ((s.F.right n).card : ℝ) * c := by
    rw [Finset.sum_const, nsmul_eq_mul, vol_S, div_eq_mul_inv, mul_assoc]
  rw [Pool.vol, Pool.vol, ← h₂, ← Finset.sum_sdiff_eq_sub (s.F.subset n)]
  conv_rhs => lhs; rw [← s.sum_S_right n c]
  rw [← Finset.sum_sdiff_eq_sub (s.F.subset n)]
  exact Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (hc g) (Obj.vol_nonneg _)

@[implicit_reducible]
def P : Transport (fun _ : G => A.C) B.C where
  adm := Bdd
  adm_prod := Bdd.prod
  adm_zero := bdd_zero
  adm_iso := Bdd.iso
  obj h := s.e.P.obj (s.adm_outer h)
  map h k f := s.e.P.map (s.adm_outer h) (s.adm_outer k) (fun _ => Pool.map _ _ f)
  map_id h := by
    simp only [Pool.map_id]
    exact s.e.P.map_id _
  map_add h k f g := by
    simp only [Pool.map_add]
    exact s.e.P.map_add _ _ _ _
  map_comp h k t g f := by
    simp only [Pool.map_comp]
    exact s.e.P.map_comp _ _ _ _ _

instance : s.P.Exact where
  adm_sub := Bdd.sub
  adm_quot := Bdd.quot
  map_exact h k t f g e :=
    s.e.P.map_exact (s.adm_outer h) (s.adm_outer k) (s.adm_outer t)
      (fun _ => Pool.map _ _ f) (fun _ => Pool.map _ _ g)
      (fun _ => Pool.map_exact _ _ f g e)

variable {x y : B.C.Obj}

lemma bdd (l : s.P.Link X x) : Bdd X := l.adm

def expand (l : s.P.Link X x) : s.e.P.Link (s.outer X) x :=
  ⟨s.adm_outer l.adm, l.iso⟩

def shrink (h : Bdd X) (l : s.e.P.Link (s.outer X) x) : s.P.Link X x :=
  ⟨h, l.iso⟩

lemma expand_shrink (h : Bdd X) (l : s.e.P.Link (s.outer X) x) :
    s.expand (s.shrink h l) = l := rfl

lemma expand_inj {l m : s.P.Link X x} (h : s.expand l = s.expand m) : l = m :=
  congrArg (s.shrink l.adm) h

lemma rel_iff {l : s.P.Link X x} {m : s.P.Link Y y} {f a} :
    l.relHom m f a ↔
    (s.expand l).relHom (s.expand m) (fun _ => Pool.map _ _ f) a :=
  Iff.rfl

lemma vol (l : s.P.Link X x) {c : ℝ} (h : ∀ g, (X g).vol = c) :
    x.vol = c := by
  apply tendsto_nhds_unique (s.e.tendsto_vol (s.expand l))
  simp only [s.vol_outer h]
  exact tendsto_const_nhds

lemma rel_scalar (l : s.P.Link X x) (r : Kalg) :
    l.relHom l (fun g => A.scalars.map (X g) r) (B.scalars.map x r) := by
  rw [s.rel_iff]
  exact (s.e.rel_scalar (s.expand l) r).congr fun _ => (Pool.map_scalar _ _ A.k X r).symm

end Setup
end OAI.NumberTheory.BSD.C05.Action

/-!
## Rolling

Along the outer boxes, we have partial slides between a family
and a translate of it. In the ultrapower, these compose coherently,
hence are isomorphisms. For composition, project on the inner box
(an isomorphism in the limit): then the required identity holds
eventually at finite level because translations of inner lie in outer.

Taking these isomorphisms as identifications gives the "rolling"
action on links. Compatibility with right-tensoring by constants
is then formal from the finite-level compatibilities.
-/

namespace OAI.NumberTheory.BSD.C05.Action.Setup
open ShaFiniteness Stage Obj Transport Function

variable {G : Type} [AddCommGroup G] {A B : Env} (s : Setup G A B)
variable {X Y : G → A.C.Obj} {x y z : B.C.Obj}

section slide

def peek (X : G → A.C.Obj) (n : ℕ) : s.outer X n ⟶ₒ s.inner X n :=
  Pool.slide _ _ X _ id

def slide (σ : Motion G) (X : G → A.C.Obj) (n : ℕ) :
    s.outer X n ⟶ₒ s.outer (X ∘ σ) n :=
  Pool.slide _ _ X _ σ

def Slide (σ : Motion G) (l : s.P.Link X x) (m : s.P.Link (X ∘ σ) y)
    (f : x ⟶ₒ y) : Prop :=
  (s.expand l).relHom (s.expand m) (s.slide σ X) f

lemma slide_id (l : s.P.Link X x) :
    s.Slide (.id G) l l x.id :=
  (s.expand l).rel_id.congr fun _ => (Pool.slide_id ..).symm

/-- Projecting to inner does not lose anything on bounded families.
Thus to check a link from any input to `X`, we may replace the finite-level
map by another if they eventually agree upon projection. -/
lemma peek_congr {l : s.P.Link Y y} {m : s.P.Link X x} {a : y ⟶ₒ x}
    {f g : ∀ n, s.outer Y n ⟶ₒ s.outer X n}
    (h : (s.expand l).relHom (s.expand m) f a)
    (e : ∀ᶠ n in Filter.atTop, s.peek X n ∘ₒ f n = s.peek X n ∘ₒ g n) :
    (s.expand l).relHom (s.expand m) g a := by
  obtain ⟨w, ⟨p⟩⟩ := s.e.P.has (s.adm_inner (s.bdd m))
  have hp := (s.expand m).rel_map p (s.peek X)
  refine hp.of_comp_injective ?_
    (s.e.ultra.hom_congr (hp.comp h) (s.u_le e))
  have eq := tendsto_nhds_unique ((s.e.tendsto_vol (s.expand m)).sub (s.e.tendsto_vol p))
    ((s.inner_full (s.bdd m)).mono_left s.u_le)
  rw [← Hom.rk_eq_src, sub_eq_zero.mp eq, Hom.rk_eq_tgt]
  exact hp.surjective fun n => Pool.slide_surjective _ _ _ _ (s.F.subset n)

lemma peek_slide (σ : Motion G) (X : G → A.C.Obj) (n : ℕ) :
    s.peek _ n ∘ₒ s.slide σ X n = Pool.slide _ _ X _ σ :=
  Pool.slide_after_slide _ _ X _ σ _ id fun _ hg => s.F.subset n hg

lemma slide_comp {σ τ : Motion G} {l : s.P.Link X x} {m : s.P.Link (X ∘ σ) y}
    {p : s.P.Link ((X ∘ σ) ∘ τ) z} {f : x ⟶ₒ y} {g : y ⟶ₒ z}
    (h : s.Slide σ l m f) (k : s.Slide τ m p g) :
    s.Slide (σ.comp τ) l p (g ∘ₒ f) := by
  unfold Slide at *
  apply s.peek_congr (k.comp h)
  obtain ⟨d, hd⟩ := τ.law
  refine (s.F.translate d).mono fun n hn => ?_
  rw [← Hom.assoc, peek_slide]
  exact (Pool.slide_after_slide _ _ X _ σ _ τ (fun i hi => hd i ▸ hn i hi)).trans
    (s.peek_slide (σ.comp τ) X n).symm

lemma exists_slide (σ : Motion G) (l : s.P.Link X x) :
    ∃ (y : B.C.Obj) (m : s.P.Link (X ∘ σ) y) (f : x ⟶ₒ y), s.Slide σ l m f :=
  let m := s.P.root ((s.bdd l).pre σ)
  ⟨_, m, _, (s.expand l).rel_map (s.expand m) (s.slide σ X)⟩

lemma slide_bij_of_id {σ : Motion G} (hid : σ = .id G)
    {l : s.P.Link X x} {m : s.P.Link (X ∘ σ) y} {f : x ⟶ₒ y}
    (h : s.Slide σ l m f) : Bijective f := by
  subst σ
  unfold Slide at h
  rw [h.congr_eq ((s.expand l).rel_change (s.expand m)).hom fun _ => Pool.slide_id ..]
  exact Iso.bijective _

lemma slide_after {σ : Motion G}
    {l : s.P.Link X x} {m : s.P.Link (X ∘ σ) y} {f : x ⟶ₒ y}
    (h : s.Slide σ l m f) :
    ∃ (τ : Motion G) (z : B.C.Obj) (p : s.P.Link ((X ∘ σ) ∘ τ) z) (g : y ⟶ₒ z),
      s.Slide τ m p g ∧ Bijective (g ∘ f) := by
  obtain ⟨d, hd⟩ := σ.law
  let τ := Motion.byAdd (-d)
  have e : σ.comp τ = .id G :=
    Motion.ext fun i => (hd (τ i)).trans (neg_add_cancel_right i d)
  obtain ⟨z, p, g, k⟩ := s.exists_slide τ m
  exact ⟨_, _, _, _, k, s.slide_bij_of_id e (s.slide_comp h k)⟩

lemma slide_bij {σ : Motion G}
    {l : s.P.Link X x} {m : s.P.Link (X ∘ σ) y} {f : x ⟶ₒ y}
    (h : s.Slide σ l m f) : Bijective f := by
  obtain ⟨τ, z, p, g, k, h₁⟩ := s.slide_after h
  obtain ⟨_, _, _, _, _, h₂⟩ := s.slide_after k
  refine ⟨Injective.of_comp h₁.1, fun b => ?_⟩
  obtain ⟨a, ha⟩ := h₁.2 (g b)
  exact ⟨a, Injective.of_comp h₂.1 ha⟩

lemma exists_roll (σ : Motion G) (l : s.P.Link X x) :
    ∃ m : s.P.Link (X ∘ σ) x, s.Slide σ l m x.id := by
  obtain ⟨y, m, f, h⟩ := s.exists_slide σ l
  let e : x ≅ₒ y := ⟨f, s.slide_bij h⟩
  refine ⟨m.relink e.symm, ?_⟩
  rw [show x.id = e.symm.hom ∘ₒ f from (Hom.ext e.symm_apply_apply).symm]
  exact ((s.expand m).rel_relink _).hom.comp h

end slide

def roll (σ : Motion G) (l : s.P.Link X x) : s.P.Link (X ∘ σ) x :=
  (s.exists_roll σ l).choose

lemma rel_slide (σ : Motion G) (l : s.P.Link X x) :
    (s.expand l).relHom (s.expand (s.roll σ l)) (s.slide σ X) x.id :=
  (s.exists_roll σ l).choose_spec

lemma roll_eq {σ : Motion G} {l : s.P.Link X x} {m : s.P.Link (X ∘ σ) x}
    (h : s.Slide σ l m x.id) : s.roll σ l = m :=
  s.expand_inj (Link.eq_of_epi (s.rel_slide σ l) h surjective_id)

lemma roll_id (l : s.P.Link X x) : s.roll (.id G) l = l :=
  s.roll_eq (s.slide_id l)

lemma roll_comp (σ τ : Motion G) (l : s.P.Link X x) :
    s.roll (σ.comp τ) l = s.roll τ (s.roll σ l) :=
  s.roll_eq (s.slide_comp (s.rel_slide σ l) (s.rel_slide τ (s.roll σ l)))

lemma rel_roll (σ : Motion G) {l : s.P.Link X x} {m : s.P.Link Y y}
    {f a} (h : l.relHom m f a) :
    (s.roll σ l).relHom (s.roll σ m) (fun g => f (σ g)) a := by
  rw [s.rel_iff] at h ⊢
  apply (s.rel_slide σ l).of_comp_surjective surjective_id
  exact ((s.rel_slide σ m).comp h).congr fun _ => Pool.slide_map ..

variable {V W : A.C.Obj} {v w : B.C.Obj}

section constant

def constant (m : s.e.F.Link V v) : s.e.P.Link (fun _ => V) v :=
  (s.e.link V).relink m.iso

lemma rel_constant_aux (m : s.e.F.Link V v) :
    (s.e.link V).relHom (s.constant m) (fun _ => V.id) m.iso.hom :=
  ((s.e.link V).rel_relink m.iso).hom

lemma rel_constant {m : s.e.F.Link V v} {n : s.e.F.Link W w}
    {g b} (h : m.relHom n g b) :
    (s.constant m).relHom (s.constant n) (fun _ => g) b := by
  apply (s.rel_constant_aux m).of_comp_surjective m.iso.surjective
  rw [← h.comm]
  exact (s.rel_constant_aux n).comp (s.e.rel_map g)

lemma constant_tens (m : s.e.F.Link V v) (n : s.e.F.Link W w) :
    s.constant (m.tens n) = (s.constant m).tens (s.constant n) :=
  Link.eq_of_epi (s.rel_constant_aux (m.tens n))
    ((((s.rel_constant_aux m).tens (s.rel_constant_aux n)).comp (s.e.rel_tens V W).hom).congr
      (fun _ => id_tens_id _ _))
    (m.tens n).iso.surjective

end constant

def right (l : s.P.Link X x) (m : s.e.F.Link V v) :
    s.P.Link (fun g => X g ⊗ₒ V) (x ⊗ₒ v) :=
  s.shrink ((s.bdd l).right V)
    (((s.expand l).tens (s.constant m)).move (fun _ => Pool.right ..) (.refl _))

lemma rel_right (l : s.P.Link X x) (m : s.e.F.Link V v) :
    ((s.expand l).tens (s.constant m)).relHom (s.expand (s.right l m))
      (fun _ => (Pool.right ..).hom) (x ⊗ₒ v).id :=
  (((s.expand l).tens (s.constant m)).rel_move (fun _ => Pool.right ..) (.refl _)).hom

lemma rel_tens {l : s.P.Link X x} {l' : s.P.Link Y y}
    {m : s.e.F.Link V v} {m' : s.e.F.Link W w}
    {f a g b} (h : l.relHom l' f a) (k : m.relHom m' g b) :
    (s.right l m).relHom (s.right l' m') (fun i => f i ⊗ₕ g) (a ⊗ₕ b) := by
  rw [s.rel_iff] at h ⊢
  apply (s.rel_right l m).of_comp_surjective surjective_id
  exact ((s.rel_right l' m').comp (h.tens (s.rel_constant k))).congr
    fun _ => (Pool.right_nat ..).symm

lemma rel_assoc (l : s.P.Link X x) (m : s.e.F.Link V v) (n : s.e.F.Link W w) :
    (s.right (s.right l m) n).relHom (s.right l (m.tens n))
      (fun i => ((X i).assoc V W).hom) (x.assoc v w).hom := by
  have h := (s.rel_right l m).tens (s.constant n).rel_id
  rw [id_tens_id] at h
  have h' := s.rel_right l (m.tens n)
  rw [constant_tens] at h'
  rw [s.rel_iff]
  apply ((s.rel_right (s.right l m) n).comp h).of_comp_surjective surjective_id
  exact (h'.comp ((s.expand l).rel_assoc (s.constant m) (s.constant n)).hom).congr
    fun _ => (Pool.right_assoc ..).symm

lemma roll_right (σ : Motion G) (l : s.P.Link X x) (m : s.e.F.Link V v) :
    s.roll σ (s.right l m) = s.right (s.roll σ l) m := by
  apply s.roll_eq
  unfold Slide
  apply (s.rel_right l m).of_comp_surjective surjective_id
  have h := (s.rel_slide σ l).tens (s.constant m).rel_id
  rw [id_tens_id] at h
  exact ((s.rel_right (s.roll σ l) m).comp h).congr fun _ => (Pool.slide_right ..).symm

/-- Build a translation-invariant mean compatible with the diagonal.
The setup requires only Følner boxes, objects of reciprocal volumes,
and a nonprincipal rank ultrapower. -/
theorem hasAverage : Nonempty (Average G A B s.e.F) :=
  ⟨{ P := s.P
     adm := fun h => h
     vol := s.vol
     rel_scalar := s.rel_scalar
     roll σ := s.roll σ
     roll_id := s.roll_id
     roll_comp σ τ := s.roll_comp σ τ
     rel_roll σ := s.rel_roll σ
     right := s.right
     rel_tens := s.rel_tens
     rel_assoc := s.rel_assoc
     roll_right σ := s.roll_right σ }⟩

end OAI.NumberTheory.BSD.C05.Action.Setup

namespace OAI.NumberTheory.BSD.C05.Action
open ShaFiniteness Stage Filter

/-- Given objects of any positive volume and an extension along
a nonprincipal ultrafilter, we can take a mean over any countable
abelian group. -/
public theorem hasAverage (G : Type) [AddCommGroup G] [Countable G]
    {A B : Env} (h : ∀ c : ℝ, 0 < c → ∃ X : A.C.Obj, X.vol = c)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (e : A.Ext B u) :
    Nonempty (Average G A B e.F) := by
  obtain ⟨F⟩ : Nonempty (FBoxes G) := inferInstance
  choose S hS using fun n => h ((F.right n).card : ℝ)⁻¹
    (inv_pos_of_pos (by exact_mod_cast (F.right_nonempty n).card_pos))
  exact Setup.hasAverage ⟨F, S, hS, u, hu, e⟩

end OAI.NumberTheory.BSD.C05.Action
