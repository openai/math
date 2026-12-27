module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussianUL
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Passing along a rank ultralimit

Category layer of Sequence.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat Gauss

variable {Ω D : Type} [SmallCategory D] [Abelian D] [LengthInf D]

set_option backward.isDefEq.respectTransparency false

namespace Atlas

private lemma surj (a : Atlas D) : a.incl.SubobjectSurjective := by
  intro X S
  obtain ⟨Y,⟨e⟩⟩ := a.cover (S : D) ((elen_le_of_mono S.arrow).trans_lt (by rw [a.len]; simp))
  refine ⟨imageSubobject (a.incl.preimage (e.hom ≫ S.arrow)), ?_⟩
  rw [Subobject.fmap_image, Functor.map_preimage, Subobject.image_comp_epi,
      imageSubobject_mono, Subobject.mk_arrow]

/-- The finite part of a raw ultrapower is (up to equivalence) the
ultrapower of the finite part. Thus we keep Gaussian tensor operations. -/
public lemma toUltra (a : Atlas D) (u : Ultrafilter Ω) [CountablyIncomplete u] :
    Nonempty (Atlas (Ultra.stdInf (fun _ => D) u).Raw) := by
  let U := Ultra.std (fun _ => a.T) u
  let V := Ultra.stdInf (fun _ => D) u
  have h : U.SameLength V (fun i => i) (fun _ => a.incl) := fun X =>
    tendsto_nhds_unique_of_eventuallyEq (V.tendsto_piLen _) (U.tendsto_piLen _)
      (.of_forall fun i => a.len (X i))
  let F := U.map V _ _ h.respects
  have lp : F.LenPres := h.lenPres
  have : F.Faithful := lp.faithful
  have : F.SubobjectSurjective := by
    intro X S
    obtain ⟨T,rfl⟩ := V.cut_surjective (F.obj X) S
    choose A e using fun i => a.surj (X.rep i) (T i)
    refine ⟨U.cut X A, ?_⟩
    rw [U.fmap_map_cut]
    exact congrArg _ (funext e)
  have : F.Full := this.full_of_faithful
  refine ⟨{
    T := .of U.UL
    gaussian := Gaussian.ul_std u (fun _ => a.gaussian)
    incl := F ⋙ V.incl
    lim := comp_preservesFiniteLimits _ _
    colim := comp_preservesFiniteColimits _ _
    len := fun X => (V.elen_incl _).trans (congrArg _ (lp X))
    cover := ?_
  }⟩
  intro X hx
  let X' : V.UL := ⟨X.rep, by rw [V.bounded_iff, ← V.elen_rawQ]; exact hx.ne⟩
  obtain ⟨b,hb,h⟩ := V.bounded_iff_exists.mp X'.bounded
  have : ∀ i, ∃ Y, elen (X.rep i) ≤ b → Nonempty (a.incl.obj Y ≅ X.rep i) := by
    intro i
    by_cases hi : elen (X.rep i) ≤ b
    · obtain ⟨Y,hY⟩ := a.cover _ (hi.trans_lt hb.lt_top)
      exact ⟨Y, fun _ => hY⟩
    exact ⟨MonoidalCategory.tensorUnit _, fun h => (hi h).elim⟩
  choose Y e using this
  have bd : U.Bounded Y := U.bounded_iff_exists.mpr ⟨b,hb,h.mono fun i hi =>
    le_trans ((a.len (Y i)).symm.trans (elen_iso (e i hi).some)).le hi⟩
  let y : U.UL := ⟨Y,bd⟩
  exact ⟨y, ⟨V.incl.mapIso (V.isoOn (F.obj y) X' h (fun i hi => (e i hi).some))⟩⟩

public lemma firstUltra (T : Ω → TensorCat.{0}) (g : ∀ i, Gaussian (T i))
    (u : Ultrafilter Ω) [CountablyIncomplete u] :
    Nonempty (Atlas (Ultra.std (fun i => T i) u).Raw) := by
  let V := Ultra.std (fun i => T i) u
  refine ⟨{
    T := .of V.UL
    gaussian := Gaussian.ul_std u g
    incl := V.incl
    len := V.elen_incl
    cover := fun X hx =>
      ⟨⟨X.rep, by rw [V.bounded_iff, ← V.elen_rawQ]; exact hx.ne⟩, ⟨Iso.refl _⟩⟩
  }⟩

end Atlas


open FM

/-! ## Finite systems -/

namespace Sequence

variable {J : Type}

@[expose] public section
/-- One finite possibility test in given cuts. -/
def Test {C : Type} [SmallCategory C] [Abelian C] {X : C}
    (e : Eqs J) (k : J) (u : Finset J) (a : J → Subobject X) : Prop :=
  ∃ x, (∀ j ∈ u, x j ∈ a j) ∧ Satisfies (e.within u) x ∧ (x k : El X) ≠ 0

/-- Projection maps from a domain. -/
def Asked {C : Type} [SmallCategory C] [Abelian C] {X : C}
    (e : Eqs J) (k : J) (u : Finset J) (a : J → Subobject X) : Prop :=
  ∃ (S : C) (p : J → (S ⟶ X)),
    (∀ j ∈ u, imageSubobject (p j) ≤ a j) ∧ Satisfies (e.within u) p ∧ p k ≠ 0
end

/-- Nonzero projection in the target ensures nonzero realized image
for the designated projection of the original solution object. -/
private theorem reflect {C E : Type} [SmallCategory C] [Abelian C]
    [SmallCategory E] [Abelian E]
    (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Y : C} (a : J → Subobject Y) (e : Eqs J) {k : J} {u : Finset J} (hk : k ∈ u)
    (h : Test e k u (fun j => (a j).fmap F)) :
    ∃ (S : C) (g : J → (S ⟶ Y)), (∀ j ∈ u, imageSubobject (g j) ≤ a j) ∧
      Satisfies (e.within u) g ∧ F.map (g k) ≠ 0 := by
  classical
  obtain ⟨x,hx,he,hn⟩ := h
  let R := (u.powerset ×ˢ u.powerset).filter fun t => e t.1 t.2
  let y : u → C := fun _ => Y
  let W := ⨁ y
  let π (j : J) : W ⟶ Y := if h : j ∈ u then biproduct.π y ⟨j,h⟩ else 0
  let ι (j : u) : Y ⟶ W := biproduct.ι y j
  let eqn (t : Finset J × Finset J) := ∑ j ∈ t.1, π j - ∑ j ∈ t.2, π j

  have memR v w : (v,w) ∈ R ↔ e.within u v w := by
    simp [R, Eqs.within, and_comm]
  let K := u.inf (fun j => (a j).pull (π j)) ⊓ R.inf (fun t => kernelSubobject (eqn t))
  have im (j) : imageSubobject (K.arrow ≫ π j) = K.push (π j) := by
    rw [Subobject.image_comp, imageSubobject_mono, Subobject.mk_arrow]
  refine ⟨K, fun j => K.arrow ≫ π j, ?_, ?_, ?_⟩
  · intro j hj
    rw [im, Subobject.push_le_iff_le_pull]
    exact inf_le_left.trans (Finset.inf_le hj)
  · intro v w h
    have : K ≤ kernelSubobject (eqn (v,w)) :=
      inf_le_right.trans (Finset.inf_le ((memR _ _).mpr h))
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← sub_eq_zero, ← Preadditive.comp_sub]
    exact Subobject.le_kernel_iff.mp this
  rw [Ne, ← Subobject.image_eq_bot_iff, ← Subobject.fmap_image, im, Subobject.fmap_push]
  let z := ∑ j : u, ap (F.map (ι j)) (x j)
  have read (j) (hj : j ∈ u) : ap (F.map (π j)) z = x j := by
    unfold z π ι
    rw [map_sum, _root_.dite_eq_left hj, Finset.sum_eq_single (⟨j,hj⟩ : u)]
    · rw [← ap_comp, ← F.map_comp, biproduct.ι_π_self, F.map_id, ap_id]
    · intro i _ h
      rw [← ap_comp, ← F.map_comp, biproduct.ι_π_ne _ h]
      simp
    · simp

  intro h
  apply hn
  rw [← FM.mem_bot, ← h, mem_push]
  refine ⟨z, ?_, read k hk⟩
  rw [Subobject.fmap_inf, Subobject.fmap_finset_inf, Subobject.fmap_finset_inf, FM.mem_inf,
    mem_finset_inf, mem_finset_inf]
  constructor
  · intro j hj
    rw [Subobject.fmap_pull, mem_pull, read j hj]
    exact hx j hj
  · rintro ⟨v,w⟩ h
    have hw := (memR _ _).mp h
    rw [Subobject.fmap_kernel, mem_kernelSubobject]
    simp only [eqn, F.map_sub, F.map_sum, ap_sub, ap_sum]
    rw [Finset.sum_congr rfl (fun j hj => read j (hw.2.1 hj)),
        Finset.sum_congr rfl (fun j hj => read j (hw.2.2 hj))]
    exact sub_eq_zero.mpr (he _ _ hw)

section

variable {C : Ω → Type} [∀ i, SmallCategory (C i)] [∀ i, Abelian (C i)] (U : Ultra C)
variable {E : Type} [SmallCategory E] [Abelian E]

/-- Reflection through exact realization into a rank ultralimit.
Solutions can even be taken to be coordinate projections from the
solution object. -/
public lemma Test.requests (F : ∀ i, E ⥤ C i) [∀ i, (F i).Additive]
    [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    {V : Ω → E} (a : J → ∀ i, Subobject (V i))
    {e : Eqs J} {k : J} {u : Finset J} (hk : k ∈ u)
    (h : Test e k u (fun j =>
      U.rawCut ⟨fun i => (F i).obj (V i)⟩ (fun i => (a j i).fmap (F i)))) :
    ∀ᶠ i in U.u, Asked e k u (fun j => a j i) := by
  let G i := Pi.eval (fun _ : Ω => E) i ⋙ F i
  have lim (i) : PreservesFiniteLimits (G i) := comp_preservesFiniteLimits _ _
  have colim (i) : PreservesFiniteColimits (G i) := comp_preservesFiniteColimits _ _
  have h' : Test e k u (fun j => (Subobject.pi (a j)).fmap (U.rawInto G)) := by
    simp only [Ultra.fmap_rawInto, G, Subobject.fmap_comp, Subobject.fmap_eval,
      Subobject.evalPi_pi]
    exact h
  obtain ⟨S,g,hg,hg',hn⟩ := reflect _ _ _ hk h'

  have : ∀ᶠ i in U.u, g k i ≠ 0 := by
    by_contra! bad
    apply hn
    rw [Ultra.rawInto_map]
    apply Ultra.rawArrow_eq_zero
    filter_upwards [bad] with i hi
    change (F i).map (g k i) = _
    rw [hi,Functor.map_zero]
  filter_upwards [this] with i hi
  refine ⟨S i, fun j => g j i, ?_, ?_, hi⟩
  · intro j hj
    simpa only [Subobject.evalPi_image, Subobject.evalPi_pi] using
      Subobject.le_iff_evalPi.mp (hg j hj) i
  · intro s t hst
    simpa only [Pi.hom_sum_apply] using congrFun (hg' s t hst) i

public lemma Asked.test {X : E} {a : J → Subobject X} {e : Eqs J} {k : J} {u : Finset J}
    (h : Asked e k u a) : Test e k u a := by
  obtain ⟨S,p,hp,he,hk⟩ := h
  have : ∃ x, ap (p k) x ≠ 0 := by
    by_contra! h
    exact hk (ap_ext fun x => by simpa using h x)
  obtain ⟨x,hx⟩ := this
  refine ⟨fun j => ap (p j) x, ?_, ?_, hx⟩
  · intro j hj
    exact mem_of_le (hp j hj) ((mem_imageSubobject _ _).mpr ⟨x,rfl⟩)
  · intro s t h
    simpa only [ap_sum] using congrArg (fun f => ap f x) (he s t h)
end

/-! ## Palettes

At each stage we have a palette, i.e., a stock of commuting operators
in a big ambient space X. We pass all requests at once by working out
how the palette and the finite witnessing property (`Plays`) behave
under rank limits.
-/

@[expose] public section

variable {C : Type} [SmallCategory C]

structure Palette (X : C) where
  ops : Set (End X)
  together : ∀ f ∈ ops, ∀ g ∈ ops, Commute f g

namespace Palette

variable [Abelian C] {X : C} (p : Palette X)

/-- The palette realizes a request, with these equations, variables of
interest, and desired properties of the operators. -/
def Gives (e : Eqs J) (k : J) (u : Set J) (τ : J → End X → Prop) : Prop :=
  ∃ f : J → End X, Satisfies e f ∧ IsUnit (f k) ∧ ∀ j ∈ u, f j ∈ p.ops ∧ τ j (f j)

lemma Gives.weaken {e : Eqs J} {k : J} {u : Set J} {τ τ' : J → End X → Prop} {p : Palette X}
    (h : p.Gives e k u τ) (i : ∀ j ∈ u, ∀ f, τ j f → τ' j f) : p.Gives e k u τ' := by
  obtain ⟨f,hf,hk,h⟩ := h
  exact ⟨f,hf,hk, fun j hj => (h j hj).imp_right (i j hj _)⟩

variable {G H : Type} [Add G] [Add H]

def Shift (b : G → H → Subobject X) (ok : G → Prop) (a : G) (t : H) (f : End X) : Prop :=
  ∀ c, ok c → ∀ d, (b c d).push f ≤ b (a+c) (t+d)


/-- Finite, unpadded witness rule. -/
def Plays (b : G → H → Subobject X) (ok : G → Prop) : Prop :=
  ∀ {J : Type} (e : Eqs J) {k : J} {u : Finset J}, k ∈ u →
    ∀ (a : J → G) (t : J → H), (∀ j ∈ u, ok (a j)) →
      Test e k u (fun j => b (a j) (t j)) →
        p.Gives (e.within u) k u (fun j => Shift b ok (a j) (t j))


variable {R : Ω → Type} [∀ i, SmallCategory (R i)] [∀ i, Abelian (R i)]
variable (U : Ultra R) (Y : U.Raw)

def roll (p : ∀ i, Palette (Y.rep i)) : Palette Y where
  ops := {x | ∃ f, x = U.rawArrow Y Y f ∧ ∀ᶠ i in U.u, f i ∈ (p i).ops}
  together := by
    rintro _ ⟨f,rfl,hf⟩ _ ⟨g,rfl,hg⟩
    change _ ≫ _ = _ ≫ _
    rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow]
    exact U.rawArrow_congr _ _ ((hf.and hg).mono fun i h => (p i).together _ h.1 _ h.2)

/-- Pass requests, allowing stage-dependent equations or subsets in use.
Movement property is retained for every pair of cuts eventually certified
by the stage request. -/
lemma carry (p : ∀ i, Palette (Y.rep i))
    (e : Ω → Eqs J) (u : Ω → Set J) (τ : ∀ i, J → End (Y.rep i) → Prop)
    {k : J} {d : Eqs J} {v : Set J}
    (h : ∀ᶠ i in U.u, (p i).Gives (e i) k (u i) (τ i))
    (he : ∀ s t, d s t → ∀ᶠ i in U.u, e i s t)
    (hu : ∀ j ∈ v, ∀ᶠ i in U.u, j ∈ u i) :
    (roll U Y p).Gives d k v (fun j f =>
      ∀ A B, (∀ᶠ i in U.u, ∀ g, τ i j g → (A i).push g ≤ B i) →
        (U.rawCut Y A).push f ≤ U.rawCut Y B) := by
  classical
  have choose (i) : ∃ g, (p i).Gives (e i) k (u i) (τ i) →
      Satisfies (e i) g ∧ IsUnit (g k) ∧ ∀ j ∈ u i, g j ∈ (p i).ops ∧ τ i j (g j) := by
    by_cases hi : (p i).Gives (e i) k (u i) (τ i)
    · obtain ⟨g,hg⟩ := hi
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose g hg using choose

  refine ⟨fun j => U.rawArrow Y Y (fun i => g i j), ?_, ?_, ?_⟩
  · intro s t hst
    rw [← U.rawArrow_sum, ← U.rawArrow_sum]
    exact U.rawArrow_congr _ _ ((h.and (he s t hst)).mono fun i hi => (hg i hi.1).1 s t hi.2)
  · exact (isUnit_iff_isIso _).mpr (U.isIso_rawArrow _ _
      (h.mono fun i hi => (isUnit_iff_isIso _).mp (hg i hi).2.1))
  · intro j hj
    refine ⟨⟨_,rfl,(h.and (hu j hj)).mono fun i hi => ((hg i hi.1).2.2 j hi.2).1⟩, ?_⟩
    intro A B hb
    rw [← U.rawCut_push]
    apply U.rawCut_le
    filter_upwards [h, hu j hj,hb] with i hi hj hb
    exact hb _ ((hg i hi).2.2 j hj).2


end Palette

/-- Use this same ultrafilter for all our sequential passages
(but take genuinely successive limits). -/
def pulse : Ultrafilter ℕ := Ultrafilter.of atTop

lemma pulse_le : (pulse : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

instance : CountablyIncomplete pulse := CountablyIncomplete.of_le_atTop pulse_le

variable (D) in
abbrev wave := Ultra.stdInf (fun _ => D) pulse

variable (D) in
abbrev diag := (wave D).rawInto (fun _ => 𝟭 D)
abbrev ctrl (X : D) : (ℕ → Subobject X) → Subobject ((diag D).obj X) :=
   (wave D).rawCut ((diag D).obj X)
abbrev Palette.next {X : D} (p : Palette X) :=
  Palette.roll (wave D) ((diag D).obj X) (fun _ => p)

lemma Test.down {X : D} (a : J → ℕ → Subobject X) {e : Eqs J} {k : J} {u : Finset J}
    (hk : k ∈ u)
    (h : Test e k u (fun j => ctrl X (a j))) :
    ∀ᶠ n in pulse, Test e k u (fun j => a j n) := by
  refine (Test.requests (wave D) (fun _ => 𝟭 D) a hk ?_).mono fun _ g => g.test
  simpa only [Subobject.fmap_id]

variable {G H : Type} [Add G] [Add H]
variable {X : D} {p : Palette X} {b : G → H → Subobject X} {ok : G → Prop}

/-- Joint limiting shift property; also works with varying input blocks.
We use only the fixed twist case. -/
def Tracking (b : G → H → Subobject X) (ok : G → Prop)
    (a : ℕ → G) (t : H) (f : End ((diag D).obj X)) : Prop :=
  ∀ c : ℕ → G, (∀ n, ok (c n)) → ∀ d,
    (ctrl X (fun n => b (c n) d)).push f ≤
      ctrl X (fun n => b (a n + c n) (t+d))

lemma Palette.Plays.carry (hb : p.Plays b ok)
    {e : Eqs J} {k : J} (u : ℕ → Finset J)
    (a : J → ℕ → G) (t : J → H)
    (h : ∀ᶠ n in pulse, k ∈ u n ∧
      (∀ j ∈ u n, ok (a j n)) ∧ Test e k (u n) (fun j => b (a j n) (t j)))
    {d : Eqs J} {v : Set J}
    (he : ∀ s t, d s t → ∀ᶠ n in pulse, e.within (u n) s t)
    (hu : ∀ j ∈ v, ∀ᶠ n in pulse, j ∈ u n) :
    p.next.Gives d k v (fun j => Tracking b ok (a j) (t j)) := by
  refine (Palette.carry (wave D) ((diag D).obj X) (fun _ => p) _
    (fun n => (u n : Set J)) (fun n j => Shift b ok (a j n) (t j)) ?_ he hu).weaken ?_
  · exact h.mono fun n hn => hb _ hn.1 _ _ hn.2.1 hn.2.2
  · intro j _ f hf c hc d
    exact hf _ _ (.of_forall fun n _ hg => hg _ (hc n) d)

lemma Palette.Plays.step (hb : p.Plays b ok)
    {e : Eqs J} {k : J} {u : Finset J} (hk : k ∈ u)
    (a : J → ℕ → G) (t : J → H) (ha : ∀ j ∈ u, ∀ n, ok (a j n))
    (h : Test e k u (fun j => ctrl X (fun n => b (a j n) (t j)))) :
    p.next.Gives (e.within u) k u (fun j => Tracking b ok (a j) (t j)) :=
  hb.carry (fun _ => u) a t
    ((Test.down _ hk h).mono fun n hn => ⟨hk, fun j hj => ha j hj n, hn⟩)
    (fun _ _ h => .of_forall fun _ => h) (fun _ h => .of_forall fun _ => h)

lemma Palette.Plays.one (hb : p.Plays b ok)
    (a : ℕ → G) (t : H) (ha : ∀ n, ok (a n)) (hn : ∀ n, b (a n) t ≠ ⊥) :
    ∃ f ∈ p.next.ops, IsUnit f ∧ Tracking b ok a t f := by
  have nz n : ∃ x : El X, x ∈ b (a n) t ∧ x ≠ 0 := by
    by_contra! bad
    exact hn n (le_bot_iff.mp (FM.le_iff.mpr fun hx => (mem_bot _).mpr (bad _ hx)))
  have h : p.next.Gives (fun _ _ => False) () Set.univ (fun _ => Tracking b ok a t) := by
    refine hb.carry (e := fun _ _ => False) (fun _ => Finset.univ) (fun _ => a) (fun _ => t)
      (.of_forall fun n => ⟨Finset.mem_univ _, fun _ _ => ha n, ?_⟩)
      (fun _ _ h => h.elim) (fun _ _ => .of_forall fun _ => Finset.mem_univ _)
    obtain ⟨x,hx,hx'⟩ := nz n
    exact ⟨fun _ => x, fun _ _ => hx, fun _ _ h => h.1.elim, hx'⟩
  obtain ⟨f,-,hu,hf⟩ := h
  obtain ⟨hm,h⟩ := hf () trivial
  exact ⟨_,hm,hu,h⟩

lemma Palette.Plays.countable [Countable J] (hb : p.Plays b ok)
    (e : Eqs J) (k : J)
    (a : J → ℕ → G) (t : J → H) (ha : ∀ j n, ok (a j n))
    (h : ∀ (u : Finset J), k ∈ u → ∀ n,
      Test e k u (fun j => ctrl X (fun _ => b (a j n) (t j)))) :
    p.next.Gives e k Set.univ (fun j => Tracking b ok (a j) (t j)) := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (α := Finset J) atTop
  have grow (s) : ∀ᶠ n in pulse, s ⊆ u n := tendsto_atTop.mp (hu.mono_left pulse_le) s
  have use (j) : ∀ᶠ n in pulse, j ∈ u n :=
    (grow {j}).mono fun _ hi => hi (Finset.mem_singleton_self _)
  refine hb.carry (e := e) u a t ?_ ?_ (fun j _ => use j)
  · refine (use k).mono fun n hn => ⟨hn, fun j _ => ha j n, ?_⟩
    exact (Test.down _ hn (h _ hn n)).exists.choose_spec
  · exact fun s t h => ((grow s).and (grow t)).mono fun _ hi => ⟨h,hi⟩

lemma diag_len (X : D) : elen ((diag D).obj X) = elen X :=
  tendsto_nhds_unique ((wave D).tendsto_raw _) tendsto_const_nhds

lemma fmap_diag (S : Subobject X) :
    S.fmap (diag D) = ctrl X (fun _ => S) := by
  rw [Ultra.fmap_rawInto]
  simp only [Subobject.fmap_id,ctrl]

lemma ctrl_const (S : Subobject X) :
    esize (ctrl X (fun _ => S)) = esize S :=
  tendsto_nhds_unique ((wave D).tendsto_esize _ _) tendsto_const_nhds

lemma ctrl_size (S : ℕ → Subobject X) {v : ℕ → ℝ} {t : ℝ}
    (h : Tendsto v atTop (nhds t)) (hs : ∀ n, esize (S n) = ENNReal.ofReal (v n)) :
    esize (ctrl X S) = ENNReal.ofReal t :=
  tendsto_nhds_unique_of_eventuallyEq ((wave D).tendsto_esize _ _)
    ((ENNReal.tendsto_ofReal h).mono_left pulse_le) (.of_forall hs)

lemma ctrl_mono : Monotone (ctrl X) :=
  fun _ _ h => (wave D).rawCut_le _ (.of_forall h)

lemma ctrl_inf (S T : ℕ → Subobject X) :
    ctrl X (fun n => S n ⊓ T n) = ctrl X S ⊓ ctrl X T :=
  (wave D).rawCut_inf _ _ _

lemma ctrl_sup (s : Finset J) (S : J → ℕ → Subobject X) :
    ctrl X (fun n => s.sup (fun j => S j n)) = s.sup (fun j => ctrl X (S j)) :=
  (wave D).rawCut_finset_sup _ _ _


lemma finite_unique {A B : Subobject X} {t : ℝ} (h : A ≤ B)
    (ha : esize A = ENNReal.ofReal t) (hb : esize B = ENNReal.ofReal t) : A = B :=
  eq_of_le_of_esize_le h ((ha.trans hb.symm).symm.le) (by rw [ha]; simp)

/-- Commuting witnesses persist on the constant blocks. -/
lemma Palette.Plays.diagonal (hb : p.Plays b ok) :
    p.next.Plays (fun a t => ctrl X (fun _ => b a t)) ok := by
  intro J e k u hk a t ha test
  exact (hb.step hk (fun j _ => a j) t (fun _ h _ => ha _ h) test).weaken
    (fun _ _ _ track c hc d => track (fun _ => c) (fun _ => hc) d)

end
end Sequence

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
