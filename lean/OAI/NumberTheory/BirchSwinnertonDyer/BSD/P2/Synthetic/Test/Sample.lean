module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std

/-!
# Spectators on finite blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory Log

open OAI.NumberTheory.BirchSwinnertonDyer (CategoryTheory.End.coeHom)

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Box

variable (T : Finset A)

abbrev slice (d : Box A Pole.H) : T → Pole := fun a => d a.val

lemma slice_mono : Monotone (slice T) := fun _ _ e a => e a.val

abbrev cut (W : Wire C) : Box A Pole.H ⥤ C :=
  (slice_mono T).functor ⋙ (W.rect T).toFunctor

variable {T}

def Fits (k : I ↪ A) (T : Finset A) := ∀ i, k i ∈ T

def Fits.sub {k : I ↪ A} (h : Fits k T) : I ↪ T :=
  ⟨fun i => ⟨k i, h i⟩, fun _ _ e => k.injective (Subtype.mk.inj e)⟩

variable [Finite I] [SymmetricCategory C]

abbrev wt (f : ℝ) (I : Type) := (f ^ Nat.card I)⁻¹

/-- A spectator and the window comparison; use a zero spectator
and zero map if the window isn't present. -/
structure Sample (W : Wire C) (f : ℝ) (k : I ↪ A) (T : Finset A) where
  rest : C
  len_rest (h : Fits k T) : wt f T * len rest = wt f I
  project {d} (p : I → Pole) (e : d = window Pole.H k p) :
    (cut T W).obj d ⟶ (W.rect I).obj p ⊗ rest
  conforms (h : Fits k T) {d} (p) (e : d = window Pole.H k p) : IsIso (project p e)
  natural (h : Fits k T) {p q} (g : p ⟶ q) :
    (net (cut T W) k).map g ≫ project _ rfl = project _ rfl ≫ (W.rect I).map g ▷ rest
  at_base (h : Fits k T) (x) :
    (inflate h.sub x).coeHom ≫ project (ref I) (window_base k).symm =
      project (ref I) (window_base k).symm ≫ x.coeHom ▷ rest

/-- Split the rectangle along an embedding. -/
def split (W : Wire C) [Finite J] (i : I ↪ J) (v : J → Pole) {p s}
    (e : v ∘ i = p) (e' : v ∘ (Subtype.val : tensorPi.Rest i → J) = s) :
    (W.rect J).obj v ≅ (W.rect I).obj p ⊗ (W.rect (tensorPi.Rest i)).obj s :=
  by subst p s; exact tensorPi.take i fun j => W.obj (v j)

omit [Length C] in
lemma split_natural (W : Wire C) [Finite J] (i : I ↪ J) {v v' p p' s s'} (h : v ≤ v')
    (hp : p ≤ p') (hs : s ≤ s') (e e' b b') :
    (W.rect J).incl h ≫ (split W i v' e' b').hom = (split W i v e b).hom ≫
      ((W.rect I).incl hp ⊗ₘ (W.rect (tensorPi.Rest i)).incl hs) := by
  subst p p' s s'
  exact tensorPi.take_naturality i fun j => W.incl (h j)

namespace Fits

variable {k : I ↪ A} (h : Fits k T)

lemma hit {d p} (e : d = window Pole.H k p) : slice T d ∘ h.sub = p := by
  subst d
  exact funext (window_hit k p)

lemma off {d p} (e : d = window Pole.H k p) :
    slice T d ∘ (Subtype.val : tensorPi.Rest h.sub → T) = ref _ := by
  subst d
  refine funext fun j => window_miss k p ?_
  rintro ⟨i, hi⟩
  exact j.2 ⟨i, Subtype.ext hi⟩
end Fits

variable [Length.Complete C] [Length.Multiplicative C]

omit [SymmetricCategory C] in
lemma len_power (h : Ready W f) : len (power W I) = f ^ Nat.card I := by
  let := Fintype.ofFinite I
  change len (tensorPi fun _ : I => W.obj Pole.H) = _
  have e : len (W.obj Pole.H) = f :=
    (h.lengths Pole.H).trans (by simp)
  simp [len_tensorPi, e, Nat.card_eq_fintype_card]

open scoped ZeroObject in
@[instance_reducible]
def sample (h : Ready W f) (k : I ↪ A) (T : Finset A) :
    Sample W f k T := by
  classical
  by_cases g : Fits k T
  swap
  · exact ⟨0, fun a => (g a).elim, fun _ _ => 0, fun a => (g a).elim,
      fun a => (g a).elim, fun a => (g a).elim⟩
  refine ⟨power W (tensorPi.Rest g.sub), fun _ => ?_,
    fun {_} _ e => (split W g.sub _ (g.hit e) (g.off e)).hom,
    fun _ _ _ _ => inferInstance, ?_, fun _ x => inflate_take g.sub x⟩
  · rw [len_power h, wt, wt, ← Nat.card_congr (tensorPi.withRest g.sub),
      Nat.card_sum, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ h.pos.ne'), mul_one]
  · intro _ p q t
    have a {r : I → Pole} := g.hit (p := r) rfl
    have b {r : I → Pole} := g.off (p := r) rfl
    have e := split_natural W g.sub (slice_mono T (window_mono k t.le))
      t.le le_rfl a a b b
    rw [Sheet.incl_refl, tensorHom_id] at e
    exact e

/-! ## One rank test for all finite supports -/

open Filter Topology

def filter (A : Type) : Ultrafilter (Finset A) :=
  Ultrafilter.of atTop

lemma filter_le : (filter A : Filter (Finset A)) ≤ atTop := Ultrafilter.of_le _

lemma fits (k : I ↪ A) : ∀ᶠ T in filter A, Fits k T := by
  classical
  apply filter_le
  unfold Fits
  exact eventually_all.mpr fun i => (eventually_ge_atTop ({k i} : Finset A)).mono
    (fun _ e => e (Finset.mem_singleton_self _))

instance [Infinite A] : CountablyIncomplete (filter A) := by
  refine ⟨Finset.card, tendsto_atTop.2 fun n => ?_⟩
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq A n
  exact filter_le ((eventually_ge_atTop S).mono fun _ e => hS.ge.trans (Finset.card_le_card e))

lemma exists_window (d : Box A Pole.H) :
    ∃ (I : Type) (_ : Finite I) (k : I ↪ A) (p : I → Pole), d = window Pole.H k p := by
  let S := {a | d a ≠ Pole.H}
  let k : S ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨S, d.finite, k, d.pole ∘ k, ?_⟩
  have : Finite S := d.finite
  ext a : 1
  by_cases e : a ∈ Set.range k
  · obtain ⟨i, rfl⟩ := e
    rw [window_hit]
    rfl
  · rw [window_miss _ _ e]
    exact not_not.mp fun h => e ⟨⟨a, h⟩, rfl⟩

variable (h : Ready W f)

abbrev space (_h : Ready W f) (A : Type) :=
  Ultra.scaled (fun _ => C) (filter A) (fun T => wt f T)

lemma stays (k : I ↪ A) (X : C) :
    ∀ᶠ (T : Finset A) in filter A, wt f T * len (X ⊗ (sample h k T).rest) = wt f I * len X := by
  filter_upwards [fits k] with T g
  rw [len_tensor, mul_comm (len X), ← mul_assoc, Sample.len_rest _ g]

omit [SymmetricCategory C] [Length.Multiplicative C] in
lemma stays_len (X : (space h A).UL) {x : ℝ}
    (hx : ∀ᶠ (T : Finset A) in filter A, wt f T * len (X.rep T) = x) : len X = x :=
  tendsto_nhds_unique_of_eventuallyEq (Ultra.scaled_tendsto_len
    (Eventually.of_forall fun _ => inv_nonneg.mpr (pow_nonneg h.pos.le _)) X)
    tendsto_const_nhds hx

/-- The object of sections on each box in the test. -/
abbrev board (A : Type) : Box A Pole.H ⥤ (space h A).UL :=
  (space h A).into (fun T => cut T W) (by
    intro d
    obtain ⟨I, _, k, p, e⟩ := exists_window d
    apply Ultra.scaled_bounded (a := wt f I * len ((W.rect I).obj p))
    filter_upwards [fits k, stays h k ((W.rect I).obj p)] with T g hT
    have := (sample h k T).conforms g p e
    rw [len_iso (asIso ((sample h k T).project p e))]
    exact hT.le)

lemma len_base : len ((board h A).obj base) = 1 := by
  apply stays_len h
  refine Eventually.of_forall fun T => ?_
  change (f ^ Nat.card T)⁻¹ * len (power W T) = _
  rw [len_power h, inv_mul_cancel₀ (pow_ne_zero _ h.pos.ne')]

abbrev across (k : I ↪ A) : C ⥤ (space h A).UL :=
  (space h A).into (fun T => tensorRight (sample h k T).rest)
    (fun X => Ultra.scaled_bounded ((stays h k X).mono fun _ e => e.le))

variable (k : I ↪ A)

abbrev proj {d} (p : I → Pole) (e : d = window Pole.H k p) :
    (board h A).obj d ⟶ (across h k).obj ((W.rect I).obj p) :=
  (space h A).arrow _ _ fun T => (sample h k T).project p e

lemma iso_proj {d} (p : I → Pole) (e) : IsIso (proj h k (d := d) p e) :=
  (space h A).isIso_arrow _ _ ((fits k).mono fun T g => (sample h k T).conforms g p e)

def view : View W f (board h A) k where
  F := across h k
  lim := by infer_instance
  colim := by infer_instance
  len_eq X := stays_len h _ (stays h k X)
  iso := by
    refine Iso.symm (NatIso.ofComponents (fun p => @asIso _ _ _ _ _ (iso_proj h k p rfl)) ?_)
    intro p q g
    change (board h A).map _ ≫ proj h k q rfl =
      proj h k p rfl ≫ (across h k).map ((W.rect I).map g)
    rw [Ultra.into_map, Ultra.into_map, proj, proj, Ultra.arrow_comp_arrow, Ultra.arrow_comp_arrow]
    exact (space h A).arrow_congr _ _ ((fits k).mono fun T a => (sample h k T).natural a g)

lemma here_inv :
    (view h k).here.inv = proj h k (ref I) (window_base k).symm := by
  suffices ∀ d (e : d = window Pole.H k (ref I)),
      (board h A).map (eqToHom e) ≫ proj h k (ref I) rfl = proj h k (ref I) e from
    this base (window_base k).symm
  rintro d rfl
  simp

lemma emb_eq (x) (a : ∀ T : Finset A, End (power W T))
    (ha : ∀ᶠ T in filter A, ∀ g : Fits k T, a T = inflate g.sub x) :
    ((view h k).emb x).coeHom =
      (space h A).arrow ((board h A).obj base) ((board h A).obj base) (fun T => (a T).coeHom) := by
  rw [View.emb_map, ← Category.assoc, ← Iso.eq_comp_inv, here_inv]
  change _ ≫ (across h k).map x.coeHom = _
  rw [proj, Ultra.into_map, Ultra.arrow_comp_arrow]
  erw [Ultra.arrow_comp_arrow]
  apply Ultra.arrow_congr
  filter_upwards [fits k, ha] with T g hg
  rw [hg g]
  exact ((sample h k T).at_base g x).symm

def station (A : Type) : Station W f (board h A) where
  view := view h
  coh {I J} _ _ i k x := by
    classical
    let y := inflate i x
    let a (T : Finset A) : End (power W T) :=
      if g : Fits k T then inflate g.sub y else 0
    apply End.coeHom_injective
    rw [emb_eq h k y a (Eventually.of_forall fun T g => _root_.dite_eq_left g)]
    refine (emb_eq h (i.trans k) x a ?_).symm
    filter_upwards [fits k] with T g
    exact fun _ => (_root_.dite_eq_left g).trans (inflate_trans i g.sub x).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test
