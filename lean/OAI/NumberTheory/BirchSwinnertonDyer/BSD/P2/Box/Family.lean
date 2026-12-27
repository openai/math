module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Families of box projectives

In any supported quick presentation, the concrete box matrices
form VP objects on fast families, with split increase maps.
-/

namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable {D E F : ι → Box I r}

/-- Fast boxes on given support. -/
structure Fits (b : Budget ι) (Ω : ι → Set I) (D : ι → Box I r) : Prop where
  fast : Fast b D
  span : ∀ i, (D i).live ⊆ Ω i

lemma Fits.base (b : Budget ι) (Ω : ι → Set I) :
    Fits b Ω (fun _ => (Box.base : Box I r)) :=
  ⟨.base _, by simp⟩

lemma Fits.enlarge (h : Fits b Ω D) {Ω'} (e : Ω ≤ Ω') : Fits b Ω' D :=
  ⟨h.fast, fun i => (h.span i).trans (e i)⟩

lemma Fits.comp (h : Fits b Ω D) (f : κ → ι) :
    Fits (b.comp f) (fun i => Ω (f i)) (fun i => D (f i)) :=
  ⟨h.fast.comp f, fun i => h.span (f i)⟩

lemma Fits.mono (h : Fits b Ω D) {b'} (e : b.Le b') : Fits b' Ω D :=
  ⟨h.fast.mono e, h.span⟩

lemma Fits.single (a : ι → I) {p : ι → P} (ha : ∀ i, a i ∈ Ω i)
    (hp : Bound.ScaledModerate b.v b.T (fun i => max (mass (p i)) 0)) :
    Fits b Ω (fun i => (Box.single (a i) (p i) : Box I r)) :=
  ⟨Fast.single a hp, fun i _ h => by
    by_contra he
    exact h (single_of_ne (ne_of_mem_of_not_mem (ha i) he).symm _)⟩

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep

/-- Certificate sufficient for VP. -/
structure Cert (ρ : Rep V A) (L : Plot A) (M : Support I A) : Prop where
  quick : ρ.Quick L
  supported : ρ.Supported M

namespace Cert

variable (c : ρ.Cert L M)

/-- Family VP box. -/
@[instance_reducible]
def obj (hD : Fits b Ω D) : VP L b (fun i => M (Ω i)) :=
  VP.concrete (fun i => ρ.rect.obj (D i))
    (fun i => c.supported.obj _ (hD.span i)) (c.quick.obj hD.fast)

lemma concrete (hD : Fits b Ω D) : (c.obj hD).IsConcrete := rfl

/-- Lift a boxwise arrow. -/
def lift (hD : Fits b Ω D) (hE : Fits b Ω E) (f : ∀ i, ρ.rect.obj (D i) ⟶ ρ.rect.obj (E i))
    (hs : ∀ i, (f i).over (M (Ω i))) (hg : L.Good b (fun i => (f i).matrix)) :
    c.obj hD ⟶ c.obj hE :=
  ⟨f,hs,(VP.good_iff_concrete (c.concrete hD) (c.concrete hE) _).mpr hg⟩

def map (hD : Fits b Ω D) (hE : Fits b Ω E) (h : D ≤ E) :
    c.obj hD ⟶ c.obj hE :=
  c.lift hD hE (fun i => inc ρ.rect (h i))
    (fun i => c.supported.map _ (hD.span i) (hE.span i)) (c.quick.map hD.fast hE.fast h)

def back (hD : Fits b Ω D) (hE : Fits b Ω E) (h : D ≤ E) :
    c.obj hE ⟶ c.obj hD :=
  c.lift hE hD (fun i => Box.back ρ.rect (h i))
    (fun i => c.supported.back _ (hD.span i) (hE.span i)) (c.quick.back hD.fast hE.fast h)

@[simp] lemma map_id (hD : Fits b Ω D) : c.map hD hD le_rfl = 𝟙 _ :=
  VP.Hom.ext fun i => inc_id ρ.rect (D i)

@[reassoc (attr := simp)]
lemma map_map (hD : Fits b Ω D) (hE : Fits b Ω E) (hF : Fits b Ω F) (h : D ≤ E) (k : E ≤ F) :
    c.map hD hE h ≫ c.map hE hF k = c.map hD hF (h.trans k) :=
  VP.Hom.ext fun i => inc_trans ρ.rect (h i) (k i)

@[reassoc (attr := simp)]
lemma map_back (hD : Fits b Ω D) (hE : Fits b Ω E) (h : D ≤ E) :
    c.map hD hE h ≫ c.back hD hE h = 𝟙 _ :=
  VP.Hom.ext fun i => inc_back ρ.rect (h i)

instance (hD : Fits b Ω D) (hE : Fits b Ω E) (h : D ≤ E) : IsSplitMono (c.map hD hE h) :=
  .mk' ⟨_, c.map_back hD hE h⟩

def eval (hD : Fits b Ω D) (hE : Fits b Ω E) {u : ι → Route I P}
    (h : ∀ i, (u i).Valid (D i) (E i)) (hu : Short b u) (hs : ∀ i, (u i).live ⊆ Ω i) :
    c.obj hD ⟶ c.obj hE :=
  c.lift hD hE (fun i => (h i).eval ρ.rect)
    (fun i => c.supported.eval _ (hD.span i) (hE.span i) (hs i))
    (c.quick.eval hD.fast hE.fast h hu)

def proj (hD : Fits b Ω D) (hE : Fits b Ω E) {a : ι → I}
    (h : ∀ i, Split (a i) (D i) (E i) (F i)) (ha : ∀ i, a i ∈ Ω i) :
    c.obj hD ⟶ c.obj hE :=
  c.lift hD hE (fun i => (h i).proj ρ.rect)
    (fun i => c.supported.proj _ (hD.span i) (ha i))
    (c.quick.proj hD.fast hE.fast h)

lemma vanishes (hD : Fits b Ω D) (h : ∀ i, ∃ a, mass (D i a) ≤ (0:ℝ)) :
    IsZero (c.obj hD) := by
  rw [IsZero.iff_id_eq_zero]
  refine VP.Hom.ext fun i => ?_
  obtain ⟨a,ha⟩ := h i
  exact (Binary.vanishes (V := ρ.rect) _ a ha).eq_of_src ..

lemma split (hD : Fits b Ω D) (hE : Fits b Ω E) (hF : Fits b Ω F) {a : ι → I}
    (h : ∀ i, Split (a i) (D i) (E i) (F i)) (ha : ∀ i, a i ∈ Ω i) :
    Rect.Duo (c.map hE hD (fun i => (h i).left)) (c.map hF hD (fun i => (h i).right)) :=
  ⟨c.proj hD hE h ha, c.proj hD hF (fun i => (h i).symm) ha,
   VP.Hom.ext (fun i => (h i).left_proj ρ.rect),
   VP.Hom.ext (fun i => (h i).symm.right_proj ρ.rect),
   VP.Hom.ext (fun i => (h i).right_proj ρ.rect),
   VP.Hom.ext (fun i => (h i).symm.left_proj ρ.rect),
   VP.Hom.ext (fun i => (h i).add_proj ρ.rect)⟩

lemma iso (hD : Fits b Ω D) (hE : Fits b Ω E) (h : D ≤ E)
    (hi : ∀ i, IsIso (inc ρ.rect (h i))) : IsIso (c.map hD hE h) := by
  refine ⟨_,c.map_back hD hE h, VP.Hom.ext (fun i => ?_)⟩
  change Box.back ρ.rect (h i) ≫ inc ρ.rect (h i) = 𝟙 _
  rw [← cancel_epi (inc ρ.rect (h i)), ← Category.assoc, inc_back,
    Category.id_comp, Category.comp_id]

/-- Functor on fitting boxes. -/
@[instance_reducible]
def diagram (b : Budget ι) (Ω : ι → Set I) :
    {D : ι → Box I r // Fits b Ω D} ⥤ VP L b (fun i => M (Ω i)) where
  obj D := c.obj D.2
  map {D E} f := c.map D.2 E.2 f.le
  map_id D := c.map_id D.2
  map_comp f g := (c.map_map _ _ _ f.le g.le).symm

end Cert
end Rep
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
