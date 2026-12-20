module

public import OAI.NumberTheory.BSD.C11.E.Site.Defs
public import OAI.NumberTheory.BSD.C11.E.Site.Badge
public import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Site evaluation gauge

We evaluate bundle arrows at sites and let the resulting function matrix
act on copies of the underlying object via the grid. This is an exact
Lex functor, with gauges prescribed by the given adjustments.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι]

variable {I : Type}

namespace Grid

/-! ## Transferring families of linear maps by a grid -/

variable {k : Type} [Field k] {A B D : Type}
  [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A]

/-- Lift a family of linear maps on the site fibers. -/
def liftFamily (g : Grid k I W) (f : I → (A → k) →ₗ[k] (B → k)) :
    C.copies A W ⟶ₒ C.copies B W :=
  W.matrix g.act (Matrix.of fun b a i => LinearMap.toMatrix' (f i) b a)

variable (g : Grid k I W) (f f' : I → (A → k) →ₗ[k] (B → k))

lemma entry_liftFamily (b : B) (a : A) :
    (g.liftFamily f).entry b a = g.act (fun i => f i (Pi.single a 1) b) := by
  simp [liftFamily, LinearMap.toMatrix'_apply]

lemma liftFamily_zero : g.liftFamily (fun _ => (0 : (A → k) →ₗ[k] (B → k))) = 0 := by
  apply Obj.Hom.entry_ext
  intro b a
  rw [entry_liftFamily, Obj.Hom.entry_zero]
  exact map_zero _

lemma liftFamily_add :
    g.liftFamily (fun i => f i + f' i) = g.liftFamily f + g.liftFamily f' := by
  apply Obj.Hom.entry_ext
  intro b a
  rw [Obj.Hom.entry_add, entry_liftFamily, entry_liftFamily, entry_liftFamily, ← map_add]
  rfl

lemma liftFamily_id :
    g.liftFamily (fun _ => LinearMap.id) = (C.copies A W).id := by
  unfold liftFamily
  refine Eq.trans ?_ (matrix_one g.act)
  congr 1
  ext a b i
  simp only [Matrix.of_apply, LinearMap.toMatrix'_id, Matrix.one_apply]
  split <;> rfl

lemma liftFamily_smul (k₀ : C.Scalars k)
    (hk : ∀ a, g.act (fun _ => a) = k₀.map W a) (r : k) :
    g.liftFamily (fun i => r • f i) = k₀.act r (g.liftFamily f) := by
  apply Obj.Hom.entry_ext
  intro b a
  have rhs : (k₀.act r (g.liftFamily f)).entry b a =
      k₀.act r ((g.liftFamily f).entry b a) := by
    unfold Obj.Hom.entry
    rw [Scalars.act_comp, Scalars.comp_act]
  rw [rhs, entry_liftFamily, entry_liftFamily, Scalars.act_end, ← hk, ← map_mul]
  rfl

variable [DecidableEq B]

lemma liftFamily_comp (h : I → (B → k) →ₗ[k] (D → k)) :
    g.liftFamily (fun i => h i ∘ₗ f i) = g.liftFamily h ∘ₒ g.liftFamily f := by
  unfold liftFamily
  rw [← matrix_mul]
  congr 1
  ext b a i
  simp only [Matrix.of_apply, LinearMap.toMatrix'_comp, Matrix.mul_apply,
    Finset.sum_apply, Pi.mul_apply]

lemma liftFamily_left (hf : ∀ i, Function.Injective (f i)) :
    ∃ l, g.liftFamily l ∘ₒ g.liftFamily f = (C.copies A W).id := by
  choose l hl using fun i =>
    (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf i))
  exact ⟨l, by rw [← liftFamily_comp, funext hl, liftFamily_id]⟩

lemma liftFamily_right (hf : ∀ i, Function.Surjective (f i)) :
    ∃ r, g.liftFamily f ∘ₒ g.liftFamily r = (C.copies B W).id := by
  choose r hr using fun i =>
    (f i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hf i))
  exact ⟨r, by rw [← liftFamily_comp, funext hr, liftFamily_id]⟩

lemma liftFamily_short [DecidableEq D] (h : I → (B → k) →ₗ[k] (D → k))
    (hf : ∀ i, Function.Injective (f i))
    (he : ∀ i, Function.Exact (f i) (h i))
    (hh : ∀ i, Function.Surjective (h i)) :
    (g.liftFamily f).Short (g.liftFamily h) := by
  constructor
  · obtain ⟨l,hl⟩ := g.liftFamily_left f hf
    exact Function.LeftInverse.injective (g := g.liftFamily l) (DFunLike.congr_fun hl)
  constructor
  · ext x
    rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
    constructor
    · rintro ⟨a,rfl⟩
      have z (i) : h i ∘ₗ f i = 0 := LinearMap.ext fun a => (he i _).mpr ⟨a,rfl⟩
      rw [← Obj.Hom.comp_apply, ← liftFamily_comp, funext z, liftFamily_zero]
      rfl
    · intro hx
      choose l hl using fun i =>
        (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf i))
      choose r hr using fun i =>
        (h i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hh i))
      let t i := l i ∘ₗ (LinearMap.id - r i ∘ₗ h i)
      have eq i : f i ∘ₗ t i + r i ∘ₗ h i = LinearMap.id := by
        apply LinearMap.ext
        intro b
        change f i (l i (b - r i (h i b))) + r i (h i b) = b
        rw [← eq_sub_iff_add_eq]
        have hz : h i (b - r i (h i b)) = 0 := by
          rw [map_sub, ← LinearMap.comp_apply, hr, LinearMap.id_apply, sub_self]
        obtain ⟨a,ha⟩ := (he i _).mp hz
        rw [← ha, ← LinearMap.comp_apply (l i), hl, LinearMap.id_apply]
      have e : g.liftFamily f ∘ₒ g.liftFamily t + g.liftFamily r ∘ₒ g.liftFamily h =
          (C.copies B W).id := by
        rw [← liftFamily_comp, ← liftFamily_comp, ← liftFamily_add, funext eq, liftFamily_id]
      exact ⟨g.liftFamily t x, by simpa [hx] using DFunLike.congr_fun e x⟩
  · obtain ⟨r,hr⟩ := g.liftFamily_right h hh
    exact fun x => ⟨g.liftFamily r x, DFunLike.congr_fun hr x⟩

end Grid

namespace SiteEval
open scoped AuxFast

variable (S : SiteEval W ι I)
variable {U V Z : VB (pow ι).sp}

omit [Fintype ι] in
def point (i : I) : (pow ι).K :=
  (pow ι).pt (S.y i)

def fiberMap (f : U ⟶ᵥ V) (i : I) : Fib U →ₗ[Kalg] Fib V :=
  fib f (S.point i)

def image (f : U ⟶ᵥ V) : C.copies U.ι W ⟶ₒ C.copies V.ι W :=
  S.g.liftFamily (S.fiberMap f)

omit [Fintype ι] in
lemma image_short {f : U ⟶ᵥ V} {h : V ⟶ᵥ Z} (e : VB.SES f h) :
    (S.image f).Short (S.image h) :=
  S.g.liftFamily_short _ _ (fun _ => e.inj _) (fun _ => e.exact _) (fun _ => e.surj _)

/-- Lex functor with the standard objectwise trivialization. -/
@[implicit_reducible]
def lex : LexMod (powChart ι) C where
  obj U := C.copies U.vb.ι W
  map _ _ := S.image
  map_id _ := Grid.liftFamily_id _
  map_comp _ _ _ g f := Grid.liftFamily_comp _ (S.fiberMap f) (S.fiberMap g)
  map_add _ _ f g := Grid.liftFamily_add _ (S.fiberMap f) (S.fiberMap g)
  map_ses _ _ _ _ _ e := ⟨(S.image_short e).1, (S.image_short e).2.1⟩

theorem eval_bijective :
    Function.Bijective (eval (fun _ : Unit => W) ()) :=
  ⟨fun _ _ h => funext fun | () => h, fun x => ⟨fun _ => x,rfl⟩⟩

/-- Gauge evaluated at sites. -/
@[implicit_reducible]
def evalGauge : Gauge W ι where
  F := S.lex
  gauge t := Iso.trans ⟨_, eval_bijective⟩ (S.u t)

lemma evalGauge_gauge (t : ι → Tors) :
    (S.evalGauge.gauge t).hom =
      (S.u t).hom ∘ₒ eval (fun _ : Unit => W) () := rfl

lemma evalGauge_good (k : C.Scalars Kalg) (hk : S.Good k) :
    S.evalGauge.Good k where
  exact _ := ⟨fun e => S.image_short e⟩
  linear := ⟨fun _ _ a f => S.g.liftFamily_smul (S.fiberMap f) k hk a⟩

lemma evalGauge_badged (p : W.End → Prop) (hp : S.Badged p) :
    S.evalGauge.Badged p := by
  let tr : S.evalGauge.Trivializations := fun _ => .refl _
  have e U : (tr U).symm.hom = (C.copies U.vb.ι W).id :=
    Obj.Hom.ext fun x => (tr U).apply_symm_apply x
  have frames (U V : (powChart ι).Obj) (f : I → Fib U.vb →ₗ[Kalg] Fib V.vb) :
      S.evalGauge.InFrames p tr U V (S.g.liftFamily f) := by
    intro a b
    rw [e]
    change p ((S.g.liftFamily f).entry a b)
    rw [Grid.entry_liftFamily]
    exact hp.act _
  refine ⟨⟨tr, fun U V f => frames U V (S.fiberMap f), ?_, ?_, ?_, ?_⟩⟩
  · intro U V f hf
    obtain ⟨l,hl⟩ := S.g.liftFamily_left (S.fiberMap f) (fun _ => hf _)
    exact ⟨_, frames V U l, hl⟩
  · intro U V f hf
    obtain ⟨r,hr⟩ := S.g.liftFamily_right (S.fiberMap f) (fun _ => hf _)
    exact ⟨_, frames V U r, hr⟩
  · rintro t ⟨⟩
    rw [e]
    change p ((S.u t).hom ∘ₒ eval (fun _ : Unit => W) () ∘ₒ single (fun _ : Unit => W) ())
    rw [show eval (fun _ : Unit => W) () ∘ₒ single (fun _ : Unit => W) () = W.id from
      by ext; simp]
    exact hp.hom _
  · rintro t ⟨⟩
    suffices h : eval (fun _ : Unit => W) () ∘ₒ (S.evalGauge.gauge t).symm.hom =
        (S.u t).symm.hom from h.symm ▸ hp.inv t
    exact Obj.Hom.ext fun x => (S.u t).injective
      (((S.evalGauge.gauge t).apply_symm_apply x).trans ((S.u t).apply_symm_apply x).symm)

lemma evalGauge_read (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp) (hH : Rigid H)
    (x : S.evalGauge.F.on (testVB t w H)) (r : Tors) :
    (S.u (walk t w r)).symm (S.evalGauge.read t w H r x) =
      ∑ j : (testVB t w H).ι,
        S.g.act (fun i => secRow (testLine t w H) (S.point i) (Pi.single j 1) r)
          ((show C.copies (testVB t w H).ι W from x) j) := by
  change (S.u _).symm (S.u _ ((S.image (readVB t w H r)) x ())) = _
  rw [Iso.symm_apply_apply, image, Grid.liftFamily, matrix_apply]
  simp only [Matrix.of_apply, LinearMap.toMatrix'_apply, fiberMap, fib_readVB t w H hH]

end SiteEval
end OAI.NumberTheory.BSD.C11
