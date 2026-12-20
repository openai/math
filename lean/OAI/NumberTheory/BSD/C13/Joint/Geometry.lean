module
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
public import OAI.NumberTheory.BSD.C13.Layout.Paste
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width
public import OAI.NumberTheory.BSD.C07.Payload.Settings
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.C08.Ext.Regular
import OAI.NumberTheory.BSD.C13.Layout.Width
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.C06.XP.GridDefs
import OAI.NumberTheory.BSD.C06.XP.MarkInduction

/-!
# The comb grid

Notch labels a width over tooth `a` (positive diagonal marker choice)
plus variable λ-width T. Split propagation from this grid for marker
positivity. Splitting assertions via Künneth.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C13.Joint
open AG
open scoped ComplexOrder

/-- Tooth of the comb: a positive marker choice. -/
@[ext] structure Tooth (X : Case) (d : ℕ) where
  val : Fin d → ℚ
  pos : ∀ i, 0 < val i

variable {X : Case} {d : ℕ}

namespace Tooth

variable (a : Tooth X d)

/-- marker width (in view format). -/
def wt : Width := diagW (a.val ∘ yEquiv X d)

theorem wt_eq : a.wt = vWidth X a.val 0 :=
  (vWidth_diagW X a.val).symm

theorem valid : GoodWidthIn (yScope X d) a.wt := by
  rw [a.wt_eq]
  exact vWidth_marker ..

theorem positive : (vSplit X d).pos a.wt := by
  rw [a.wt_eq]
  exact vWidth_pos X a.pos 0

theorem wt_injective : Function.Injective (wt (X := X) (d := d)) := by
  intro a b h
  have he := diagW_injective h
  ext i
  simpa using congrFun he ((yEquiv X d).symm i)

def vol : ℝ := C07.widthProd a.val

theorem exists_split_diag (c : Axis → ℚ) (hc : (vSplit X d).Positive c) :
    ∃ a : Tooth X d, a.wt = (vSplit X d).diag c ∧ a.vol = (vSplit X d).vol c := by
  refine ⟨⟨c ∘ y X, fun i => hc _ (y_mem X i)⟩, ?_, ?_⟩
  · rw [wt_eq, v_diag]
  · rw [vol, C07.widthProd_eq, Split.vol, vSplit_m, prod_yScope]; rfl

def bump (i : Fin d) : Tooth X d :=
  ⟨Function.update a.val i (a.val i + 2), by
    intro j; rw [Function.update_apply]
    split
    · exact add_pos (a.pos _) (by norm_num)
    · exact a.pos _⟩

theorem wt_bump (i : Fin d) :
    (a.bump i).wt = a.wt + 2 • (y X i).sq := by
  let j := (yEquiv X d).symm i
  have ej : yEquiv X d j = i := (yEquiv X d).apply_symm_apply _
  have e : (a.bump i).val ∘ yEquiv X d = Function.update
      (a.val ∘ yEquiv X d) j ((a.val ∘ yEquiv X d) j + 2) := by
    funext k
    simp only [bump, Function.comp_apply, ← ej, Function.update_apply, Equiv.apply_eq_iff_eq]
  rw [wt, e, diagW_update_add]
  simp [wt, Axis.w, j, two_smul]

open C07 in
theorem vol_bump (i : Fin d) :
    a.vol + ((a.bump i).bump i).vol = 2 * (a.bump i).vol := by
  simp only [bump, vol, widthProd_update, widthMinor_update, Function.update_self]
  rw [← widthMinor_mul _ i]
  push_cast
  ring

theorem exists_add {D} (hD : DiagonalWidthIn (yScope X d) D) :
    ∃ b : Tooth X d, b.wt = a.wt + D := by
  obtain ⟨p,hp,rfl⟩ := hD.1.exists_diagW hD.2
  refine ⟨⟨a.val + p ∘ (yEquiv X d).symm,
    fun i => add_pos_of_pos_of_nonneg (a.pos _) (hp _)⟩, ?_⟩
  unfold wt
  rw [← diagW_add]
  congr 1
  ext i
  simp

end Tooth

/-- A point on a tooth of the comb. -/
structure Notch (a : Tooth X d) (T W : Width) : Prop where
  ok : GoodWidthIn {lam X} T
  eqn : W = a.wt + T

def grid (X : Case) (d : ℕ) : Set Width :=
  {W | ∃ (a : Tooth X d) (T : Width), Notch a T W}

theorem Tooth.atWidth (a : Tooth X d) {T} (h : GoodWidthIn {lam X} T) :
    Notch a T (a.wt + T) :=
  ⟨h,rfl⟩

theorem Tooth.base (a : Tooth X d) :
    Notch a 0 (vWidth X a.val 0) :=
  ⟨.zero, by rw [a.wt_eq, add_zero]⟩

section
variable {a b : Tooth X d} {T U W V : Width}

namespace Notch

theorem mem (h : Notch a T W) : W ∈ grid X d :=
  ⟨_,_,h⟩

theorem unique (h : Notch a T W) (g : Notch b U W) : a = b ∧ T = U := by
  obtain ⟨e1,e2⟩ := (parts_v X d).add_inj a.valid.2 h.ok.2 b.valid.2 g.ok.2
    (h.eqn.symm.trans g.eqn)
  exact ⟨Tooth.wt_injective e1,e2⟩

theorem positive (h : Notch a T W) : (vSplit X d).pos W := by
  rw [h.eqn]
  exact a.positive.add_u (by rw [vSplit_u]; exact h.ok)

theorem valid (h : Notch a T W) : GoodWidthIn (vScope X d) W :=
  h.positive.good

theorem sub_tooth (h : Notch a T W) (g : Notch a U V) :
    V - W = U - T := by rw [h.eqn, g.eqn, add_sub_add_left_eq_sub]

theorem sub_across (h : Notch a T W) (g : Notch b T V) :
    V - W = b.wt - a.wt := by rw [h.eqn, g.eqn, add_sub_add_right_eq_sub]

theorem step_y (h : Notch a T W) (i : Fin d) :
    Notch (a.bump i) T (W + 2 • (y X i).sq) :=
  ⟨h.ok, by rw [h.eqn, Tooth.wt_bump, add_right_comm]⟩

theorem step_lam (h : Notch a T W) :
    Notch a (T + 2 • (lam X).sq) (W + 2 • (lam X).sq) :=
  ⟨h.ok.add (.step (Finset.mem_singleton_self _)), by rw [h.eqn, add_assoc]⟩

end Notch

namespace grid

theorem pos (h : W ∈ grid X d) : (vSplit X d).pos W := by
  obtain ⟨_,_,hn⟩ := h
  exact hn.positive

open scoped Pointwise in
theorem add_diag (h : W ∈ grid X d) (hv : DiagonalWidthIn (vScope X d) V) :
    W + V ∈ grid X d := by
  change V ∈ {V | DiagonalWidthIn (vScope X d) V} at hv
  rw [← (parts_v X d).add_diagonal] at hv
  obtain ⟨V1,h1,V2,h2,rfl⟩ := hv
  obtain ⟨a,T,hn⟩ := h
  obtain ⟨b,hb⟩ := a.exists_add h1
  rw [hn.eqn, add_add_add_comm, ← hb]
  exact (b.atWidth (hn.ok.add (DiagonalWidthIn.valid h2))).mem

theorem isGrid (X : Case) (d : ℕ) : IsGrid (vScope X d) (grid X d) where
  nonempty := by
    let a : Tooth X d := ⟨1,fun _ => zero_lt_one⟩
    exact ⟨_,a.base.mem⟩
  valid _ h := (pos h).good
  step _ _ h hi := add_diag h (.step hi)

open Filter in
theorem lower (h : (vSplit X d).pos W) :
    ∃ V ∈ grid X d, (W - V).PD (vScope X d) := by
  obtain ⟨n,hn,hd⟩ := ((eventually_gt_atTop (0:ℕ)).and h.lower_sandwich).exists
  refine ⟨_,?_,hd⟩
  let a : Tooth X d := ⟨fun _ => 1 / n, fun _ => by positivity⟩
  have ha : a.wt = (1 / (n:ℚ)) • projW (vSplit X d).m := diagW_const _ _
  rw [← ha, sub_eq_add_neg]
  refine (a.atWidth ?_).mem
  have hT := ((GoodWidthIn.proj (vSplit X d).allDiv_u).nsmul n).neg
  rwa [← vSplit_u X d]

variable {C : Stage} [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI]

theorem good (F : LexMod (widthChart X.E (vScope X d)) C)
    (ha : ∀ V ∈ grid X d, F.IsAcyclic V) (h : (vSplit X d).pos W) :
    F.Good W := by
  obtain ⟨V,hv,hpd⟩ := lower h
  have g : F.Good V := ⟨(pos hv).good, fun hd => ha _ (add_diag hv hd)⟩
  exact g.of_pd h.good hpd

end grid

/-- To check a predicate of grid action-arrows, stable under composition
and addition, check separately within each tooth and across teeth. -/
theorem grid.induction [MarkAPI]
    (P : ∀ W V, W ∈ grid X d → V ∈ grid X d → MarkVal → Prop)
    (add : ∀ {W V h g s t}, P W V h g s → P W V h g t → P W V h g (s+t))
    (mul : ∀ {W U V} h m g {s t}, s ∈ marks X.E (U-W) → t ∈ marks X.E (V-U) →
      P W U h m s → P U V m g t → P W V h g (s*t))
    (tooth : ∀ {a T U W V} (p : Notch a T W) (q : Notch a U V) {s},
      s ∈ marks X.E (U - T) → P W V p.mem q.mem s)
    (across : ∀ {a b T W V} (p : Notch a T W) (q : Notch b T V) {s},
      s ∈ marks X.E (b.wt - a.wt) → P W V p.mem q.mem s)
    (h : W ∈ grid X d) (g : V ∈ grid X d)
    {s} (hs : s ∈ marks X.E (V-W)) : P W V h g s := by
  obtain ⟨a,T,p⟩ := h
  obtain ⟨b,U,q⟩ := g
  rw [p.eqn, q.eqn, add_sub_add_comm] at hs
  refine (parts_v X d).marks_induction (b.valid.sub a.valid) (q.ok.sub p.ok) s hs ?_
    (fun _ _ _ _ => add)
  intro s t hs ht
  have r := b.atWidth p.ok
  exact mul _ r.mem _ (by rwa [p.sub_across r]) (by rwa [r.sub_tooth q])
    (across p r hs) (tooth r q ht)

/-- Descent of data on the comb, widthwise. -/
theorem grid.descend {D : Width → Type*}
    (f : ∀ {a : Tooth X d} {T W}, Notch a T W → D W) :
    ∃ g : ∀ W ∈ grid X d, D W, ∀ {a T W} (h : Notch a T W), g W h.mem = f h := by
  have e : ∀ W ∈ grid X d, ∃ z : D W, ∀ {a T} (h : Notch a T W), z = f h := by
    rintro W ⟨a,T,p⟩
    refine ⟨f p, fun q => ?_⟩
    obtain ⟨rfl,rfl⟩ := p.unique q
    rfl
  exact ⟨fun W h => (e W h).choose, fun p => (e _ p.mem).choose_spec p⟩

end

/-! ## Racks -/

variable {C : Stage}

abbrev combChart (X : Case) (d : ℕ) := widthChart X.E (vScope X d)
abbrev toothChart (X : Case) := widthChart X.E {lam X}
abbrev spineChart (X : Case) (d : ℕ) := widthChart X.E (yScope X d)

/-- Teeth of a module, with marker operators (bars).
The operators could equivalently be derived by continuation. -/
structure Rack (F : LexMod (combChart X d) C)
    (H : Tooth X d → LexMod (toothChart X) C) where
  iso {a T W} (p : Notch a T W) :
    F.eval W ≅ₒ (H a).eval T
  bar (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (H a).Hom (H b)
  tooth {a T U W V} (p : Notch a T W) (q : Notch a U V) {s}
      (hs : s ∈ marks X.E (U - T)) :
    Sq (iso p).hom (iso q).hom (F.act W V s) ((H a).act T U s)
  across {a b T W V} (p : Notch a T W) (q : Notch b T V) {s}
      (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (iso p).hom (iso q).hom (F.act W V s) ((bar a b hs).eval T)

namespace Rack

variable {F G : LexMod (combChart X d) C}
variable {H K : Tooth X d → LexMod (toothChart X) C}
variable (r : Rack F H) (r' : Rack G K)

/-- Cube, four vertical squares, conclude top given bottom. -/
theorem cube
    {A B C' D A₂ B₂ C₂ D₂ : C.Obj}
    {a : A ⟶ₒ A₂} {b : B ⟶ₒ B₂} {c : C' ⟶ₒ C₂} {d' : D ≅ₒ D₂}
    {l : A ⟶ₒ C'} {m : B ⟶ₒ D} {l₂ : A₂ ⟶ₒ C₂} {m₂ : B₂ ⟶ₒ D₂}
    {f : A ⟶ₒ B} {g : C' ⟶ₒ D} {f₂ : A₂ ⟶ₒ B₂} {g₂ : C₂ ⟶ₒ D₂}
    (hl : Sq a c l l₂) (hm : Sq b d'.hom m m₂)
    (hf : Sq a b f f₂) (hg : Sq c d'.hom g g₂)
    (h : Sq l₂ m₂ f₂ g₂) :
    Sq l m f g := by
  apply Sq.of_apply
  intro x
  apply d'.injective
  change d'.hom (m _) = d'.hom (g _)
  rw [hm.w_apply, hg.w_apply, hf.w_apply, hl.w_apply, h.w_apply]

/-- Commutation with bars at zero. -/
def Natural (f : ∀ a, (H a).Hom (K a)) : Prop :=
  ∀ (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)),
    Sq ((f a).eval 0) ((f b).eval 0) ((r.bar a b hs).eval 0) ((r'.bar a b hs).eval 0)

theorem natural_eval (hl : (toothChart X).X.HasLines) (he : ∀ a, (H a).Exact)
    (f : ∀ a, (H a).Hom (K a)) (hf : r.Natural r' f)
    (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) (T : Width) :
    Sq ((f a).eval T) ((f b).eval T) ((r.bar a b hs).eval T) ((r'.bar a b hs).eval T) := by
  have e : (f b).comp (r.bar a b hs) = (r'.bar a b hs).comp (f a) :=
    LexMod.Hom.ext_eval hl (he a) 0 (hf a b hs).w
  exact ⟨congrArg (fun g => g.eval T) e⟩

/-- A transformation between modules restricting on teeth to the given maps. -/
def Extends (f : ∀ a, (H a).Hom (K a)) (g : F.Hom G) : Prop :=
  ∀ {a T W} (p : Notch a T W),
    Sq (r.iso p).hom (r'.iso p).hom (g.eval W) ((f a).eval T)

variable [stage.GradeAPI] [MarkAPI] [stage.SetupAPI] [EncodeAPI] [LexCogenAPI]

theorem lift (hl : (toothChart X).X.HasLines) (he : ∀ a, (H a).Exact)
    (f : ∀ a, (H a).Hom (K a)) (hf : r.Natural r' f) :
    ∃ g : F.Hom G, r.Extends r' f g := by
  obtain ⟨u,hu⟩ := grid.descend (D := fun W => F.eval W ⟶ₒ G.eval W)
    (fun {a T _} p => (r'.iso p).symm.hom ∘ₒ (f a).eval T ∘ₒ (r.iso p).hom)
  have sq {a T W} (p : Notch a T W) :
      Sq (r.iso p).hom (r'.iso p).hom (u W p.mem) ((f a).eval T) := by
    rw [hu p]
    constructor
    rw [← Obj.Hom.assoc]; simp
  have nat (W) (h) (V) (g) (s) (hs : s ∈ marks X.E (V-W)) :
      Sq (u W h) (u V g) (F.act W V s) (G.act W V s) := by
    refine grid.induction (fun W V h g s => Sq (u W h) (u V g) (F.act W V s) (G.act W V s))
      ?_ ?_ ?_ ?_ h g hs
    · intro W V h g s t ps pt
      rw [F.act_add, G.act_add]
      exact ps.hadd pt
    · intro W U V h m g s t hs ht ps pt
      have val := (grid.isGrid X d).valid
      rw [mul_comm, F.act_mul (val h) (val m) (val g) ht hs, G.act_mul (val h) (val m) (val g) ht hs]
      exact ps.horiz pt
    · intro a T U W V p q s hs
      exact cube (sq p) (sq q) (r.tooth p q hs) (r'.tooth p q hs)
        ⟨(f a).naturality_act T U s⟩
    · intro a b T W V p q s hs
      exact cube (sq p) (sq q) (r.across p q hs) (r'.across p q hs)
        (r.natural_eval r' hl he f hf a b hs T)
  refine ⟨LexMod.Hom.ofGrid (grid.isGrid X d) u
    (fun W h V g s hs => (nat W h V g s hs).w), ?_⟩
  intro a T W p
  rw [LexMod.Hom.ofGrid_eval _ _ _ p.mem]
  exact sq p

end Rack

/-! ## Arithmetic compatibility -/

namespace Rack

open AC

variable {A : AC}

theorem integral_sq {U V U' V' : A.Bundle} (e : U ≅ᵦ U') (e' : V ≅ᵦ V')
    {f : U.fiber ⟶ₒ V.fiber} {g : U'.fiber ⟶ₒ V'.fiber}
    (sq : Sq e.fiber.hom e'.fiber.hom f g) (h : U'.Integral V' g) :
    U.Integral V f := by
  have w : e'.fiber.symm.hom ∘ₒ g ∘ₒ e.fiber.hom = f := by
    rw [← sq.w, ← Obj.Hom.assoc]
    simp
  rw [← w]
  exact e'.symm.hom.integral.comp (h.comp e.hom.integral)

/-- A generic rack that respects forms, with acyclicity and exactness conditions. -/
structure Sound (F : BLex (combChart X d) A) (H : Tooth X d → BLex (toothChart X) A)
    (r : Rack F.gen (fun a => (H a).gen)) : Prop where
  good {W} : (vSplit X d).pos W → F.Good W
  exact (a) : (H a).Exact
  transport {a T W} (p : Notch a T W) :
    (F.eval W).form.transport (r.iso p) = ((H a).eval T).form

namespace Sound

variable {F G : BLex (combChart X d) A}
variable {H K : Tooth X d → BLex (toothChart X) A}
variable {r : Rack F.gen (fun a => (H a).gen)} {r' : Rack G.gen (fun a => (K a).gen)}
variable (h : r.Sound F H)

def iso {a T W} (p : Notch a T W) :
    F.eval W ≅ᵦ (H a).eval T :=
  Bundle.transportFormIso _ _ (r.iso p) (h.transport p)

theorem iso_fiber {a T W} (p : Notch a T W) :
    (h.iso p).fiber = r.iso p := rfl

theorem tooth {a T U W V} (p : Notch a T W) (q : Notch a U V)
    {s} (hs : s ∈ marks X.E (U - T)) :
    (h.iso q).hom ∘ᵦ F.act W V s = (H a).act T U s ∘ᵦ (h.iso p).hom :=
  Bundle.Hom.ext_fiber (r.tooth p q hs).w

variable [stage.GradeAPI] [stage.SetupAPI]

include h in
theorem integral_bar (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (H a).Integral (H b) (r.bar a b hs) := by
  apply (BLex.integral_iff_cogen ((IsGrid.all _).cogen _)).mpr
  rintro ⟨T,hT⟩
  have p := a.atWidth hT
  have q := b.atWidth hT
  exact integral_sq (h.iso p).symm (h.iso q).symm (r.across p q hs).vinv
    (F.act _ _ s).integral

def bar (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (H a).Hom (H b) :=
  (h.integral_bar a b hs).lift

theorem bar_gen (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (h.bar a b hs).gen = r.bar a b hs := rfl

theorem across {a b T W V} (p : Notch a T W) (q : Notch b T V)
    {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (h.iso q).hom ∘ᵦ F.act W V s = (h.bar a b hs).eval T ∘ᵦ (h.iso p).hom :=
  Bundle.Hom.ext_fiber (r.across p q hs).w

include h in
theorem integral (h' : r'.Sound G K)
    (hl : (toothChart X).X.HasLines)
    {f : ∀ a, (H a).gen.Hom (K a).gen} {g : F.gen.Hom G.gen} (hg : r.Extends r' f g)
    (hf : ∀ a, ((H a).eval 0).Integral ((K a).eval 0) ((f a).eval 0)) :
    F.Integral G g := by
  apply (BLex.integral_iff_cogen ((grid.isGrid X d).cogen _)).mpr
  rintro ⟨W, a, T, p⟩
  exact integral_sq (h.iso p) (h'.iso p) (hg p)
    ((BLex.integral_iff_eval hl (h.exact a) 0).mpr (hf a) (.ofTag T))

end Sound
end Rack
end OAI.NumberTheory.BSD.C13.Joint
