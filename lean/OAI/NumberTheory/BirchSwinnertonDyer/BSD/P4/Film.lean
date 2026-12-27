module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station

/-!
# Viewing a cell on a sensor

Match an arithmetic raw matrix with sensor calculations.

* `xs`: sensor sections (an `Obj`).
* `Film i X`: a box realizing Dress X, with the relevant
  regularity for station matching.
* `chart`: identifies sensor sections with the actual
  matrix at this precision.
* `peer`: read arrows on sensor sections as actual finite
  matrices. The basic `peer_send` formula uses `tracks`
  for matching arrows along the station comparison.

Only uses one sensor, one window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log P2 Skip

section Abstract

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

/-- Representation at a test. -/
abbrev Viewer (F : P ⥤ Q) [F.Additive] (X : Obj P) (x : Q) :=
  RepBy ((Obj.change F).obj X) x

namespace Viewer

variable {X Y Z : Obj P} {x y z : Q} {F : P ⥤ Q} [F.Additive]
  (r : Viewer F X x) (s : Viewer F Y y) (t : Viewer F Z z)

abbrev ray := RepBy.ray F r

lemma tight : r.ray.Tight := r.ray_tight F

/-- Read matrix of a sensor arrow. -/
def peer (f : X ⟶ Y) : x ⟶ y :=
  r.send s ((Obj.change F).map f)

lemma peer_eq (f a) :
    r.peer s f = a ↔
      here f ≫ₛ s.ray = r.ray ≫ₛ here ((reps _).map a) :=
  (r.send_eq ..).trans (r.rel_iff_ray F)

lemma peer_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.peer t (f ≫ g) = r.peer s f ≫ s.peer t g := by
  rw [peer, Functor.map_comp, RepBy.send_comp _ s]; rfl

@[simp] lemma peer_id : r.peer r (𝟙 _) = 𝟙 _ := by simp [peer]

@[simp] lemma peer_zero : r.peer s 0 = 0 := by simp [peer]

@[simp] lemma peer_add (f g) :
    r.peer s (f+g) = r.peer s f + r.peer s g := by simp [peer]

@[simp] lemma peer_neg (f) : r.peer s (-f) = -r.peer s f := by simp [peer]

@[simp] lemma peer_sub (f g) : r.peer s (f-g) = r.peer s f-r.peer s g := by simp [peer]

@[simp] lemma peer_sum {ι : Type*} (S : Finset ι) (f : ι → (X ⟶ Y)) :
    r.peer s (∑ i ∈ S, f i) = ∑ i ∈ S, r.peer s (f i) := by simp [peer]

@[simp] lemma peer_nsmul (n : ℕ) (f) : r.peer s (n • f) = n • r.peer s f := by
  induction n with
  | zero => simp
  | succ _ h => simp [succ_nsmul,h]

instance (f) [IsIso f] : IsIso (r.peer s f) := by unfold peer; infer_instance

variable {P' : Type*} [Category.{h} P'] [Preadditive P']

/-- Compatibility across tests. -/
lemma peer_map (G : Q ⥤ R) [G.Additive]
    {X' Y' : Obj P'} {F' : P' ⥤ R} [F'.Additive]
    (r' : Viewer F' X' (G.obj x)) (s' : Viewer F' Y' (G.obj y))
    {u : Skip X X'} {v : Skip Y Y'}
    (hu : u.Tight)
    (er : u ≫ₛ r'.ray = r.ray ≫ₛ repSkip G (𝟙 _))
    (es : v ≫ₛ s'.ray = s.ray ≫ₛ repSkip G (𝟙 _))
    {f f'} (h : here f ≫ₛ v = u ≫ₛ here f') :
    r'.peer s' f' = G.map (r.peer s f) := by
  rw [peer_eq]
  apply hu.cancel
  · change 𝟭 _ ⋙ _ = _ ⋙ 𝟭 _
    rw [Functor.id_comp,Functor.comp_id]
  rw [← reassoc h, es, reassoc ((r.peer_eq s f _).mp rfl), reassoc er, repSkip_square_id]

lemma extend {Z : Obj R} (u : Skip X (Z : Obj R)) (hu : u.Tight)
    (G : Q ⥤ P') [G.Additive] (F' : R ⥤ P') [F'.Additive]
    (e : u.base ⋙ Obj.change F' = Obj.change F ⋙ Obj.change G) :
    ∃ v : Viewer F' Z (G.obj x),
      u ≫ₛ v.ray = r.ray ≫ₛ repSkip G (𝟙 _) := by
  obtain ⟨v,h⟩ := hu.factor _ (r.tight.seq (repSkip_tight G (𝟙 _))) e
  exact ⟨⟨v⟩,h⟩

/-- Replace sensor object. -/
def along (e : X ≅ Y) : Viewer F Y x :=
  r.pre ((Obj.change F).mapIso e.symm)

lemma peer_along (e : X ≅ Y) :
    r.peer (r.along e) e.hom = 𝟙 _ :=
  (RepBy.Rel.symm (i := Iso.refl _) (r.rel_pre ((Obj.change F).mapIso e.symm))).send

end Viewer

end Abstract

namespace Sonde

variable {α I : Type} {R : Realization} [R.World] {b : Budget α}
    {B : α → AxBlock ℝ I} (s : Sonde R b B)

abbrev Chip := Raw (End (R.Wmod (s.p.val ^ s.n)))

/-- Read the reduction of an arithmetic matrix. -/
abbrev raw : Raw R.A ⥤ s.Chip :=
  Raw.baseChange (R.reduce _)

/-- Forget support of a sensor matrix. -/
abbrev forget : s.sense.P ⥤ s.Chip :=
  RawOver.forget _

lemma change_forget : s.change ⋙ s.forget = VP.eval s.i ⋙ s.raw := rfl

lemma change_forget_obj :
    Obj.change s.change ⋙ Obj.change s.forget =
      Obj.change (VP.eval s.i) ⋙ Obj.change s.raw :=
  (Obj.change_comp ..).symm.trans (Obj.change_comp (VP.eval s.i) s.raw)

end Sonde

namespace WX

variable {C : Context} {W : WX C}

/-- Slot at the sensor. -/
abbrev Tray.skin (x : W.Tray) (s : W.Probe) :=
  s.sense.slot (x.w s.i) (s.cuts W.dial x.ps)

/-- Sections at the sensor. -/
abbrev Box.xs (x : W.Box) (s : W.Probe) :=
  (Γ (x.skin s)).obj (s.tw W.dial x.d)

namespace Box

variable (s : W.Probe) {x y z : W.Box} (hx : x.Solid) (hy : y.Solid) (hz : z.Solid)

/-- Comparison on sections. -/
abbrev transfer :
    (Obj.change s.change).obj x.sec ≅ x.xs s :=
  (hx.test s).app x.d

abbrev trace := Skip.mk _ (transfer s hx).hom

lemma tight_trace : (trace s hx).Tight :=
  inferInstanceAs (IsIso (transfer s hx).hom)

/-- Comparison of arrows on sections. -/
def Tracks (f : x.sec ⟶ y.sec) (g : x.xs s ⟶ y.xs s) : Prop :=
  (Obj.change s.change).map f ≫ (transfer s hy).hom = (transfer s hx).hom ≫ g

lemma tracks_iff (f : x.sec ⟶ y.sec) (g : x.xs s ⟶ y.xs s) :
    Tracks s hx hy f g ↔ here f ≫ₛ trace s hy = trace s hx ≫ₛ here g :=
  square_iff.symm

lemma exists_tracks (f : x.sec ⟶ y.sec) :
    ∃ g, Tracks s hx hy f g :=
  ⟨(transfer s hx).inv ≫ (Obj.change s.change).map f ≫ (transfer s hy).hom,
    ((transfer s hx).hom_inv_id_assoc _).symm⟩

lemma tracks_id :
    Tracks s hx hx (𝟙 _) (𝟙 _) := by simp [Tracks]

namespace Tracks

variable {s hx hy hz}
variable {f : x.sec ⟶ y.sec} {g : x.xs s ⟶ y.xs s}

@[reassoc] lemma hom (h : Tracks s hx hy f g) :
    (Obj.change s.change).map f ≫ (transfer s hy).hom = (transfer s hx).hom ≫ g := h

lemma comp (h : Tracks s hx hy f g) {f' g'} (h' : Tracks s hy hz f' g') :
    Tracks s hx hz (f ≫ f') (g ≫ g') := by
  rw [Tracks,Functor.map_comp_assoc,h'.hom,h.hom_assoc]

lemma unique (h : Tracks s hx hy f g) {g'} (h' : Tracks s hx hy f g') :
    g = g' := (cancel_epi _).mp (h.hom.symm.trans h'.hom)

lemma isIso (h : Tracks s hx hy f g) [IsIso f] :
    IsIso g := by
  have : IsIso ((transfer s hx).hom ≫ g) := by rw [← h.hom]; infer_instance
  exact IsIso.of_isIso_comp_left (transfer s hx).hom g

end Tracks

/-- Film for a cell. -/
structure Film (x : W.Box) (i : W.α) (X : Dress C) : Prop where
  sees : x.Sees i X
  solid : x.Solid

namespace Film

variable {X Y : Dress C}
variable (a : x.Film s.i X) (b : y.Film s.i Y)

/-- Integral leg. -/
abbrev integral :
    Viewer (VP.eval s.i) x.sec X.raw := a.sees.see

lemma exists_chart :
    ∃ v : Viewer s.forget (x.xs s) (s.raw.obj X.raw),
      trace s a.solid ≫ₛ v.ray = (integral s a).ray ≫ₛ repSkip s.raw (𝟙 _) :=
  (integral s a).extend _ (tight_trace s a.solid) s.raw s.forget s.change_forget_obj

/-- Chart: sensor sections viewed at the actual gauge. -/
def chart : Viewer s.forget (x.xs s) (s.raw.obj X.raw) :=
  (a.exists_chart s).choose

lemma chart_spec :
    trace s a.solid ≫ₛ (a.chart s).ray = a.sees.ray ≫ₛ repSkip s.raw (𝟙 _) :=
  (a.exists_chart s).choose_spec

lemma peer_send {f : x.sec ⟶ y.sec} {g : x.xs s ⟶ y.xs s}
    (h : Tracks s a.solid b.solid f g) :
    (a.chart s).peer (b.chart s) g = s.raw.map (a.sees.send b.sees f) :=
  Viewer.peer_map (a.integral s) (b.integral s) s.raw _ _
    (tight_trace s a.solid) (a.exists_chart s).choose_spec (b.exists_chart s).choose_spec
    ((tracks_iff ..).mp h)

end Film

open SharedCat

/-- Transfer a station operation on sections. -/
lemma tracks_Sat {d e} {f : Sat x.slot y.slot d}
    {g : Sat (x.skin s) (y.skin s) e}
    (h : (hx.test s).Rel (hy.test s) f g)
    (a : x.d + d ≤ y.d) :
    Tracks s hx hy (f.Γ.app _ _ a)
      (g.Γ.app _ _ (h.fee a)) :=
  h.comm _ _ a

end Box
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
